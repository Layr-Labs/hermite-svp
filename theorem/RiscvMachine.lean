import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import RiscvZkvm.Rv64.Execution
import RiscvZkvm.Rv64.StepOn
import RiscvZkvm.Interpreter.Decode

/-!
# Fixed RV64IM executor

Adapted from `CommitGolf/Riscv.lean` in Layr-Labs/commit.golf, commit
`181f74f6b24a913bdca4ea4488709f4b1e8eade7` (Apache-2.0; see
`THIRD_PARTY_NOTICES.md`). The instruction decoder, word-operation corrections,
memory checks and cycle prices are preserved. The underlying instruction
semantics are pinned to riscv-zkvm commit
`4634e41b229da4256e4a1f1688b94133fffa4af0`.

This is a finite machine: 64-bit words, 64 GiB of addressable data memory, and an
immutable submitted instruction image smaller than 1 MiB including its data.
Normal instructions cost one modeled cycle. Integer multiplication and division
cost four modeled cycles.

HALT (`ECALL` with `t0 = 1`) exits successfully when `a0 = 0`. RAND64
(`ECALL` with `t0 = 2`) writes the next independent uniform 64-bit word to
`a0` for one cycle. Other syscalls fail.
-/

namespace HermiteSVP.Riscv

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter

abbrev State := MachineState
abbrev Byte := BitVec 8

def MEMORY_BYTES : Nat := 2 ^ 36
def MAX_PROGRAM_BYTES : Nat := 2 ^ 20

structure Image where
  code : List (BitVec 32)
  data : List Byte

def Image.byteSize (image : Image) : Nat :=
  4 * image.code.length + image.data.length

/-- Embedded data sits at the top of data memory, aligned to 16 bytes. -/
def dataBase (image : Image) : Nat :=
  16 * ((MEMORY_BYTES - image.data.length) / 16)

abbrev DisjointBuffers (left right : Nat × Nat) : Prop :=
  left.2 = 0 ∨ right.2 = 0 ∨
    left.1 + left.2 ≤ right.1 ∨ right.1 + right.2 ≤ left.1

abbrev LayoutValid (buffers : List (Nat × Nat)) (image : Image) : Prop :=
  (∀ buffer ∈ buffers,
    buffer.1 % 8 = 0 ∧ buffer.1 + buffer.2 ≤ dataBase image) ∧
  buffers.Pairwise DisjointBuffers

abbrev Image.Valid (image : Image) (buffers : List (Nat × Nat)) : Prop :=
  image.byteSize < MAX_PROGRAM_BYTES ∧ LayoutValid buffers image

def initialMachine : State :=
  { regs := fun _ => 0, mem := fun _ => 0, pc := 0x1000 }

def rangeValid (address : BitVec 64) (bytes : Nat) : Bool :=
  decide (address.toNat + bytes ≤ MEMORY_BYTES)

def accessValid (address : BitVec 64) (bytes : Nat) : Bool :=
  rangeValid address bytes && decide (address.toNat % bytes = 0)

/-- Little-endian read of exactly `bytes` bytes, without changing the machine. -/
def readBuffer (state : State) (address bytes : Nat) : BitVec (8 * bytes) :=
  BitVec.ofNat (8 * bytes)
    (∑ i ∈ Finset.range bytes,
      (state.getByte (BitVec.ofNat 64 (address + i))).toNat * 2 ^ (8 * i))

inductive WordOp where
  | add | sub | sll | srl | sra | mul | div | divu | rem | remu
  deriving DecidableEq

inductive Instruction where
  | base (instruction : Instr)
  | word (op : WordOp) (rd rs1 rs2 : Reg)
  | sraiw (rd rs1 : Reg) (shift : BitVec 5)

/-- Decode exact ECALL/EBREAK encodings and the reference's corrected word
operations before using the pinned RV64IM decoder. CSR encodings are rejected. -/
def decodeInstruction (word : BitVec 32) : Option Instruction := do
  let opcode := (word.extractLsb' 0 7).toNat
  let rd := regOfBits (word.extractLsb' 7 5)
  let rs1 := regOfBits (word.extractLsb' 15 5)
  let rs2 := regOfBits (word.extractLsb' 20 5)
  let f3 := (word.extractLsb' 12 3).toNat
  let f7 := (word.extractLsb' 25 7).toNat
  if opcode = 0x73 then
    if word = 0x00000073 then return .base .ECALL
    else if word = 0x00100073 then return .base .EBREAK
    else none
  else if opcode = 0x3b then
    let op ← match f7, f3 with
      | 0, 0 => some WordOp.add
      | 0x20, 0 => some .sub
      | 0, 1 => some .sll
      | 0, 5 => some .srl
      | 0x20, 5 => some .sra
      | 1, 0 => some .mul
      | 1, 4 => some .div
      | 1, 5 => some .divu
      | 1, 6 => some .rem
      | 1, 7 => some .remu
      | _, _ => none
    return .word op rd rs1 rs2
  else if opcode = 0x1b && f3 = 5 && f7 = 0x20 then
    return .sraiw rd rs1 (word.extractLsb' 20 5)
  else
    return .base (← decode word)

/-- Word operations produce a 32-bit result, later sign-extended to 64 bits.
Division and remainder by zero follow the same RV64 rules as the reference. -/
def wordResult (op : WordOp) (a b : BitVec 32) : BitVec 32 :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .sll => a <<< (b.toNat % 32)
  | .srl => a >>> (b.toNat % 32)
  | .sra => a.sshiftRight (b.toNat % 32)
  | .mul => a * b
  | .div => if b = 0 then BitVec.allOnes 32 else a.sdiv b
  | .divu => if b = 0 then BitVec.allOnes 32 else a / b
  | .rem => if b = 0 then a else a.srem b
  | .remu => if b = 0 then a else a % b

def memoryArgumentsValid (state : State) (instruction : Instr) : Bool :=
  match memAccess state instruction with
  | some (address, width, _) => accessValid address width
  | none => true

/-- One ordinary instruction, with bounds/alignment checks for every memory
access. Instruction fetch is always from the immutable image, not data memory. -/
def ordinaryStep (state : State) : Instruction → Option State
  | .base .ECALL | .base .EBREAK | .base (.CSRS _ _) => none
  | .base (.LI _ _) | .base (.MV _ _) | .base .NOP => none
  | .base instruction =>
      if memoryArgumentsValid state instruction then
        some (execInstrBr state instruction)
      else none
  | .word op rd rs1 rs2 =>
      let value := wordResult op
        ((state.getReg rs1).truncate 32) ((state.getReg rs2).truncate 32)
      some ((state.setReg rd (value.signExtend 64)).setPC (state.pc + 4))
  | .sraiw rd rs shift =>
      let value := ((state.getReg rs).truncate 32).sshiftRight shift.toNat
      some ((state.setReg rd (value.signExtend 64)).setPC (state.pc + 4))

def instructionCycles : Instruction → Nat
  | .base (.MUL ..) | .base (.MULH ..) | .base (.MULHSU ..) | .base (.MULHU ..)
  | .base (.DIV ..) | .base (.DIVU ..) | .base (.REM ..) | .base (.REMU ..) => 4
  | .word .mul .. | .word .div .. | .word .divu ..
  | .word .rem .. | .word .remu .. => 4
  | _ => 1

def fetch (image : Image) (state : State) : Option Instruction :=
  if 0x1000 ≤ state.pc.toNat ∧ state.pc.toNat % 4 = 0 then
    match image.code[(state.pc.toNat - 0x1000) / 4]? with
    | some word => decodeInstruction word
    | none => none
  else none

inductive Exit where
  | success | failure | unfinished
  deriving DecidableEq, Repr

structure Execution where
  exit : Exit
  state : State
  cycles : Nat

def Execution.charge (result : Execution) (cycles : Nat) : Execution :=
  { result with cycles := cycles + result.cycles }

/-- At most one word can be consumed per instruction. Unused words have no
effect on the run. The challenge gives every tape of this length equal weight. -/
abbrev RandomTape (steps : Nat) := Fin steps → BitVec 64

/-- The fuel counts instructions, while `cycles` records their fixed prices.
With no tape, a request for randomness faults. This is the deterministic mode
used by existing execution proofs. -/
def execute (image : Image) (steps : Nat) (state : State)
    (random : Nat → Option (BitVec 64) := fun _ => none) : Execution :=
  match steps with
  | 0 => { exit := .unfinished, state := state, cycles := 0 }
  | steps + 1 =>
    match fetch image state with
    | none => { exit := .failure, state := state, cycles := 0 }
    | some (.base .ECALL) =>
      let halt : Execution :=
        { exit := if state.getReg .x5 = 1 && state.getReg .x10 = 0 then .success else .failure
          state := state
          cycles := 1 }
      match random 0 with
      | none => halt
      | some word =>
        if state.getReg .x5 = 2 then
          let next := (state.setReg .x10 word).setPC (state.pc + 4)
          (execute image steps next (fun i => random (i + 1))).charge 1
        else halt
    | some instruction =>
      match ordinaryStep state instruction with
      | none => { exit := .failure, state := state, cycles := 1 }
      | some next =>
        (execute image steps next random).charge (instructionCycles instruction)

/-- Run with explicit words from the finite random-tape space. Only RAND64
advances the tape. The instruction fuel allows at most `steps` draws. -/
def executeWithRandomness (image : Image) (steps : Nat) (state : State)
    (tape : RandomTape steps) : Execution :=
  execute image steps state fun i => if h : i < steps then some (tape ⟨i, h⟩) else none

/-- A successful deterministic run uses no RAND64 and has the same exit,
output state and cycle count for every tape. -/
theorem executeWithRandomness_eq_of_success (image : Image) (steps : Nat) (state : State)
    (tape : RandomTape steps) (success : (execute image steps state).exit = .success) :
    executeWithRandomness image steps state tape = execute image steps state := by
  suffices ∀ source, execute image steps state source = execute image steps state by apply this
  clear tape
  intro source
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
    simp only [execute] at success ⊢
    split at success
    · contradiction
    · rename_i fetched
      simp only [fetched] at *
      by_cases rand : state.getReg .x5 = 2
      · simp [rand] at success
      · cases source 0 <;> simp only [if_neg rand]
    · rename_i instruction notEcall fetched
      split at success
      · contradiction
      · rename_i next stepped
        simpa [fetched, notEcall, stepped] using
          congrArg (fun run => run.charge (instructionCycles instruction))
            (ih next success)

end HermiteSVP.Riscv
