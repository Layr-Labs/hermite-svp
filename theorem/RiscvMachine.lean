import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import RiscvZkvm.Rv64.Execution
import RiscvZkvm.Rv64.StepOn
import RiscvZkvm.Interpreter.Decode
import VCVio.OracleComp.Constructions.SampleableType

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

/-- A base byte address and reserved byte count for each read/write region.
The scored ABI constructs these regions. Instruction fetch and embedded
read-only data use the addresses and sizes of the submitted image. -/
structure MemoryRegions where
  input : Nat × Nat
  output : Nat × Nat
  scratch : Nat × Nat

def regionContains (region : Nat × Nat) (address width : Nat) : Bool :=
  decide (region.1 ≤ address ∧ address + width ≤ region.1 + region.2)

def MemoryRegions.permits (regions : MemoryRegions) (image : Image)
    (address width : Nat) (store : Bool) : Bool :=
  regionContains regions.input address width ||
  regionContains regions.output address width ||
  regionContains regions.scratch address width ||
  (!store && regionContains (dataBase image, image.data.length) address width)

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

abbrev instructionMemoryAllowed (regions : Option MemoryRegions) (image : Image)
    (state : State) (instruction : Instruction) : Bool :=
  match regions, instruction with
  | some allowed, .base op => match memAccess state op with
    | some (address, width, store) => allowed.permits image address.toNat width store
    | none => true
  | _, _ => true

@[simp] theorem instructionMemoryAllowed_none (image : Image) (state : State)
    (instruction : Instruction) : instructionMemoryAllowed none image state instruction = true := by
  cases instruction <;> rfl

inductive Exit where
  | success | failure | unfinished | spaceViolation
  deriving DecidableEq, Repr

structure Execution where
  exit : Exit
  state : State
  cycles : Nat

def Execution.charge (result : Execution) (cycles : Nat) : Execution :=
  { result with cycles := cycles + result.cycles }

/-- A terminating ordinary fault is an unsuccessful execution. Exhausting fuel
or touching memory outside the permitted regions fails the all-paths bound. -/
def Execution.withinResources (result : Execution) (cycles : Nat) : Prop :=
  (result.exit = .success ∨ result.exit = .failure) ∧ result.cycles ≤ cycles

/-- An undecodable word inside code faults normally. Fetching bytes outside
code invalidates the space claim, even if that path would otherwise fail. -/
def fetchFault (regions : Option MemoryRegions) (image : Image) (state : State) : Exit :=
  if regions.isSome && !regionContains (0x1000, 4 * image.code.length) state.pc.toNat 4
  then .spaceViolation else .failure

@[simp] theorem fetchFault_none (image : Image) (state : State) :
    fetchFault none image state = .failure := rfl

/-- HALT succeeds only with selector one and exit code zero. -/
@[simp] def haltResult (state : State) : Execution :=
  { exit := if state.getReg .x5 = 1 && state.getReg .x10 = 0 then .success else .failure
    state := state, cycles := 1 }

/-- Share fetch, faults and ordinary instruction dispatch while keeping the equations of
both executors available to `rw` and `simp` in machine-code proofs. -/
local macro "machineStep" image:term:arg state:term:arg regions:term:arg terminal:term:arg ecall:term:arg
    continueAt:term:arg : term =>
  `(match fetch $image $state with
    | none => $terminal { exit := fetchFault $regions $image $state, state := $state, cycles := 0 }
    | some (.base .ECALL) => $ecall
    | some instruction =>
      match instructionMemoryAllowed $regions $image $state instruction with
      | true => match ordinaryStep $state instruction with
        | none => $terminal { exit := .failure, state := $state, cycles := 1 }
        | some next => $continueAt next (instructionCycles instruction)
      | false => $terminal { exit := .spaceViolation, state := $state, cycles := 1 })

/-- Deterministic execution used by existing machine-code proofs. Requests for
randomness fault. Both executors use instruction fuel and record the actual cycle cost. -/
def execute (image : Image) (steps : Nat) (state : State)
    (regions : Option MemoryRegions := none) : Execution :=
  match steps with
  | 0 => { exit := .unfinished, state := state, cycles := 0 }
  | steps + 1 => machineStep image state regions id (haltResult state)
      (fun next price => (execute image steps next regions).charge price)

/-- Scored execution. Each RAND64 draws a fresh uniform word through VCVio,
returns it in a0, advances the program counter, and charges one cycle. -/
def executeRandomized (image : Image) (steps : Nat) (state : State)
    (regions : Option MemoryRegions := none) : ProbComp Execution :=
  match steps with
  | 0 => pure { exit := .unfinished, state := state, cycles := 0 }
  | steps + 1 => machineStep image state regions pure
      (if state.getReg .x5 = 2 then do
        let word ← $ᵗ BitVec 64
        let next := (state.setReg .x10 word).setPC (state.pc + 4)
        return (← executeRandomized image steps next regions).charge 1
      else pure (haltResult state))
      (fun next price =>
        (fun result => result.charge price) <$> executeRandomized image steps next regions)

end HermiteSVP.Riscv
