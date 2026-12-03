import RiscvCandidate.Program
import RiscvCandidate.Execution
import RiscvCandidate.ProgramFast

/-!
Machine-level proofs for the concrete image's integer storage primitives.
The memory relation includes the sign, canonical used length, and all used
limbs. Unused cells are outside the represented number.
-/

namespace HermiteSVP.RiscvCandidate.ProgramMemory

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def limbAddress (address : BitVec 64) (i : Nat) : BitVec 64 :=
  address + BitVec.ofNat 64 (16 + 8 * i)

def Stores (state : State) (address : BitVec 64)
    (negative : Bool) (digits : List Nat) : Prop :=
  state.getMem address = (if negative then 1 else 0) ∧
  state.getMem (address + 8) = BitVec.ofNat 64 digits.length ∧
  digits.length ≤ Program.limbCapacity ∧ ValidLimbs digits ∧
  (digits = [] → negative = false) ∧
  (digits ≠ [] → digits.getLast! ≠ 0) ∧
  ∀ i : Fin digits.length,
    state.getMem (limbAddress address i.val) = BitVec.ofNat 64 digits[i.val]

def zeroEnd (state : State) : State :=
  execInstrBr
    (execInstrBr
      (execInstrBr state (.SD .x10 .x0 0))
      (.SD .x10 .x0 8))
    (.JALR .x0 .x1 0)

theorem run_zero (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 517))
    (first : accessValid (state.getReg .x10) 8 = true)
    (second : accessValid (state.getReg .x10 + 8) 8 = true) :
    Runs Program.image state (zeroEnd state) 3 3 := by
  let s1 := execInstrBr state (.SD .x10 .x0 0)
  let s2 := execInstrBr s1 (.SD .x10 .x0 8)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 518) := by
    simp [s1, execInstrBr, MachineState.setPC, pc]
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 519) := by
    simp [s2, execInstrBr, MachineState.setPC, p1]
  have f0 := fetch_fast Program.image state 517 (.base (.SD .x10 .x0 0))
    (by decide) pc (by rfl)
  have f1 := fetch_fast Program.image s1 518 (.base (.SD .x10 .x0 8))
    (by decide) p1 (by rfl)
  have f2 := fetch_fast Program.image s2 519 (.base (.JALR .x0 .x1 0))
    (by decide) p2 (by rfl)
  have r0 : Runs Program.image state s1 1 1 := by
    apply Runs.ordinary f0
    simpa [ordinaryStep, memoryArgumentsValid, memAccess, signExtend12, s1] using first
  have r1 : Runs Program.image s1 s2 1 1 := by
    apply Runs.ordinary f1
    simpa [ordinaryStep, memoryArgumentsValid, memAccess, signExtend12, s1, s2,
      execInstrBr, MachineState.setMem, MachineState.setPC, MachineState.getReg] using second
  have r2 : Runs Program.image s2 (zeroEnd state) 1 1 := Runs.ordinary f2 (by rfl)
  exact r0.thenDo r1 |>.thenDo r2

theorem zeroEnd_registers (state : State) (reg : Reg) :
    (zeroEnd state).getReg reg = state.getReg reg := by
  simp [zeroEnd, execInstrBr, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, MachineState.getReg]

theorem zeroEnd_pc (state : State) :
    (zeroEnd state).pc = state.getReg .x1 &&& ~~~(1 : BitVec 64) := by
  simp [zeroEnd, execInstrBr, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, MachineState.getReg, signExtend12]

theorem zeroEnd_memory (state : State) (address : BitVec 64) :
    (zeroEnd state).getMem address =
      if address = state.getReg .x10 + 8 ∨ address = state.getReg .x10 then 0
      else state.getMem address := by
  simp [zeroEnd, execInstrBr, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, MachineState.getReg, MachineState.getMem, signExtend12]
  split_ifs <;> simp_all

theorem zeroEnd_stores (state : State) :
    Stores (zeroEnd state) (state.getReg .x10) false [] := by
  simp [Stores, zeroEnd_memory, ValidLimbs]

def copyDigitInstructions : List Instr :=
  [.LD .x5 .x11 0, .SD .x10 .x5 0, .ADDI .x10 .x10 8,
   .ADDI .x11 .x11 8, .ADDI .x6 .x6 (-1), .BNE .x6 .x0 (-20)]

def copyDigitState (state : State) (i : Nat) : State :=
  (copyDigitInstructions.take i).foldl execInstrBr state

def copyDigitEnd (state : State) : State := copyDigitState state 6

theorem bne_memory (state : State) (left right : Reg) (offset : BitVec 13)
    (address : BitVec 64) :
    (execInstrBr state (.BNE left right offset)).getMem address = state.getMem address := by
  by_cases same : state.getReg left = state.getReg right <;>
    simp [execInstrBr, same]

theorem bne_register (state : State) (left right reg : Reg) (offset : BitVec 13) :
    (execInstrBr state (.BNE left right offset)).getReg reg = state.getReg reg := by
  by_cases same : state.getReg left = state.getReg right <;>
    simp [execInstrBr, same]

theorem beq_memory (state : State) (left right : Reg) (offset : BitVec 13)
    (address : BitVec 64) :
    (execInstrBr state (.BEQ left right offset)).getMem address = state.getMem address := by
  by_cases same : state.getReg left = state.getReg right <;>
    simp [execInstrBr, same]

theorem beq_register (state : State) (left right reg : Reg) (offset : BitVec 13) :
    (execInstrBr state (.BEQ left right offset)).getReg reg = state.getReg reg := by
  by_cases same : state.getReg left = state.getReg right <;>
    simp [execInstrBr, same]

private theorem copyDigit_code :
    ∀ i : Fin 6,
      (fastCode (527 + i.val)).bind decodeInstruction =
        some (.base (copyDigitInstructions[i.val]'(by simp [copyDigitInstructions]))) := by
  intro i
  fin_cases i <;> rfl

theorem copyDigitState_next (state : State) (i : Fin 6) :
    copyDigitState state (i.val + 1) =
      execInstrBr (copyDigitState state i.val)
        (copyDigitInstructions[i.val]'(by simp [copyDigitInstructions])) := by
  simp only [copyDigitState,
    List.take_succ_eq_append_getElem
      (show i.val < copyDigitInstructions.length by simp [copyDigitInstructions]),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem copyDigitEnd_eq (state : State) :
    copyDigitEnd state = execInstrBr (copyDigitState state 5) (.BNE .x6 .x0 (-20)) :=
  copyDigitState_next state ⟨5, by decide⟩

theorem copyDigitState_pc (state : State) (i : Fin 6) :
    (copyDigitState state i.val).pc = state.pc + BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;>
    simp [copyDigitState, copyDigitInstructions, execInstrBr, MachineState.setPC] <;>
    simp only [BitVec.add_assoc] <;> rfl

theorem run_copyDigit (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 527))
    (source : accessValid (state.getReg .x11) 8 = true)
    (destination : accessValid (state.getReg .x10) 8 = true) :
    Runs Program.image state (copyDigitEnd state) 6 6 := by
  have trace (i : Fin 6) :
      ∃ instruction, fetch Program.image (copyDigitState state i.val) = some instruction ∧
        ordinaryStep (copyDigitState state i.val) instruction =
          some (copyDigitState state (i.val + 1)) ∧ instructionCycles instruction = 1 := by
    refine ⟨.base (copyDigitInstructions[i.val]'(by simp [copyDigitInstructions])), ?_, ?_, ?_⟩
    · have here : (copyDigitState state i.val).pc =
          BitVec.ofNat 64 (4096 + 4 * (527 + i.val)) := by
        rw [copyDigitState_pc state i, pc, ← BitVec.ofNat_add]
        congr 1
        omega
      apply fetch_fast Program.image _ (527 + i.val) _ (by omega) here
      exact copyDigit_code i
    · rw [copyDigitState_next state i]
      fin_cases i <;> try rfl
      · change (if accessValid (state.getReg .x11 + 0) 8 then some _ else none) = _
        exact if_pos (by simpa using source)
      · change (if accessValid (state.getReg .x10 + 0) 8 then some _ else none) = _
        exact if_pos (by simpa using destination)
    · fin_cases i <;> rfl
  exact Runs.trace (copyDigitState state) 6 1 (fun i hi => trace ⟨i, hi⟩)

theorem copyDigitEnd_memory (state : State) (address : BitVec 64) :
    (copyDigitEnd state).getMem address =
      if address = state.getReg .x10 then state.getMem (state.getReg .x11)
      else state.getMem address := by
  rw [copyDigitEnd_eq, bne_memory]
  rw [copyDigitState_next state ⟨4, by decide⟩]
  change (execInstrBr (copyDigitState state 4) (.ADDI .x6 .x6 (-1))).getMem address = _
  simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  rw [copyDigitState_next state ⟨3, by decide⟩]
  change (execInstrBr (copyDigitState state 3) (.ADDI .x11 .x11 8)).getMem address = _
  simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  rw [copyDigitState_next state ⟨2, by decide⟩]
  change (execInstrBr (copyDigitState state 2) (.ADDI .x10 .x10 8)).getMem address = _
  simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  change (execInstrBr (execInstrBr state (.LD .x5 .x11 0)) (.SD .x10 .x5 0)).getMem address = _
  have loadedSource : (execInstrBr state (.LD .x5 .x11 0)).getReg .x5 =
      state.getMem (state.getReg .x11) := by
    simp [execInstrBr, signExtend12, MachineState.getReg_setReg_eq]
  have loadedDestination : (execInstrBr state (.LD .x5 .x11 0)).getReg .x10 =
      state.getReg .x10 := by
    simp [execInstrBr, MachineState.getReg_setReg_ne]
  change ((execInstrBr state (.LD .x5 .x11 0)).setMem
      ((execInstrBr state (.LD .x5 .x11 0)).getReg .x10 + signExtend12 0)
      ((execInstrBr state (.LD .x5 .x11 0)).getReg .x5)).getMem address = _
  rw [loadedSource, loadedDestination]
  by_cases same : address = state.getReg .x10
  · simp [signExtend12, same]
  · simp [signExtend12, same, execInstrBr]

/- Keep composed machine states opaque during routine theorem unification.
Their instruction-level equations above provide the intended rewrite API. -/
attribute [irreducible] copyDigitEnd copyDigitState

end HermiteSVP.RiscvCandidate.ProgramMemory
