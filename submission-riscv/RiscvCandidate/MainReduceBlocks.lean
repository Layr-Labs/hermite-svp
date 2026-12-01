import RiscvCandidate.MainWorkspace

/-! Actual call setup instructions for the basis/coefficient row updates in
one size-reduction column. The two loops share the same instruction pattern. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg, MachineState.getReg]
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc = word := rfl
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address = state.getMem address := rfl
private theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl

inductive ReduceRowStage | multiply | subtract | copy
  deriving DecidableEq
def reduceRowBase (coefficients : Bool) : Nat :=
  if coefficients then Program.coefficientsBase else Program.basisBase
def reduceRowSlot (coefficients : Bool) (row col : Nat) : BitVec 64 :=
  matrixSlot (reduceRowBase coefficients) row col
def reduceRowWork (coefficients : Bool) (row col : Nat) : Nat :=
  (if coefficients then 64 else 0) + 8 * row + col
theorem reduceRowSlot_work (coefficients : Bool) (row col : Nat) :
    reduceRowSlot coefficients row col = workSlot (reduceRowWork coefficients row col) := by
  cases coefficients
  · simp [reduceRowSlot, reduceRowBase, reduceRowWork, matrixSlot, workSlot]
  · exact coefficientSlot_work row col
theorem reduceRowWork_lt (coefficients : Bool) (row col : Nat)
    (hr : row < 8) (hc : col < 8) : reduceRowWork coefficients row col < 128 := by
  cases coefficients <;> simp only [reduceRowWork, Bool.false_eq_true, ↓reduceIte] <;> omega

def reduceRowIndex (coefficients : Bool) : ReduceRowStage → Nat
  | .multiply => if coefficients then 242 else 215
  | .subtract => if coefficients then 250 else 223
  | .copy => if coefficients then 258 else 231
def reduceRowTarget : ReduceRowStage → Nat
  | .multiply => 707
  | .subtract => 588
  | .copy => 520
def reduceRowCount : ReduceRowStage → Nat
  | .multiply | .subtract => 8
  | .copy => 7
def reduceRowInstructions (coefficients : Bool) : ReduceRowStage → List Instr
  | .multiply =>
    [.LUI .x10 515, .LUI .x11 528, .SLLI .x12 .x20 3, .ADD .x12 .x12 .x21,
     .SLLI .x12 .x12 12, .LUI .x15 (if coefficients then 320 else 256), .ADD .x12 .x12 .x15,
     .JAL .x1 (if coefficients then 1832 else 1940)]
  | .subtract =>
    [.LUI .x10 516, .SLLI .x11 .x19 3, .ADD .x11 .x11 .x21, .SLLI .x11 .x11 12,
     .LUI .x15 (if coefficients then 320 else 256), .ADD .x11 .x11 .x15, .LUI .x12 515,
     .JAL .x1 (if coefficients then 1324 else 1432)]
  | .copy =>
    [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x21, .SLLI .x10 .x10 12,
     .LUI .x15 (if coefficients then 320 else 256), .ADD .x10 .x10 .x15, .LUI .x11 516,
     .JAL .x1 (if coefficients then 1024 else 1132)]
def reduceRowSetup (coefficients : Bool) (stage : ReduceRowStage) (state : State) : State :=
  (reduceRowInstructions coefficients stage).foldl execInstrBr state

theorem run_reduceRowSetup (coefficients : Bool) (stage : ReduceRowStage) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients stage)) :
    Runs Program.image state (reduceRowSetup coefficients stage state)
      (reduceRowCount stage) (reduceRowCount stage) := by
  have count : (reduceRowInstructions coefficients stage).length = reduceRowCount stage := by
    cases stage <;> rfl
  rw [← count]
  apply run_path (reduceRowInstructions coefficients stage)
    ((List.range (reduceRowCount stage)).map (reduceRowIndex coefficients stage + ·)) state
      (by cases coefficients <;> cases stage <;> rfl)
  · cases coefficients <;> cases stage <;> intro i <;> fin_cases i <;> rfl
  · cases coefficients <;> cases stage <;> intro i <;> fin_cases i <;>
      simp [reduceRowInstructions, reduceRowIndex, reduceRowCount, execInstrBr, MachineState.setPC, pc]
  · cases coefficients <;> cases stage <;> intro i <;> fin_cases i <;>
      simp [reduceRowIndex, reduceRowCount]
  · cases coefficients <;> cases stage <;> intro i <;> fin_cases i <;> rfl
  · cases coefficients <;> cases stage <;> intro i <;> fin_cases i <;> rfl

theorem reduceRowAddress_calc (coefficients : Bool) (row col : Nat) :
    (((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) +
      (if coefficients then 1310720#64 else 1048576#64) = reduceRowSlot coefficients row col := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 64 row * BitVec.ofNat 64 8 + BitVec.ofNat 64 col) *
    BitVec.ofNat 64 4096 + _ = _
  cases coefficients <;>
    change (BitVec.ofNat 64 row * BitVec.ofNat 64 8 + BitVec.ofNat 64 col) *
      BitVec.ofNat 64 4096 + BitVec.ofNat 64 _ = _ <;>
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add] <;>
    unfold reduceRowSlot reduceRowBase matrixSlot indexedSlot <;>
    unfold Program.basisBase Program.coefficientsBase <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;> ring

theorem reduceBasisAddress_calc (row col : Nat) :
    (((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) + 1048576#64 =
      reduceRowSlot false row col := reduceRowAddress_calc false row col
theorem reduceCoefficientAddress_calc (row col : Nat) :
    (((BitVec.ofNat 64 row <<< 3) + BitVec.ofNat 64 col) <<< 12) + 1310720#64 =
      reduceRowSlot true row col := reduceRowAddress_calc true row col

def reduceRowDestination (coefficients : Bool) (stage : ReduceRowStage) (k i : Nat) : BitVec 64 :=
  match stage with
  | .multiply => temporarySlot 3
  | .subtract => temporarySlot 4
  | .copy => reduceRowSlot coefficients k i
def reduceRowLeft (coefficients : Bool) (stage : ReduceRowStage) (k i : Nat) : BitVec 64 :=
  match stage with
  | .multiply => temporarySlot 16
  | .subtract => reduceRowSlot coefficients k i
  | .copy => temporarySlot 4
def reduceRowRight (coefficients : Bool) (stage : ReduceRowStage) (state : State) (j i : Nat) : BitVec 64 :=
  match stage with
  | .multiply => reduceRowSlot coefficients j i
  | .subtract => temporarySlot 3
  | .copy => state.getReg .x12

theorem reduceRowSetup_main (coefficients : Bool) (stage : ReduceRowStage) (state : State) :
    MainPreserved state (reduceRowSetup coefficients stage state) := by
  intro reg saved
  rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg <;>
    cases coefficients <;> cases stage <;>
    simp only [reduceRowSetup, reduceRowInstructions, Bool.false_eq_true, ↓reduceIte,
      List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc, reg_set, reduceCtorEq, ↓reduceIte]

theorem reduceRowSetup_memory (coefficients : Bool) (stage : ReduceRowStage)
    (state : State) (address : BitVec 64) :
    (reduceRowSetup coefficients stage state).getMem address = state.getMem address := by
  cases coefficients <;> cases stage <;>
    simp only [reduceRowSetup, reduceRowInstructions, Bool.false_eq_true, ↓reduceIte,
      List.foldl_cons, List.foldl_nil, execInstrBr, mem_pc, MachineState.getMem_setReg]

theorem reduceRowSetup_fields (coefficients : Bool) (stage : ReduceRowStage)
    (state : State) (k j i : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients stage))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (ri : state.getReg .x21 = BitVec.ofNat 64 i) :
    (reduceRowSetup coefficients stage state).pc = BitVec.ofNat 64 (4096 + 4 * reduceRowTarget stage) ∧
    (reduceRowSetup coefficients stage state).getReg .x1 =
      BitVec.ofNat 64 (4096 + 4 * (reduceRowIndex coefficients stage + reduceRowCount stage)) ∧
    (reduceRowSetup coefficients stage state).getReg .x10 = reduceRowDestination coefficients stage k i ∧
    (reduceRowSetup coefficients stage state).getReg .x11 = reduceRowLeft coefficients stage k i ∧
    (reduceRowSetup coefficients stage state).getReg .x12 = reduceRowRight coefficients stage state j i ∧
    MainPreserved state (reduceRowSetup coefficients stage state) ∧
    (∀ address, (reduceRowSetup coefficients stage state).getMem address = state.getMem address) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, reduceRowSetup_main coefficients stage state,
    reduceRowSetup_memory coefficients stage state⟩
  all_goals cases coefficients <;> cases stage <;>
    simp only [reduceRowSetup, reduceRowInstructions, Bool.false_eq_true, ↓reduceIte,
      List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc, reg_set, mem_pc,
      MachineState.getMem_setReg, reg_zero, signExtend12, signExtend21,
      reduceCtorEq, rk, rj, ri, pc,
      reduceRowIndex, reduceRowCount, reduceRowTarget,
      reduceRowDestination, reduceRowLeft, reduceRowRight, Bool.false_eq_true, ↓reduceIte]
  all_goals try decide
  · change (((BitVec.ofNat 64 k <<< 3) + BitVec.ofNat 64 i) <<< 12) + 1048576#64 =
      reduceRowSlot false k i
    exact reduceBasisAddress_calc k i
  · change (((BitVec.ofNat 64 k <<< 3) + BitVec.ofNat 64 i) <<< 12) + 1310720#64 =
      reduceRowSlot true k i
    exact reduceCoefficientAddress_calc k i
  · change (((BitVec.ofNat 64 k <<< 3) + BitVec.ofNat 64 i) <<< 12) + 1048576#64 =
      reduceRowSlot false k i
    exact reduceBasisAddress_calc k i
  · change (((BitVec.ofNat 64 k <<< 3) + BitVec.ofNat 64 i) <<< 12) + 1310720#64 =
      reduceRowSlot true k i
    exact reduceCoefficientAddress_calc k i
  · change (((BitVec.ofNat 64 j <<< 3) + BitVec.ofNat 64 i) <<< 12) + 1048576#64 =
      reduceRowSlot false j i
    exact reduceBasisAddress_calc j i
  · change (((BitVec.ofNat 64 j <<< 3) + BitVec.ofNat 64 i) <<< 12) + 1310720#64 =
      reduceRowSlot true j i
    exact reduceCoefficientAddress_calc j i

attribute [irreducible] reduceRowSetup
end HermiteSVP.RiscvCandidate.MainExecution
