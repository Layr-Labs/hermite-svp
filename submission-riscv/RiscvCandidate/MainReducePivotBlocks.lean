import RiscvCandidate.MainReduceCoordinate
import RiscvCandidate.MainReduceQuotientBlocks
import RiscvCandidate.MainOutputBlocks

/-! Instruction setup for ν[k,j] ← ν[k,j] − quotient*d[j+1]. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def pivotIndex : ReduceRowStage → Nat | .multiply => 267 | .subtract => 273 | .copy => 281
def pivotCount : ReduceRowStage → Nat | .multiply => 6 | .subtract => 8 | .copy => 7
def pivotInstructions : ReduceRowStage → List Instr
  | .multiply =>
    [.LUI .x10 515,.LUI .x11 528,.SLLI .x12 .x24 12,.LUI .x15 448,.ADD .x12 .x12 .x15,.JAL .x1 1740]
  | .subtract =>
    [.LUI .x10 516,.SLLI .x11 .x19 3,.ADD .x11 .x11 .x20,.SLLI .x11 .x11 12,
     .LUI .x15 320,.ADD .x11 .x11 .x15,.LUI .x12 515,.JAL .x1 1232]
  | .copy =>
    [.SLLI .x10 .x19 3,.ADD .x10 .x10 .x20,.SLLI .x10 .x10 12,
     .LUI .x15 320,.ADD .x10 .x10 .x15,.LUI .x11 516,.JAL .x1 932]
def pivotSetup (stage : ReduceRowStage) (state : State) : State :=
  (pivotInstructions stage).foldl execInstrBr state
def pivotDest (k j : Nat) : ReduceRowStage → Nat
  | .multiply => 259 | .subtract => 260 | .copy => reduceRowWork true k j
def pivotLeft (k j : Nat) : ReduceRowStage → Nat
  | .multiply => 272 | .subtract => reduceRowWork true k j | .copy => 260
def pivotRight (state : State) (index : Nat) : ReduceRowStage → Word
  | .multiply => workSlot (192+index) | .subtract => workSlot 259 | .copy => state.getReg .x12

theorem run_pivotSetup (stage : ReduceRowStage) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*pivotIndex stage)) :
    Runs Program.image state (pivotSetup stage state) (pivotCount stage) (pivotCount stage) := by
  have count : (pivotInstructions stage).length = pivotCount stage := by cases stage <;> rfl
  rw [← count]
  apply run_path (pivotInstructions stage)
    ((List.range (pivotCount stage)).map (pivotIndex stage + ·)) state (by cases stage <;> rfl)
  · cases stage <;> intro i <;> fin_cases i <;> rfl
  · cases stage <;> intro i <;> fin_cases i <;>
      simp [pivotInstructions,pivotIndex,pivotCount,execInstrBr,MachineState.setPC,pc]
  · cases stage <;> intro i <;> fin_cases i <;> simp [pivotIndex,pivotCount]
  · cases stage <;> intro i <;> fin_cases i <;> rfl
  · cases stage <;> intro i <;> fin_cases i <;> rfl

theorem pivotSetup_main (stage : ReduceRowStage) (state : State) : MainPreserved state (pivotSetup stage state) := by
  intro reg saved
  rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg <;> cases stage <;>
    simp only [pivotSetup,pivotInstructions,List.foldl_cons,List.foldl_nil,
      execInstrBr,reg_pc,reg_set,reduceCtorEq,↓reduceIte]
theorem pivotSetup_memory (stage : ReduceRowStage) (state : State) (address : Word) :
    (pivotSetup stage state).getMem address = state.getMem address := by
  cases stage <;> simp only [pivotSetup,pivotInstructions,List.foldl_cons,List.foldl_nil,
    execInstrBr,mem_pc,MachineState.getMem_setReg]
theorem pivotSetup_effect (stage : ReduceRowStage) (state : State) : WorkEffect state (pivotSetup stage state) [] :=
  WorkEffect.of_memory (pivotSetup_main stage state) (pivotSetup_memory stage state)

theorem pivotSetup_fields (stage : ReduceRowStage) (state : State) (k j index : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*pivotIndex stage))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 index) :
    (pivotSetup stage state).pc = BitVec.ofNat 64 (4096+4*reduceRowTarget stage) ∧
    (pivotSetup stage state).getReg .x1 = BitVec.ofNat 64 (4096+4*(pivotIndex stage+pivotCount stage)) ∧
    (pivotSetup stage state).getReg .x10 = workSlot (pivotDest k j stage) ∧
    (pivotSetup stage state).getReg .x11 = workSlot (pivotLeft k j stage) ∧
    (pivotSetup stage state).getReg .x12 = pivotRight state index stage := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals cases stage <;>
    simp only [pivotSetup,pivotInstructions,List.foldl_cons,List.foldl_nil,execInstrBr,
      pc_set,reg_pc,reg_set,reduceCtorEq,↓reduceIte,pc,rk,rj,rnext,
      pivotIndex,pivotCount,reduceRowTarget,pivotDest,pivotLeft,pivotRight,signExtend21]
  all_goals try decide
  · change (((BitVec.ofNat 64 k <<< 3)+BitVec.ofNat 64 j) <<< 12)+1310720#64 = _
    exact (reduceCoefficientAddress_calc k j).trans (reduceRowSlot_work true k j)
  · change (((BitVec.ofNat 64 k <<< 3)+BitVec.ofNat 64 j) <<< 12)+1310720#64 = _
    exact (reduceCoefficientAddress_calc k j).trans (reduceRowSlot_work true k j)
  · change (BitVec.ofNat 64 index <<< 12)+1835008#64 = _
    exact quotientAddress_calc index

attribute [irreducible] pivotSetup
end HermiteSVP.RiscvCandidate.MainExecution
