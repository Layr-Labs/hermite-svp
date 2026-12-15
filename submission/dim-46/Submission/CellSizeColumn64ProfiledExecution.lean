import Submission.CellSizeTaken64ProfiledExecution
import Submission.CellSizeColumn64Execution
import Submission.CellImage64Gates

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellSizeColumn64ProfiledExecution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64 CellCoordinate64Execution

open CellProfileCost64
open CellSizeColumn64Execution (negative decisionState decisionSteps decisionCycles decision_at)

def annotations (n j : Nat) : Annotated := guardAnnotations j++CellSizeTaken64ProfiledExecution.annotations n j

def budget (price : List CellMachineCall64.Call → Nat) (n j : Nat) : Nat :=
  CellSizeColumn64Execution.budget price n j+cost (annotations n j)

theorem run_at (regions : Option MemoryRegions) (heap n j : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1091) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 64) (index : j<64)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedNext : s.getMem (slotAddress heap 12)=BitVec.ofNat 64 (j+1))
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe (CellReductionSafety64.selectedCalls values n j) values)
    (profiled : Profiles (columnAnnotations values n j) values) :
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 1684 heap s t
      (CellReduction64.reducedColumn values n j) steps cycles ∧
      Persistent s t heap [7] ∧ steps ≤ budget setupSteps n j ∧ cycles ≤ budget setupCycles n j := by
  let checked := CellPlan64.executeCalls (CellReduction64.guardPlan j) values
  have parts : AllSafe (CellReduction64.guardPlan j) values ∧
      AllSafe (if negative checked then CellReduction64.takenPlan n j else []) checked := by
    simpa only [CellReductionSafety64.selectedCalls,allSafe_append,checked] using safe
  have profiles : Profiles (guardAnnotations j) values ∧
      Profiles (if negative checked then CellSizeTaken64ProfiledExecution.annotations n j else []) checked := by
    simpa only [columnAnnotations,profiles_append,guardAnnotations_calls,
      CellSizeTaken64ProfiledExecution.annotations,checked] using profiled
  have concreteGuard := CellController64Calls.guard_concrete s heap j base index storedJ storedNext
  have safeGuard : AllSafe (physicalCalls CellController64Calls.guard s) values := by
    rw [concreteGuard]
    exact parts.1
  obtain ⟨a,sa,ca,first,saBound,caBound⟩ := chain_at_profiled CellController64Calls.guard (guardAnnotations j) CellImage64.image regions
    1091 heap CellController64Calls.guard_sites s pc base values realizes space access safeGuard
    (concreteGuard.trans (guardAnnotations_calls j).symm) profiles.1
  rw [concreteGuard] at first
  have accA : CellBody64.Result CellImage64.image regions 1203 heap s a checked sa ca := CellBody64.Result.of_chain first
  have frameA := CellSizeTaken64Execution.chain_persistent first
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base
  have checkedTest := decision_at regions a heap checked accA.pc baseA accA.realizes access
  have accB := accA.trans checkedTest.1
  have frameB := frameA.trans checkedTest.2
  have baseB := (accB.registers .x29 (Or.inl rfl)).trans base
  by_cases take : negative checked
  · have nextPC : (decisionState a).pc=pcAt 1224 := by simpa only [if_pos take] using accB.pc
    have takenSafe : AllSafe (CellReduction64.takenPlan n j) checked := by simpa only [if_pos take] using parts.2
    obtain ⟨b,sb,cb,last,frameLast,sbBound,cbBound⟩ := CellSizeTaken64ProfiledExecution.run_at regions heap n j checked
      (decisionState a) nextPC baseB small index
      ((frameB.controls 5 (by decide) (by simp)).trans storedJ) ((frameB.controls 12 (by decide) (by simp)).trans storedNext)
      ((frameB.controls 2 (by decide) (by simp)).trans storedN) accB.realizes space access takenSafe (by simpa only [if_pos take] using profiles.2)
    have final := accB.trans last
    have resultHeap : CellPlan64.executeCalls (CellReduction64.takenPlan n j) checked=CellReduction64.reducedColumn values n j := by
      change _=(if negative checked then CellPlan64.executeCalls (CellReduction64.takenPlan n j) checked else checked)
      rw [if_pos take]
    rw [resultHeap] at final
    refine ⟨b,_,_,final,frameB.trans frameLast,?_,?_⟩
    · unfold budget CellSizeColumn64Execution.budget
      simp only [annotations,cost_append]
      simp only [decisionSteps,if_pos take]
      unfold CellSizeTaken64ProfiledExecution.budget at *
      omega
    · unfold budget CellSizeColumn64Execution.budget
      simp only [annotations,cost_append]
      simp only [decisionCycles,if_pos take]
      unfold CellSizeTaken64ProfiledExecution.budget at *
      omega
  · have resultHeap : checked=CellReduction64.reducedColumn values n j := by
      change _=(if negative checked then CellPlan64.executeCalls (CellReduction64.takenPlan n j) checked else checked)
      rw [if_neg take]
    have finish : CellBody64.Result CellImage64.image regions 1684 heap s (decisionState a)
        (CellReduction64.reducedColumn values n j) (sa+decisionSteps checked) (ca+decisionCycles checked) := by
      have stopped := accB
      rw [if_neg take] at stopped
      refine ⟨stopped.execution,stopped.pc,?_,stopped.controls,stopped.registers⟩
      rw [← resultHeap]
      exact stopped.realizes
    refine ⟨decisionState a,_,_,finish,frameB,?_,?_⟩
    · unfold budget CellSizeColumn64Execution.budget
      simp only [annotations,cost_append]
      simp only [decisionSteps,if_neg take]
      unfold CellSizeTaken64ProfiledExecution.budget at *
      omega
    · unfold budget CellSizeColumn64Execution.budget
      simp only [annotations,cost_append]
      simp only [decisionCycles,if_neg take]
      unfold CellSizeTaken64ProfiledExecution.budget at *
      omega

end HermiteSVP.Lll.CellSizeColumn64ProfiledExecution
