import Submission.CellProfileCoordinate64Execution
import Submission.CellProfileSequence64
import Submission.CellSizeTaken64Execution
import Submission.CellBody64Adapters
import Submission.CellSafeSequence64
import Submission.CellImage64Assignments
import Submission.CellReductionSafety64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellSizeTaken64ProfiledExecution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64 CellCoordinate64Execution

open CellProfileCost64
open CellSizeTaken64Execution (chain_persistent)

def annotations (n j : Nat) : Annotated :=
  quotientAnnotations j (TargetBudget.determinantDigits (j+1)) (doubleDigits j)++updateAllAnnotations n j

theorem annotations_calls (n j : Nat) : calls (annotations n j)=CellReduction64.takenPlan n j := by
  rw [annotations,calls_append,quotientAnnotations_calls,updateAllAnnotations_calls]
  rfl

def budget (price : List CellMachineCall64.Call → Nat) (n j : Nat) : Nat :=
  CellSizeTaken64Execution.budget price n j+cost (annotations n j)

theorem run_at (regions : Option MemoryRegions) (heap n j : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1224) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 64) (index : j<64)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedNext : s.getMem (slotAddress heap 12)=BitVec.ofNat 64 (j+1))
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe (CellReduction64.takenPlan n j) values)
    (profiled : Profiles (annotations n j) values) :
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 1684 heap s t
      (CellPlan64.executeCalls (CellReduction64.takenPlan n j) values) steps cycles ∧
      Persistent s t heap [7] ∧ steps ≤ budget setupSteps n j ∧ cycles ≤ budget setupCycles n j := by
  let prepared := CellPlan64.executeCalls (CellReduction64.quotientPlan j) values
  let basisChanged := CellPlan64.executeCalls (CellReduction64.basisPlan n j) prepared
  let prefixChanged := CellPlan64.executeCalls (CellReduction64.nuPlan j) basisChanged
  have parts : AllSafe (CellReduction64.quotientPlan j) values ∧
      AllSafe (CellReduction64.basisPlan n j) prepared ∧
      AllSafe (CellReduction64.nuPlan j) basisChanged ∧ AllSafe (CellReduction64.pivotStep j) prefixChanged := by
    simpa only [CellReduction64.takenPlan,CellReduction64.updatePlan,allSafe_append,CellPlan64.executeCalls_append,and_assoc,
      prepared,basisChanged,prefixChanged] using safe
  have profiles : Profiles (quotientAnnotations j (TargetBudget.determinantDigits (j+1)) (doubleDigits j)) values ∧
      Profiles (basisAnnotations n j) prepared ∧ Profiles (nuAnnotations j j) basisChanged ∧
      Profiles (pivotAnnotations j) prefixChanged := by
    simpa only [annotations,updateAllAnnotations,profiles_append,calls_append,CellPlan64.executeCalls_append,
      quotientAnnotations_calls,basisAnnotations_calls,nuAnnotations_calls,and_assoc,
      CellReduction64.nuPlan,prepared,basisChanged,prefixChanged] using profiled
  have concreteQuotient := CellController64Calls.quotient_concrete s heap j base index storedNext
  have safeQuotient : AllSafe (physicalCalls CellController64Calls.quotient s) values := by
    rw [concreteQuotient]
    exact parts.1
  obtain ⟨a,sa,ca,first,saBound,caBound⟩ := chain_at_profiled CellController64Calls.quotient (quotientAnnotations j (TargetBudget.determinantDigits (j+1)) (doubleDigits j)) CellImage64.image regions
    1224 heap CellController64Calls.quotient_sites s pc base values realizes space access safeQuotient
    (concreteQuotient.trans (quotientAnnotations_calls j _ _).symm) profiles.1
  rw [concreteQuotient] at first
  have accA : CellBody64.Result CellImage64.image regions 1361 heap s a prepared sa ca := CellBody64.Result.of_chain first
  have frameA := chain_persistent first
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base
  have assignA := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) CellImage64.image regions
    1361 heap (by decide) CellImage64.assign_size_basis_coordinates a accA.pc baseA prepared accA.realizes space access
  let b := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) a
  have accB := accA.trans (CellBody64.Result.of_assign assignA (by decide))
  have frameB := frameA.trans assignA.persistent
  have baseB := (accB.registers .x29 (Or.inl rfl)).trans base
  have inputB : Input b heap 7 2 0 n :=
    ⟨baseB,assignA.assigned,(frameB.controls 2 (by decide) (by simp)).trans storedN⟩
  obtain ⟨c,sc,cc,runC,pcC,inputC,realizesC,persistentC,scBound,ccBound⟩ := CellProfileCoordinate64Execution.basisStep_at
    regions heap n j prepared b accB.pc small index
    ((frameB.controls 5 (by decide) (by simp)).trans storedJ) inputB accB.realizes space access
    (fun l hl => CellSafeSequence64.range_step (CellReduction64.basisStep j) prepared n l parts.2.1 hl)
    (fun l hl => by simpa only [calls,updateAnnotations,List.map_cons,List.map_nil,firstCalls,CellController64Calls.basisStepPlan,
      CellReduction64.basisStep,CellReduction64.wide,CellReduction64.quotient,CellStaging64.activeBasis,CellStaging64.activeNu,CellStaging64.basis,CellStaging64.nu] using
      profiles_range_step (fun l => updateAnnotations (CellStaging64.activeBasis l) (CellStaging64.basis j l) 2 74) prepared n l profiles.2.1 hl)
  rw [weighted_profiles,←List.range_eq_range'] at scBound ccBound
  change sc ≤ n*(setupSteps CellController64Calls.basisStep+7)+cost (basisAnnotations n j)+4 at scBound
  change cc ≤ n*(setupCycles CellController64Calls.basisStep+7)+cost (basisAnnotations n j)+4 at ccBound
  have accC := accB.trans (CellBody64.Result.of_persistent runC pcC realizesC persistentC (by decide))
  have frameC := frameB.trans persistentC
  have baseC := (accC.registers .x29 (Or.inl rfl)).trans base
  have assignC := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) CellImage64.image regions
    1473 heap (by decide) CellImage64.assign_size_nu_prefix c accC.pc baseC basisChanged accC.realizes space access
  let d := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) c
  have accD := accC.trans (CellBody64.Result.of_assign assignC (by decide))
  have frameD := frameC.trans assignC.persistent
  have baseD := (accD.registers .x29 (Or.inl rfl)).trans base
  have inputD : Input d heap 7 5 0 j :=
    ⟨baseD,assignC.assigned,(frameD.controls 5 (by decide) (by simp)).trans storedJ⟩
  obtain ⟨e,se,ce,runE,pcE,inputE,realizesE,persistentE,seBound,ceBound⟩ := CellProfileCoordinate64Execution.nuStep_at
    regions heap j basisChanged d accD.pc index ((frameD.controls 5 (by decide) (by simp)).trans storedJ)
    inputD accD.realizes space access
    (fun l hl => CellSafeSequence64.range_step (CellReduction64.nuStep j) basisChanged j l parts.2.2.1 hl)
    (fun l hl => by simpa only [calls,updateAnnotations,List.map_cons,List.map_nil,firstCalls,CellController64Calls.nuStepPlan,
      CellReduction64.nuStep,CellReduction64.wide,CellReduction64.quotient,CellStaging64.activeBasis,CellStaging64.activeNu,CellStaging64.basis,CellStaging64.nu] using
      profiles_range_step (fun l => updateAnnotations (CellStaging64.activeNu l) (CellStaging64.nu j l) (TargetBudget.coefficientDigits l) 213) basisChanged j l profiles.2.2.1 hl)
  rw [weighted_profiles,←List.range_eq_range'] at seBound ceBound
  change se ≤ j*(setupSteps CellController64Calls.nuStep+7)+cost (nuAnnotations j j)+4 at seBound
  change ce ≤ j*(setupCycles CellController64Calls.nuStep+7)+cost (nuAnnotations j j)+4 at ceBound
  have accE := accD.trans (CellBody64.Result.of_persistent runE pcE realizesE persistentE (by decide))
  have frameE := frameD.trans persistentE
  have baseE := (accE.registers .x29 (Or.inl rfl)).trans base
  have concretePivot := CellController64Calls.pivot_concrete e heap j baseE index
    ((frameE.controls 5 (by decide) (by simp)).trans storedJ) ((frameE.controls 12 (by decide) (by simp)).trans storedNext)
  have safePivot : AllSafe (physicalCalls CellController64Calls.pivot e) prefixChanged := by
    rw [concretePivot]
    exact parts.2.2.2
  obtain ⟨f,sf,cf,last,sfBound,cfBound⟩ := chain_at_profiled CellController64Calls.pivot (pivotAnnotations j) CellImage64.image regions
    1585 heap CellController64Calls.pivot_sites e accE.pc baseE prefixChanged accE.realizes space access safePivot
    (concretePivot.trans (pivotAnnotations_calls j).symm) profiles.2.2.2
  rw [concretePivot] at last
  have accF := accE.trans (CellBody64.Result.of_chain last)
  have frameF := frameE.trans (chain_persistent last)
  have finalHeap : CellPlan64.executeCalls (CellController64Calls.pivotPlan j) prefixChanged=
      CellPlan64.executeCalls (CellReduction64.takenPlan n j) values := by
    simp only [CellReduction64.takenPlan,CellReduction64.updatePlan,CellPlan64.executeCalls_append]
    rfl
  rw [finalHeap] at accF
  refine ⟨f,_,_,accF,frameF,?_,?_⟩
  · unfold budget CellSizeTaken64Execution.budget
    simp only [annotations,updateAllAnnotations,cost_append]
    change sa+2+sc+2+se+sf ≤ _
    omega
  · unfold budget CellSizeTaken64Execution.budget
    simp only [annotations,updateAllAnnotations,cost_append]
    change ca+2+cc+2+ce+cf ≤ _
    omega

end HermiteSVP.Lll.CellSizeTaken64ProfiledExecution
