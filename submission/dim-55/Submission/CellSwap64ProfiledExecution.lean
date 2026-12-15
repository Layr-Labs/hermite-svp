import Submission.CellSwap64ProfiledLoops
import Submission.CellSwap64Execution
import Submission.CellBody64Adapters
import Submission.CellSafeSequence64
import Submission.CellImage64Assignments
import Submission.CellSwap64Plan

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
namespace HermiteSVP.Lll.CellSwap64ProfiledExecution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64 CellCoordinate64Execution CellProfileCost64

/-- Actual profile cost plus the fixed pointer, assignment, and loop overhead. -/
def budget (price : List CellMachineCall64.Call → Nat) (n k : Nat) : Nat :=
  CellSwap64Execution.budget price n k+cost (swapAnnotations n k)

theorem run_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 2081) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 64) (positive : 1 ≤ k) (inside : k < n)
    (storedK : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (storedNext : s.getMem (slotAddress heap 10)=BitVec.ofNat 64 (k+1))
    (storedPrevious : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe (CellSwap64.plan n k) values)
    (profiled : Profiles (swapAnnotations n k) values) :
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 2978 heap s t (CellSwap64.state values n k) steps cycles ∧
      steps ≤ budget setupSteps n k ∧ cycles ≤ budget setupCycles n k := by
  let prepared := CellSwap64.prepare values k
  let basisChanged := CellSwap64.coordinates prepared .basis k n
  let prefixChanged := CellSwap64.coordinates basisChanged .nu k (k-1)
  let tailsChanged := CellSwap64.tails prefixChanged n k
  have parts : AllSafe (CellSwap64.prepareCalls k) values ∧
      AllSafe (CellSwap64.coordinateCalls .basis k n) prepared ∧
      AllSafe (CellSwap64.coordinateCalls .nu k (k-1)) basisChanged ∧
      AllSafe (CellSwap64.tailCalls n k) prefixChanged ∧
      AllSafe [.copy (CellSwap64.determinant k) (CellSwap64.saved 4)] tailsChanged := by
    simpa only [CellSwap64.plan,allSafe_append,CellPlan64.executeCalls_append,and_assoc,CellSwap64.prepare,CellSwap64.coordinates,CellSwap64.tails,
      prepared,basisChanged,prefixChanged,tailsChanged] using safe
  have profiles : Profiles (prepareAnnotations k) values ∧
      Profiles (coordinateAnnotations .basis k n (fun _ => 2)) prepared ∧
      Profiles (coordinateAnnotations .nu k (k-1) TargetBudget.coefficientDigits) basisChanged ∧
      Profiles (tailAnnotations k (n-(k+1))) prefixChanged ∧
      Profiles [(.copy (CellSwap64.determinant k) (CellSwap64.saved 4),⟨TargetBudget.determinantDigits k,0,0⟩)] tailsChanged := by
    simpa only [swapAnnotations,profiles_append,calls_append,CellPlan64.executeCalls_append,
      prepareAnnotations_calls,coordinateAnnotations_calls,tailAnnotations_calls,and_assoc,
      CellSwap64.prepare,CellSwap64.coordinates,CellSwap64.tails,CellSwap64.tailCalls,prepared,basisChanged,prefixChanged,tailsChanged] using profiled
  have concretePrepare := CellController64Calls.swapPrepare_concrete s heap k base (by omega) storedK storedNext storedPrevious
  have safePrepare : AllSafe (physicalCalls CellController64Calls.swapPrepare s) values := by
    rw [concretePrepare]
    exact parts.1
  obtain ⟨a,sa,ca,first,saBound,caBound⟩ := chain_at_profiled CellController64Calls.swapPrepare (prepareAnnotations k) CellImage64.image regions
    2081 heap CellController64Calls.swapPrepare_sites s pc base values realizes space access safePrepare
    (concretePrepare.trans (prepareAnnotations_calls k).symm) profiles.1
  rw [concretePrepare] at first
  have accA : CellBody64.Result CellImage64.image regions 2358 heap s a prepared sa ca := CellBody64.Result.of_chain first
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base
  have assignA := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) CellImage64.image regions
    2358 heap (by decide) CellImage64.assign_swap_basis_coordinates a accA.pc baseA prepared accA.realizes space access
  let b := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) a
  have accB := accA.trans (CellBody64.Result.of_assign assignA (by decide))
  have baseB := (accB.registers .x29 (Or.inl rfl)).trans base
  have inputB : Input b heap 7 2 0 n :=
    ⟨baseB,assignA.assigned,(accB.controls 2 (by decide)).trans storedN⟩
  obtain ⟨c,sc,cc,runC,pcC,inputC,realizesC,persistentC,scBound,ccBound⟩ := CellSwap64ProfiledLoops.swapBasis_at
    regions heap n k prepared b accB.pc small (by omega)
    ((accB.controls 3 (by decide)).trans storedK) ((accB.controls 11 (by decide)).trans storedPrevious)
    inputB accB.realizes space access
    (fun l hl => CellSafeSequence64.range_step (CellSwap64.coordinateStep .basis k) prepared n l parts.2.1 hl)
    (fun l hl => by simpa only [coordinateStepAnnotations_calls,firstCalls,CellController64Calls.swapBasisPlan,CellController64Calls.swapNuPlan,CellSwap64.coordinateStep,CellSwap64.coordinate,CellSwap64.wide] using
      profiles_range_step (fun l => coordinateStepAnnotations .basis k l 2) prepared n l profiles.2.1 hl)
  rw [weighted_profiles,←List.range_eq_range'] at scBound ccBound
  change sc ≤ n*(setupSteps CellController64Calls.swapBasis+7)+cost (coordinateAnnotations .basis k n (fun _ => 2))+4 at scBound
  change cc ≤ n*(setupCycles CellController64Calls.swapBasis+7)+cost (coordinateAnnotations .basis k n (fun _ => 2))+4 at ccBound
  have accC := accB.trans (CellBody64.Result.of_persistent runC pcC realizesC persistentC (by decide))
  have baseC := (accC.registers .x29 (Or.inl rfl)).trans base
  have assignC := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) CellImage64.image regions
    2455 heap (by decide) CellImage64.assign_swap_nu_prefix c accC.pc baseC basisChanged accC.realizes space access
  let d := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) c
  have accD := accC.trans (CellBody64.Result.of_assign assignC (by decide))
  have baseD := (accD.registers .x29 (Or.inl rfl)).trans base
  have inputD : Input d heap 7 11 0 (k-1) :=
    ⟨baseD,assignC.assigned,(accD.controls 11 (by decide)).trans storedPrevious⟩
  obtain ⟨e,se,ce,runE,pcE,inputE,realizesE,persistentE,seBound,ceBound⟩ := CellSwap64ProfiledLoops.swapNu_at
    regions heap k basisChanged d accD.pc (by omega)
    ((accD.controls 3 (by decide)).trans storedK) ((accD.controls 11 (by decide)).trans storedPrevious)
    inputD accD.realizes space access
    (fun l hl => CellSafeSequence64.range_step (CellSwap64.coordinateStep .nu k) basisChanged (k-1) l parts.2.2.1 hl)
    (fun l hl => by simpa only [coordinateStepAnnotations_calls,firstCalls,CellController64Calls.swapBasisPlan,CellController64Calls.swapNuPlan,CellSwap64.coordinateStep,CellSwap64.coordinate,CellSwap64.wide] using
      profiles_range_step (fun l => coordinateStepAnnotations .nu k l (TargetBudget.coefficientDigits l)) basisChanged (k-1) l profiles.2.2.1 hl)
  rw [weighted_profiles,←List.range_eq_range'] at seBound ceBound
  change se ≤ (k-1)*(setupSteps CellController64Calls.swapNu+7)+cost (coordinateAnnotations .nu k (k-1) TargetBudget.coefficientDigits)+4 at seBound
  change ce ≤ (k-1)*(setupCycles CellController64Calls.swapNu+7)+cost (coordinateAnnotations .nu k (k-1) TargetBudget.coefficientDigits)+4 at ceBound
  have accE := accD.trans (CellBody64.Result.of_persistent runE pcE realizesE persistentE (by decide))
  have baseE := (accE.registers .x29 (Or.inl rfl)).trans base
  have assignE := CellControlAssign64.complete_at ⟨6,by decide⟩ (.control ⟨10,by decide⟩ 0) CellImage64.image regions
    2552 heap (by decide) CellImage64.assign_swap_nu_tail e accE.pc baseE prefixChanged accE.realizes space access
  let f := CellControlAssign64.state ⟨6,by decide⟩ (.control ⟨10,by decide⟩ 0) e
  have accF := accE.trans (CellBody64.Result.of_assign assignE (by decide))
  have baseF := (accF.registers .x29 (Or.inl rfl)).trans base
  have assignedF : f.getMem (slotAddress heap 6)=BitVec.ofNat 64 (k+1) :=
    assignE.assigned.trans (CellOperand64Values.control_zero ⟨10,by decide⟩ e heap (k+1) baseE
      ((accE.controls 10 (by decide)).trans storedNext))
  have inputF : Input f heap 6 2 (k+1) n :=
    ⟨baseF,assignedF,(accF.controls 2 (by decide)).trans storedN⟩
  obtain ⟨g,sg,cg,runG,pcG,inputG,realizesG,persistentG,sgBound,cgBound⟩ := CellSwap64ProfiledLoops.tail_at
    regions heap n k prefixChanged f accF.pc small inside
    ((accF.controls 3 (by decide)).trans storedK) ((accF.controls 11 (by decide)).trans storedPrevious)
    inputF accF.realizes space access
    (fun i lower upper => CellSafeSequence64.rangeFrom_step (CellSwap64.tailStep k) prefixChanged
      (k+1) (n-(k+1)) i parts.2.2.2.1 lower (by omega))
    (fun i lower upper => by simpa only [tailStepAnnotations_calls,fromCalls,CellController64Calls.swapTailPlan,CellSwap64.tailStep,CellSwap64.wide,CellSwap64.saved,CellStaging64.nu] using
      profiles_rangeFrom_step (tailStepAnnotations k) prefixChanged (k+1) (n-(k+1)) i profiles.2.2.2.1 lower (by omega))
  rw [weighted_profiles] at sgBound cgBound
  change sg ≤ (n-(k+1))*(setupSteps CellController64Calls.swapTail+7)+cost (tailAnnotations k (n-(k+1)))+4 at sgBound
  change cg ≤ (n-(k+1))*(setupCycles CellController64Calls.swapTail+7)+cost (tailAnnotations k (n-(k+1)))+4 at cgBound
  have accG := accF.trans (CellBody64.Result.of_persistent runG pcG realizesG persistentG (by decide))
  have baseG := (accG.registers .x29 (Or.inl rfl)).trans base
  have concreteFinish := CellController64Calls.swapFinish_concrete g heap k baseG (by omega)
    ((accG.controls 3 (by decide)).trans storedK)
  have safeFinish : AllSafe (physicalCalls CellController64Calls.swapFinish g) tailsChanged := by
    rw [concreteFinish]
    exact parts.2.2.2.2
  obtain ⟨h,sh,ch,last,shBound,chBound⟩ := chain_at_profiled CellController64Calls.swapFinish
    [(.copy (CellSwap64.determinant k) (CellSwap64.saved 4),⟨TargetBudget.determinantDigits k,0,0⟩)] CellImage64.image regions
    2953 heap CellController64Calls.swapFinish_sites g accG.pc baseG tailsChanged accG.realizes space access safeFinish
    concreteFinish profiles.2.2.2.2
  rw [concreteFinish] at last
  have accH := accG.trans (CellBody64.Result.of_chain last)
  have finalHeap : CellPlan64.executeCalls (CellController64Calls.swapFinishPlan k) tailsChanged=CellSwap64.state values n k := by
    rw [CellSwap64.state_parts]
    rfl
  rw [finalHeap] at accH
  refine ⟨h,_,_,accH,?_,?_⟩
  · unfold budget CellSwap64Execution.budget
    simp only [swapAnnotations,cost_append]
    change sa+2+sc+2+se+2+sg+sh ≤ _
    omega
  · unfold budget CellSwap64Execution.budget
    simp only [swapAnnotations,cost_append]
    change ca+2+cc+2+ce+2+cg+ch ≤ _
    omega

end HermiteSVP.Lll.CellSwap64ProfiledExecution
