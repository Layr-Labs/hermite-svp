import Submission.CellPlanWeighted64
import Submission.CellCoordinate64Execution
import Submission.CellProfileChain64
import Submission.CellColumnProfiles64

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellProfileCoordinate64Execution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64 CellCoordinate64Execution
open CellProfileCost64

theorem basisStep_at (regions : Option MemoryRegions) (heap n j : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1363)
    (small : n ≤ 64)
    (jSmall : j<64)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (input : Input s heap 7 2 0 n) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l < n,AllSafe (CellController64Calls.basisStepPlan j l) (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l))
    (profiled : ∀l < n,Profiles (updateAnnotations (CellStaging64.activeBasis l) (CellStaging64.basis j l) 2 74) (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 1473 ∧
      Input t heap 7 2 n n ∧ Realizes t heap (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values n) ∧
      Persistent s t heap [7] ∧
      steps ≤ weightedCost (fun l => setupSteps CellController64Calls.basisStep+cost (updateAnnotations (CellStaging64.activeBasis l) (CellStaging64.basis j l) 2 74)) 0 n ∧
      cycles ≤ weightedCost (fun l => setupCycles CellController64Calls.basisStep+cost (updateAnnotations (CellStaging64.activeBasis l) (CellStaging64.basis j l) 2 74)) 0 n := by
  apply CellPlanWeighted64.run_at CellImage64.loop_size_basis_coordinates
    (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
    (fun l => firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l) s 0 n (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have jValue : t.getMem (slotAddress heap 5)=BitVec.ofNat 64 j :=
    (invariant.persistent.controls 5 (by decide) (by simp)).trans storedJ
  have concrete := CellController64Calls.basisStep_concrete t heap j l loopInput.base jSmall (by omega)
    jValue loopInput.indexValue
  have callSafe : AllSafe (physicalCalls CellController64Calls.basisStep t) (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l) := by
    rw [concrete]
    exact safe l active
  have matching : physicalCalls CellController64Calls.basisStep t=calls (updateAnnotations (CellStaging64.activeBasis l) (CellStaging64.basis j l) 2 74) := by
    rw [concrete]
    rfl
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_profiled CellController64Calls.basisStep (updateAnnotations (CellStaging64.activeBasis l) (CellStaging64.basis j l) 2 74) CellImage64.image regions
    1367 heap CellController64Calls.basisStep_sites t entryPC loopInput.base _ invariant.realizes space access callSafe matching (profiled l active)
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.basisStep t) (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l)=
      firstCalls (fun l => CellController64Calls.basisStepPlan j l) values (l+1) := by
    rw [concrete]
    exact (firstCalls_succ (fun l => CellController64Calls.basisStepPlan j l) values l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

theorem nuStep_at (regions : Option MemoryRegions) (heap j : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1475)
    (jSmall : j<64)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (input : Input s heap 7 5 0 j) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l < j,AllSafe (CellController64Calls.nuStepPlan j l) (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l))
    (profiled : ∀l < j,Profiles (updateAnnotations (CellStaging64.activeNu l) (CellStaging64.nu j l) (TargetBudget.coefficientDigits l) 213) (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 1585 ∧
      Input t heap 7 5 j j ∧ Realizes t heap (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values j) ∧
      Persistent s t heap [7] ∧
      steps ≤ weightedCost (fun l => setupSteps CellController64Calls.nuStep+cost (updateAnnotations (CellStaging64.activeNu l) (CellStaging64.nu j l) (TargetBudget.coefficientDigits l) 213)) 0 j ∧
      cycles ≤ weightedCost (fun l => setupCycles CellController64Calls.nuStep+cost (updateAnnotations (CellStaging64.activeNu l) (CellStaging64.nu j l) (TargetBudget.coefficientDigits l) 213)) 0 j := by
  apply CellPlanWeighted64.run_at CellImage64.loop_size_nu_prefix
    (ports _ _ heap 7 5 access space (by decide) (by decide) (by decide)) space
    (fun l => firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l) s 0 j (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have jValue : t.getMem (slotAddress heap 5)=BitVec.ofNat 64 j :=
    (invariant.persistent.controls 5 (by decide) (by simp)).trans storedJ
  have concrete := CellController64Calls.nuStep_concrete t heap j l loopInput.base jSmall (by omega)
    jValue loopInput.indexValue
  have callSafe : AllSafe (physicalCalls CellController64Calls.nuStep t) (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l) := by
    rw [concrete]
    exact safe l active
  have matching : physicalCalls CellController64Calls.nuStep t=calls (updateAnnotations (CellStaging64.activeNu l) (CellStaging64.nu j l) (TargetBudget.coefficientDigits l) 213) := by
    rw [concrete]
    rfl
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_profiled CellController64Calls.nuStep (updateAnnotations (CellStaging64.activeNu l) (CellStaging64.nu j l) (TargetBudget.coefficientDigits l) 213) CellImage64.image regions
    1479 heap CellController64Calls.nuStep_sites t entryPC loopInput.base _ invariant.realizes space access callSafe matching (profiled l active)
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.nuStep t) (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l)=
      firstCalls (fun l => CellController64Calls.nuStepPlan j l) values (l+1) := by
    rw [concrete]
    exact (firstCalls_succ (fun l => CellController64Calls.nuStepPlan j l) values l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellProfileCoordinate64Execution
