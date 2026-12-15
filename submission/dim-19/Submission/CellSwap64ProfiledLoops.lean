import Submission.CellPlanWeighted64
import Submission.CellSwapTail64Execution
import Submission.CellProfileSequence64
import Submission.CellSwapProfileBudget64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellSwap64ProfiledLoops
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64 CellCoordinate64Execution CellProfileCost64

theorem swapBasis_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 2360)
    (small : n ≤ 64)
    (kSmall : k<64)
    (stored_3 : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_11 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (input : Input s heap 7 2 0 n) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l < n,AllSafe (CellController64Calls.swapBasisPlan k l) (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l))
    (profiled : ∀l < n,Profiles (coordinateStepAnnotations .basis k l (2))
      (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 2455 ∧
      Input t heap 7 2 n n ∧ Realizes t heap (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values n) ∧
      Persistent s t heap [7] ∧
      steps ≤ weightedCost (fun l => setupSteps CellController64Calls.swapBasis+cost (coordinateStepAnnotations .basis k l (2))) 0 n ∧
      cycles ≤ weightedCost (fun l => setupCycles CellController64Calls.swapBasis+cost (coordinateStepAnnotations .basis k l (2))) 0 n := by
  apply CellPlanWeighted64.run_at CellImage64.loop_swap_basis_coordinates
    (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
    (fun l => firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l) s 0 n (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have value_3 : t.getMem (slotAddress heap 3)=BitVec.ofNat 64 k :=
    (invariant.persistent.controls 3 (by decide) (by simp)).trans stored_3
  have value_11 : t.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1) :=
    (invariant.persistent.controls 11 (by decide) (by simp)).trans stored_11
  have concrete := CellController64Calls.swapBasis_concrete t heap k l loopInput.base kSmall (by omega)
    value_3 loopInput.indexValue value_11
  have callSafe : AllSafe (physicalCalls CellController64Calls.swapBasis t) (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l) := by
    rw [concrete]
    exact safe l active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_profiled CellController64Calls.swapBasis (coordinateStepAnnotations .basis k l (2)) CellImage64.image regions
    2364 heap CellController64Calls.swapBasis_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
    (concrete.trans (coordinateStepAnnotations_calls _ _ _ _).symm) (profiled l active)
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapBasis t) (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l)=
      firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values (l+1) := by
    rw [concrete]
    exact (firstCalls_succ (fun l => CellController64Calls.swapBasisPlan k l) values l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

theorem swapNu_at (regions : Option MemoryRegions) (heap k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 2457)
    (kSmall : k<64)
    (stored_3 : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_11 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (input : Input s heap 7 11 0 (k-1)) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l < (k-1),AllSafe (CellController64Calls.swapNuPlan k l) (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l))
    (profiled : ∀l < (k-1),Profiles (coordinateStepAnnotations .nu k l (TargetBudget.coefficientDigits l))
      (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 2552 ∧
      Input t heap 7 11 (k-1) (k-1) ∧ Realizes t heap (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values (k-1)) ∧
      Persistent s t heap [7] ∧
      steps ≤ weightedCost (fun l => setupSteps CellController64Calls.swapNu+cost (coordinateStepAnnotations .nu k l (TargetBudget.coefficientDigits l))) 0 (k-1) ∧
      cycles ≤ weightedCost (fun l => setupCycles CellController64Calls.swapNu+cost (coordinateStepAnnotations .nu k l (TargetBudget.coefficientDigits l))) 0 (k-1) := by
  apply CellPlanWeighted64.run_at CellImage64.loop_swap_nu_prefix
    (ports _ _ heap 7 11 access space (by decide) (by decide) (by decide)) space
    (fun l => firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l) s 0 (k-1) (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have value_3 : t.getMem (slotAddress heap 3)=BitVec.ofNat 64 k :=
    (invariant.persistent.controls 3 (by decide) (by simp)).trans stored_3
  have value_11 : t.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1) :=
    (invariant.persistent.controls 11 (by decide) (by simp)).trans stored_11
  have concrete := CellController64Calls.swapNu_concrete t heap k l loopInput.base kSmall (by omega)
    value_3 loopInput.indexValue value_11
  have callSafe : AllSafe (physicalCalls CellController64Calls.swapNu t) (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l) := by
    rw [concrete]
    exact safe l active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_profiled CellController64Calls.swapNu (coordinateStepAnnotations .nu k l (TargetBudget.coefficientDigits l)) CellImage64.image regions
    2461 heap CellController64Calls.swapNu_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
    (concrete.trans (coordinateStepAnnotations_calls _ _ _ _).symm) (profiled l active)
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapNu t) (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l)=
      firstCalls (fun l => CellController64Calls.swapNuPlan k l) values (l+1) := by
    rw [concrete]
    exact (firstCalls_succ (fun l => CellController64Calls.swapNuPlan k l) values l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩
theorem tail_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 2554) (small : n ≤ 64) (current : k < n)
    (storedK : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (storedPrevious : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (input : Input s heap 6 2 (k+1) n) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀i,k+1 ≤ i → i < n → AllSafe (CellController64Calls.swapTailPlan i k)
      (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i))
    (profiled : ∀i,k+1 ≤ i → i < n → Profiles (tailStepAnnotations k i)
      (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 2953 ∧
      Input t heap 6 2 n n ∧
      Realizes t heap (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) n) ∧
      Persistent s t heap [6] ∧
      steps ≤ weightedCost (fun i => setupSteps CellController64Calls.swapTail+cost (tailStepAnnotations k i)) (k+1) (n-(k+1)) ∧
      cycles ≤ weightedCost (fun i => setupCycles CellController64Calls.swapTail+cost (tailStepAnnotations k i)) (k+1) (n-(k+1)) := by
  have initial : Realizes s heap (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) (k+1)) := by
    simpa [fromCalls,CellPlan64.executeCalls] using realizes
  apply CellPlanWeighted64.run_from_at CellImage64.loop_swap_nu_tail
    (ports _ _ heap 6 2 access space (by decide) (by decide) (by decide)) space
    (fun i => fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i)
    s (k+1) (n-(k+1)) (by omega) input initial (by omega) pc
  intro i t lower active invariant loopInput entryPC
  have kValue : t.getMem (slotAddress heap 3)=BitVec.ofNat 64 k :=
    (invariant.persistent.controls 3 (by decide) (by simp)).trans storedK
  have previousValue : t.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1) :=
    (invariant.persistent.controls 11 (by decide) (by simp)).trans storedPrevious
  have concrete := CellController64Calls.swapTail_concrete t heap i k loopInput.base
    (by omega) (by omega) kValue loopInput.indexValue previousValue
  have callSafe : AllSafe (physicalCalls CellController64Calls.swapTail t)
      (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i) := by
    rw [concrete]
    exact safe i lower active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_profiled CellController64Calls.swapTail (tailStepAnnotations k i) CellImage64.image regions
    2558 heap CellController64Calls.swapTail_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
    (concrete.trans (tailStepAnnotations_calls _ _).symm) (profiled i lower active)
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapTail t)
      (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i)=
      fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) (i+1) := by
    rw [concrete]
    exact (fromCalls_succ (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i lower).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellSwap64ProfiledLoops
