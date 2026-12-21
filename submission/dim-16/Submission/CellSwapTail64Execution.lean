import Submission.CellCoordinate64Execution

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellSwapTail64Execution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64 CellCoordinate64Execution

theorem run_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 2554) (small : n ≤ 256) (current : k < n)
    (storedK : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (storedPrevious : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (input : Input s heap 6 2 (k+1) n) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀i,k+1 ≤ i → i < n → AllSafeEff (CellController64Calls.swapTailPlan i k)
      (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 2953 ∧
      Input t heap 6 2 n n ∧
      Realizes t heap (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) n) ∧
      Persistent s t heap [6] ∧
      steps ≤ (n-(k+1))*(effStepLimit CellController64Calls.swapTail+7)+4 ∧
      cycles ≤ (n-(k+1))*(effCycleLimit CellController64Calls.swapTail+7)+4 := by
  have initial : Realizes s heap (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) (k+1)) := by
    simpa [fromCalls,CellPlan64.executeCalls] using realizes
  apply CellPlanLoop64.run_from_at CellImage64.loop_swap_nu_tail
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
  have callSafe : AllSafeEff (physicalCalls CellController64Calls.swapTail t)
      (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i) := by
    rw [concrete]
    exact safe i lower active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_eff CellController64Calls.swapTail CellImage64.image regions
    2558 heap CellController64Calls.swapTail_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapTail t)
      (fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i)=
      fromCalls (fun i => CellController64Calls.swapTailPlan i k) values (k+1) (i+1) := by
    rw [concrete]
    exact (fromCalls_succ (fun i => CellController64Calls.swapTailPlan i k) values (k+1) i lower).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellSwapTail64Execution
