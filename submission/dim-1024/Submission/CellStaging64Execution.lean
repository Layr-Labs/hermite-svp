import Submission.CellPlanLoop64
import Submission.CellController64Calls
import Submission.CellImage64Loops
import Submission.CellStaging64

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellStaging64Execution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64

theorem stage_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1014) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 1024) (current : k<n)
    (storedK : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (input : Input s heap 7 2 0 n) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l<n,AllSafe (CellStaging64.stageStep k l) (CellStaging64.stage values k l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 1078 ∧
      Input t heap 7 2 n n ∧ Realizes t heap (CellStaging64.stage values k n) ∧
      Persistent s t heap [7] ∧
      steps ≤ n*(stepLimit CellController64Calls.stage+7)+4 ∧
      cycles ≤ n*(cycleLimit CellController64Calls.stage+7)+4 := by
  apply CellPlanLoop64.run_at CellImage64.loop_stage_active_row
    (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
    (fun l => CellStaging64.stage values k l) s 0 n (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have kValue : t.getMem (slotAddress heap 3)=BitVec.ofNat 64 k :=
    (invariant.persistent.controls 3 (by decide) (by simp)).trans storedK
  have concrete : physicalCalls CellController64Calls.stage t=CellStaging64.stageStep k l :=
    CellController64Calls.stage_concrete t heap k l loopInput.base (by omega) (by omega) kValue loopInput.indexValue
  have callSafe : AllSafe (physicalCalls CellController64Calls.stage t) (CellStaging64.stage values k l) := by
    rw [concrete]
    exact safe l active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at CellController64Calls.stage CellImage64.image regions
    1018 heap CellController64Calls.stage_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.stage t) (CellStaging64.stage values k l)=
      CellStaging64.stage values k (l+1) := by
    rw [concrete]
    exact (CellStaging64.stage_succ values k l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

theorem commit_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1690) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (small : n ≤ 1024) (current : k<n)
    (storedK : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (input : Input s heap 7 2 0 n) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l<n,AllSafe (CellStaging64.commitStep k l) (CellStaging64.commit values k l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 1754 ∧
      Input t heap 7 2 n n ∧ Realizes t heap (CellStaging64.commit values k n) ∧
      Persistent s t heap [7] ∧
      steps ≤ n*(stepLimit CellController64Calls.commit+7)+4 ∧
      cycles ≤ n*(cycleLimit CellController64Calls.commit+7)+4 := by
  apply CellPlanLoop64.run_at CellImage64.loop_commit_active_row
    (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
    (fun l => CellStaging64.commit values k l) s 0 n (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have kValue : t.getMem (slotAddress heap 3)=BitVec.ofNat 64 k :=
    (invariant.persistent.controls 3 (by decide) (by simp)).trans storedK
  have concrete : physicalCalls CellController64Calls.commit t=CellStaging64.commitStep k l :=
    CellController64Calls.commit_concrete t heap k l loopInput.base (by omega) (by omega) kValue loopInput.indexValue
  have callSafe : AllSafe (physicalCalls CellController64Calls.commit t) (CellStaging64.commit values k l) := by
    rw [concrete]
    exact safe l active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at CellController64Calls.commit CellImage64.image regions
    1694 heap CellController64Calls.commit_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.commit t) (CellStaging64.commit values k l)=
      CellStaging64.commit values k (l+1) := by
    rw [concrete]
    exact (CellStaging64.commit_succ values k l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellStaging64Execution
