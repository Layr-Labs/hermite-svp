import Submission.CellPlanLoop64
import Submission.CellController64Calls
import Submission.CellImage64Loops

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellCoordinate64Execution
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64
open CellIo64.Loops CellInitializerSafety64 CellCallChain64

def firstCalls (plan : Nat → List CellPlan64.Call) (values : Heap) (count : Nat) : Heap :=
  CellPlan64.executeCalls ((List.range count).flatMap plan) values

theorem firstCalls_succ (plan : Nat → List CellPlan64.Call) (values : Heap) (count : Nat) :
    firstCalls plan values (count+1)=CellPlan64.executeCalls (plan count) (firstCalls plan values count) := by
  simp only [firstCalls,List.range_succ,List.flatMap_append,List.flatMap_singleton,CellPlan64.executeCalls_append]

theorem basisStep_at (regions : Option MemoryRegions) (heap n j : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1363)
    (small : n ≤ 16)
    (jSmall : j < 16)
    (stored_5 : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (input : Input s heap 7 2 0 n) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l < n,AllSafeEff (CellController64Calls.basisStepPlan j l) (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 1473 ∧
      Input t heap 7 2 n n ∧ Realizes t heap (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values n) ∧
      Persistent s t heap [7] ∧
      steps ≤ n*(effStepLimit CellController64Calls.basisStep+7)+4 ∧
      cycles ≤ n*(effCycleLimit CellController64Calls.basisStep+7)+4 := by
  apply CellPlanLoop64.run_at CellImage64.loop_size_basis_coordinates
    (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
    (fun l => firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l) s 0 n (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have value_5 : t.getMem (slotAddress heap 5)=BitVec.ofNat 64 j :=
    (invariant.persistent.controls 5 (by decide) (by simp)).trans stored_5
  have concrete := CellController64Calls.basisStep_concrete t heap j l loopInput.base jSmall (by omega)
    value_5 loopInput.indexValue
  have callSafe : AllSafeEff (physicalCalls CellController64Calls.basisStep t) (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l) := by
    rw [concrete]
    exact safe l active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_eff CellController64Calls.basisStep CellImage64.image regions
    1367 heap CellController64Calls.basisStep_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.basisStep t) (firstCalls (fun l => CellController64Calls.basisStepPlan j l) values l)=
      firstCalls (fun l => CellController64Calls.basisStepPlan j l) values (l+1) := by
    rw [concrete]
    exact (firstCalls_succ (fun l => CellController64Calls.basisStepPlan j l) values l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

theorem nuStep_at (regions : Option MemoryRegions) (heap j : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 1475)
    (jSmall : j < 16)
    (stored_5 : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (input : Input s heap 7 5 0 j) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l < j,AllSafeEff (CellController64Calls.nuStepPlan j l) (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 1585 ∧
      Input t heap 7 5 j j ∧ Realizes t heap (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values j) ∧
      Persistent s t heap [7] ∧
      steps ≤ j*(effStepLimit CellController64Calls.nuStep+7)+4 ∧
      cycles ≤ j*(effCycleLimit CellController64Calls.nuStep+7)+4 := by
  apply CellPlanLoop64.run_at CellImage64.loop_size_nu_prefix
    (ports _ _ heap 7 5 access space (by decide) (by decide) (by decide)) space
    (fun l => firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l) s 0 j (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have value_5 : t.getMem (slotAddress heap 5)=BitVec.ofNat 64 j :=
    (invariant.persistent.controls 5 (by decide) (by simp)).trans stored_5
  have concrete := CellController64Calls.nuStep_concrete t heap j l loopInput.base jSmall (by omega)
    value_5 loopInput.indexValue
  have callSafe : AllSafeEff (physicalCalls CellController64Calls.nuStep t) (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l) := by
    rw [concrete]
    exact safe l active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_eff CellController64Calls.nuStep CellImage64.image regions
    1479 heap CellController64Calls.nuStep_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.nuStep t) (firstCalls (fun l => CellController64Calls.nuStepPlan j l) values l)=
      firstCalls (fun l => CellController64Calls.nuStepPlan j l) values (l+1) := by
    rw [concrete]
    exact (firstCalls_succ (fun l => CellController64Calls.nuStepPlan j l) values l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

theorem swapBasis_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 2360)
    (small : n ≤ 16)
    (kSmall : k < 16)
    (stored_3 : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_11 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (input : Input s heap 7 2 0 n) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l < n,AllSafeEff (CellController64Calls.swapBasisPlan k l) (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 2455 ∧
      Input t heap 7 2 n n ∧ Realizes t heap (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values n) ∧
      Persistent s t heap [7] ∧
      steps ≤ n*(effStepLimit CellController64Calls.swapBasis+7)+4 ∧
      cycles ≤ n*(effCycleLimit CellController64Calls.swapBasis+7)+4 := by
  apply CellPlanLoop64.run_at CellImage64.loop_swap_basis_coordinates
    (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
    (fun l => firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l) s 0 n (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have value_3 : t.getMem (slotAddress heap 3)=BitVec.ofNat 64 k :=
    (invariant.persistent.controls 3 (by decide) (by simp)).trans stored_3
  have value_11 : t.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1) :=
    (invariant.persistent.controls 11 (by decide) (by simp)).trans stored_11
  have concrete := CellController64Calls.swapBasis_concrete t heap k l loopInput.base kSmall (by omega)
    value_3 loopInput.indexValue value_11
  have callSafe : AllSafeEff (physicalCalls CellController64Calls.swapBasis t) (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l) := by
    rw [concrete]
    exact safe l active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_eff CellController64Calls.swapBasis CellImage64.image regions
    2364 heap CellController64Calls.swapBasis_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapBasis t) (firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values l)=
      firstCalls (fun l => CellController64Calls.swapBasisPlan k l) values (l+1) := by
    rw [concrete]
    exact (firstCalls_succ (fun l => CellController64Calls.swapBasisPlan k l) values l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

theorem swapNu_at (regions : Option MemoryRegions) (heap k : Nat) (values : Heap)
    (s : State) (pc : s.pc=pcAt 2457)
    (kSmall : k < 16)
    (stored_3 : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_11 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    (input : Input s heap 7 11 0 (k-1)) (realizes : Realizes s heap values)
    (space : heap+scratchBytes ≤ 2^64) (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : ∀l < (k-1),AllSafeEff (CellController64Calls.swapNuPlan k l) (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l)) :
    ∃t steps cycles,Cps CellImage64.image regions s t steps cycles ∧ t.pc=pcAt 2552 ∧
      Input t heap 7 11 (k-1) (k-1) ∧ Realizes t heap (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values (k-1)) ∧
      Persistent s t heap [7] ∧
      steps ≤ (k-1)*(effStepLimit CellController64Calls.swapNu+7)+4 ∧
      cycles ≤ (k-1)*(effCycleLimit CellController64Calls.swapNu+7)+4 := by
  apply CellPlanLoop64.run_at CellImage64.loop_swap_nu_prefix
    (ports _ _ heap 7 11 access space (by decide) (by decide) (by decide)) space
    (fun l => firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l) s 0 (k-1) (by omega) input realizes (by omega) pc
  intro l t active invariant loopInput entryPC
  have value_3 : t.getMem (slotAddress heap 3)=BitVec.ofNat 64 k :=
    (invariant.persistent.controls 3 (by decide) (by simp)).trans stored_3
  have value_11 : t.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1) :=
    (invariant.persistent.controls 11 (by decide) (by simp)).trans stored_11
  have concrete := CellController64Calls.swapNu_concrete t heap k l loopInput.base kSmall (by omega)
    value_3 loopInput.indexValue value_11
  have callSafe : AllSafeEff (physicalCalls CellController64Calls.swapNu t) (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l) := by
    rw [concrete]
    exact safe l active
  obtain ⟨u,steps,cycles,result,stepBound,cycleBound⟩ := chain_at_eff CellController64Calls.swapNu CellImage64.image regions
    2461 heap CellController64Calls.swapNu_sites t entryPC loopInput.base _ invariant.realizes space access callSafe
  have next : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapNu t) (firstCalls (fun l => CellController64Calls.swapNuPlan k l) values l)=
      firstCalls (fun l => CellController64Calls.swapNuPlan k l) values (l+1) := by
    rw [concrete]
    exact (firstCalls_succ (fun l => CellController64Calls.swapNuPlan k l) values l).symm
  rw [next] at result
  exact ⟨u,steps,cycles,result,stepBound,cycleBound⟩

def fromCalls (plan : Nat → List CellPlan64.Call) (values : Heap) (start stop : Nat) : Heap :=
  CellPlan64.executeCalls ((List.range' start (stop-start)).flatMap plan) values

theorem fromCalls_succ (plan : Nat → List CellPlan64.Call) (values : Heap) (start stop : Nat)
    (inside : start ≤ stop) : fromCalls plan values start (stop+1)=
      CellPlan64.executeCalls (plan stop) (fromCalls plan values start stop) := by
  have difference : stop+1-start=(stop-start)+1 := by omega
  simp only [fromCalls,difference,List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,CellPlan64.executeCalls_append]
  rw [show start+(stop-start)=stop from by omega]

end HermiteSVP.Lll.CellCoordinate64Execution
