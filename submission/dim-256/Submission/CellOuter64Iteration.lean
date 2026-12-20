import Submission.CellOuter64Movement

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64.Loops

structure IterationResult (regions : Option MemoryRegions) (heap n k pass phaseCap swapCap : Nat)
    (values : Heap) (s t : State) (steps cycles : Nat) : Prop where
  execution : Cps CellImage64.image regions s t steps cycles
  pc : t.pc=pcAt 998
  realizes : Realizes t heap (nextHeap values n k)
  live : Live t heap n (nextIndex values n k) (pass+1)
  retained : Retained s t heap
  step_bound : steps≤ phaseCap+swapCap*swapBit values n k+44
  cycle_bound : cycles≤ phaseCap+swapCap*swapBit values n k+44

theorem iteration_at {regions : Option MemoryRegions} {heap n phaseCap swapCap : Nat}
    {P : Heap → Nat → Nat → Nat → Prop} (callbacks : Callbacks regions heap n phaseCap swapCap P)
    (values : Heap) (k pass swaps : Nat) (s : State) (invariant : P values k pass swaps)
    (positive : 1≤k) (active : k<n) (cutoff : n≤1024) (remaining : pass<80514847742)
    (live : Live s heap n k pass) (realizes : Realizes s heap values) (pc : s.pc=pcAt 998)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access CellImage64.image regions heap) :
    ∃t steps cycles,IterationResult regions heap n k pass phaseCap swapCap values s t steps cycles := by
  have guard := guard_at regions s heap n k pass values pc live positive active cutoff remaining realizes space ports
  obtain ⟨phaseState,phaseSteps,phaseCycles,phase,phaseStepBound,phaseCycleBound⟩ :=
    callbacks.phase values k pass swaps (guardState s) invariant positive active remaining guard.live guard.neighbors guard.realizes guard.pc
  have phaseLive := guard.live.body phase
  have phaseNeighbors := guard.neighbors.body phase
  have decide := decision_at regions phaseState heap (measured values n k) phase.pc phaseLive.base phase.realizes ports
  have decideLive := phaseLive.body decide
  have decideNeighbors := phaseNeighbors.body decide
  have prefixRun := (guard.execution.trans phase.execution).trans decide.execution
  have prefixFrame := (guard.retained.trans (Retained.body phase)).trans (Retained.body decide)
  by_cases take : negative (measured values n k)
  · have decidePC : (decisionState phaseState).pc=pcAt 2081 := by simpa only [if_pos take] using decide.pc
    obtain ⟨swapState,swapSteps,swapCycles,swap,swapStepBound,swapCycleBound⟩ :=
      callbacks.swap values k pass swaps _ invariant positive active remaining decideLive decideNeighbors decide.realizes decidePC take
    have swapLive := decideLive.body swap
    have updated := swap_end_at regions swapState heap k _ swap.pc swapLive.base swapLive.index positive (by omega)
      swap.realizes space ports
    have updateLive := UpdateResult.live_index swapLive updated
    have finished := Jump.pass.update_at regions _ heap pass _ updated.pc updateLive.base updateLive.used updated.realizes space ports
    have finalLive := UpdateResult.live_pass updateLive finished
    have execution := ((prefixRun.trans swap.execution).trans updated.execution).trans finished.execution
    refine ⟨_,_,_,⟨execution,finished.pc,?_,?_,
      ((prefixFrame.trans (Retained.body swap)).trans (updated.retained (Or.inl rfl))).trans (finished.retained (Or.inr rfl)),?_,?_⟩⟩
    · simpa only [nextHeap,if_pos take] using finished.realizes
    · simpa only [nextIndex,if_pos take] using finalLive
    · have tailBound : (if k=1 then 4 else 6)≤6 := by split <;> omega
      simp only [decisionSteps,swapBit,if_pos take,Nat.mul_one]
      omega
    · have tailBound : (if k=1 then 4 else 6)≤6 := by split <;> omega
      simp only [decisionCycles,swapBit,if_pos take,Nat.mul_one]
      omega
  · have decidePC : (decisionState phaseState).pc=pcAt 2077 := by simpa only [if_neg take] using decide.pc
    have updated := Jump.advance.update_at regions _ heap k _ decidePC decideLive.base decideLive.index decide.realizes space ports
    have updateLive := UpdateResult.live_index decideLive updated
    have finished := Jump.pass.update_at regions _ heap pass _ updated.pc updateLive.base updateLive.used updated.realizes space ports
    have finalLive := UpdateResult.live_pass updateLive finished
    have execution := (prefixRun.trans updated.execution).trans finished.execution
    refine ⟨_,_,_,⟨execution,finished.pc,?_,?_,
      (prefixFrame.trans (updated.retained (Or.inl rfl))).trans (finished.retained (Or.inr rfl)),?_,?_⟩⟩
    · simpa only [nextHeap,if_neg take] using finished.realizes
    · simpa only [nextIndex,if_neg take] using finalLive
    · simp only [decisionSteps,swapBit,if_neg take,Nat.mul_zero]
      omega
    · simp only [decisionCycles,swapBit,if_neg take,Nat.mul_zero]
      omega

theorem next_bounds (values : Heap) (n k : Nat) (positive : 1≤k) (active : k<n) :
    1≤nextIndex values n k ∧ nextIndex values n k≤n := by
  unfold nextIndex
  split <;> omega

theorem model_succ (values : Heap) (n k fuel : Nat) (active : k<n) :
    CellController64.run values n k (fuel+1)=CellController64.run (nextHeap values n k) n (nextIndex values n k) fuel := by
  rw [CellController64.run,if_pos active]
  dsimp only
  unfold nextHeap nextIndex measured negative
  split_ifs <;> rfl

end HermiteSVP.Lll.CellOuter64
