import Submission.CellOuter64Iteration

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64.Loops

structure LoopResult (regions : Option MemoryRegions) (heap n k pass swaps fuel phaseCap swapCap : Nat)
    (P : Heap → Nat → Nat → Nat → Prop) (values : Heap) (s t : State) (steps cycles used switched : Nat) : Prop where
  execution : Cps CellImage64.image regions s t steps cycles
  pc : t.pc=pcAt (if (CellController64.run values n k fuel).2<n then 3022 else 2989)
  realizes : Realizes t heap (CellController64.run values n k fuel).1
  live : Live t heap n (CellController64.run values n k fuel).2 (pass+used)
  invariant : P (CellController64.run values n k fuel).1 (CellController64.run values n k fuel).2 (pass+used) (swaps+switched)
  retained : Retained s t heap
  used_bound : used≤fuel
  switched_bound : switched≤used
  exhausted : (CellController64.run values n k fuel).2<n → used=fuel
  step_bound : steps≤used*(phaseCap+44)+switched*swapCap+7
  cycle_bound : cycles≤used*(phaseCap+44)+switched*swapCap+7

theorem loop_at {regions : Option MemoryRegions} {heap n phaseCap swapCap : Nat}
    {P : Heap → Nat → Nat → Nat → Prop} (callbacks : Callbacks regions heap n phaseCap swapCap P)
    (fuel : Nat) (values : Heap) (k pass swaps : Nat) (s : State) (invariant : P values k pass swaps)
    (positive : 1≤k) (indexBound : k≤n) (cutoff : n≤1024) (remaining : pass+fuel=80514847742)
    (live : Live s heap n k pass) (realizes : Realizes s heap values) (pc : s.pc=pcAt 998)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access CellImage64.image regions heap) :
    ∃t steps cycles used switched,LoopResult regions heap n k pass swaps fuel phaseCap swapCap P values s t steps cycles used switched := by
  induction fuel generalizing values k pass swaps s with
  | zero =>
    have passFull : pass=80514847742 := by omega
    by_cases active : k<n
    · subst pass
      have result := exhausted_at regions s heap n k values pc live cutoff active realizes ports
      refine ⟨_,7,7,0,0,⟨result.execution,?_,result.realizes,?_,?_,Retained.body result,by omega,by omega,by simp,by simp,by simp⟩⟩
      · change (Check.fuel.state (Check.dimension.state s)).pc=pcAt (if k<n then 3022 else 2989)
        rw [if_pos active]
        exact result.pc
      · simpa only [CellController64.run,Nat.add_zero] using live.body result
      · simpa only [CellController64.run,Nat.add_zero] using invariant
    · have result := done_at regions s heap n k pass values pc live cutoff indexBound active realizes ports
      refine ⟨_,4,4,0,0,⟨result.execution,?_,result.realizes,?_,?_,Retained.body result,by omega,by omega,by simp,by simp,by simp⟩⟩
      · change (Check.dimension.state s).pc=pcAt (if k<n then 3022 else 2989)
        rw [if_neg active]
        exact result.pc
      · simpa only [CellController64.run,Nat.add_zero] using live.body result
      · simpa only [CellController64.run,Nat.add_zero] using invariant
  | succ fuel ih =>
    by_cases active : k<n
    · have available : pass<80514847742 := by omega
      obtain ⟨next,firstSteps,firstCycles,first⟩ := iteration_at callbacks values k pass swaps s invariant positive active cutoff available live realizes pc space ports
      have nextBound := next_bounds values n k positive active
      obtain ⟨finish,lastSteps,lastCycles,used,switched,last⟩ := ih (nextHeap values n k) (nextIndex values n k)
        (pass+1) (swaps+swapBit values n k) next (callbacks.progress values k pass swaps invariant positive active available)
        nextBound.1 nextBound.2 (by omega) first.live first.realizes first.pc
      have model := model_succ values n k fuel active
      have oneSwap : swapBit values n k≤1 := by unfold swapBit;split <;> omega
      refine ⟨finish,firstSteps+lastSteps,firstCycles+lastCycles,1+used,swapBit values n k+switched,
        ⟨first.execution.trans last.execution,?_,?_,?_,?_,first.retained.trans last.retained,
          by have := last.used_bound;omega,by have := last.switched_bound;omega,?_,?_,?_⟩⟩
      · rw [model];exact last.pc
      · rw [model];exact last.realizes
      · rw [model]
        simpa only [Nat.add_assoc] using last.live
      · rw [model]
        simpa only [Nat.add_assoc] using last.invariant
      · intro incomplete
        rw [model] at incomplete
        have all := last.exhausted incomplete
        omega
      · have sum := Nat.add_le_add first.step_bound last.step_bound
        have equal : phaseCap+swapCap*swapBit values n k+44+(used*(phaseCap+44)+switched*swapCap+7)=
            (1+used)*(phaseCap+44)+(swapBit values n k+switched)*swapCap+7 := by ring
        exact sum.trans_eq equal
      · have sum := Nat.add_le_add first.cycle_bound last.cycle_bound
        have equal : phaseCap+swapCap*swapBit values n k+44+(used*(phaseCap+44)+switched*swapCap+7)=
            (1+used)*(phaseCap+44)+(swapBit values n k+switched)*swapCap+7 := by ring
        exact sum.trans_eq equal
    · have result := done_at regions s heap n k pass values pc live cutoff indexBound active realizes ports
      have model : CellController64.run values n k (fuel+1)=(values,k) := by rw [CellController64.run,if_neg active]
      refine ⟨_,4,4,0,0,⟨result.execution,?_,?_,?_,?_,Retained.body result,by omega,by omega,?_,by simp,by simp⟩⟩
      · simpa only [model,if_neg active] using result.pc
      · simpa only [model] using result.realizes
      · simpa only [model,Nat.add_zero] using live.body result
      · simpa only [model,Nat.add_zero] using invariant
      · simpa only [model] using fun impossible => False.elim (active impossible)


theorem LoopResult.finished {regions : Option MemoryRegions} {heap n k pass swaps fuel phaseCap swapCap : Nat}
    {P : Heap → Nat → Nat → Nat → Prop} {values : Heap} {s t : State} {steps cycles used switched : Nat}
    (result : LoopResult regions heap n k pass swaps fuel phaseCap swapCap P values s t steps cycles used switched)
    (remaining : pass+fuel=80514847742) (bound : pass+used<80514847742) : ¬(CellController64.run values n k fuel).2<n := by
  intro incomplete
  have all := result.exhausted incomplete
  omega

theorem LoopResult.output_pc {regions : Option MemoryRegions} {heap n k pass swaps fuel phaseCap swapCap : Nat}
    {P : Heap → Nat → Nat → Nat → Prop} {values : Heap} {s t : State} {steps cycles used switched : Nat}
    (result : LoopResult regions heap n k pass swaps fuel phaseCap swapCap P values s t steps cycles used switched)
    (remaining : pass+fuel=80514847742) (bound : pass+used<80514847742) : t.pc=pcAt 2989 := by
  rw [result.pc,if_neg (result.finished remaining bound)]

theorem model_bounds (fuel : Nat) (values : Heap) (n k : Nat) (positive : 1≤k) (inside : k≤n) :
    1≤(CellController64.run values n k fuel).2 ∧ (CellController64.run values n k fuel).2≤n := by
  induction fuel generalizing values k with
  | zero => exact ⟨positive,inside⟩
  | succ fuel ih =>
    by_cases active : k<n
    · rw [model_succ values n k fuel active]
      have bound := next_bounds values n k positive active
      exact ih _ _ bound.1 bound.2
    · rw [CellController64.run,if_neg active]
      exact ⟨positive,inside⟩

end HermiteSVP.Lll.CellOuter64
