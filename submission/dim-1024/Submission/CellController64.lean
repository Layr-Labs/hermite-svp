import Submission.CellPersistent64
import Submission.Controller64Loop

/-! Finite-fuel correspondence of the physical integer-cell controller with
the pinned native LLL loop. Actual RV instruction execution is connected separately. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellController64
open Hex Hex.Internal Hex.Internal.LLLState CellHeap64 CellPlan64 CellStaging64 LLLBounds

def run (heap : Heap) (n k : Nat) : Nat → Heap × Nat
  | 0 => (heap,k)
  | fuel+1 =>
    if k<n then
      let reduced := CellReductionRow64.phase heap n k
      let measured := CellLovasz64.state reduced k
      if measured (CellReduction64.wide 3)<0 then
        run (CellSwap64.state measured n k) n (max (k-1) 1) fuel
      else run measured n (k+1) fuel
    else (heap,k)

local instance lovaszDecidable {n : Nat} (state : LLLState n n) (k : Fin n) (positive : 0<k.val) :
    Decidable (LLLBounds.Lovasz state k positive) := by
  unfold LLLBounds.Lovasz
  infer_instance

theorem run_spec {n : Nat} {basis : Hex.Matrix Int n n} (fuel : Nat)
    (heap : Heap) (state : LLLState n n) (k : Nat) (positive : 1≤k) (inside : k≤n) (small : n≤1024)
    (view : Controller64.NativeView (project heap) state) (three : heap CellLovasz64.constantThree=3)
    (passes swaps : Nat) (counted : CountedReachable basis passes swaps k state) :
    ∃ (finalPasses finalSwaps : Nat) (result : LLLState n n),
      CountedReachable basis finalPasses finalSwaps (run heap n k fuel).2 result ∧
      Controller64.NativeView (project (run heap n k fuel).1) result ∧
      (run heap n k fuel).1 CellLovasz64.constantThree=3 ∧
      lllLoop state k (3/4) (by norm_num) (by norm_num) positive inside fuel=result.b ∧
      finalPasses≤passes+fuel ∧ ((run heap n k fuel).2<n → finalPasses=passes+fuel) := by
  induction fuel generalizing heap state k passes swaps with
  | zero => exact ⟨passes,swaps,state,counted,view,three,rfl,by omega,by intro _;omega⟩
  | succ fuel ih =>
    by_cases done : k=n
    · rw [run,ite_eq_right (by omega),lllLoop,dite_eq_left done]
      exact ⟨passes,swaps,state,counted,view,three,rfl,by omega,by intro impossible;omega⟩
    · have current : k<n := by omega
      let kFin : Fin n := ⟨k,current⟩
      have kPositive : 0<kFin.val := positive
      let reduced := CellReductionRow64.phase heap n k
      let measured := CellLovasz64.state reduced k
      have reducedView : Controller64.NativeView (project reduced) (state.sizeReduce k) :=
        CellReductionRow64.phase_native heap state kFin small view
      have measuredView : Controller64.NativeView (project measured) (state.sizeReduce k) :=
        CellLovasz64.native_view reduced k _ reducedView
      have reducedThree : reduced CellLovasz64.constantThree=3 :=
        (CellPersistent64.phase_constant heap n k).trans three
      have measuredThree : measured CellLovasz64.constantThree=3 :=
        (CellPersistent64.lovasz_constant reduced k).trans reducedThree
      have classical := reducedView.lovasz_classical _ _ kFin kPositive
      have negative : measured (CellReduction64.wide 3)<0 ↔ ¬LLLBounds.Lovasz (state.sizeReduce k) kFin kPositive := by
        have iff := CellLovasz64.negative_iff_swap reduced k reducedThree
        rw [classical] at iff
        constructor
        · intro take
          exact decide_eq_false_iff_not.mp (iff.mp take)
        · intro fails
          exact iff.mpr (decide_eq_false_iff_not.mpr fails)
      by_cases check : LLLBounds.Lovasz (state.sizeReduce k) kFin kPositive
      · have noSwap : ¬measured (CellReduction64.wide 3)<0 := fun take => negative.mp take check
        have route : run heap n k (fuel+1)=run measured n (k+1) fuel := by
          rw [run,ite_eq_left current]
          change (if measured (CellReduction64.wide 3)<0 then run (CellSwap64.state measured n k) n (max (k-1) 1) fuel
            else run measured n (k+1) fuel)=_
          exact ite_eq_right noSwap
        rw [route]
        obtain ⟨fp,fs,result,trace,nextView,nextThree,native,bound,finish⟩ :=
          ih measured (state.sizeReduce k) (k+1) (by omega) (by omega) measuredView measuredThree
            (passes+1) swaps (CountedReachable.advance kFin kPositive counted check)
        refine ⟨fp,fs,result,trace,nextView,nextThree,?_,by omega,by intro incomplete;have := finish incomplete;omega⟩
        rw [lllLoop,dite_eq_right done]
        dsimp only
        split_ifs with actual
        · exact native
        · exfalso
          apply actual
          norm_num
          simpa [LLLBounds.Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,GramSchmidt.prevRow,kFin] using check
      · have swap : measured (CellReduction64.wide 3)<0 := negative.mpr check
        have route : run heap n k (fuel+1)=run (CellSwap64.state measured n k) n (max (k-1) 1) fuel := by
          rw [run,ite_eq_left current]
          change (if measured (CellReduction64.wide 3)<0 then run (CellSwap64.state measured n k) n (max (k-1) 1) fuel
            else run measured n (k+1) fuel)=_
          exact ite_eq_left swap
        rw [route]
        have swappedView := CellSwap64.native measured (state.sizeReduce k) kFin kPositive small measuredView
        have swappedThree := (CellPersistent64.swap_constant measured n k).trans measuredThree
        obtain ⟨fp,fs,result,trace,nextView,nextThree,native,bound,finish⟩ :=
          ih (CellSwap64.state measured n k) ((state.sizeReduce k).swapStep k) (max (k-1) 1)
            (by omega) (by omega) swappedView swappedThree (passes+1) (swaps+1)
            (CountedReachable.swap kFin kPositive counted check)
        refine ⟨fp,fs,result,trace,nextView,nextThree,?_,by omega,by intro incomplete;have := finish incomplete;omega⟩
        rw [lllLoop,dite_eq_right done]
        dsimp only
        split_ifs with actual
        · exfalso
          apply check
          norm_num at actual
          simpa [LLLBounds.Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,GramSchmidt.prevRow,kFin] using actual
        · exact native

end HermiteSVP.Lll.CellController64
