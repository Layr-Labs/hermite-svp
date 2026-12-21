import Submission.Controller64Swap
import Submission.IterationBounds

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.Controller64
open Hex Hex.Internal Hex.Internal.LLLState Initializer64 LLLBounds

/-- The mathematical controller uses the proved column and swap equations.
The returned index exposes whether the supplied pass budget reached completion. -/
def run (heap : Heap) (n k : Nat) : Nat → Heap × Nat
  | 0 => (heap,k)
  | fuel+1 =>
    if k<n then
      let reduced := reducedRow heap n k
      if lovaszGuard reduced k (999/1000) then run reduced n (k+1) fuel
      else run (swappedHeap reduced k) n (max (k-1) 1) fuel
    else (heap,k)

local instance lovaszDecidable {n : Nat} (state : LLLState n n) (k : Fin n) (positive : 0<k.val) :
    Decidable (LLLBounds.Lovasz state k positive) := by
  unfold LLLBounds.Lovasz
  infer_instance

theorem NativeView.lovasz_classical {n : Nat} (heap : Heap) (state : LLLState n n)
    (view : NativeView heap state) (k : Fin n) (positive : 0<k.val) :
    lovaszGuard heap k.val (999/1000)=decide (LLLBounds.Lovasz state k positive) := by
  rw [view.lovasz heap state k positive]
  congr 1
  norm_num [LLLBounds.Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,GramSchmidt.prevRow]

/-- Every actual heap-controller pass is the corresponding pinned native pass;
unconsumed fuel is possible only after reaching the final row index. -/
theorem run_spec {n : Nat} {basis : Hex.Matrix Int n n} (fuel : Nat)
    (heap : Heap) (state : LLLState n n) (k : Nat) (positive : 1≤k) (inside : k≤n)
    (view : NativeView heap state) (passes swaps : Nat)
    (counted : CountedReachable basis passes swaps k state) :
    ∃ (finalPasses finalSwaps : Nat) (result : LLLState n n),
      CountedReachable basis finalPasses finalSwaps (run heap n k fuel).2 result ∧
      NativeView (run heap n k fuel).1 result ∧
      lllLoop state k (999/1000) (by norm_num) (by norm_num) positive inside fuel=result.b ∧
      finalPasses≤passes+fuel ∧ ((run heap n k fuel).2<n → finalPasses=passes+fuel) := by
  induction fuel generalizing heap state k passes swaps with
  | zero => exact ⟨passes,swaps,state,counted,view,rfl,by omega,by intro _;omega⟩
  | succ fuel ih =>
    by_cases done : k=n
    · rw [run,ite_eq_right (by omega),lllLoop,dite_eq_left done]
      exact ⟨passes,swaps,state,counted,view,rfl,by omega,by intro impossible;omega⟩
    · have current : k<n := by omega
      let kFin : Fin n := ⟨k,current⟩
      have kPositive : 0<kFin.val := positive
      have reducedView := view.reducedRow_view heap state k
      have guard := reducedView.lovasz_classical (reducedRow heap n k) (state.sizeReduce k) kFin kPositive
      rw [run,ite_eq_left current]
      dsimp only
      change ∃ finalPasses finalSwaps result,
        CountedReachable basis finalPasses finalSwaps
          (if lovaszGuard (reducedRow heap n k) k (999/1000) then run (reducedRow heap n k) n (k+1) fuel
           else run (swappedHeap (reducedRow heap n k) k) n (max (k-1) 1) fuel).2 result ∧ _
      rw [guard]
      by_cases check : LLLBounds.Lovasz (state.sizeReduce k) kFin kPositive
      · simp only [check,decide_true,ite_true]
        obtain ⟨fp,fs,result,trace,nextView,native,bound,finish⟩ :=
          ih (reducedRow heap n k) (state.sizeReduce k) (k+1) (by omega) (by omega)
            reducedView (passes+1) swaps (CountedReachable.advance kFin kPositive counted check)
        refine ⟨fp,fs,result,trace,nextView,?_,by omega,by intro incomplete;have := finish incomplete;omega⟩
        rw [lllLoop,dite_eq_right done]
        dsimp only
        split_ifs with actual
        · exact native
        · exfalso
          apply actual
          norm_num
          simpa [LLLBounds.Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,GramSchmidt.prevRow,kFin] using check
      · simp only [check,decide_false,ite_false]
        obtain ⟨fp,fs,result,trace,nextView,native,bound,finish⟩ :=
          ih (swappedHeap (reducedRow heap n k) k) ((state.sizeReduce k).swapStep k) (max (k-1) 1)
            (by omega) (by omega) (reducedView.swappedHeap_view _ _ kFin kPositive)
            (passes+1) (swaps+1) (CountedReachable.swap kFin kPositive counted check)
        refine ⟨fp,fs,result,trace,nextView,?_,by omega,by intro incomplete;have := finish incomplete;omega⟩
        rw [lllLoop,dite_eq_right done]
        dsimp only
        split_ifs with actual
        · exfalso
          apply check
          norm_num at actual
          simpa [LLLBounds.Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,GramSchmidt.prevRow,kFin] using actual
        · exact native

end HermiteSVP.Lll.Controller64
