import Submission.Controller64SwapFields
import Submission.NativeSwapEntries

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.Controller64
open Hex Hex.Internal Hex.Internal.LLLState Initializer64

theorem NativeView.swappedHeap_view {n : Nat} (heap : Heap) (state : LLLState n n)
    (view : NativeView heap state) (k : Fin n) (positive : 0<k.val) :
    NativeView (swappedHeap heap k.val) (state.swapStep k.val) := by
  let prev : Fin n := ⟨k.val-1,by omega⟩
  have previousBefore : prev.val<k.val := by dsimp [prev];omega
  have prevVal : prev.val=k.val-1 := rfl
  have pivot := view.coefficient k prev previousBefore
  have dPrev := view.determinant ⟨k.val-1,by omega⟩
  have dAt := view.determinant ⟨k.val,by omega⟩
  have dNext := view.determinant ⟨k.val+1,by omega⟩
  constructor
  · intro i l
    rw [native_swapped_basis state k i l positive]
    simp only [swappedHeap]
    by_cases first : i.val=k.val-1
    · rw [ite_eq_left first,ite_eq_left first]
      exact view.basis k l
    · rw [ite_eq_right first,ite_eq_right first]
      by_cases second : i.val=k.val
      · rw [ite_eq_left second,ite_eq_left second]
        exact view.basis prev l
      · rw [ite_eq_right second,ite_eq_right second]
        exact view.basis i l
  · intro i j lower
    rw [NativeSwapEntries.coefficient_eq state k positive i j lower]
    simp only [swappedHeap,NativeSwapEntries.coefficient]
    by_cases first : i.val=k.val-1 ∧ j.val<k.val-1
    · rw [ite_eq_left first,ite_eq_left first]
      exact view.coefficient k j (by omega)
    · rw [ite_eq_right first,ite_eq_right first]
      by_cases second : i.val=k.val ∧ j.val<k.val-1
      · rw [ite_eq_left second,ite_eq_left second]
        exact view.coefficient prev j (by change j.val<k.val-1;omega)
      · rw [ite_eq_right second,ite_eq_right second]
        by_cases third : k.val< i.val ∧ j.val=k.val-1
        · rw [ite_eq_left third,ite_eq_left third]
          have left := view.coefficient i k third.1
          have right := view.coefficient i prev (by change k.val-1< i.val;omega)
          rw [dPrev,dAt,show heap (.nu k.val (k.val-1))=(state.ν.getRow k).get prev from pivot,left,
            show heap (.nu i.val (k.val-1))=(state.ν.getRow i).get prev from right]
          exact Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)
        · rw [ite_eq_right third,ite_eq_right third]
          by_cases fourth : k.val< i.val ∧ j.val=k.val
          · rw [ite_eq_left fourth,ite_eq_left fourth]
            have left := view.coefficient i k fourth.1
            have right := view.coefficient i prev (by change k.val-1< i.val;omega)
            rw [dNext,dAt,show heap (.nu k.val (k.val-1))=(state.ν.getRow k).get prev from pivot,left,
              show heap (.nu i.val (k.val-1))=(state.ν.getRow i).get prev from right]
            exact Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)
          · rw [ite_eq_right fourth,ite_eq_right fourth]
            exact view.coefficient i j lower
  · intro i
    rw [native_swapped_determinant state k positive i]
    simp only [swappedHeap]
    by_cases same : i.val=k.val
    · rw [ite_eq_left same,ite_eq_left same]
      unfold newDet
      rw [dPrev,dAt,dNext,show heap (.nu k.val (k.val-1))=(state.ν.getRow k).get prev from pivot,
        Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),mul_comm (state.d.get ⟨k.val-1,by omega⟩ : Int)]
    · rw [ite_eq_right same,ite_eq_right same]
      exact view.determinant i

end HermiteSVP.Lll.Controller64
