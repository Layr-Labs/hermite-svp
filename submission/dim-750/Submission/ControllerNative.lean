import Submission.ControllerForms
import Submission.Vendor.HexLLLTheory.ReductionInvariant

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.ControllerPlan
open Hex Hex.Internal Hex.Internal.LLLState

/-- Exactly the persistent fields read by LLL: active rows, lower coefficients,
and leading Gram determinants. Temporary cells are intentionally unrestricted. -/
structure NativeView {n : Nat} (heap : Heap) (state : LLLState n n) : Prop where
  basis : ∀ i j : Fin n, heap (.basis i.val j.val)=(state.b.getRow i).get j
  coefficient : ∀ i j : Fin n, j.val < i.val →
    heap (.nu i.val j.val)=(state.ν.getRow i).get j
  determinant : ∀ i : Fin (n+1), heap (.determinant i.val)=(state.d.get i : Int)

theorem NativeView.guard {n : Nat} (heap : Heap) (state : LLLState n n)
    (view : NativeView heap state) (j k : Fin n) (before : j.val < k.val) :
    reduceGuard heap k.val j.val =
      decide (2*Int.natAbs ((state.ν.getRow k).get j) >
        state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩) := by
  unfold reduceGuard
  rw [view.coefficient k j before,
    view.determinant ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩]
  congr 1
  rw [← two_mul,abs_mul]
  norm_num only [Int.abs_natCast,show |(2 : Int)|=2 by decide]
  rw [← Int.natCast_natAbs]
  norm_cast

theorem NativeView.quotient_eq {n : Nat} (heap : Heap) (state : LLLState n n)
    (view : NativeView heap state) (j k : Fin n) (before : j.val < k.val) :
    quotient heap k.val j.val = nearestQuotient ((state.ν.getRow k).get j)
      (state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩) := by
  unfold quotient nearestQuotient
  rw [view.coefficient k j before,
    view.determinant ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩]
  simp only [two_mul]
  rfl

theorem native_reduced_basis {n : Nat} (state : LLLState n n) (j k i l : Fin n)
    (before : j.val < k.val)
    (take : 2*Int.natAbs ((state.ν.getRow k).get j) >
      state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩) :
    ((state.sizeReduceColumn j k before).b.getRow i).get l =
      if i=k then (state.b.getRow k).get l -
        nearestQuotient ((state.ν.getRow k).get j)
          (state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩)*(state.b.getRow j).get l
      else (state.b.getRow i).get l := by
  rw [sizeReduceColumn_b_reduce state j k before take]
  change (Matrix.rowAdd state.b j k (-nearestQuotient ((state.ν.getRow k).get j)
    (state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩)))[i][l]=_
  rw [Matrix.getElem_rowAdd]
  simp only [neg_mul,sub_eq_add_neg]
  rfl

theorem native_reduced_coefficient {n : Nat} (state : LLLState n n) (j k i l : Fin n)
    (before : j.val < k.val)
    (take : 2*Int.natAbs ((state.ν.getRow k).get j) >
      state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩) :
    ((state.sizeReduceColumn j k before).ν.getRow i).get l =
      let r := nearestQuotient ((state.ν.getRow k).get j)
        (state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩)
      if i=k then
        if l.val < j.val then (state.ν.getRow k).get l-r*(state.ν.getRow j).get l
        else if l=j then (state.ν.getRow k).get l-r*(state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ : Int)
        else (state.ν.getRow k).get l
      else (state.ν.getRow i).get l := by
  dsimp only
  by_cases same : i=k
  · subst i
    rw [if_pos rfl,sizeReduceColumn_ν_get_k state j k before take _ rfl]
    by_cases pivot : l=j
    · subst l
      rw [if_neg (Nat.lt_irrefl _),if_pos rfl]
      exact Vector.getElem_set_self j.isLt
    · have apart : j.val≠l.val := by intro h; exact pivot (Fin.ext h.symm)
      rw [show ∀ (xs : Vector Int n) (x : Int),
          (xs.set j.val x j.isLt).get l=xs.get l from
          fun xs x => Vector.getElem_set_ne j.isLt l.isLt apart]
      rw [foldl_finRange_set_outerSubMul_get_eq j.val (Nat.le_of_lt j.isLt)
        (state.ν.getRow k) (state.ν.getRow k) (state.ν.getRow j) _ l]
      rw [if_neg pivot]
  · rw [if_neg same,sizeReduceColumn_ν_get_ne state j k before take i same]

theorem NativeView.transfer {n : Nat} (heap other : Heap) (state : LLLState n n)
    (view : NativeView heap state)
    (same : ∀ cell, Relevant n cell → other cell=heap cell) : NativeView other state := by
  constructor
  · intro i j
    rw [same (.basis i.val j.val) ⟨i.isLt,j.isLt⟩]
    exact view.basis i j
  · intro i j hji
    rw [same (.nu i.val j.val) ⟨i.isLt,hji⟩]
    exact view.coefficient i j hji
  · intro i
    rw [same (.determinant i.val) (by change i.val ≤ n;omega)]
    exact view.determinant i

theorem NativeView.reducedColumn_view {n : Nat} (heap : Heap) (state : LLLState n n)
    (view : NativeView heap state) (j k : Fin n) (before : j.val < k.val) :
    NativeView (reducedColumn heap n k.val j.val) (state.sizeReduceColumn j k before) := by
  have guard := view.guard heap state j k before
  have quot := view.quotient_eq heap state j k before
  by_cases take : 2*Int.natAbs ((state.ν.getRow k).get j) >
      state.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
  · have guardTrue : reduceGuard heap k.val j.val=true := by rw [guard];simp [take]
    simp only [reducedColumn,guardTrue,ite_true]
    constructor
    · intro i l
      rw [native_reduced_basis state j k i l before take]
      by_cases same : i=k
      · subst i
        simp only [reducedHeap,quot,ite_true,l.isLt,and_self]
        rw [view.basis k l,view.basis j l]
      · have apart : i.val≠k.val := by intro h;exact same (Fin.ext h)
        simp only [reducedHeap,apart,false_and,ite_false,same]
        exact view.basis i l
    · intro i l lower
      rw [native_reduced_coefficient state j k i l before take]
      by_cases same : i=k
      · subst i
        simp only [reducedHeap,quot,ite_true]
        by_cases earlier : l.val < j.val
        · rw [if_pos earlier,if_pos earlier,view.coefficient k l lower,view.coefficient j l earlier]
        · rw [if_neg earlier,if_neg earlier]
          by_cases pivot : l=j
          · subst l
            simp only [ite_true]
            rw [view.coefficient k j before,view.determinant ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩]
          · have apart : l.val≠j.val := by intro h;exact pivot (Fin.ext h)
            rw [if_neg apart,if_neg pivot]
            exact view.coefficient k l lower
      · have apart : i.val≠k.val := by intro h;exact same (Fin.ext h)
        simp only [reducedHeap,apart,same,ite_false]
        exact view.coefficient i l lower
    · intro i
      simp only [reducedHeap,sizeReduceColumn_d_eq]
      exact view.determinant i
  · have guardFalse : reduceGuard heap k.val j.val=false := by rw [guard];simp [take]
    have unchanged : state.sizeReduceColumn j k before=state := by
      unfold sizeReduceColumn
      rw [dif_neg take]
    simpa only [reducedColumn,guardFalse,Bool.false_eq_true,ite_false,unchanged] using view

end HermiteSVP.Lll.ControllerPlan

#print axioms HermiteSVP.Lll.ControllerPlan.NativeView.reducedColumn_view
