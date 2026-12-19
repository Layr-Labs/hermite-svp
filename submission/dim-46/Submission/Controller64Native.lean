import Submission.Controller64
import Submission.ControllerNative

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.Controller64
open Hex Hex.Internal Hex.Internal.LLLState Initializer64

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
      rw [ControllerPlan.native_reduced_basis state j k i l before take]
      by_cases same : i=k
      · subst i
        simp only [reducedHeap,quot,ite_true,l.isLt,and_self]
        rw [view.basis k l,view.basis j l]
      · have apart : i.val≠k.val := by intro h;exact same (Fin.ext h)
        simp only [reducedHeap,apart,false_and,ite_false,same]
        exact view.basis i l
    · intro i l lower
      rw [ControllerPlan.native_reduced_coefficient state j k i l before take]
      by_cases same : i=k
      · subst i
        simp only [reducedHeap,quot,ite_true]
        by_cases earlier : l.val < j.val
        · rw [ite_eq_left earlier,ite_eq_left earlier,view.coefficient k l lower,view.coefficient j l earlier]
        · rw [ite_eq_right earlier,ite_eq_right earlier]
          by_cases pivot : l=j
          · subst l
            simp only [ite_true]
            rw [view.coefficient k j before,view.determinant ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩]
          · have apart : l.val≠j.val := by intro h;exact pivot (Fin.ext h)
            rw [ite_eq_right apart,ite_eq_right pivot]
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
      rw [dite_eq_right take]
    simpa only [reducedColumn,guardFalse,Bool.false_eq_true,ite_false,unchanged] using view


theorem NativeView.reducedColumns_view {n : Nat} (heap : Heap) (state : LLLState n n)
    (view : NativeView heap state) (k : Fin n) (count : Nat) (inside : count≤k.val) :
    NativeView (reducedColumns heap n k.val count)
      (Fin.foldr count (fun j current => current.sizeReduceColumn
        ⟨j.val,by omega⟩ k (by change j.val<k.val;omega)) state) := by
  induction count generalizing heap state with
  | zero => exact view
  | succ count ih =>
    rw [reducedColumns_succ,Fin.foldr_succ_last]
    exact ih _ _ (view.reducedColumn_view heap state ⟨count,by omega⟩ k (by change count<k.val;omega)) (by omega)

theorem NativeView.reducedRow_view {n : Nat} (heap : Heap) (state : LLLState n n)
    (view : NativeView heap state) (k : Nat) :
    NativeView (reducedRow heap n k) (state.sizeReduce k) := by
  by_cases inside : k<n
  · rw [reducedRow,ite_eq_left inside,sizeReduce,dite_eq_left inside]
    exact view.reducedColumns_view heap state ⟨k,inside⟩ k (Nat.le_refl k)
  · unfold reducedRow sizeReduce
    rw [ite_eq_right inside,dite_eq_right inside]
    exact view

theorem NativeView.lovasz {n : Nat} (heap : Heap) (state : LLLState n n)
    (view : NativeView heap state) (k : Fin n) (positive : 0<k.val) (delta : Rat) :
    lovaszGuard heap k.val delta =
      decide ((delta.den : Int)*((state.d.get ⟨k.val+1,by omega⟩ : Int)*
        (state.d.get ⟨k.val-1,by omega⟩ : Int)+
        ((state.ν.getRow k).get ⟨k.val-1,by omega⟩)^2) ≥
        delta.num*(state.d.get ⟨k.val,by omega⟩ : Int)^2) := by
  unfold lovaszGuard
  rw [view.determinant ⟨k.val+1,by omega⟩,view.determinant ⟨k.val-1,by omega⟩,
    view.determinant ⟨k.val,by omega⟩,view.coefficient k ⟨k.val-1,by omega⟩ (by change k.val-1<k.val;omega)]

theorem NativeView.initial {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (stored : Initializer64.StoresBasis heap basis) :
    NativeView (Initializer64.executeCalls (Initializer64.plan n) heap) (Core.initial basis) := by
  have represented := Initializer64.plan_initial heap basis stored
  exact ⟨represented.basisStored,fun i j _ => represented.coefficients i j,represented.determinants⟩

end HermiteSVP.Lll.Controller64
