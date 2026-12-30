import Submission.Controller64Native

set_option autoImplicit false
namespace HermiteSVP.Lll.Controller64
open Hex Hex.Internal Hex.Internal.LLLState Initializer64

/-- The row swap projection has no invariant or dimension cutoff premise. -/
theorem native_swapped_basis {n : Nat} (state : LLLState n n) (k i l : Fin n)
    (positive : 0<k.val) :
    ((state.swapStep k.val).b.getRow i).get l =
      if i.val=k.val-1 then (state.b.getRow k).get l
      else if i.val=k.val then (state.b.getRow ⟨k.val-1,by omega⟩).get l
      else (state.b.getRow i).get l := by
  have projection : (state.swapStep k.val).b=GramSchmidt.Int.adjacentSwap state.b k positive := by
    unfold swapStep
    rw [dite_eq_left k.isLt,dite_eq_left positive]
  rw [projection]
  change (state.b.rowSwap (GramSchmidt.prevRow k positive) k)[i][l]=_
  rw [Matrix.getElem_rowSwap]
  by_cases first : i.val=k.val-1
  · have index : i=GramSchmidt.prevRow k positive := Fin.ext first
    have apart : i≠k := by intro same;have val:=congrArg Fin.val same;omega
    rw [ite_eq_right apart,ite_eq_left index,ite_eq_left first]
    rfl
  · by_cases second : i.val=k.val
    · have index : i=k := Fin.ext second
      subst i
      simp only [ite_true,first,ite_false]
      rfl
    · have apart : i≠k := by intro same;exact second (congrArg Fin.val same)
      have apartPrev : i≠GramSchmidt.prevRow k positive := by intro same;exact first (congrArg Fin.val same)
      simp only [first,second,apart,apartPrev,ite_false]
      rfl

/-- Natural determinant storage agrees with its nonnegative integer quotient. -/
theorem native_swapped_determinant {n : Nat} (state : LLLState n n) (k : Fin n)
    (positive : 0<k.val) (i : Fin (n+1)) :
    ((state.swapStep k.val).d.get i : Int)=
      if i.val=k.val then
        ((state.d.get ⟨k.val+1,by omega⟩ : Int)*(state.d.get ⟨k.val-1,by omega⟩ : Int)+
          ((state.ν.getRow k).get ⟨k.val-1,by omega⟩)^2)/(state.d.get ⟨k.val,by omega⟩ : Int)
      else (state.d.get i : Int) := by
  unfold swapStep
  rw [dite_eq_left k.isLt,dite_eq_left positive]
  let q : Int :=
    ((state.d.get ⟨k.val+1,by omega⟩ : Int)*(state.d.get ⟨k.val-1,by omega⟩ : Int)+
      ((state.ν.getRow k).get ⟨k.val-1,by omega⟩)^2)/(state.d.get ⟨k.val,by omega⟩ : Int)
  change ((state.d.set k.val q.toNat (by omega))[i.val] : Int)=
    if i.val=k.val then q else (state.d.get i : Int)
  rw [Vector.getElem_set]
  by_cases same : i.val=k.val
  · rw [ite_eq_left same.symm,ite_eq_left same]
    apply Int.toNat_of_nonneg
    apply Int.ediv_nonneg
    · exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (sq_nonneg _)
    · exact Int.natCast_nonneg _
  · rw [ite_eq_right (Ne.symm same),ite_eq_right same]
    rfl

end HermiteSVP.Lll.Controller64
