import Submission.BKZDependentPotential
import Submission.BKZDependentSize
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option maxHeartbeats 0

/-- Zero-column padding embeds an enlarged rectangular row matrix in a
square matrix without introducing any spurious lattice direction. -/
def padRows {n : Nat} (B : Fin (n+1) → Fin n → Int) :
    Fin (n+1) → Fin (n+1) → Int :=
  fun i j => if h : j.val < n then B i ⟨j.val,h⟩ else 0

theorem padRows_det_zero {n : Nat} (B : Fin (n+1) → Fin n → Int) :
    (Matrix.of (padRows B)).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last n)
  intro i
  simp [padRows]

/-- Every square prefix Gram matrix is exactly the same before and after
padding the columns; in particular this padding has no effect on
the integer potential used by the dependent loop. -/
theorem padRows_gram {n : Nat} (B : Fin (n+1) → Fin n → Int)
    (i j : Fin (n+1)) :
    gramMat (padRows B) i j = ∑ r : Fin n, B i r * B j r := by
  simp only [gramMat, Matrix.of_apply, Fin.sum_univ_castSucc, padRows]
  simp

/-- An oversized padded basis cannot reach a state with all pivots
positive. Thus the cloned LLL loop cannot finish via ordinary passes
without eliminating a row. -/
theorem padded_cannot_pass_all {n : Nat} (B : Fin (n+1) → Fin n → Int)
    {MU : Nat → Nat → Int} {D : Nat → Int} {P : Nat} {alpha : ℚ}
    (inv : DepCholeskyInv (padRows B) MU D (n+1) P alpha) : False := by
  have hp := dep_bD_pos (padRows B) (m := n+1) le_rfl inv.hpos
  rw [bD_self] at hp
  have hGram : gramMat (padRows B) = Matrix.of (padRows B) * (Matrix.of (padRows B)).transpose := by
    ext i j; simp [gramMat, Matrix.mul_apply]
  rw [hGram, Matrix.det_mul, Matrix.det_transpose, padRows_det_zero, zero_mul] at hp
  omega

/-- Full rational row rank of the original lattice forces every family
that generates it to contain at least as many rows. This holds regardless
of the ordering of the generators and after any zero-row deletion. -/
theorem span_preserves_row_count {n r : Nat} (B : Fin n → Fin n → Int)
    (C : Fin r → Fin n → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hspan : Submodule.span ℚ (Set.range fun i : Fin n => fun j => (B i j : ℚ)) ≤
      Submodule.span ℚ (Set.range fun i : Fin r => fun j => (C i j : ℚ))) :
    n ≤ r := by
  let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (B i j : ℚ)
  have hc : A.det = ((Matrix.of B).det : ℚ) := by
    rw [Int.cast_det]; congr 1
  have ha : A.det ≠ 0 := by rw [hc]; exact_mod_cast hdet
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero ha
  have h1 := finrank_span_eq_card hi
  have h2 := Submodule.finrank_mono hspan
  have h3 := finrank_range_le_card (R := ℚ) (fun i : Fin r => fun j => (C i j : ℚ))
  change Module.finrank ℚ (Submodule.span ℚ
    (Set.range fun i : Fin n => fun j => (B i j : ℚ))) = Fintype.card (Fin n) at h1
  change Module.finrank ℚ (Submodule.span ℚ
    (Set.range fun i : Fin r => fun j => (C i j : ℚ))) ≤ Fintype.card (Fin r) at h3
  have hh := h2.trans h3
  rw [h1] at hh
  simpa only [Fintype.card_fin] using hh

/-- At most one zero row can be removed from an enlarged full-rank
prefix as long as every deletion preserves its rational row span. -/
theorem at_most_one_zero_deletion {n d : Nat} (B : Fin n → Fin n → Int)
    (C : Fin (n+1-d) → Fin n → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hn : 0 < n) (hspan : Submodule.span ℚ (Set.range fun i : Fin n => fun j => (B i j : ℚ)) ≤
      Submodule.span ℚ (Set.range fun i : Fin (n+1-d) => fun j => (C i j : ℚ))) :
    d ≤ 1 := by
  have := span_preserves_row_count B C hdet hspan
  omega

/-- Size reduction preserves the current GSO square even when that
square is zero. -/
theorem dep_gsSqQ_rowUpdate_current {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Nat} (hi : i < k) (hj : j < i) (q : Int)
    (hp : ∀ l (hl : l < i), 0 < gsSqQ B l (by omega)) :
    gsSqQ (rowUpdate B ⟨i,hi⟩ ⟨j,by omega⟩ q) i hi = gsSqQ B i hi := by
  let B' := rowUpdate B ⟨i,hi⟩ ⟨j,by omega⟩ q
  have hp' : ∀ l (hl : l < i), 0 < gsSqQ B' l (by omega) := by
    intro l hl
    unfold gsSqQ
    rw [bStar_rowUpdate_lt B hj hi hl q]
    exact hp l hl
  change gsSqQ B' i hi = gsSqQ B i hi
  rw [dep_gsSqQ_eq_bD_div B' hi hp', dep_gsSqQ_eq_bD_div B hi hp,
      bD_rowUpdate_eq B hj hi q (by omega), bD_rowUpdate_eq B hj hi q (by omega)]

#print axioms padRows_gram
#print axioms padded_cannot_pass_all
#print axioms span_preserves_row_count
#print axioms at_most_one_zero_deletion
#print axioms dep_gsSqQ_rowUpdate_current
end HermiteSVP.FP
