import Submission.InputBasis

namespace HermiteSVP.LLLHermite

open LLLGeometry
open scoped BigOperators

private theorem fold_product {R : Type*} [CommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun total i => total * f i) 1 = ∏ i, f i := by
  have h := List.prod_ofFn (f := f)
  rw [List.ofFn_eq_map, List.prod_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

/-- Product form of the native full Gram determinant. -/
theorem gramDet_product {n m : Nat} (b : Hex.Matrix Int n m) (independent : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b n le_rfl : Rat) =
      ∏ j : Fin n, ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
  rw [Hex.GramSchmidt.Int.gramDet_eq_prod_normSq b independent]
  unfold Hex.GramSchmidt.Int.gramSchmidtNormProduct
  exact fold_product _

/-- The standard LLL determinant inequality at delta=99/100, before taking roots. -/
theorem first_power_le_gram {n m : Nat} (b : Hex.Matrix Int n m) (positive : 0 < n)
    (independent : b.independent) (reduced : Hex.isLLLReduced b (999/1000) (1/2)) :
    (rowNorm b ⟨0, positive⟩ : Rat)^n ≤
      (∏ j : Fin n, (1000/749 : Rat)^j.val) * (Hex.GramSchmidt.Int.gramDet b n le_rfl : Rat) := by
  have first : ((Hex.GramSchmidt.Int.basis b).row ⟨0, positive⟩).normSq =
      (rowNorm b ⟨0, positive⟩ : Rat) := by
    simpa only [Hex.Internal.LLLCore.basisNormSq, rowNorm_eq] using
      Hex.Internal.LLLCore.basisNormSq_zero b positive
  have each (j : Fin n) : (rowNorm b ⟨0, positive⟩ : Rat) ≤
      (1000/749 : Rat)^j.val * ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
    have h := Hex.Internal.LLLCore.teleBound b reduced (by norm_num) j.val j.isLt
    norm_num only [show (1 / ((999:Rat)/1000 - (1/2)*(1/2))) = 1000/749 by norm_num] at h
    change ((Hex.GramSchmidt.Int.basis b).row ⟨0, positive⟩).normSq ≤ _ at h
    rw [first] at h
    exact h
  calc
    _ = ∏ _j : Fin n, (rowNorm b ⟨0, positive⟩ : Rat) := by simp
    _ ≤ ∏ j : Fin n, (1000/749 : Rat)^j.val * ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact_mod_cast rowNorm_nonnegative b ⟨0, positive⟩
      · intro j _
        exact each j
    _ = (∏ j : Fin n, (1000/749 : Rat)^j.val) *
        ∏ j : Fin n, ((Hex.GramSchmidt.Int.basis b).row j).normSq := Finset.prod_mul_distrib
    _ = _ := by rw [← gramDet_product b independent]

/-- Gamma 17/10 is above the LLL Hermite factor in every positive dimension through four. -/
theorem first_power_gamma {n m : Nat} (b : Hex.Matrix Int n m) (positive : 0 < n)
    (small : n ≤ 4) (independent : b.independent)
    (reduced : Hex.isLLLReduced b (999/1000) (1/2)) :
    (rowNorm b ⟨0, positive⟩ : Rat)^n ≤
      ((738981 : Rat)/(250000 : Rat))^(2*n) * (Hex.GramSchmidt.Int.gramDet b n le_rfl : Rat) := by
  have factor : (∏ j : Fin n, (1000/749 : Rat)^j.val) ≤ ((738981 : Rat)/(250000 : Rat))^(2*n) := by
    interval_cases n <;> norm_num [Fin.prod_univ_succ]
  exact (first_power_le_gram b positive independent reduced).trans
    (mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg _))

/-- Taking the positive root converts the algebraic power inequality to the challenge metric. -/
theorem length_of_power {n : Nat} (positive : 0 < n) (basis : Basis n) (v : Vector n)
    (bound : (squaredNorm v : Real)^n ≤
      ((738981 : Real)/(250000 : Real))^(2*n) * (basis.det : Real)^2) :
    HermiteLengthBound 738981 250000 basis v := by
  have normNonnegative : 0 ≤ (squaredNorm v : Real) := by
    exact_mod_cast Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i))
  have detNonnegative : 0 ≤ (|basis.det| : Real) := by positivity
  have leftPower : (Real.sqrt (squaredNorm v : Real))^(2*n) =
      (squaredNorm v : Real)^n := by
    rw [pow_mul, Real.sq_sqrt normNonnegative]
  have rightPower : ((|basis.det| : Real)^((n : Real)⁻¹))^(2*n) =
      (basis.det : Real)^2 := by
    rw [Nat.mul_comm 2 n, pow_mul,
      Real.rpow_inv_natCast_pow detNonnegative (Nat.ne_of_gt positive)]
    simp only [Int.cast_abs, sq_abs]
  unfold HermiteLengthBound
  norm_num only [Nat.cast_ofNat]
  apply le_of_pow_le_pow_left₀ (n := 2*n) (by omega) (by positivity)
  rw [mul_pow, leftPower, rightPower]
  exact bound

/-- Independence excludes the zero vector as the first output row. -/
theorem first_nonzero {n m : Nat} (b : Hex.Matrix Int n m) (positive : 0 < n)
    (independent : b.independent) : (fun i => (b.row ⟨0, positive⟩)[i]) ≠ (0 : Vector m) := by
  have positiveNorm : 0 < (rowNorm b ⟨0, positive⟩ : Rat) := by
    rw [rowNorm_eq, ← Hex.Internal.LLLCore.basisNormSq_zero b positive]
    change 0 < ((Hex.GramSchmidt.Int.basis b).row ⟨0, positive⟩).normSq
    rw [Hex.GramSchmidt.Int.basis_normSq b independent 0 positive,
      Hex.GramSchmidt.Int.gramDet_zero]
    simpa using (show (0 : Rat) < Hex.GramSchmidt.Int.gramDet b 1 (by omega) by
      exact_mod_cast independent ⟨0, positive⟩)
  intro zeroVector
  have each (i : Fin m) : (b.row ⟨0, positive⟩)[i] = 0 := congrFun zeroVector i
  have zeroNorm : rowNorm b ⟨0, positive⟩ = 0 := by simp [rowNorm, each]
  simp only [zeroNorm, Int.cast_zero, lt_self_iff_false] at positiveNorm

/-- A reduced output with preserved full Gram determinant meets gamma17/10. -/
theorem first_length {n : Nat} (basis : Basis n) (b : Hex.Matrix Int n n)
    (positive : 0 < n) (small : n ≤ 4) (independent : b.independent)
    (reduced : Hex.isLLLReduced b (999/1000) (1/2))
    (fullDet : Hex.GramSchmidt.Int.gramDet b n le_rfl =
      Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) n le_rfl) :
    HermiteLengthBound 738981 250000 basis (fun i => (b.row ⟨0, positive⟩)[i]) := by
  have power := first_power_gamma b positive small independent reduced
  have realPower : (rowNorm b ⟨0, positive⟩ : Real)^n ≤
      ((738981 : Real)/(250000 : Real))^(2*n) * (Hex.GramSchmidt.Int.gramDet b n le_rfl : Real) := by
    have transported := (Rat.cast_le (K := Real)).mpr power
    simpa only [Rat.cast_pow, Rat.cast_intCast, Rat.cast_mul, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_natCast] using transported
  have determinant : (Hex.GramSchmidt.Int.gramDet b n le_rfl : Real) =
      (basis.det : Real)^2 := by
    rw [fullDet]
    exact_mod_cast LLLInputBasis.fromBasis_gramDet basis
  rw [determinant] at realPower
  exact length_of_power positive basis _ realPower

/-- Complete challenge quality contract for a reduced lattice-preserving native output. -/
theorem first_short {n : Nat} (basis : Basis n) (b : Hex.Matrix Int n n)
    (positive : 0 < n) (small : n ≤ 4) (independent : b.independent)
    (reduced : Hex.isLLLReduced b (999/1000) (1/2))
    (fullDet : Hex.GramSchmidt.Int.gramDet b n le_rfl =
      Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) n le_rfl)
    (lattice : ∀ v, Hex.Matrix.memLattice b v ↔
      Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) :
    HermiteShortVector 738981 250000 basis (fun i => (b.row ⟨0, positive⟩)[i]) := by
  refine ⟨first_nonzero b positive independent, ?_,
    first_length basis b positive small independent reduced fullDet⟩
  apply LLLInputBasis.memLattice_to_input basis
  apply (lattice _).mp
  exact Hex.Matrix.row_memLattice b ⟨0, positive⟩

end HermiteSVP.LLLHermite
