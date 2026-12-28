import Submission.FPSlideDualMathBridge

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Matrix
open HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Gen.FPSlideDualBarrier

private theorem bD_full_eq_of_sameRowLat {k : Nat} {A B : Fin k → Fin k → Int}
    (hlat : SameRowLat A B) : bD (gramMat A) k = bD (gramMat B) k := by
  have hA : bD (gramMat A) k = (Matrix.of A).det ^ 2 := by
    have h1 : bD (gramMat A) k = (Matrix.of A * (Matrix.of A)ᵀ).det := by
      unfold bD gramMat; rw [dite_eq_left le_rfl]
      refine congrArg Matrix.det ?_; ext i j; rfl
    rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
  have hB : bD (gramMat B) k = (Matrix.of B).det ^ 2 := by
    have h1 : bD (gramMat B) k = (Matrix.of B * (Matrix.of B)ᵀ).det := by
      unfold bD gramMat; rw [dite_eq_left le_rfl]
      refine congrArg Matrix.det ?_; ext i j; rfl
    rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hA, hB, det_sq_eq_of_sameRowLat hlat]


theorem fpsd_hermiteShortVector_dim {k a b maxDim : Nat} (hk : 1 ≤ k) (hkmax : k ≤ maxDim) (hmax64 : maxDim ≤ 64)
    (hb : 0 < b) (h1 : (b : ℝ) ≤ (a : ℝ))
    (hsq_hi : ((10000000 / 9999978 : ℚ) * gammaBarRatCE64 maxDim) ≤ ((a : ℚ) / (b : ℚ)) ^ 2)
    (hsq_lo : ((10000 / 9866 : ℚ) * gammaBarRatCE64 40) ≤ ((a : ℚ) / (b : ℚ)) ^ 2)
    (basis : Basis k) (hdet : basis.det ≠ 0)
    {R_out : Fin k → Fin k → Int}
    (hlat_out : SameRowLat R_out (fun r c => basis c r))
    (hc2 : 2 ≤ k → k ≤ 64 → ∃ R_lll : Fin k → Fin k → Int,
      SameRowLat R_lll (fun r c => basis c r) ∧ (Matrix.of R_lll).det ≠ 0 ∧ (Matrix.of R_out).det ≠ 0 ∧
      PrimalBlockCE R_lll R_out 0 k) :
    HermiteShortVector a b basis (R_out ⟨0, hk⟩) := by
  have hk64 : k ≤ 64 := hkmax.trans hmax64
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  by_cases hk1 : k = 1
  · subst hk1
    exact hermiteShortVector_of_bD_one_le le_rfl basis hdet hlat_out 1 zero_le_one
      (by simp) ((one_le_div hbR).mpr h1)
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨R_lll, hlat_lll, _, _, hce⟩ := hc2 hk2 hk64
    have hce' := hce (by omega) le_rfl (by omega)
    simp only [Nat.zero_add, Nat.sub_zero] at hce'
    have h0 : bD (gramMat R_lll) 0 = 1 := by unfold bD; simp
    have hfull : bD (gramMat R_lll) k = bD (gramMat R_out) k :=
      (bD_full_eq_of_sameRowLat hlat_lll).trans (bD_full_eq_of_sameRowLat hlat_out).symm
    rw [h0, hfull] at hce'
    simp only [Int.cast_one, Real.one_rpow, mul_one] at hce'
    have hce_eq : gammaBarRatCE106 k = gammaBarRatCE64 k := by
      unfold gammaBarRatCE106 gammaBarRatCE96
      simp [show k ≤ 96 by omega, hk64]
    have hcoef_le : primalCEFactor k * (gammaBarRatCE106 k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
      rw [hce_eq]; unfold primalCEFactor
      by_cases hk40 : 40 < k
      · rw [ite_eq_left hk40]
        have hmono : (gammaBarRatCE64 k : ℝ) ≤ (gammaBarRatCE64 maxDim : ℝ) := by
          exact_mod_cast gammaBarRatCE64_mono hk hkmax hmax64
        have hsqR : (10000000 / 9999978 : ℝ) * (gammaBarRatCE64 maxDim : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
          have h := Rat.cast_le (K := ℝ).mpr hsq_hi
          simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using h
        exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hsqR
      · rw [ite_eq_right hk40]
        have hmono : (gammaBarRatCE64 k : ℝ) ≤ (gammaBarRatCE64 40 : ℝ) := by
          exact_mod_cast gammaBarRatCE64_mono hk (by omega) (by decide)
        have hsqR : (10000 / 9866 : ℝ) * (gammaBarRatCE64 40 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
          have h := Rat.cast_le (K := ℝ).mpr hsq_lo
          simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using h
        exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hsqR
    have hpos_k : (0 : ℝ) ≤ (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_nonneg (by exact_mod_cast (bD_gram_pos R_out (det_ne_zero_of_sameRowLat hlat_out (by
        have : Matrix.of (fun r c => basis c r) = basis.transpose := by ext r c; rfl
        rw [this, Matrix.det_transpose]; exact hdet)) le_rfl).le) _
    have hbD1 : (bD (gramMat R_out) 1 : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 * (bD (gramMat R_out) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      hce'.trans (mul_le_mul_of_nonneg_right hcoef_le hpos_k)
    exact hermiteShortVector_of_bD_one_le hk basis hdet hlat_out ((a : ℝ) / (b : ℝ))
      (div_nonneg (Nat.cast_nonneg _) hbR.le) hbD1 le_rfl


end HermiteSVP.Gen
