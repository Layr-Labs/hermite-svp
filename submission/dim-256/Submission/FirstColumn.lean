import Challenge
import Submission.Bounds

/-! The submitted output — the first basis column — is a short lattice vector for the
multiplier `γ = 2^84`. Every eligible basis at cutoff `256` has entries of magnitude
below `2^80`, so its first column has squared norm at most `256 · (2^80)² = (2^84)²`,
while the integer determinant is nonzero and hence `|det|^(1/k) ≥ 1`. -/

namespace HermiteSVP.RiscvChallenge

open HermiteSVP

theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 256)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector gammaNum gammaDen basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hp1 : 1 ≤ p := by omega
  have hebound : riscvDimensionEntryBits p ≤ 80 := (entryBits_bounds hp1 hp).2
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ ((2 : Int) ^ 80) ^ 2 := by
      have habs : (column i).natAbs < 2 ^ riscvDimensionEntryBits p := entries i first
      have hle : (column i).natAbs < 2 ^ 80 :=
        lt_of_lt_of_le habs (Nat.pow_le_pow_right (by norm_num) hebound)
      have hi : |column i| ≤ (2 : Int) ^ 80 := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hnorm : squaredNorm column ≤ ((2 : Int) ^ 84) ^ 2 := by
      calc squaredNorm column
          ≤ ∑ _ : Fin n, ((2 : Int) ^ 80) ^ 2 := Finset.sum_le_sum fun i _ => entry i
        _ = (n : Int) * ((2 : Int) ^ 80) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((2 : Int) ^ 84) ^ 2 := by
            have h : (n : Int) ≤ 256 := by exact_mod_cast (show n ≤ 256 by omega)
            nlinarith [h, Int.ofNat_nonneg n]
    have hgamma : ((gammaNum : ℝ)) = (2 : ℝ) ^ 84 := by
      rw [gammaNum_eq]; push_cast; ring
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (gammaNum : ℝ) := by
      rw [hgamma]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : ((squaredNorm column : Int) : ℝ) ≤ (((2 : Int) ^ 84) ^ 2 : Int) := by exact_mod_cast hnorm
      calc (squaredNorm column : ℝ) ≤ (((2 : Int) ^ 84) ^ 2 : Int) := this
        _ = ((2 : ℝ) ^ 84) ^ 2 := by push_cast; ring
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    rw [gammaDen, Nat.cast_one, div_one]
    exact length.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left detRoot (by positivity : (0 : ℝ) ≤ (gammaNum : ℝ)))

end HermiteSVP.RiscvChallenge
