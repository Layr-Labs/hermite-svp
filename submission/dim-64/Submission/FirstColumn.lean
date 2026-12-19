import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Every dim-64 basis has at most 64 rows with entries of magnitude below 2^32.
Its first column therefore has norm at most 8 * (2^32 - 1) = 34359738360 and its
integer determinant has absolute value at least one. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 64)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 34359738360 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p ≤ 32 := by
    simp only [riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      Nat.ceilDiv_eq_add_pred_div]
    omega
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (4294967295 : Int) ^ 2 := by
      have habs := entries i first
      have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) width
      have hlt : (column i).natAbs ≤ 4294967295 := by
        change (column i).natAbs < 2 ^ riscvDimensionEntryBits p at habs
        omega
      have hi : |column i| ≤ (4294967295 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hlt
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 34359738360 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (4294967295 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 64 := by exact_mod_cast (show n ≤ 64 by omega)
        nlinarith
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 34359738360 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one]
    exact length.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot (by norm_num : (0 : ℝ) ≤ 34359738360))

end HermiteSVP.RiscvChallenge
