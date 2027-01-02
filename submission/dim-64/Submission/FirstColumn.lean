import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Every basis through dimension 64 has entries of magnitude below 2^32.
Its first column therefore has norm at most 8 * (2^32 - 1), and its integer
determinant has absolute value at least one. The submitted ratio
`295147905175057858561 / 4294967296 = 2^36 - 1 + 1/2^32` is strictly weaker than the proved `8 * (2^32 - 1)`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 64)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 295147905175057858561 4294967296 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p ≤ 32 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (4294967295 : Int) ^ 2 := by
      have habs := entries i first
      have hle : (column i).natAbs < 4294967296 :=
        habs.trans_le (by
          calc 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) width
            _ = 4294967296 := by norm_num)
      have hi : |column i| ≤ (4294967295 : Int) := by
        rw [← Int.natCast_natAbs]; have : (column i).natAbs ≤ 4294967295 := by omega
        exact_mod_cast this
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 34359738360 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (4294967295 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 64 := by exact_mod_cast (show n ≤ 64 by omega)
        have : (n : Int) * 4294967295 ^ 2 ≤ 64 * 4294967295 ^ 2 :=
          mul_le_mul_of_nonneg_right h (by positivity)
        norm_num at this ⊢
        omega
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 34359738360 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat]
    have weaker : (34359738360 : ℝ) ≤ 295147905175057858561 / 4294967296 := by norm_num
    refine length.trans (weaker.trans ?_)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left detRoot (by norm_num : (0 : ℝ) ≤ 295147905175057858561 / 4294967296)

end HermiteSVP.RiscvChallenge
