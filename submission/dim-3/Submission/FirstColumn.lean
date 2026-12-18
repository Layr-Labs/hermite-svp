import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Use at most 3 rows and the strict integer magnitude limit. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 3)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 227021631398860316 1000000000000 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  rw [width] at entries
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (131071 : Int) ^ 2 := by
      have habs := entries i first
      change (column i).natAbs < 131072 at habs
      have hi : |column i| ≤ (131071 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast (show (column i).natAbs ≤ 131071 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 3 * 131071 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (131071 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
        omega
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 227021631398860316 / 1000000000000 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have realNorm : (squaredNorm column : ℝ) ≤ 3 * 131071 ^ 2 := by exact_mod_cast hnorm
      exact realNorm.trans (by norm_num)
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    simp only [Nat.cast_ofNat]
    exact length.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot (by norm_num : (0 : ℝ) ≤ 227021631398860316 / 1000000000000))

end HermiteSVP.RiscvChallenge
