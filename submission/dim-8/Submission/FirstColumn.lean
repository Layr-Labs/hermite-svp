import Challenge

namespace HermiteSVP.RiscvChallenge

/-- At the dimension-8 cutoff every starter basis has at most 8 rows with entries of
magnitude at most `2^18 - 1 = 262143`.  Its first column therefore has norm at most
`262143 * sqrt 8`, and its integer determinant has absolute value at least one, so
`gamma = 741453` is a valid Hermite factor: `741453^2 = 549752551209 >= 8 * 262143^2 = 549751619592`,
and `741452` would not do (`741452^2 = 549751068304 < 549751619592`). -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 8)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 741453 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hbits : riscvDimensionEntryBits p ≤ 18 := by interval_cases p <;> decide
  have ebound : ∀ i j, (basis i j).natAbs < 262144 := by
    intro i j
    have h := entries i j
    have hmono : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 18 :=
      Nat.pow_le_pow_right (by norm_num) hbits
    have : (2 : Nat) ^ 18 = 262144 := by norm_num
    omega
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (262143 : Int) ^ 2 := by
      have habs := ebound i first
      change (column i).natAbs < 262144 at habs
      have hi : |column i| ≤ (262143 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_of_lt_succ habs
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 741453 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (262143 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ (8 : Int) * 262143 ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
        exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ 741453 ^ 2 := by norm_num
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 741453 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one]
    exact length.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot (by norm_num : (0 : ℝ) ≤ 741453))

end HermiteSVP.RiscvChallenge
