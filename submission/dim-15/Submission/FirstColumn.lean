import Challenge

namespace HermiteSVP.RiscvChallenge

/-- At the dimension-15 cutoff every starter basis has at most 15 rows with entries of
magnitude at most `2^20 - 1 = 1048575`.  Its first column therefore has norm at most
`1048575 * sqrt 15`, and its integer determinant has absolute value at least one, so
`gamma = 4061114` is a valid Hermite factor: `4061114^2 = 16492646920996 >= 15 * 1048575^2 = 16492642959375`,
and `4061113` would not do (`4061113^2 = 16492638798769 < 16492642959375`). -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 15)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 4061114 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hbits : riscvDimensionEntryBits p ≤ 20 := by interval_cases p <;> decide
  have ebound : ∀ i j, (basis i j).natAbs < 1048576 := by
    intro i j
    have h := entries i j
    have hmono : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 20 :=
      Nat.pow_le_pow_right (by norm_num) hbits
    have : (2 : Nat) ^ 20 = 1048576 := by norm_num
    omega
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (1048575 : Int) ^ 2 := by
      have habs := ebound i first
      change (column i).natAbs < 1048576 at habs
      have hi : |column i| ≤ (1048575 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_of_lt_succ habs
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 4061114 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (1048575 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ (15 : Int) * 1048575 ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 15 := by exact_mod_cast (show n ≤ 15 by omega)
        exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ 4061114 ^ 2 := by norm_num
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 4061114 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one]
    exact length.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot (by norm_num : (0 : ℝ) ≤ 4061114))

end HermiteSVP.RiscvChallenge
