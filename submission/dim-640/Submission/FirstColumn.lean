import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Every admitted precision through cutoff 640 has at most 176 magnitude bits. -/
theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 640) :
    riscvDimensionEntryBits p ≤ 176 := by
  change (p ⌈/⌉ 4) + 16 ≤ 176
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

/-- The strict integral input bound gives magnitude at most `2^176 - 1`.
There are at most 640 coordinates, and the chosen integer multiplier is the
ceiling of `sqrt (640 * (2^176 - 1)^2)`. A nonzero integral determinant has
magnitude at least one, so the absolute norm bound is determinant-relative. -/
theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 640)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 2423088206593928984145893253909216098979355941557514216 1 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 176 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (95780971304118053647396689196894323976171195136475135 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 95780971304118053647396689196894323976171195136475136 at habs
      have hi : |column i| ≤ (95780971304118053647396689196894323976171195136475135 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 95780971304118053647396689196894323976171195136475135 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 2423088206593928984145893253909216098979355941557514216 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin k, (95780971304118053647396689196894323976171195136475135 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (k : Int) ≤ 640 := by exact_mod_cast (show k ≤ 640 by omega)
        omega
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 2423088206593928984145893253909216098979355941557514216 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one]
    exact length.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot
        (by norm_num : (0 : ℝ) ≤ 2423088206593928984145893253909216098979355941557514216))

end HermiteSVP.RiscvChallenge
