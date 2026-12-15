import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Every admitted precision through cutoff 682 has at most 187 magnitude bits. -/
theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 682) :
    riscvDimensionEntryBits p ≤ 187 := by
  change (p ⌈/⌉ 4) + 16 ≤ 187
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 682)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 5122728939066124531102304348674782763377789525258720346387 1 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 187 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (196159429230833773869868419475239575503198607639501078527 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 196159429230833773869868419475239575503198607639501078528 at habs
      have hi : |column i| ≤ (196159429230833773869868419475239575503198607639501078527 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 196159429230833773869868419475239575503198607639501078527 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 5122728939066124531102304348674782763377789525258720346387 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin k, (196159429230833773869868419475239575503198607639501078527 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (k : Int) ≤ 682 := by exact_mod_cast (show k ≤ 682 by omega)
        omega
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 5122728939066124531102304348674782763377789525258720346387 :=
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
        (by norm_num : (0 : ℝ) ≤ 5122728939066124531102304348674782763377789525258720346387))

end HermiteSVP.RiscvChallenge
