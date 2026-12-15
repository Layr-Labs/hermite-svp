import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 96) :
    riscvDimensionEntryBits p ≤ 40 := by
  change (p ⌈/⌉ 4) + 16 ≤ 40
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 96)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 1508215774411191 140 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 40 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (1099511627775 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 1099511627776 at habs
      have hi : |column i| ≤ (1099511627775 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 1099511627775 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : (140 : Int) ^ 2 * squaredNorm column ≤ (1508215774411191 : Int) ^ 2 := by
      have hsum : squaredNorm column ≤ (96 : Int) * (1099511627775 : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin k, (1099511627775 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => entry i
        _ ≤ (96 : Int) * (1099511627775 : Int) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h : (k : Int) ≤ 96 := by exact_mod_cast (show k ≤ 96 by omega)
          nlinarith
      have hconst : (140 : Int) ^ 2 * ((96 : Int) * (1099511627775 : Int) ^ 2) ≤ (1508215774411191 : Int) ^ 2 := by decide
      have hd2 : (0 : Int) ≤ (140 : Int) ^ 2 := by positivity
      nlinarith
    have hnormR : (squaredNorm column : ℝ) ≤ ((1508215774411191 : ℝ) / (140 : ℝ)) ^ 2 := by
      have hdpos : (0 : ℝ) < (140 : ℝ) := by positivity
      rw [div_pow, le_div_iff₀ (pow_pos hdpos 2), mul_comm]
      exact_mod_cast hnorm
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (1508215774411191 : ℝ) / (140 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hnormR⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    calc Real.sqrt (squaredNorm column : ℝ)
      _ ≤ (1508215774411191 : ℝ) / (140 : ℝ) := length
      _ = (1508215774411191 : ℝ) / (140 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (1508215774411191 : ℝ) / (140 : ℝ) * |(basis.det : ℝ)| ^ (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left detRoot (by positivity)
      _ = ((1508215774411191 : Nat) : ℝ) / ((140 : Nat) : ℝ) * (|(basis.det : Int)| : ℝ) ^ (k : ℝ)⁻¹ := by
          norm_num [Int.cast_abs]

end HermiteSVP.RiscvChallenge
