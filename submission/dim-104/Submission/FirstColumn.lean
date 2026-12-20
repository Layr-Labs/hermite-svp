import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 104) :
    riscvDimensionEntryBits p ≤ 42 := by
  change (p ⌈/⌉ 4) + 16 ≤ 42
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 104)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 493365949599663 11 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 42 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (4398046511103 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 4398046511104 at habs
      have hi : |column i| ≤ (4398046511103 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 4398046511103 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : (11 : Int) ^ 2 * squaredNorm column ≤ (493365949599663 : Int) ^ 2 := by
      have hsum : squaredNorm column ≤ (104 : Int) * (4398046511103 : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin k, (4398046511103 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => entry i
        _ ≤ (104 : Int) * (4398046511103 : Int) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h : (k : Int) ≤ 104 := by exact_mod_cast (show k ≤ 104 by omega)
          nlinarith
      have hconst : (11 : Int) ^ 2 * ((104 : Int) * (4398046511103 : Int) ^ 2) ≤ (493365949599663 : Int) ^ 2 := by decide
      have hd2 : (0 : Int) ≤ (11 : Int) ^ 2 := by positivity
      nlinarith
    have hnormR : (squaredNorm column : ℝ) ≤ ((493365949599663 : ℝ) / (11 : ℝ)) ^ 2 := by
      have hdpos : (0 : ℝ) < (11 : ℝ) := by positivity
      rw [div_pow, le_div_iff₀ (pow_pos hdpos 2), mul_comm]
      exact_mod_cast hnorm
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (493365949599663 : ℝ) / (11 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hnormR⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    calc Real.sqrt (squaredNorm column : ℝ)
      _ ≤ (493365949599663 : ℝ) / (11 : ℝ) := length
      _ = (493365949599663 : ℝ) / (11 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (493365949599663 : ℝ) / (11 : ℝ) * |(basis.det : ℝ)| ^ (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left detRoot (by positivity)
      _ = ((493365949599663 : Nat) : ℝ) / ((11 : Nat) : ℝ) * (|(basis.det : Int)| : ℝ) ^ (k : ℝ)⁻¹ := by
          norm_num [Int.cast_abs]

end HermiteSVP.RiscvChallenge
