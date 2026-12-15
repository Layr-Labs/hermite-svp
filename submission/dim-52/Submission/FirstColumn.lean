import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 52) :
    riscvDimensionEntryBits p ≤ 29 := by
  change (p ⌈/⌉ 4) + 16 ≤ 29
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 52)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 6143961307784 1587 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 29 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (536870911 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 536870912 at habs
      have hi : |column i| ≤ (536870911 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 536870911 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : (1587 : Int) ^ 2 * squaredNorm column ≤ (6143961307784 : Int) ^ 2 := by
      have hsum : squaredNorm column ≤ (52 : Int) * (536870911 : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin k, (536870911 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => entry i
        _ ≤ (52 : Int) * (536870911 : Int) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h : (k : Int) ≤ 52 := by exact_mod_cast (show k ≤ 52 by omega)
          nlinarith
      have hconst : (1587 : Int) ^ 2 * ((52 : Int) * (536870911 : Int) ^ 2) ≤ (6143961307784 : Int) ^ 2 := by decide
      have hd2 : (0 : Int) ≤ (1587 : Int) ^ 2 := by positivity
      nlinarith
    have hnormR : (squaredNorm column : ℝ) ≤ ((6143961307784 : ℝ) / (1587 : ℝ)) ^ 2 := by
      have hdpos : (0 : ℝ) < (1587 : ℝ) := by positivity
      rw [div_pow, le_div_iff₀ (pow_pos hdpos 2), mul_comm]
      exact_mod_cast hnorm
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (6143961307784 : ℝ) / (1587 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hnormR⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    calc Real.sqrt (squaredNorm column : ℝ)
      _ ≤ (6143961307784 : ℝ) / (1587 : ℝ) := length
      _ = (6143961307784 : ℝ) / (1587 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (6143961307784 : ℝ) / (1587 : ℝ) * |(basis.det : ℝ)| ^ (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left detRoot (by positivity)
      _ = ((6143961307784 : Nat) : ℝ) / ((1587 : Nat) : ℝ) * (|(basis.det : Int)| : ℝ) ^ (k : ℝ)⁻¹ := by
          norm_num [Int.cast_abs]

end HermiteSVP.RiscvChallenge
