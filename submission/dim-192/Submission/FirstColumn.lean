import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 192) :
    riscvDimensionEntryBits p ≤ 64 := by
  change (p ⌈/⌉ 4) + 16 ≤ 64
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 192)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 255605583759080241612 1 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (18446744073709551615 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 18446744073709551616 at habs
      have hi : |column i| ≤ (18446744073709551615 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 18446744073709551615 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ (255605583759080241612 : Int) ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin k, (18446744073709551615 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => entry i
      _ ≤ (192 : Int) * (18446744073709551615 : Int) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (k : Int) ≤ 192 := by exact_mod_cast (show k ≤ 192 by omega)
        nlinarith
      _ ≤ (255605583759080241612 : Int) ^ 2 := by decide
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (255605583759080241612 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    calc Real.sqrt (squaredNorm column : ℝ)
      _ ≤ (255605583759080241612 : ℝ) := length
      _ = (255605583759080241612 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (255605583759080241612 : ℝ) * |(basis.det : ℝ)| ^ (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left detRoot (by positivity)
      _ = ((255605583759080241612 : Nat) : ℝ) / ((1 : Nat) : ℝ) * (|(basis.det : Int)| : ℝ) ^ (k : ℝ)⁻¹ := by
          norm_num [Int.cast_abs]

end HermiteSVP.RiscvChallenge
