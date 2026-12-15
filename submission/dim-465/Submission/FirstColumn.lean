import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Every admitted precision through cutoff 465 has at most 133 magnitude bits. -/
theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 465) :
    riscvDimensionEntryBits p ≤ 133 := by
  change (p ⌈/⌉ 4) + 16 ≤ 133
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 465)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 234809627594867752715734940886107832081312 1 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 133 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (10889035741470030830827987437816582766591 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 10889035741470030830827987437816582766592 at habs
      have hi : |column i| ≤ (10889035741470030830827987437816582766591 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 10889035741470030830827987437816582766591 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 234809627594867752715734940886107832081312 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin k, (10889035741470030830827987437816582766591 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (k : Int) ≤ 465 := by exact_mod_cast (show k ≤ 465 by omega)
        omega
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 234809627594867752715734940886107832081312 :=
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
        (by norm_num : (0 : ℝ) ≤ 234809627594867752715734940886107832081312))

end HermiteSVP.RiscvChallenge
