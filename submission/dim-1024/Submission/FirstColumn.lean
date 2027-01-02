import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 1024) :
    riscvDimensionEntryBits p ≤ 272 := by
  change (p ⌈/⌉ 4) + 16 ≤ 272
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 1024)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 242833611528216133864932738352939863330300854881517440156476551217363035650651062240 1 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 272 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (7588550360256754183279148073529370729071901715047420004889892225542594864082845695 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 7588550360256754183279148073529370729071901715047420004889892225542594864082845696 at habs
      have hi : |column i| ≤ (7588550360256754183279148073529370729071901715047420004889892225542594864082845695 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 7588550360256754183279148073529370729071901715047420004889892225542594864082845695 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ (242833611528216133864932738352939863330300854881517440156476551217363035650651062240 : Int) ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin k, (7588550360256754183279148073529370729071901715047420004889892225542594864082845695 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => entry i
      _ ≤ (1024 : Int) * (7588550360256754183279148073529370729071901715047420004889892225542594864082845695 : Int) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (k : Int) ≤ 1024 := by exact_mod_cast (show k ≤ 1024 by omega)
        nlinarith
      _ ≤ (242833611528216133864932738352939863330300854881517440156476551217363035650651062240 : Int) ^ 2 := by decide
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (242833611528216133864932738352939863330300854881517440156476551217363035650651062240 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    calc Real.sqrt (squaredNorm column : ℝ)
      _ ≤ (242833611528216133864932738352939863330300854881517440156476551217363035650651062240 : ℝ) := length
      _ = (242833611528216133864932738352939863330300854881517440156476551217363035650651062240 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (242833611528216133864932738352939863330300854881517440156476551217363035650651062240 : ℝ) * |(basis.det : ℝ)| ^ (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left detRoot (by positivity)
      _ = ((242833611528216133864932738352939863330300854881517440156476551217363035650651062240 : Nat) : ℝ) / ((1 : Nat) : ℝ) * (|(basis.det : Int)| : ℝ) ^ (k : ℝ)⁻¹ := by
          norm_num [Int.cast_abs]

end HermiteSVP.RiscvChallenge
