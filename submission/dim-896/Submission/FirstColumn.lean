import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 896) :
    riscvDimensionEntryBits p ≤ 240 := by
  change (p ⌈/⌉ 4) + 16 ≤ 240
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 896)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 52887490969823185962889324930013385684818132574295564247066207047740642620 1 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 240 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (1766847064778384329583297500742918515827483896875618958121606201292619775 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 1766847064778384329583297500742918515827483896875618958121606201292619776 at habs
      have hi : |column i| ≤ (1766847064778384329583297500742918515827483896875618958121606201292619775 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 1766847064778384329583297500742918515827483896875618958121606201292619775 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ (52887490969823185962889324930013385684818132574295564247066207047740642620 : Int) ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin k, (1766847064778384329583297500742918515827483896875618958121606201292619775 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => entry i
      _ ≤ (896 : Int) * (1766847064778384329583297500742918515827483896875618958121606201292619775 : Int) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (k : Int) ≤ 896 := by exact_mod_cast (show k ≤ 896 by omega)
        nlinarith
      _ ≤ (52887490969823185962889324930013385684818132574295564247066207047740642620 : Int) ^ 2 := by decide
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (52887490969823185962889324930013385684818132574295564247066207047740642620 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    calc Real.sqrt (squaredNorm column : ℝ)
      _ ≤ (52887490969823185962889324930013385684818132574295564247066207047740642620 : ℝ) := length
      _ = (52887490969823185962889324930013385684818132574295564247066207047740642620 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (52887490969823185962889324930013385684818132574295564247066207047740642620 : ℝ) * |(basis.det : ℝ)| ^ (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left detRoot (by positivity)
      _ = ((52887490969823185962889324930013385684818132574295564247066207047740642620 : Nat) : ℝ) / ((1 : Nat) : ℝ) * (|(basis.det : Int)| : ℝ) ^ (k : ℝ)⁻¹ := by
          norm_num [Int.cast_abs]

end HermiteSVP.RiscvChallenge
