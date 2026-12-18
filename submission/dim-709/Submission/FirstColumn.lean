import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 709) :
    riscvDimensionEntryBits p ≤ 194 := by
  change (p ⌈/⌉ 4) + 16 ≤ 194
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 709)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 227500167837973654889812903754204381149530879749588164505617466075437351250482323677489909745854801 340282366920938463463374607431768211456 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 194 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (25108406941546723055343157692830665664409421777856138051583 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 25108406941546723055343157692830665664409421777856138051584 at habs
      have hi : |column i| ≤ (25108406941546723055343157692830665664409421777856138051583 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 25108406941546723055343157692830665664409421777856138051583 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 709 * (25108406941546723055343157692830665664409421777856138051583 : Int) ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin k, (25108406941546723055343157692830665664409421777856138051583 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => entry i
      _ ≤ 709 * (25108406941546723055343157692830665664409421777856138051583 : Int) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 709 by omega)) (sq_nonneg _)
    let A : Nat := 227500167837973654889812903754204381149530879749588164505617466075437351250482323677489909745854801
    let D : Nat := 340282366920938463463374607431768211456
    have hd : (0 : ℝ) < D := by unfold D; positivity
    have scaled : squaredNorm column * (D : Int) ^ 2 ≤ (A : Int) ^ 2 :=
      (mul_le_mul_of_nonneg_right hnorm (sq_nonneg (D : Int))).trans (by unfold A D; decide)
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (A : ℝ) / D := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast scaled
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    refine length.trans ?_
    exact le_mul_of_one_le_right (by positivity) detRoot

end HermiteSVP.RiscvChallenge
