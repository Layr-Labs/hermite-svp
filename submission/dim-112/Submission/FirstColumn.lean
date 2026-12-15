import Challenge

namespace HermiteSVP.RiscvChallenge

theorem firstColumn_entryBits_le {p : Nat} (hp : p ≤ 112) :
    riscvDimensionEntryBits p ≤ 44 := by
  change (p ⌈/⌉ 4) + 16 ≤ 44
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 112)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 744712788664051 4 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have powerBound : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 44 :=
    Nat.pow_le_pow_right (by decide) (firstColumn_entryBits_le hp)
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (17592186044415 : Int) ^ 2 := by
      have habs := (entries i first).trans_le powerBound
      change (column i).natAbs < 17592186044416 at habs
      have hi : |column i| ≤ (17592186044415 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (column i).natAbs ≤ 17592186044415 by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : (4 : Int) ^ 2 * squaredNorm column ≤ (744712788664051 : Int) ^ 2 := by
      have hsum : squaredNorm column ≤ (112 : Int) * (17592186044415 : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin k, (17592186044415 : Int) ^ 2 :=
          Finset.sum_le_sum fun i _ => entry i
        _ ≤ (112 : Int) * (17592186044415 : Int) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h : (k : Int) ≤ 112 := by exact_mod_cast (show k ≤ 112 by omega)
          nlinarith
      have hconst : (4 : Int) ^ 2 * ((112 : Int) * (17592186044415 : Int) ^ 2) ≤ (744712788664051 : Int) ^ 2 := by decide
      have hd2 : (0 : Int) ≤ (4 : Int) ^ 2 := by positivity
      nlinarith
    have hnormR : (squaredNorm column : ℝ) ≤ ((744712788664051 : ℝ) / (4 : ℝ)) ^ 2 := by
      have hdpos : (0 : ℝ) < (4 : ℝ) := by positivity
      rw [div_pow, le_div_iff₀ (pow_pos hdpos 2), mul_comm]
      exact_mod_cast hnorm
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (744712788664051 : ℝ) / (4 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hnormR⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    calc Real.sqrt (squaredNorm column : ℝ)
      _ ≤ (744712788664051 : ℝ) / (4 : ℝ) := length
      _ = (744712788664051 : ℝ) / (4 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (744712788664051 : ℝ) / (4 : ℝ) * |(basis.det : ℝ)| ^ (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left detRoot (by positivity)
      _ = ((744712788664051 : Nat) : ℝ) / ((4 : Nat) : ℝ) * (|(basis.det : Int)| : ℝ) ^ (k : ℝ)⁻¹ := by
          norm_num [Int.cast_abs]

end HermiteSVP.RiscvChallenge
