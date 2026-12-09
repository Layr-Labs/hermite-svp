import Challenge
import Mathlib.Analysis.Real.Pi.Bounds

namespace HermiteSVP.RiscvChallenge

private theorem gamma_lower {n : Nat} (supported : n = 2 ∨ n = 4) :
    1 ≤ Real.Gamma ((n : ℝ) / 2 + 1) := by
  rcases supported with rfl | rfl
  · simpa using (Real.Gamma_nat_eq_factorial 1).ge
  · norm_num

/-- The first column has at most four entries of magnitude below 2^17. In both
starter dimensions the Gaussian-heuristic radius is at least 1/2, since the
nonzero integer determinant has magnitude at least one and Γ(n/2+1) ≥ 1. -/
theorem firstColumn_short {n : Nat} (dimensions : n = 2 ∨ n = 4) (basis : Basis n)
    (input : RiscvDimensionInput basis) (hn : 0 < n) :
    GaussianShortVector 1048576 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits n = 17 := by rcases dimensions with rfl | rfl <;> rfl
  rw [width] at entries
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (131072 : Int) ^ 2 := by
      have habs := entries i first
      change (column i).natAbs < 131072 at habs
      have hi : |column i| ≤ (131072 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast habs.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 262144 ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (131072 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by rcases dimensions with rfl | rfl <;> simp
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 262144 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    have gammaRoot := Real.one_le_rpow (gamma_lower dimensions) (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    have sqrtPi : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have radius : 1/2 ≤ Real.Gamma ((n : ℝ)/2+1) ^ ((n : ℝ)⁻¹) / Real.sqrt Real.pi := by
      apply (le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)).mpr; linarith
    unfold GaussianLengthBound gaussianRadius
    calc
      Real.sqrt (squaredNorm column : ℝ) ≤ 262144 := length
      _ ≤ (1048576 : ℝ) / 1 * (1 / 2) * 1 := by norm_num
      _ ≤ _ := by gcongr <;> norm_num

end HermiteSVP.RiscvChallenge
