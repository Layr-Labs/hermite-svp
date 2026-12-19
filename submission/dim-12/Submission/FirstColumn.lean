import Challenge
import Submission.Input

namespace HermiteSVP.Dim12

/-- Elementary first-column Euclidean norm bound through dimension 12.
Every basis entry has magnitude `< 2^19`, hence `≤ 524287`, so column 0 has
squared norm `≤ 12 * 524287^2 = 3298522300428 ≤ 1816184^2`, while `|det B| ≥ 1`. -/
theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 12)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hbits : riscvDimensionEntryBits p ≤ 19 := entryBits_le_19 hp
  let first : Fin k := ⟨0, hk⟩
  let col : Vector k := fun i => basis i first
  have hcol_le : ∀ i : Fin k, (col i).natAbs ≤ 524287 := by
    intro i
    have h1 := entries i first
    have h2 : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) hbits
    change (col i).natAbs < 2 ^ riscvDimensionEntryBits p at h1
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : col i ^ 2 ≤ (524287 : Int) ^ 2 := by
      rw [← sq_abs, ← Int.natCast_natAbs]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcol_le i) 2
    have hnorm : squaredNorm col ≤ 1816184 ^ 2 := by
      unfold squaredNorm
      calc ∑ i : Fin k, col i ^ 2
          ≤ ∑ _ : Fin k, (524287 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
        _ = (k : Int) * 524287 ^ 2 := by simp [Finset.sum_const]
        _ ≤ 1816184 ^ 2 := by
            have hk_le : (k : Int) ≤ 12 := by exact_mod_cast (show k ≤ 12 by omega)
            nlinarith
    have length : Real.sqrt (squaredNorm col : ℝ) ≤ 1816184 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : (1 : ℝ) ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (k : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound GAMMA_NUM GAMMA_DEN
    norm_num only [Nat.cast_ofNat, div_one]
    exact length.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot (by norm_num : (0 : ℝ) ≤ 1816184))

end HermiteSVP.Dim12
