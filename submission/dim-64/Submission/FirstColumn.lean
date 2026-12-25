import Challenge
import Submission.Layout

namespace HermiteSVP.RiscvChallenge

/-- The first basis column is a nonzero lattice vector whose length stays within
`2^36 * |det B|^(1/k)` on every eligible basis through cutoff 64. Entries are
below `2^32`, so the squared norm is at most `k * 2^64 ≤ 2^70` and the length at
most `2^35`, while `|det B| ≥ 1` gives `|det B|^(1/k) ≥ 1`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 64)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 68719476736 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hb : riscvDimensionEntryBits p ≤ 32 := entryBits_le_32 hp
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ ((2 : Int) ^ 32) ^ 2 := by
      have habs := entries i first
      change (column i).natAbs < 2 ^ riscvDimensionEntryBits p at habs
      have h32 : (column i).natAbs < 2 ^ 32 :=
        lt_of_lt_of_le habs (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
      have hi : |column i| ≤ (2 : Int) ^ 32 := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h32.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ (2 : Int) ^ 70 := by
      calc
        squaredNorm column ≤ ∑ _ : Fin n, ((2 : Int) ^ 32) ^ 2 :=
          Finset.sum_le_sum fun i _ => entry i
        _ = (n : Int) * ((2 : Int) ^ 32) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (64 : Int) * ((2 : Int) ^ 32) ^ 2 := by
          have hn64 : (n : Int) ≤ 64 := by exact_mod_cast (show n ≤ 64 by omega)
          exact mul_le_mul_of_nonneg_right hn64 (by positivity)
        _ = (2 : Int) ^ 70 := by norm_num
    have hsq : (squaredNorm column : ℝ) ≤ ((2 : ℝ) ^ 35) ^ 2 := by
      calc
        (squaredNorm column : ℝ) ≤ ((2 : Int) ^ 70 : ℝ) := by exact_mod_cast hnorm
        _ = ((2 : ℝ) ^ 35) ^ 2 := by norm_num
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (2 : ℝ) ^ 35 := by
      calc
        Real.sqrt (squaredNorm column : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ 35) ^ 2) :=
          Real.sqrt_le_sqrt hsq
        _ = (2 : ℝ) ^ 35 := Real.sqrt_sq (by positivity)
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one]
    calc
      Real.sqrt (squaredNorm (fun i => basis i ⟨0, hn⟩) : ℝ) ≤ (2 : ℝ) ^ 35 := length
      _ ≤ (68719476736 : ℝ) * 1 := by norm_num
      _ ≤ (68719476736 : ℝ) * |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left detRoot (by norm_num)

end HermiteSVP.RiscvChallenge
