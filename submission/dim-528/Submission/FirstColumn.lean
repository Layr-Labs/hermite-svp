import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Loose first-column bound for `n ≤ 528` and `p ≤ 528`.  Write
`M = 2^148 - 1` for the largest admissible entry magnitude: every coordinate of
column `0` has magnitude at most `M`, so `‖col_0‖² ≤ 528 * M²`, which is far
below `gamma²` for the uniform-limb gamma of this family.  `|det B| ≥ 1` then
only helps. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 528)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 1461501637330902918203684832716283019655932542976 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 148 := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  have hcoord (i : Fin n) : (column i).natAbs ≤ 356811923176489970264571492362373784095686655 := by
    have h := (entries i first).trans_le hpow
    change (column i).natAbs < 2 ^ 148 at h
    omega
  have hsq (i : Fin n) : column i ^ 2 ≤ (356811923176489970264571492362373784095686655 : Int) ^ 2 := by
    have hi : |column i| ≤ (356811923176489970264571492362373784095686655 : Int) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hcoord i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · unfold HermiteLengthBound
    have hnorm : squaredNorm column ≤ 528 * (356811923176489970264571492362373784095686655 : Int) ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (356811923176489970264571492362373784095686655 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = (n : Int) * (356811923176489970264571492362373784095686655 : Int) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 528 * (356811923176489970264571492362373784095686655 : Int) ^ 2 := by
          have : (n : Int) ≤ 528 := by exact_mod_cast (show n ≤ 528 by omega)
          nlinarith
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (1461501637330902918203684832716283019655932542976 : ℝ) / (1 : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hnr : (squaredNorm column : ℝ) ≤ (528 : ℝ) * (356811923176489970264571492362373784095686655 : ℝ) ^ 2 := by exact_mod_cast hnorm
      linarith [show (528 : ℝ) * (356811923176489970264571492362373784095686655 : ℝ) ^ 2 ≤ ((1461501637330902918203684832716283019655932542976 : ℝ) / (1 : ℝ)) ^ 2 by norm_num]
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    have step := mul_le_mul_of_nonneg_left detRoot
      (show (0 : ℝ) ≤ (1461501637330902918203684832716283019655932542976 : ℝ) / (1 : ℝ) by positivity)
    rw [mul_one] at step
    exact length.trans step

end HermiteSVP.RiscvChallenge
