import Challenge

namespace HermiteSVP.RiscvChallenge

/-!
# The first basis column is short enough for `2 ^ 100 / 1`

Through cutoff 161 every eligible entry has magnitude at most `M = 2 ^ 57 - 1`, so the first
column has squared norm at most `161 * M ^ 2 = 3343839176896428946368549075592151201`, whose
square root is below `1.83e18`.

The submitted multiplier is `2 ^ 100 / 1 = 1267650600228229401496703205376`, which is about
`6.9e11` times that, so **one** case suffices: the determinant only has to contribute
`|det B| ^ (1/k) ≥ 1`, which holds because the determinant is a nonzero integer.  This is
deliberately not the tight gcd/determinant argument the dimension-64 and dimension-160 entries
use: at this cutoff `riscvDimensionEntryBits 161 = 57`, and the family `[M·1 | e₂ … e₁₆₁]`
forces any *provable* ratio above `2 ^ 60`, so `outputLimbs` is three limbs for every ratio in
`[2 ^ 100, 2 ^ 123]` and the image is the same either way.  Taking the smallest such power of two
keeps the output slot uniform across all 161 precisions, which is what the copy engine needs;
a tighter ratio would buy nothing on `W` or `S` and would cost a second copy engine.
-/

open scoped BigOperators

theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 161)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 1267650600228229401496703205376 1 basis (fun i => basis i ⟨0, hn⟩) := by
  classical
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p ≤ 57 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  set first : Fin n := ⟨0, hn⟩ with hfirst
  set column : Vector n := fun i => basis i first with hcolumn
  -- Every coordinate of the first column is bounded by `2 ^ 57 - 1`.
  have bound : ∀ i : Fin n, |column i| ≤ (144115188075855871 : Int) := by
    intro i
    have habs := entries i first
    have hle : (column i).natAbs < 144115188075855872 :=
      habs.trans_le (by
        calc 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 57 := Nat.pow_le_pow_right (by omega) width
          _ = 144115188075855872 := by norm_num)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show (column i).natAbs ≤ 144115188075855871 by omega)
  have square_bound : ∀ i : Fin n, column i ^ 2 ≤ (144115188075855871 : Int) ^ 2 := by
    intro i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
  -- The determinant is a nonzero integer, so its root is at least one.
  have detOne : (1 : ℝ) ≤ |(basis.det : ℝ)| := by
    have dint : 1 ≤ basis.det.natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
  have rootOne : (1 : ℝ) ≤ |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) :=
    Real.one_le_rpow detOne (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [hcolumn, hfirst, mul_ite]
  · unfold HermiteLengthBound
    have hnorm : squaredNorm column ≤ 161 * (144115188075855871 : Int) ^ 2 := by
      have hsum : squaredNorm column ≤ ∑ _ : Fin n, (144115188075855871 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => square_bound i
      refine hsum.trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : (n : Int) ≤ 161 := by exact_mod_cast (show n ≤ 161 by omega)
      nlinarith [h]
    have length : Real.sqrt (squaredNorm column : ℝ)
        ≤ ((1267650600228229401496703205376 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hcast : ((squaredNorm column : Int) : ℝ)
          ≤ ((161 * (144115188075855871 : Int) ^ 2 : Int) : ℝ) := by exact_mod_cast hnorm
      refine hcast.trans ?_
      norm_num
    refine length.trans ?_
    calc ((1267650600228229401496703205376 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)
        = ((1267650600228229401496703205376 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rootOne (by positivity)

end HermiteSVP.RiscvChallenge
