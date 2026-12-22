import Challenge

namespace HermiteSVP.RiscvChallenge

/-! ## The determinant-balance length certificate

Every admitted basis at cutoff two has entries of magnitude at most `2^17 - 1 = 131071`.
Writing `d = det B`, the program returns either the first basis column `b₁` or the
lattice vector `(d, 0)`, whichever the comparison against `T = 185362` selects.
Both branches satisfy the single integer invariant

  `squaredNorm v ≤ 185362 * |d|`

and `430.5369² = 185362.0315… ≥ 185362`, so `γ = 4305369/10000` is sound. -/

/-- The integer invariant implies the scored real length bound at every `k ≤ 2`.
`|d| ≥ 1` and `1/2 ≤ 1/k`, so `√|d| ≤ |d|^(1/k)`. -/
theorem balanced_short {k : Nat} (hk : 0 < k) (hk2 : k ≤ 2)
    (basis : Basis k) (hdet0 : basis.det ≠ 0)
    (v : Vector k) (hv : v ≠ 0) (hlat : InLattice basis v)
    (hnorm : squaredNorm v ≤ 185362 * |basis.det|) :
    HermiteShortVector 4305369 10000 basis v := by
  refine ⟨hv, hlat, ?_⟩
  have dint : 1 ≤ basis.det.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet0)
  have hdet : (1 : Int) ≤ |basis.det| := by
    rw [← Int.natCast_natAbs]; exact_mod_cast dint
  set D : ℝ := (|basis.det| : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hdet
  have hD0 : (0 : ℝ) ≤ D := le_trans zero_le_one hD1
  have hN : ((squaredNorm v : Int) : ℝ) ≤ 185362 * D := by
    rw [hD]; exact_mod_cast hnorm
  -- √N ≤ √(185362 · D) = √185362 · √D ≤ γ · D^(1/k)
  have step1 : Real.sqrt ((squaredNorm v : Int) : ℝ) ≤ Real.sqrt (185362 * D) :=
    Real.sqrt_le_sqrt hN
  have step2 : Real.sqrt (185362 * D) = Real.sqrt 185362 * Real.sqrt D :=
    Real.sqrt_mul (by norm_num) _
  have step3 : Real.sqrt 185362 ≤ 4305369 / 10000 := by
    rw [show (4305369 / 10000 : ℝ) = Real.sqrt ((4305369 / 10000 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hexp : (1 / 2 : ℝ) ≤ ((k : ℝ))⁻¹ := by
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk2' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
    rw [← one_div]
    exact one_div_le_one_div_of_le hk0 hk2'
  have step4 : Real.sqrt D ≤ D ^ ((k : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hD1 hexp
  have combine : Real.sqrt 185362 * Real.sqrt D ≤ (4305369 / 10000 : ℝ) * D ^ ((k : ℝ))⁻¹ :=
    mul_le_mul step3 step4 (Real.sqrt_nonneg _) (by norm_num)
  unfold HermiteLengthBound
  calc Real.sqrt ((squaredNorm v : Int) : ℝ)
      ≤ Real.sqrt (185362 * D) := step1
    _ = Real.sqrt 185362 * Real.sqrt D := step2
    _ ≤ (4305369 / 10000 : ℝ) * D ^ ((k : ℝ))⁻¹ := combine
    _ = ((4305369 : Nat) : ℝ) / ((10000 : Nat) : ℝ) * D ^ ((k : ℝ))⁻¹ := by norm_num

/-- The first basis column, the fallback output. -/
def col0 {k : Nat} (hk : 0 < k) (basis : Basis k) : Vector k := fun i => basis i ⟨0, hk⟩

theorem col0_inLattice {k : Nat} (hk : 0 < k) (basis : Basis k) :
    InLattice basis (col0 hk basis) := by
  refine ⟨fun j => if j = ⟨0, hk⟩ then 1 else 0, fun i => ?_⟩
  simp [col0, mul_ite]

theorem col0_ne_zero {k : Nat} (hk : 0 < k) (basis : Basis k) (hdet0 : basis.det ≠ 0) :
    col0 hk basis ≠ 0 := by
  intro hzero
  exact hdet0 (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk⟩ (fun i => congrFun hzero i))

end HermiteSVP.RiscvChallenge
