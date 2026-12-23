import Submission.GammaCore

/-!
# `WorldRecordGamma` — the scored `HermiteShortVector` wrappers

The submitted gamma is `3878865813611 / 10000000000`, i.e. `sqrt(B_K)` rounded up with
`B_K = 150456`, `K = 8`. The truncated Lagrange-Gauss loop has two exits and this
file covers both with the same `short_core` tail:

* the **reduced** exit, where the output pair is Gauss-reduced and `GammaCore.gamma_bound_int`
  gives the much stronger `|u| ≤ 1.0745699318157235 · |det B|^(1/2)`, rescaled here, and
* the **truncated** exit, where only `|u|² ≤ B_K` is known; since `|det B| ≥ 1` for any
  nonsingular integer matrix, `GD² · |u|² ≤ GD² · B_K ≤ GN² ≤ GN² · |det B|`.
-/

namespace HermiteSVP.WorldRecord

open Riscv

/-- The submitted numerator `a = 3878865813611`. -/
abbrev gammaNum : Nat := 3878865813611

/-- The submitted denominator `b = 10000000000`. -/
abbrev gammaDen : Nat := 10000000000

/-- At cutoff two every admitted precision has `b(p) = 17`. -/
theorem entryBits {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) : riscvDimensionEntryBits p = 17 := by
  interval_cases p <;> rfl

/-- Each basis entry of an eligible cutoff-two input has magnitude at most `M = 131071`. -/
theorem entry_abs_le {p k : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) {basis : Basis k}
    (input : RiscvDimensionInput p basis) (i j : Fin k) :
    |basis i j| ≤ 131071 := by
  obtain ⟨_, entries⟩ := input
  rw [entryBits hp1 hp] at entries
  have h : (basis i j).natAbs < 131072 := entries i j
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.lt_succ_iff.mp h

/-- Each basis entry of an eligible cutoff-two input squares to at most `M² = 131071²`. -/
theorem entry_sq_le {p k : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) {basis : Basis k}
    (input : RiscvDimensionInput p basis) (i j : Fin k) :
    (basis i j) ^ 2 ≤ 17179607041 := by
  have habs := entry_abs_le hp1 hp input i j
  have hnn : (0 : Int) ≤ |basis i j| := abs_nonneg _
  have hsq : (basis i j) ^ 2 = |basis i j| ^ 2 := (sq_abs _).symm
  rw [hsq]
  nlinarith [habs, hnn]

/-! ## `k = 1` -/

set_option linter.unusedVariables false in
/-- At `k = 1` the first (only) column is already short: `a/b > 1` and `|det| ≥ 1`. -/
theorem short_k1 {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector gammaNum gammaDen basis (fun i => basis i 0) := by
  have hdet0 : basis.det ≠ 0 := input.1
  have hdet1 : basis.det = basis 0 0 := Matrix.det_fin_one basis
  refine ⟨?_, ⟨fun _ => 1, ?_⟩, ?_⟩
  · intro h
    apply hdet0
    rw [hdet1]
    simpa using congrFun h (0 : Fin 1)
  · intro i
    simp
  · have hs : squaredNorm (fun i => basis i 0) = basis 0 0 ^ 2 := by
      simp [squaredNorm]
    unfold HermiteLengthBound
    rw [hs, hdet1]
    have hexp : (((1 : Nat) : ℝ))⁻¹ = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    have hc1 : (((basis 0 0 ^ 2 : Int)) : ℝ) = ((basis 0 0 : Int) : ℝ) ^ 2 := by push_cast; ring
    rw [hc1, Real.sqrt_sq_eq_abs]
    have hr : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]
      norm_num
    calc |((basis 0 0 : Int) : ℝ)| = 1 * |((basis 0 0 : Int) : ℝ)| := (one_mul _).symm
      _ ≤ (gammaNum : ℝ) / (gammaDen : ℝ) * |((basis 0 0 : Int) : ℝ)| :=
          mul_le_mul_of_nonneg_right hr (abs_nonneg _)

/-! ## `k = 2` -/

/-- The `Real` tail, shared by both exits: the scored predicate follows from the integer
inequality `b²·|v|² ≤ a²·|det B|`. -/
private theorem short_core (basis : Basis 2) (vec : Vector 2)
    (hvne : vec ≠ 0) (hlat : InLattice basis vec)
    (hint : (10000000000 : Int) ^ 2 * squaredNorm vec ≤ (3878865813611 : Int) ^ 2 * |basis.det|) :
    HermiteShortVector gammaNum gammaDen basis vec := by
  refine ⟨hvne, hlat, ?_⟩
  have hb0 : (0 : ℝ) < (10000000000 : ℝ) ^ 2 := by norm_num
  have hNR : ((squaredNorm vec : Int) : ℝ) * (10000000000 : ℝ) ^ 2
      ≤ (3878865813611 : ℝ) ^ 2 * |((basis.det : Int) : ℝ)| := by
    have h2 : (squaredNorm vec) * (10000000000 : Int) ^ 2
        ≤ (3878865813611 : Int) ^ 2 * |basis.det| := by linarith [hint]
    exact_mod_cast h2
  have key : ((squaredNorm vec : Int) : ℝ)
      ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * |((basis.det : Int) : ℝ)| := by
    have hg : ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2
        = (3878865813611 : ℝ) ^ 2 / (10000000000 : ℝ) ^ 2 := by
      rw [div_pow]; norm_num
    rw [hg, div_mul_eq_mul_div, le_div_iff₀ hb0]
    linarith [hNR]
  unfold HermiteLengthBound
  have hexp : (((2 : Nat) : ℝ))⁻¹ = 1 / (2 : ℝ) := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow]
  calc Real.sqrt ((squaredNorm vec : Int) : ℝ)
      ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * |((basis.det : Int) : ℝ)|) :=
        Real.sqrt_le_sqrt key
    _ = (gammaNum : ℝ) / (gammaDen : ℝ) * Real.sqrt |((basis.det : Int) : ℝ)| := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- The truncated Lagrange-Gauss output is a scored short vector. The hypotheses are exactly
the ghost data `Gauss.run2` produces: the lattice coefficients `(al, be)` of the stored
vector, and a disjunction recording which of the two loop exits fired. -/
theorem short_k2 {p : Nat} (hp2 : 2 ≤ p) (hp : p ≤ 2) (basis : Basis 2)
    (input : RiscvDimensionInput p basis)
    {ux uy al be : Int}
    (hux : ux = al * basis 0 0 + be * basis 0 1)
    (huy : uy = al * basis 1 0 + be * basis 1 1)
    (hpos : 0 < ux ^ 2 + uy ^ 2)
    (hN2 : ux ^ 2 + uy ^ 2 ≤ 34359214082)
    (hexit : ux ^ 2 + uy ^ 2 ≤ 150456 ∨
      ∃ vx vy ga de : Int,
        vx = ga * basis 0 0 + de * basis 0 1 ∧
        vy = ga * basis 1 0 + de * basis 1 1 ∧
        (al * de - be * ga = 1 ∨ al * de - be * ga = -1) ∧
        ux ^ 2 + uy ^ 2 ≤ vx ^ 2 + vy ^ 2 ∧
        -(ux ^ 2 + uy ^ 2) ≤ 2 * (ux * vx + uy * vy) ∧
        2 * (ux * vx + uy * vy) ≤ ux ^ 2 + uy ^ 2)
    (vec : Vector 2) (hvec0 : vec 0 = ux) (hvec1 : vec 1 = uy) :
    HermiteShortVector gammaNum gammaDen basis vec := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp2
  have hdet0 : basis.det ≠ 0 := input.1
  have hdet1 : (1 : Int) ≤ |basis.det| := by
    rcases lt_or_gt_of_ne hdet0 with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hdnn : (0 : Int) ≤ |basis.det| := abs_nonneg _
  have hsq : squaredNorm vec = ux ^ 2 + uy ^ 2 := by
    simp [squaredNorm, Fin.sum_univ_two, hvec0, hvec1]
  -- `vec ≠ 0`
  have hvne : vec ≠ 0 := by
    intro h
    have e0 : ux = 0 := by rw [← hvec0]; simpa using congrFun h (0 : Fin 2)
    have e1 : uy = 0 := by rw [← hvec1]; simpa using congrFun h (1 : Fin 2)
    rw [e0, e1] at hpos
    norm_num at hpos
  -- `InLattice basis vec` with coefficients `![al, be]`
  have hlat : InLattice basis vec := by
    refine ⟨![al, be], ?_⟩
    rw [Fin.forall_fin_two]
    constructor
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvec0, hux]; ring
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hvec1, huy]; ring
  refine short_core basis vec hvne hlat ?_
  rw [hsq]
  rcases hexit with hBK | ⟨vx, vy, ga, de, hvx, hvy, huni, hle, hlo, hhi⟩
  · -- truncated exit: `|u|² ≤ B_K` and `|det B| ≥ 1`
    calc (10000000000 : Int) ^ 2 * (ux ^ 2 + uy ^ 2)
        ≤ (10000000000 : Int) ^ 2 * 150456 := mul_le_mul_of_nonneg_left hBK (by norm_num)
      _ ≤ (3878865813611 : Int) ^ 2 * 1 := by norm_num
      _ ≤ (3878865813611 : Int) ^ 2 * |basis.det| := mul_le_mul_of_nonneg_left hdet1 (by positivity)
  · -- reduced exit: the world-record bound, rescaled to the submitted gamma
    have hint := gamma_bound_int
      (entry_sq_le hp1 hp input 0 0) (entry_sq_le hp1 hp input 1 0)
      (entry_sq_le hp1 hp input 0 1) (entry_sq_le hp1 hp input 1 1)
      hux huy hvx hvy huni hpos hN2 hle hlo hhi
    have hdet2 : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 :=
      Matrix.det_fin_two basis
    have hint' : (10000000000000000 : Int) ^ 2 * (ux ^ 2 + uy ^ 2)
        ≤ (10745699318157235 : Int) ^ 2 * |basis.det| := by
      rw [hdet2]; exact hint
    refine le_of_mul_le_mul_right ?_ (show (0 : Int) < (10000000000000000 : Int) ^ 2 by norm_num)
    calc (10000000000 : Int) ^ 2 * (ux ^ 2 + uy ^ 2) * (10000000000000000 : Int) ^ 2
        = (10000000000 : Int) ^ 2 * ((10000000000000000 : Int) ^ 2 * (ux ^ 2 + uy ^ 2)) := by ring
      _ ≤ (10000000000 : Int) ^ 2 * ((10745699318157235 : Int) ^ 2 * |basis.det|) :=
          mul_le_mul_of_nonneg_left hint' (by positivity)
      _ = ((10000000000 : Int) ^ 2 * (10745699318157235 : Int) ^ 2) * |basis.det| := by ring
      _ ≤ ((3878865813611 : Int) ^ 2 * (10000000000000000 : Int) ^ 2) * |basis.det| :=
          mul_le_mul_of_nonneg_right (by norm_num) hdnn
      _ = (3878865813611 : Int) ^ 2 * |basis.det| * (10000000000000000 : Int) ^ 2 := by ring

end HermiteSVP.WorldRecord
