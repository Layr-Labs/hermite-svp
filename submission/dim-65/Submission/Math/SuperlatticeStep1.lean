module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Submission.Math.GaussianPoisson
public import Submission.Math.ProthPrimes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step 1 Superlattice Theory: Theta Bound, Random Prime-Index Markov, Anti-Concentration & `min_rk`

Pure-Mathlib `module` (built directly on `Submission.Math.GaussianPoisson` and
`Submission.Math.ProthPrimes`) formalizing all four Step 1 mathematical ingredients
(`dim65-spec.md §§3, 6, 8`):
1. **`theta3_le_one_add_inv` (`S7`):** 5-line proof of `θ_3(e^{-π a²}) ≤ 1 + 1/a` for all `a > 0`,
   shifted 1D theta bound, and upper-triangular dual Gaussian product bound.
2. **Step 1 Random Prime-Index Superlattice Markov (`e_0 = 7/100`, `δ_0 = 34/100`, `C_p`, `B8`):**
   Exact counting over `z ∈ F_p^k \ {0}` for `M_0(z) = L' + ℤ(B' z / p)`, dual smoothing expectation,
   Markov bound, and exact primal good-vector mass `ρ_G ≥ max(a_0, (1 - T_u) L_low(p) - 1)`.
3. **4-Line `M_0` Minimum-Norm Anti-Concentration (`S9`, `r_min = 1/8`):**
   `Pr_z[∃ v ∈ M_0(z) \ L', ‖v‖ ≤ r_min] ≤ (p / |det B|) * ρ_{1/(ps)}((L')^*) * (√(2πe/k) * r_min)^k`,
   plus certified `≤ 10^{-18}` bound at `k = 65` across all `257 ≤ p ≤ 2^143`.
4. **3-Line `det + 0.99-LLL` `min_rk` Lower Bound (`B3 + S9`):**
   General contrapositive bound (at exact fixed-point LLL Siegel ratio `100/136`, `α = 136/100`) +
   certified 26-dimension (`40 ≤ k ≤ 65`) Light/Heavy `min_rk`, `anticonc ≤ 10^{-18}`,
   `Tier1Safe` (`ρ_H ≤ 2^{18.20} ≪ 2^{22.72}`), and `D_min(H) ≥ 3,000` (`≥ 3,088` at `k = 65`
   for real tower `s_eff ≤ 32`, covering `s_eff ≤ 38` for `40 ≤ k ≤ 63` and `s_eff ≤ 34` for `k = 64`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512

namespace Submission.Math.SuperlatticeStep1

open scoped BigOperators
open Real Matrix Submission.Math.GaussianPoisson

/-! ## Shared Superlattice Predicates -/

/-- Nonzero vectors `z ∈ (ZMod p)^k \ {0}` indexing prime-index superlattices `M_0(z)`. -/
@[expose] public def nonzeroZMod (p k : ℕ) [NeZero p] : Finset (Fin k → ZMod p) :=
  Finset.univ.filter (fun z => z ≠ 0)

/-- Dual superlattice membership predicate: `(B⁻¹)ᵀ w ∈ M_0(z)^* ⇔ ⟨w mod p, z⟩ = 0`. -/
@[expose] public def dualSuperlatticePred {k : ℕ} (p : ℕ)
    (z : Fin k → ZMod p) (w : Fin k → ℤ) : Prop :=
  (∑ i : Fin k, (w i : ZMod p) * z i) = 0

public instance instDecidableDualSuperlatticePred {k p : ℕ}
    (z : Fin k → ZMod p) (w : Fin k → ℤ) : Decidable (dualSuperlatticePred p z w) :=
  inferInstanceAs (Decidable ((∑ i : Fin k, (w i : ZMod p) * z i) = 0))

/-- Primal proper-superlattice membership predicate: `(1/p) B y ∈ M_0(z) \ L'`. -/
@[expose] public def primalSuperlatticeMem {k : ℕ} (p : ℕ)
    (z : Fin k → ZMod p) (y : Fin k → ℤ) : Prop :=
  ∃ m : ZMod p, m ≠ 0 ∧ (fun i => (y i : ZMod p)) = m • z

/-! ## Section 1: 1D Jacobi Theta Bound `θ_3(e^{-π a²}) ≤ 1 + 1/a` (`S7`) & Shifted Extension -/

private theorem summable_exp_neg_pi_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a ^ 2 * (n : ℝ) ^ 2)) := by
  have hpa : 0 < Real.pi * a ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos ha)
  have hr0 : 0 ≤ Real.exp (-(Real.pi * a ^ 2)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(Real.pi * a ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun k : ℕ => Real.exp (-Real.pi * a ^ 2 * (k : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases k with _ | k
      · simp
      · have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    nlinarith
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
  simpa [Int.cast_neg, neg_sq] using hnat

private theorem theta3_le_one_add_inv_of_ge_one {a : ℝ} (ha : 1 ≤ a) :
    (∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * (n : ℝ) ^ 2)) ≤ 1 + 1 / a := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let f : ℤ → ℝ := fun n => Real.exp (-Real.pi * a ^ 2 * (n : ℝ) ^ 2)
  have hf_sum : Summable f := summable_exp_neg_pi_sq ha_pos
  have hf_pos_sum : Summable (fun k : ℕ => f (k : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hf_sum).1
  have hf_neg_sum : Summable (fun k : ℕ => f (-((k : ℤ) + 1))) := by
    have h1 : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr hf_pos_sum
    refine h1.congr fun k => ?_
    dsimp only [f]; congr 1; push_cast; ring
  have hsplit : (∑' n : ℤ, f n) = f 0 + 2 * (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) := by
    rw [tsum_of_nat_of_neg_add_one hf_pos_sum hf_neg_sum, hf_pos_sum.tsum_eq_zero_add]
    have heven : (∑' k : ℕ, f (-((k : ℤ) + 1))) = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) :=
      tsum_congr fun k => by dsimp only [f]; congr 1; push_cast; ring
    rw [heven, Nat.cast_zero]; ring
  have hf0 : f 0 = 1 := by simp [f]
  let r : ℝ := Real.exp (-(Real.pi * a ^ 2))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    have := Real.pi_pos; have := sq_pos_of_pos ha_pos; nlinarith)
  have hgeom : Summable (fun k : ℕ => r * r ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left r
  have htail_le : (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) ≤ r / (1 - r) := by
    have hpt : ∀ k : ℕ, f ((k + 1 : ℕ) : ℤ) ≤ r * r ^ k := by
      intro k
      dsimp only [f, r]
      rw [← pow_succ', ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : (k + 1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
      have hpa : 0 < Real.pi * a ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos ha_pos)
      push_cast
      nlinarith
    have hf1 : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr hf_pos_sum
    calc (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ))
        ≤ ∑' k : ℕ, r * r ^ k := hf1.tsum_le_tsum hpt hgeom
      _ = r * ∑' k : ℕ, r ^ k := tsum_mul_left
      _ = r * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0.le hr1]
      _ = r / (1 - r) := by rw [div_eq_mul_inv]
  have h2r_le : 2 * (r / (1 - r)) ≤ 1 / a := by
    have hexp_ge : 1 + 2 * a ≤ Real.exp (Real.pi * a ^ 2) := by
      have h1 := Real.add_one_le_exp (Real.pi * a ^ 2)
      have hpi := Real.pi_gt_three
      nlinarith
    have hr_inv : r = (Real.exp (Real.pi * a ^ 2))⁻¹ := Real.exp_neg (Real.pi * a ^ 2)
    have hE_pos : 0 < Real.exp (Real.pi * a ^ 2) := Real.exp_pos _
    have hrew : r / (1 - r) = 1 / (Real.exp (Real.pi * a ^ 2) - 1) := by
      rw [hr_inv]
      have hEm1 : Real.exp (Real.pi * a ^ 2) - 1 ≠ 0 := by linarith
      field_simp [hE_pos.ne', hEm1]
    rw [hrew, mul_one_div, div_le_div_iff₀ (by linarith) ha_pos]
    linarith
  rw [hsplit, hf0]
  linarith

/-- **5-Line Jacobi Theta Upper Bound (`S7`):** for every `a > 0`, `θ_3(e^{-π a²}) ≤ 1 + 1 / a`. -/
public theorem theta3_le_one_add_inv {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * (n : ℝ) ^ 2)) ≤ 1 + 1 / a := by
  by_cases ha1 : 1 ≤ a
  · exact theta3_le_one_add_inv_of_ge_one ha1
  · have hlt : a < 1 := not_le.mp ha1
    have hinv_ge : 1 ≤ 1 / a := (one_le_div ha).mpr hlt.le
    have hpois := Real.tsum_exp_neg_mul_int_sq (sq_pos_of_pos ha)
    have hsqrt : (a ^ 2) ^ ((1 : ℝ) / 2) = a := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
    have hrhs_eq : (fun n : ℤ => Real.exp (-Real.pi / a ^ 2 * (n : ℝ) ^ 2)) =
        (fun n : ℤ => Real.exp (-Real.pi * (1 / a) ^ 2 * (n : ℝ) ^ 2)) := by
      ext n; congr 1; field_simp [ha.ne']
    rw [hpois, hsqrt, hrhs_eq]
    have hbd := theta3_le_one_add_inv_of_ge_one hinv_ge
    calc (1 / a) * (∑' n : ℤ, Real.exp (-Real.pi * (1 / a) ^ 2 * (n : ℝ) ^ 2))
        ≤ (1 / a) * (1 + 1 / (1 / a)) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 1 + 1 / a := by field_simp [ha.ne']; ring

/-- **Shifted 1D Theta Bound:** for every `a > 0` and shift `c : ℝ`,
`∑_{n : ℤ} exp(-π a² (n + c)²) ≤ ∑_{n : ℤ} exp(-π a² n²) ≤ 1 + 1 / a`. -/
public theorem shifted_theta3_le_theta3 {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * ((n : ℝ) + c) ^ 2)) ≤
      ∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * (n : ℝ) ^ 2) := by
  have hinv_pos : 0 < ((1 / a ^ 2 : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; positivity
  let b : ℂ := -(Complex.I * (c : ℂ))
  have hpois := Complex.tsum_exp_neg_quadratic hinv_pos b
  have hIb : Complex.I * b = (c : ℂ) := by
    dsimp only [b]; linear_combination -(c : ℂ) * Complex.I_sq
  have hpow : ((1 / a ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((1 / a : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    rw [← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 / a ^ 2)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq ha.le]
  have hRHS_eq :
      (1 / ((1 / a ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        (∑' n : ℤ, Complex.exp (-Real.pi / ((1 / a ^ 2 : ℝ) : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)) =
      ((a * ∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * ((n : ℝ) + c) ^ 2) : ℝ) : ℂ) := by
    rw [hpow, hIb, Complex.ofReal_mul, Complex.ofReal_tsum]
    have h1a : (1 : ℂ) / ((1 / a : ℝ) : ℂ) = (a : ℂ) := by
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      push_cast; field_simp [haC]
    rw [h1a]
    congr 1
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]
    congr 1
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast; field_simp [haC]
  have hLHS_norm :
      ‖∑' n : ℤ, Complex.exp (-Real.pi * ((1 / a ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
          2 * Real.pi * b * (n : ℂ))‖ ≤
        ∑' n : ℤ, Real.exp (-Real.pi * (1 / a) ^ 2 * (n : ℝ) ^ 2) := by
    have hsum_real : Summable (fun n : ℤ => Real.exp (-Real.pi * (1 / a) ^ 2 * (n : ℝ) ^ 2)) :=
      summable_exp_neg_pi_sq (div_pos one_pos ha)
    have hnorm_pt : ∀ n : ℤ,
        ‖Complex.exp (-Real.pi * ((1 / a ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
            2 * Real.pi * b * (n : ℂ))‖ =
          Real.exp (-Real.pi * (1 / a) ^ 2 * (n : ℝ) ^ 2) := by
      intro n
      have harg : -Real.pi * ((1 / a ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ) =
          ((-Real.pi * (1 / a) ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) +
            ((-2 * Real.pi * c * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        dsimp only [b]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
      rw [harg, Complex.norm_exp]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hsum_c : Summable (fun n : ℤ =>
        ‖Complex.exp (-Real.pi * ((1 / a ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
            2 * Real.pi * b * (n : ℂ))‖) := by
      simpa only [hnorm_pt] using hsum_real
    calc _ ≤ ∑' n : ℤ, ‖Complex.exp (-Real.pi * ((1 / a ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
              2 * Real.pi * b * (n : ℂ))‖ := norm_tsum_le_tsum_norm hsum_c
      _ = ∑' n : ℤ, Real.exp (-Real.pi * (1 / a) ^ 2 * (n : ℝ) ^ 2) :=
          tsum_congr hnorm_pt
  have hLHS_eq_dual :
      (∑' n : ℤ, Real.exp (-Real.pi * (1 / a) ^ 2 * (n : ℝ) ^ 2)) =
        a * ∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * (n : ℝ) ^ 2) := by
    have hp := Real.tsum_exp_neg_mul_int_sq (sq_pos_of_pos (div_pos one_pos ha))
    have hsq : ((1 / a) ^ 2) ^ ((1 : ℝ) / 2) = 1 / a := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (div_pos one_pos ha).le]
    rw [hp, hsq]
    have h1a : (1 : ℝ) / (1 / a) = a := one_div_one_div a
    rw [h1a]
    congr 1
    refine tsum_congr fun n => ?_
    congr 1; field_simp [ha.ne']
  have hnorm_rhs :
      ‖((a * ∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * ((n : ℝ) + c) ^ 2) : ℝ) : ℂ)‖ =
        a * ∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * ((n : ℝ) + c) ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg ha.le (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have hineq : a * ∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * ((n : ℝ) + c) ^ 2) ≤
      a * ∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * (n : ℝ) ^ 2) := by
    rw [← hnorm_rhs, ← hRHS_eq, ← hpois, ← hLHS_eq_dual]
    exact hLHS_norm
  exact le_of_mul_le_mul_left hineq ha

public theorem shifted_theta3_le_one_add_inv {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * ((n : ℝ) + c) ^ 2)) ≤ 1 + 1 / a :=
  (shifted_theta3_le_theta3 ha c).trans (theta3_le_one_add_inv ha)

/-- Upper-triangular lattice Gaussian product bound (`S7`): for any upper-triangular `R` with
positive diagonal `R i i > 0` and scale `s > 0`, `ρ_s(R ℤ^k) ≤ ∏ i, (1 + s / R i i)`.
Applied to the dual `(B⁻¹)ᵀ` (whose diagonal entries are `1 / ‖b_i^*‖`), this yields
`ρ_{1/t}((L')^*) ≤ ∏ i, (1 + ‖b_i^*‖ / t)`. -/
public theorem upperTriangular_gaussian_le_prod :
    ∀ {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ),
      R.IsUpperTriangular → (∀ i : Fin k, 0 < R i i) →
      ∀ {s : ℝ}, 0 < s →
        latticeGaussianMass R s 0 ≤ ∏ i : Fin k, (1 + s / R i i)
  | 0, R, _, _, s, _ => by
    unfold latticeGaussianMass
    rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun z hz => absurd (Subsingleton.elim z 0) hz)]
    simp [gaussianRho, vecSqNorm]
  | k + 1, R, hupper, hdiag, s, hs => by
    let Rtail : Matrix (Fin k) (Fin k) ℝ := R.submatrix Fin.succ Fin.succ
    have htail_upper : Rtail.IsUpperTriangular := fun i j hij =>
      hupper (Fin.succ_lt_succ_iff.mpr hij)
    have htail_diag : ∀ i : Fin k, 0 < Rtail i i := fun i => hdiag i.succ
    have hR_det : R.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hupper]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hdiag i).ne'
    have hRt_det : Rtail.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular htail_upper]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (htail_diag i).ne'
    let e : (Fin k → ℤ) × ℤ ≃ (Fin (k + 1) → ℤ) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => ℤ))
    have hsum_full := summable_latticeGaussian R hR_det hs 0
    have hsum_prod : Summable (fun p : (Fin k → ℤ) × ℤ =>
        gaussianRho s (R.mulVec (liftZ (e p)) + 0)) :=
      e.summable_iff.mpr hsum_full
    have hR0 : 0 < R 0 0 := hdiag 0
    have hsplit_norm : ∀ (z' : Fin k → ℤ) (m : ℤ),
        vecSqNorm (R.mulVec (liftZ (e (z', m)))) =
          (R 0 0) ^ 2 * ((m : ℝ) + (∑ j : Fin k, R 0 j.succ * (z' j : ℝ)) / R 0 0) ^ 2 +
            vecSqNorm (Rtail.mulVec (liftZ z')) := by
      intro z' m
      unfold vecSqNorm
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e, Equiv.trans_apply,
          Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.consEquiv_apply, liftZ, Fin.cons_zero,
          Fin.cons_succ]
        have hrew : R 0 0 * (m : ℝ) + ∑ x : Fin k, R 0 x.succ * (z' x : ℝ) =
            R 0 0 * ((m : ℝ) + (∑ x : Fin k, R 0 x.succ * (z' x : ℝ)) / R 0 0) := by
          field_simp [hR0.ne']
        rw [hrew, mul_pow]
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e, Equiv.trans_apply,
          Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.consEquiv_apply, liftZ, Fin.cons_zero,
          Fin.cons_succ, Rtail, Matrix.submatrix_apply]
        have hzero : R i.succ 0 = 0 := hupper (Fin.succ_pos i)
        rw [hzero, zero_mul, zero_add]
    have hinner : ∀ z' : Fin k → ℤ,
        (∑' m : ℤ, gaussianRho s (R.mulVec (liftZ (e (z', m))) + 0)) ≤
          (1 + s / R 0 0) * gaussianRho s (Rtail.mulVec (liftZ z') + 0) := by
      intro z'
      let c0 : ℝ := (∑ j : Fin k, R 0 j.succ * (z' j : ℝ)) / R 0 0
      have hfac : ∀ m : ℤ, gaussianRho s (R.mulVec (liftZ (e (z', m))) + 0) =
          Real.exp (-Real.pi * (R 0 0 / s) ^ 2 * ((m : ℝ) + c0) ^ 2) *
            gaussianRho s (Rtail.mulVec (liftZ z') + 0) := by
        intro m
        simp only [add_zero, gaussianRho, hsplit_norm, ← Real.exp_add]
        congr 1; dsimp only [c0]; field_simp [hs.ne']; ring
      simp_rw [hfac, tsum_mul_right]
      have hbd := shifted_theta3_le_one_add_inv (div_pos hR0 hs) c0
      have h1div : 1 / (R 0 0 / s) = s / R 0 0 := one_div_div (R 0 0) s
      rw [h1div] at hbd
      exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    have houter_sum : Summable (fun z' : Fin k → ℤ =>
        ∑' m : ℤ, gaussianRho s (R.mulVec (liftZ (e (z', m))) + 0)) :=
      ((summable_prod_of_nonneg fun _ => (Real.exp_pos _).le).mp hsum_prod).2
    have htail_sum := (summable_latticeGaussian Rtail hRt_det hs 0).mul_left (1 + s / R 0 0)
    calc latticeGaussianMass R s 0
        = ∑' p : (Fin k → ℤ) × ℤ, gaussianRho s (R.mulVec (liftZ (e p)) + 0) :=
          (e.tsum_eq _).symm
      _ = ∑' z' : Fin k → ℤ, ∑' m : ℤ, gaussianRho s (R.mulVec (liftZ (e (z', m))) + 0) :=
          hsum_prod.tsum_prod
      _ ≤ ∑' z' : Fin k → ℤ, (1 + s / R 0 0) * gaussianRho s (Rtail.mulVec (liftZ z') + 0) :=
          houter_sum.tsum_le_tsum hinner htail_sum
      _ = (1 + s / R 0 0) * latticeGaussianMass Rtail s 0 := tsum_mul_left
      _ ≤ (1 + s / R 0 0) * ∏ i : Fin k, (1 + s / Rtail i i) :=
          mul_le_mul_of_nonneg_left (upperTriangular_gaussian_le_prod Rtail htail_upper htail_diag hs)
            (by positivity)
      _ = ∏ i : Fin (k + 1), (1 + s / R i i) := by rw [Fin.prod_univ_succ]; rfl

/-! ## Section 2: Step 1 Random Prime-Index Superlattice Markov Bound & `B8` Good-Mass Bound -/

/-- Exact equivalence between modular orthogonality `dualSuperlatticePred` and integrality of
`⟨(B⁻¹)ᵀ w, (1/p) B z⟩`. -/
public theorem mem_dual_superlattice_iff {k p : ℕ} (hp : p ≠ 0)
    (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0) (w z : Fin k → ℤ) :
    dualSuperlatticePred p (fun i => (z i : ZMod p)) w ↔
      ∃ m : ℤ, ((B⁻¹)ᵀ *ᵥ liftZ w) ⬝ᵥ (((1 : ℝ) / (p : ℝ)) • (B *ᵥ liftZ z)) = (m : ℝ) := by
  have hinv : Bᵀ * (B⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.transpose_one]
  have hinner : ((B⁻¹)ᵀ *ᵥ liftZ w) ⬝ᵥ (B *ᵥ liftZ z) = liftZ w ⬝ᵥ liftZ z := by
    calc ((B⁻¹)ᵀ *ᵥ liftZ w) ⬝ᵥ (B *ᵥ liftZ z)
        = ((B⁻¹)ᵀ *ᵥ liftZ w) ᵥ* B ⬝ᵥ liftZ z := Matrix.dotProduct_mulVec _ _ _
      _ = (Bᵀ *ᵥ ((B⁻¹)ᵀ *ᵥ liftZ w)) ⬝ᵥ liftZ z := by rw [← Matrix.mulVec_transpose B]
      _ = ((Bᵀ * (B⁻¹)ᵀ) *ᵥ liftZ w) ⬝ᵥ liftZ z := by rw [Matrix.mulVec_mulVec]
      _ = liftZ w ⬝ᵥ liftZ z := by rw [hinv, Matrix.one_mulVec]
  have hdot : ((B⁻¹)ᵀ *ᵥ liftZ w) ⬝ᵥ (((1 : ℝ) / (p : ℝ)) • (B *ᵥ liftZ z)) =
      ((∑ i : Fin k, w i * z i : ℤ) : ℝ) / (p : ℝ) := by
    rw [dotProduct_smul, smul_eq_mul, hinner, one_div_mul_eq_div]
    congr 1; simp [dotProduct, liftZ]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · intro h0
    have hcast : ((∑ i : Fin k, w i * z i : ℤ) : ZMod p) = 0 := by
      simpa [dualSuperlatticePred] using h0
    have hdvd : (p : ℤ) ∣ ∑ i : Fin k, w i * z i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    rcases hdvd with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hdot, hm]; push_cast; field_simp [hpR]
  · rintro ⟨m, hm⟩
    rw [hdot] at hm
    have heqR : ((∑ i : Fin k, w i * z i : ℤ) : ℝ) = ((p : ℤ) * m : ℤ) := by
      have := (div_eq_iff hpR).mp hm; rw [this]; push_cast; ring
    have heqZ : (∑ i : Fin k, w i * z i : ℤ) = (p : ℤ) * m := Int.cast_injective heqR
    have hcast : ((∑ i : Fin k, w i * z i : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨m, heqZ⟩
    simpa [dualSuperlatticePred] using hcast

public theorem card_nonzeroZMod {p k : ℕ} [NeZero p] :
    (nonzeroZMod p k).card = p ^ k - 1 := by
  have h0 : (0 : Fin k → ZMod p) ∈ (Finset.univ : Finset (Fin k → ZMod p)) := Finset.mem_univ _
  have heq : nonzeroZMod p k = Finset.univ.erase (0 : Fin k → ZMod p) := by
    ext z; simp [nonzeroZMod, Finset.mem_erase]
  rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fun,
    ZMod.card p, Fintype.card_fin]

/-- Exact hyperplane count over `(ZMod p)^k \ {0}`: if `u ≠ 0` and `p` is prime, then
`#{z ≠ 0 | ⟨u, z⟩ = 0} = p^(k - 1) - 1`. -/
public theorem card_orth_nonzero {p k : ℕ} (hp : Nat.Prime p) (_hk : 1 ≤ k)
    (u : Fin k → ZMod p) (hu : u ≠ 0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ((nonzeroZMod p k).filter fun z => (∑ i : Fin k, u i * z i) = 0).card = p ^ (k - 1) - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin k, u i0 ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  let H : Finset (Fin k → ZMod p) := Finset.univ.filter (fun z => (∑ i : Fin k, u i * z i) = 0)
  have hH_card : H.card = p ^ (k - 1) := by
    let f : ({i : Fin k // i ≠ i0} → ZMod p) → (Fin k → ZMod p) :=
      fun g i =>
        if h : i = i0 then
          -(u i0)⁻¹ * ∑ j : {j : Fin k // j ≠ i0}, u j.val * g j
        else g ⟨i, h⟩
    have hf_mem : ∀ g, f g ∈ H := by
      intro g
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h0 : u i0 * f g i0 = -(∑ j : {j : Fin k // j ≠ i0}, u j.val * g j) := by
        simp only [f, ↓reduceDIte]
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hi0, neg_one_mul]
      have hrest : (∑ x ∈ Finset.univ.erase i0, u x * f g x) =
          ∑ j : {j : Fin k // j ≠ i0}, u j.val * g j := by
        refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
          (fun x hx => by have hne : x ≠ i0 := (Finset.mem_erase.mp hx).1; simp [f, hne])
      rw [h0, hrest, neg_add_cancel]
    have hf_inj : Function.Injective f := by
      intro g1 g2 heq; ext ⟨i, hi⟩; simpa [f, hi] using congrFun heq i
    have hf_surj : ∀ z ∈ H, ∃ g, f g = z := by
      intro z hz
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨fun j => z j.val, ?_⟩
      ext i
      by_cases hi : i = i0
      · subst i; simp only [f, ↓reduceDIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hz
        have hrest : (∑ j : {j : Fin k // j ≠ i0}, u j.val * z j.val) =
            ∑ x ∈ Finset.univ.erase i0, u x * z x := by
          refine (Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hrest]
        have hmul : u i0 * z i0 = -(∑ x ∈ Finset.univ.erase i0, u x * z x) :=
          eq_neg_of_add_eq_zero_left hz
        calc -(u i0)⁻¹ * (∑ x ∈ Finset.univ.erase i0, u x * z x)
            = (u i0)⁻¹ * -(∑ x ∈ Finset.univ.erase i0, u x * z x) := by ring
          _ = (u i0)⁻¹ * (u i0 * z i0) := by rw [hmul]
          _ = z i0 := by rw [← mul_assoc, inv_mul_cancel₀ hi0, one_mul]
      · simp [f, hi]
    have hcard_eq : H.card = Fintype.card ({i : Fin k // i ≠ i0} → ZMod p) := by
      symm; rw [← Finset.card_univ]
      exact Finset.card_bij (fun g _ => f g) (fun g _ => hf_mem g)
        (fun _ _ _ _ h => hf_inj h)
        (fun z hz => by obtain ⟨g, hg⟩ := hf_surj z hz; exact ⟨g, Finset.mem_univ _, hg⟩)
    rw [hcard_eq, Fintype.card_fun, ZMod.card p, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have h0_mem : (0 : Fin k → ZMod p) ∈ H := by simp [H]
  have heq : (nonzeroZMod p k).filter (fun z => (∑ i : Fin k, u i * z i) = 0) = H.erase 0 := by
    ext z; simp [nonzeroZMod, H, Finset.mem_erase, and_comm]
  rw [heq, Finset.card_erase_of_mem h0_mem, hH_card]

/-- **Step 1 Superlattice Dual-Smoothing Expectation Bound:**
For any prime `p`, `k ≥ 1`, and nonnegative summable `f : (Fin k → ℤ) → ℝ`,
averaging `∑'_{w : w · z ≡ 0} f w` over `z ∈ (ZMod p)^k \ {0}` is bounded by
`∑'_u f (p • u) + (1 / p) * ∑'_w f w`. -/
public theorem superlattice_dual_expectation {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (f : (Fin k → ℤ) → ℝ) (hf_nn : ∀ w, 0 ≤ f w) (hf_sum : Summable f) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (∑ z ∈ nonzeroZMod p k,
        ∑' w : Fin k → ℤ, if dualSuperlatticePred p z w then f w else 0) /
        ((p ^ k - 1 : ℕ) : ℝ) ≤
      (∑' u : Fin k → ℤ, f (fun i => (p : ℤ) * u i)) + (1 / (p : ℝ)) * (∑' w : Fin k → ℤ, f w) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpk_ge : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hden_pos : (0 : ℝ) < ((p ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p ^ k - 1 by omega)
  have hsum_z : ∀ z : Fin k → ZMod p,
      Summable (fun w : Fin k → ℤ => if dualSuperlatticePred p z w then f w else 0) := fun z =>
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact hf_nn w; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact hf_nn w]) hf_sum
  have hswap :
      (∑ z ∈ nonzeroZMod p k, ∑' w : Fin k → ℤ, if dualSuperlatticePred p z w then f w else 0) =
        ∑' w : Fin k → ℤ, ∑ z ∈ nonzeroZMod p k, if dualSuperlatticePred p z w then f w else 0 :=
    (Summable.tsum_finsetSum fun z _ => hsum_z z).symm
  rw [hswap, ← tsum_div_const]
  let g1 : (Fin k → ℤ) → ℝ := fun w => if (fun i => (w i : ZMod p)) = 0 then f w else 0
  let g2 : (Fin k → ℤ) → ℝ := fun w => (1 / (p : ℝ)) * f w
  have hg1_sum : Summable g1 :=
    Summable.of_nonneg_of_le (fun w => by dsimp [g1]; split_ifs <;> [exact hf_nn w; exact le_rfl])
      (fun w => by dsimp [g1]; split_ifs <;> [exact le_rfl; exact hf_nn w]) hf_sum
  have hg2_sum : Summable g2 := hf_sum.mul_left (1 / (p : ℝ))
  have hpt : ∀ w : Fin k → ℤ,
      (∑ z ∈ nonzeroZMod p k, if dualSuperlatticePred p z w then f w else 0) /
          ((p ^ k - 1 : ℕ) : ℝ) ≤ g1 w + g2 w := by
    intro w
    let u : Fin k → ZMod p := fun i => (w i : ZMod p)
    have hsum_card :
        (∑ z ∈ nonzeroZMod p k, if dualSuperlatticePred p z w then f w else 0) =
          (((nonzeroZMod p k).filter fun z => (∑ i : Fin k, u i * z i) = 0).card : ℝ) * f w := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hsum_card]
    by_cases hu0 : u = 0
    · have hfilt : (nonzeroZMod p k).filter (fun z => (∑ i : Fin k, u i * z i) = 0) =
          nonzeroZMod p k := by
        ext z; simp [hu0]
      rw [hfilt, card_nonzeroZMod, mul_div_cancel_left₀ _ hden_pos.ne']
      dsimp only [g1, g2]
      rw [show (fun i : Fin k => (w i : ZMod p)) = u from rfl]
      simp only [hu0, ↓reduceIte]
      have : 0 ≤ (1 / (p : ℝ)) * f w := mul_nonneg (by positivity) (hf_nn w)
      linarith
    · rw [card_orth_nonzero hp hk u hu0]
      dsimp only [g1, g2]
      rw [show (fun i : Fin k => (w i : ZMod p)) = u from rfl]
      simp only [hu0, ↓reduceIte, zero_add]
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hf_nn w)
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      rw [div_le_div_iff₀ hden_pos hpR, one_mul]
      have hnat : (p ^ (k - 1) - 1) * p ≤ p ^ k - 1 := by
        have hpow : p ^ (k - 1) * p = p ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        have h1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
        have h2 : p ≤ p ^ k := by
          have := Nat.pow_le_pow_right hp.pos hk; simpa using this
        zify [h1, h2, (show 1 ≤ p ^ k by omega)]
        have hp_le : (p : ℤ) ≥ 2 := by exact_mod_cast hp.two_le
        have hpowZ : (p : ℤ) ^ (k - 1) * (p : ℤ) = (p : ℤ) ^ k := by exact_mod_cast hpow
        nlinarith
      exact_mod_cast hnat
  have hsum_lhs : Summable (fun w : Fin k → ℤ =>
      (∑ z ∈ nonzeroZMod p k, if dualSuperlatticePred p z w then f w else 0) /
        ((p ^ k - 1 : ℕ) : ℝ)) :=
    (summable_sum fun z _ => hsum_z z).div_const _
  have hle := hsum_lhs.tsum_le_tsum hpt (hg1_sum.add hg2_sum)
  rw [hg1_sum.tsum_add hg2_sum, tsum_mul_left] at hle
  have hg1_eq : (∑' w : Fin k → ℤ, g1 w) = ∑' u : Fin k → ℤ, f (fun i => (p : ℤ) * u i) := by
    let emb : (Fin k → ℤ) → (Fin k → ℤ) := fun u i => (p : ℤ) * u i
    have hemb_inj : Function.Injective emb := by
      intro u1 u2 heq; ext i
      have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact mul_left_cancel₀ hpZ (congrFun heq i)
    have hsupp : ∀ w : Fin k → ℤ, w ∉ Set.range emb → g1 w = 0 := by
      intro w hw; dsimp only [g1]
      split_ifs with hz
      · exfalso; apply hw
        have hdvd : ∀ i : Fin k, (p : ℤ) ∣ w i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (w i) p).mp (congrFun hz i)
        exact ⟨fun i => (hdvd i).choose, funext fun i => ((hdvd i).choose_spec).symm⟩
      · rfl
    have heq_range : (∑' u : Fin k → ℤ, g1 (emb u)) = ∑' w : Fin k → ℤ, g1 w :=
      hemb_inj.tsum_eq fun w hw => by
        by_contra hnr; exact hw (hsupp w hnr)
    rw [← heq_range]
    refine tsum_congr fun u => ?_
    dsimp only [g1, emb]
    have hz : (fun i : Fin k => (((p : ℤ) * u i : ℤ) : ZMod p)) = 0 := by ext i; simp
    simp only [hz, ↓reduceIte]
  rw [← hg1_eq]
  exact hle

/-- **Step 1 Superlattice Markov Bound (`e_0 = 7/100`, `δ_0 = 34/100`):**
If the dual expectation upper bound is `≤ δ₀ * e₀`, then at most a `δ₀`-fraction of nonzero
`z ∈ (ZMod p)^k \ {0}` have dual smoothing mass strictly exceeding `e₀`. -/
public theorem superlattice_dual_markov {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (f : (Fin k → ℤ) → ℝ) (hf_nn : ∀ w, 0 ≤ f w) (hf_sum : Summable f)
    {e0 δ0 : ℝ} (he0 : 0 < e0)
    (hE : (∑' u : Fin k → ℤ, f (fun i => (p : ℤ) * u i)) +
        (1 / (p : ℝ)) * (∑' w : Fin k → ℤ, f w) ≤ δ0 * e0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (((nonzeroZMod p k).filter fun z =>
        e0 < ∑' w : Fin k → ℤ, if dualSuperlatticePred p z w then f w else 0).card : ℝ) /
      ((p ^ k - 1 : ℕ) : ℝ) ≤ δ0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpk_ge : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hden_pos : (0 : ℝ) < ((p ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p ^ k - 1 by omega)
  let S := (nonzeroZMod p k).filter fun z =>
    e0 < ∑' w : Fin k → ℤ, if dualSuperlatticePred p z w then f w else 0
  have hS_le : (S.card : ℝ) * e0 ≤
      ∑ z ∈ nonzeroZMod p k, ∑' w : Fin k → ℤ, if dualSuperlatticePred p z w then f w else 0 := by
    calc (S.card : ℝ) * e0
        = ∑ _z ∈ S, e0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, ∑' w : Fin k → ℤ, if dualSuperlatticePred p z w then f w else 0 :=
          Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2.le
      _ ≤ ∑ z ∈ nonzeroZMod p k,
            ∑' w : Fin k → ℤ, if dualSuperlatticePred p z w then f w else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ =>
            tsum_nonneg fun w => by split_ifs <;> [exact hf_nn w; exact le_rfl]
  have hexp := (superlattice_dual_expectation hp hk f hf_nn hf_sum).trans hE
  have h1 : (S.card : ℝ) * e0 / ((p ^ k - 1 : ℕ) : ℝ) ≤ δ0 * e0 :=
    (div_le_div_of_nonneg_right hS_le hden_pos.le).trans hexp
  rw [mul_div_right_comm] at h1
  exact le_of_mul_le_mul_right h1 he0

/-- **Exact `B8` Primal Good-Vector Mass Bound (`(1 - T_u) L_low(p) - 1`):**
Given `L_low ≤ ρ_t(L')` and tail bound `ρ_t(L' \ B(0, R)) ≤ T_u * ρ_t(L')`, the nonzero good
short-vector mass satisfies `(1 - T_u) * L_low - 1 ≤ ρ_G`. -/
public theorem primal_good_mass_ge {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0)
    {t R T_u L_low : ℝ} (ht : 0 < t) (hTu1 : T_u ≤ 1)
    (hL : L_low ≤ latticeGaussianMass B t 0)
    (htail : (∑' z : Fin k → ℤ,
        if R ^ 2 < vecSqNorm (B.mulVec (liftZ z)) then
          gaussianRho t (B.mulVec (liftZ z)) else 0) ≤
        T_u * latticeGaussianMass B t 0) :
    (1 - T_u) * L_low - 1 ≤
      ∑' z : Fin k → ℤ,
        if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ R ^ 2 then
          gaussianRho t (B.mulVec (liftZ z)) else 0 := by
  let g : (Fin k → ℤ) → ℝ := fun z => gaussianRho t (B.mulVec (liftZ z))
  have hg_sum : Summable g := by simpa [g] using summable_latticeGaussian B hdet ht 0
  have hg_nn : ∀ z, 0 ≤ g z := fun _ => (Real.exp_pos _).le
  let g0 : (Fin k → ℤ) → ℝ := fun z => if z = 0 then 1 else 0
  let gG : (Fin k → ℤ) → ℝ := fun z => if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ R ^ 2 then g z else 0
  let gT : (Fin k → ℤ) → ℝ := fun z => if R ^ 2 < vecSqNorm (B.mulVec (liftZ z)) then g z else 0
  have hg0_sum : Summable g0 :=
    summable_of_ne_finset_zero (s := {0}) fun z hz => ite_eq_right (Finset.notMem_singleton.mp hz)
  have hgG_sum : Summable gG :=
    Summable.of_nonneg_of_le (fun z => by dsimp [gG]; split_ifs <;> [exact hg_nn z; exact le_rfl])
      (fun z => by dsimp [gG]; split_ifs <;> [exact le_rfl; exact hg_nn z]) hg_sum
  have hgT_sum : Summable gT :=
    Summable.of_nonneg_of_le (fun z => by dsimp [gT]; split_ifs <;> [exact hg_nn z; exact le_rfl])
      (fun z => by dsimp [gT]; split_ifs <;> [exact le_rfl; exact hg_nn z]) hg_sum
  have hle_pt : ∀ z : Fin k → ℤ, g z ≤ g0 z + gG z + gT z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have hzero : vecSqNorm (B.mulVec (liftZ (0 : Fin k → ℤ))) = 0 := by
        have : liftZ (0 : Fin k → ℤ) = 0 := by ext i; simp [liftZ]
        simp [this, vecSqNorm]
      have hg0_val : g 0 = 1 := by simp [g, gaussianRho, hzero]
      dsimp only [g0, gG, gT]
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, hg0_val]
      have : 0 ≤ (if R ^ 2 < vecSqNorm (B *ᵥ liftZ (0 : Fin k → ℤ)) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      linarith
    · by_cases hle : vecSqNorm (B.mulVec (liftZ z)) ≤ R ^ 2
      · have hnot : ¬ R ^ 2 < vecSqNorm (B.mulVec (liftZ z)) := not_lt.mpr hle
        simp [g0, gG, gT, hz, hle, hnot]
      · have hgt : R ^ 2 < vecSqNorm (B.mulVec (liftZ z)) := not_le.mp hle
        simp [g0, gG, gT, hz, hle, hgt]
  have htsum_le : latticeGaussianMass B t 0 ≤ 1 + (∑' z, gG z) + (∑' z, gT z) := by
    have h1 := hg_sum.tsum_le_tsum hle_pt ((hg0_sum.add hgG_sum).add hgT_sum)
    rw [(hg0_sum.add hgG_sum).tsum_add hgT_sum, hg0_sum.tsum_add hgG_sum] at h1
    have h0 : (∑' z : Fin k → ℤ, g0 z) = 1 := by simp [g0]
    rw [h0] at h1
    simpa [latticeGaussianMass, g] using h1
  have h1Tu : 0 ≤ 1 - T_u := by linarith
  have hstep : (1 - T_u) * L_low ≤ (1 - T_u) * latticeGaussianMass B t 0 :=
    mul_le_mul_of_nonneg_left hL h1Tu
  linarith

/-! ## Section 3: 4-Line `M_0` Minimum-Norm Anti-Concentration Lemma (`S9`, `r_min = 1/8`) -/

/-- Exact 1D-line count over `(ZMod p)^k \ {0}`: for prime `p` and `u ≠ 0`,
`#{z ≠ 0 | ∃ m ≠ 0, u = m • z} = p - 1`. -/
public theorem card_line_nonzero {p k : ℕ} (hp : Nat.Prime p)
    (u : Fin k → ZMod p) (hu : u ≠ 0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ((nonzeroZMod p k).filter fun z => ∃ m : ZMod p, m ≠ 0 ∧ u = m • z).card = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let S := (nonzeroZMod p k).filter fun z => ∃ m : ZMod p, m ≠ 0 ∧ u = m • z
  let U := (Finset.univ : Finset (ZMod p)).erase 0
  have hU_card : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have hbij : U.card = S.card := by
    refine Finset.card_bij (fun m _ => m⁻¹ • u) ?_ ?_ ?_
    · intro m hm
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      have hne : m⁻¹ • u ≠ 0 := by
        intro h0
        have := congrArg (fun v => m • v) h0
        rw [smul_smul, mul_inv_cancel₀ hm0, one_smul, smul_zero] at this
        exact hu this
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        ⟨m, hm0, by rw [smul_smul, mul_inv_cancel₀ hm0, one_smul]⟩⟩
    · intro m1 hm1 m2 hm2 heq
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu (funext h)
      have hci : m1⁻¹ * u i = m2⁻¹ * u i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun heq i
      exact inv_injective (mul_right_cancel₀ hi hci)
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨_, m, hm0, hmz⟩
      refine ⟨m, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ _⟩, ?_⟩
      rw [hmz, smul_smul, inv_mul_cancel₀ hm0, one_smul]
  rw [← hbij, hU_card]

open Classical in
/-- **4-Line `M_0` Minimum-Norm Anti-Concentration Lemma (`S9`):**
For any prime `p`, `1 ≤ k`, invertible `B : Matrix (Fin k) (Fin k) ℝ`, and `r_min > 0`, with
`s = r_min * √(2π / k)`:
```
Pr_{z ≠ 0}[∃ v ∈ M_0(z) \ L', ‖v‖ ≤ r_min]
  ≤ (p / |det B|) * ρ_{1/(p s)}((L')^*) * (√(2π e / k) * r_min)^k.
``` -/
public theorem superlattice_anticoncentration {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0) {r_min : ℝ} (hr : 0 < r_min) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    let s : ℝ := r_min * Real.sqrt (2 * Real.pi / (k : ℝ))
    (((nonzeroZMod p k).filter fun z =>
        ∃ y : Fin k → ℤ, primalSuperlatticeMem p z y ∧
          vecSqNorm (((1 : ℝ) / (p : ℝ)) • (B.mulVec (liftZ y))) ≤ r_min ^ 2).card : ℝ) /
        ((p ^ k - 1 : ℕ) : ℝ) ≤
      ((p : ℝ) / |B.det|) * latticeGaussianMass (B⁻¹)ᵀ (1 / ((p : ℝ) * s)) 0 *
        (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * r_min) ^ k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro s
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hs_pos : 0 < s := mul_pos hr (Real.sqrt_pos.mpr (by positivity))
  have hpk_ge : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hden_pos : (0 : ℝ) < ((p ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p ^ k - 1 by omega)
  let Bdiv : Matrix (Fin k) (Fin k) ℝ := ((1 : ℝ) / (p : ℝ)) • B
  have hBdiv_det : Bdiv.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero hp_pos.ne')) hdet
  let g : (Fin k → ℤ) → ℝ := fun y =>
    Real.exp ((k : ℝ) / 2) * gaussianRho s (Bdiv.mulVec (liftZ y))
  have hg_sum : Summable g := by
    simpa [g] using (summable_latticeGaussian Bdiv hBdiv_det hs_pos 0).mul_left (Real.exp ((k : ℝ) / 2))
  have hg_nn : ∀ y, 0 ≤ g y := fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h1_le_g : ∀ y : Fin k → ℤ,
      vecSqNorm (((1 : ℝ) / (p : ℝ)) • (B.mulVec (liftZ y))) ≤ r_min ^ 2 → 1 ≤ g y := by
    intro y hy
    have hsmul : Bdiv.mulVec (liftZ y) = ((1 : ℝ) / (p : ℝ)) • (B.mulVec (liftZ y)) := by
      simp [Bdiv, Matrix.smul_mulVec]
    rw [← hsmul] at hy
    dsimp only [g, gaussianRho]
    rw [← Real.exp_add]
    have hsq : s ^ 2 = r_min ^ 2 * (2 * Real.pi / (k : ℝ)) := by
      dsimp only [s]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hexp_nn : 0 ≤ (k : ℝ) / 2 + (-Real.pi * vecSqNorm (Bdiv.mulVec (liftZ y)) / s ^ 2) := by
      rw [hsq]
      have hdiv : Real.pi * vecSqNorm (Bdiv.mulVec (liftZ y)) /
          (r_min ^ 2 * (2 * Real.pi / (k : ℝ))) ≤ (k : ℝ) / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hrhs : (k : ℝ) / 2 * (r_min ^ 2 * (2 * Real.pi / (k : ℝ))) = Real.pi * r_min ^ 2 := by
          field_simp [hk_pos.ne']
        rw [hrhs]
        exact mul_le_mul_of_nonneg_left hy Real.pi_pos.le
      have hneg : -Real.pi * vecSqNorm (Bdiv.mulVec (liftZ y)) /
          (r_min ^ 2 * (2 * Real.pi / (k : ℝ))) =
          -(Real.pi * vecSqNorm (Bdiv.mulVec (liftZ y)) /
            (r_min ^ 2 * (2 * Real.pi / (k : ℝ)))) := by ring
      linarith
    exact Real.one_le_exp hexp_nn
  let Bad := (nonzeroZMod p k).filter fun z =>
    ∃ y : Fin k → ℤ, primalSuperlatticeMem p z y ∧
      vecSqNorm (((1 : ℝ) / (p : ℝ)) • (B.mulVec (liftZ y))) ≤ r_min ^ 2
  have hsum_z : ∀ z : Fin k → ZMod p,
      Summable (fun y : Fin k → ℤ => if primalSuperlatticeMem p z y then g y else 0) := fun z =>
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hg_nn y; exact le_rfl])
      (fun y => by split_ifs <;> [exact le_rfl; exact hg_nn y]) hg_sum
  have hbad_le : (Bad.card : ℝ) ≤
      ∑ z ∈ nonzeroZMod p k, ∑' y : Fin k → ℤ, if primalSuperlatticeMem p z y then g y else 0 := by
    calc (Bad.card : ℝ)
        = ∑ _z ∈ Bad, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ Bad, ∑' y : Fin k → ℤ, if primalSuperlatticeMem p z y then g y else 0 := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨y0, hy0_mem, hy0_le⟩ := (Finset.mem_filter.mp hz).2
          have h1 : 1 ≤ if primalSuperlatticeMem p z y0 then g y0 else 0 := by
            simp only [hy0_mem, ↓reduceIte]; exact h1_le_g y0 hy0_le
          exact h1.trans (Summable.le_tsum (hsum_z z) y0 fun y _ => by
            split_ifs <;> [exact hg_nn y; exact le_rfl])
      _ ≤ ∑ z ∈ nonzeroZMod p k,
            ∑' y : Fin k → ℤ, if primalSuperlatticeMem p z y then g y else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ =>
            tsum_nonneg fun y => by split_ifs <;> [exact hg_nn y; exact le_rfl]
  have hswap :
      (∑ z ∈ nonzeroZMod p k, ∑' y : Fin k → ℤ, if primalSuperlatticeMem p z y then g y else 0) =
        ∑' y : Fin k → ℤ, ∑ z ∈ nonzeroZMod p k, if primalSuperlatticeMem p z y then g y else 0 :=
    (Summable.tsum_finsetSum fun z _ => hsum_z z).symm
  have htsum_bound :
      (∑' y : Fin k → ℤ, ∑ z ∈ nonzeroZMod p k, if primalSuperlatticeMem p z y then g y else 0) ≤
        ((p - 1 : ℕ) : ℝ) * ∑' y : Fin k → ℤ, g y := by
    rw [← tsum_mul_left]
    refine (summable_sum fun z _ => hsum_z z).tsum_le_tsum (fun y => ?_) (hg_sum.mul_left _)
    let u : Fin k → ZMod p := fun i => (y i : ZMod p)
    have hcard_eq :
        (∑ z ∈ nonzeroZMod p k, if primalSuperlatticeMem p z y then g y else 0) =
          (((nonzeroZMod p k).filter fun z => ∃ m : ZMod p, m ≠ 0 ∧ u = m • z).card : ℝ) * g y := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      apply congrArg (fun n : ℝ => n * g y)
      apply congrArg (Nat.cast (R := ℝ))
      apply congrArg Finset.card
      ext z
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [hcard_eq]
    by_cases hu0 : u = 0
    · have hempty : ((nonzeroZMod p k).filter fun z => ∃ m : ZMod p, m ≠ 0 ∧ u = m • z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z hz ⟨m, hm0, hmz⟩
        have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
        have : Fact (Nat.Prime p) := ⟨hp⟩
        have hz_eq : z = 0 := by
          have := congrArg (fun v => m⁻¹ • v) hmz
          rw [hu0, smul_zero, smul_smul, inv_mul_cancel₀ hm0, one_smul] at this
          exact this.symm
        exact hz0 hz_eq
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (hg_nn y)
    · rw [card_line_nonzero hp u hu0]
  have hrat : ((p - 1 : ℕ) : ℝ) / ((p ^ k - 1 : ℕ) : ℝ) ≤ 1 / (p : ℝ) ^ (k - 1) := by
    rw [div_le_div_iff₀ hden_pos (pow_pos hp_pos _), one_mul]
    have hnat : (p - 1) * p ^ (k - 1) ≤ p ^ k - 1 := by
      have hpow : p * p ^ (k - 1) = p ^ k := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
      have h1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
      zify [hp.pos, (show 1 ≤ p ^ k by omega)]
      have hpowZ : (p : ℤ) * (p : ℤ) ^ (k - 1) = (p : ℤ) ^ k := by exact_mod_cast hpow
      have h1Z : (1 : ℤ) ≤ (p : ℤ) ^ (k - 1) := by exact_mod_cast h1
      nlinarith
    exact_mod_cast hnat
  have hpois := poisson_lattice_unshifted Bdiv hBdiv_det hs_pos
  have hBdiv_det_abs : |Bdiv.det| = |B.det| / (p : ℝ) ^ k := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (div_pos one_pos hp_pos),
      _root_.one_div_pow, one_div_mul_eq_div]
  have hBdiv_inv : (Bdiv⁻¹)ᵀ = (p : ℝ) • (B⁻¹)ᵀ := by
    let _ := invertibleOfNonzero (show (1 : ℝ) / (p : ℝ) ≠ 0 by positivity)
    have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
    rw [Matrix.inv_smul _ _ hu, invOf_eq_inv, one_div, inv_inv, Matrix.transpose_smul]
  have hdual_scale :
      latticeGaussianMass (Bdiv⁻¹)ᵀ (1 / s) 0 = latticeGaussianMass (B⁻¹)ᵀ (1 / ((p : ℝ) * s)) 0 := by
    unfold latticeGaussianMass
    rw [hBdiv_inv]
    refine tsum_congr fun w => ?_
    simp only [add_zero, Matrix.smul_mulVec, gaussianRho, vecSqNorm_smul]
    congr 1; field_simp [hp_pos.ne', hs_pos.ne']
  have hg_tsum : (∑' y : Fin k → ℤ, g y) =
      Real.exp ((k : ℝ) / 2) * ((s ^ k * (p : ℝ) ^ k / |B.det|) *
        latticeGaussianMass (B⁻¹)ᵀ (1 / ((p : ℝ) * s)) 0) := by
    dsimp only [g]
    rw [tsum_mul_left]
    have hL : (∑' y : Fin k → ℤ, gaussianRho s (Bdiv.mulVec (liftZ y))) =
        latticeGaussianMass Bdiv s 0 := by simp [latticeGaussianMass]
    rw [hL, hpois, hBdiv_det_abs, hdual_scale]
    congr 1
    have hdet_ne : |B.det| ≠ 0 := abs_ne_zero.mpr hdet
    field_simp [hdet_ne, hp_pos.ne']
  have hexp_k : Real.exp ((k : ℝ) / 2) * s ^ k =
      (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * r_min) ^ k := by
    have he1 : Real.exp ((k : ℝ) / 2) = (Real.sqrt (Real.exp 1)) ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos _).le,
        Real.exp_one_rpow]
      congr 1; ring
    rw [he1, ← mul_pow]
    congr 1
    dsimp only [s]
    have hsqrt_mul : Real.sqrt (Real.exp 1) * Real.sqrt (2 * Real.pi / (k : ℝ)) =
        Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) := by
      rw [← Real.sqrt_mul (Real.exp_pos _).le]
      congr 1; ring
    calc Real.sqrt (Real.exp 1) * (r_min * Real.sqrt (2 * Real.pi / (k : ℝ)))
        = (Real.sqrt (Real.exp 1) * Real.sqrt (2 * Real.pi / (k : ℝ))) * r_min := by ring
      _ = Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * r_min := by rw [hsqrt_mul]
  have hcomb : (Bad.card : ℝ) / ((p ^ k - 1 : ℕ) : ℝ) ≤
      (1 / (p : ℝ) ^ (k - 1)) * (∑' y : Fin k → ℤ, g y) := by
    calc (Bad.card : ℝ) / ((p ^ k - 1 : ℕ) : ℝ)
        ≤ (((p - 1 : ℕ) : ℝ) * ∑' y : Fin k → ℤ, g y) / ((p ^ k - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hbad_le.trans (hswap ▸ htsum_bound)) hden_pos.le
      _ = (((p - 1 : ℕ) : ℝ) / ((p ^ k - 1 : ℕ) : ℝ)) * ∑' y : Fin k → ℤ, g y :=
          mul_div_right_comm _ _ _
      _ ≤ (1 / (p : ℝ) ^ (k - 1)) * ∑' y : Fin k → ℤ, g y :=
          mul_le_mul_of_nonneg_right hrat (tsum_nonneg hg_nn)
  refine hcomb.trans_eq ?_
  rw [hg_tsum]
  have hp_pow : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  have hp_ne : (p : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  calc (1 / (p : ℝ) ^ (k - 1)) *
        (Real.exp ((k : ℝ) / 2) * (s ^ k * (p : ℝ) ^ k / |B.det| *
          latticeGaussianMass (B⁻¹)ᵀ (1 / ((p : ℝ) * s)) 0))
      = ((p : ℝ) ^ k / (p : ℝ) ^ (k - 1) / |B.det|) *
          latticeGaussianMass (B⁻¹)ᵀ (1 / ((p : ℝ) * s)) 0 *
          (Real.exp ((k : ℝ) / 2) * s ^ k) := by ring
    _ = ((p : ℝ) / |B.det|) * latticeGaussianMass (B⁻¹)ᵀ (1 / ((p : ℝ) * s)) 0 *
          (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * r_min) ^ k := by
        rw [hp_pow, mul_div_cancel_right₀ _ hp_ne, hexp_k]

/-- Certified `k = 65` numerical anti-concentration bound (`S9`, `r_min = 1/8`):
for any `257 ≤ p ≤ 2^143` and `b_max ≤ 601/100`, the anti-concentration RHS is `≤ 10^{-18}`. -/
public theorem anticonc_65_le_1e18 {p : ℕ} (hp_lo : 257 ≤ p) (hp_hi : p ≤ 2 ^ 143) :
    let s : ℝ := (1 / 8 : ℝ) * Real.sqrt (2 * Real.pi / 65)
    (p : ℝ) * (1 + (601 / 100 : ℝ) / ((p : ℝ) * s)) ^ 65 *
      (Real.sqrt (2 * Real.pi * Real.exp 1 / 65) * (1 / 8 : ℝ)) ^ 65 ≤ (10 : ℝ) ^ (-18 : ℤ) := by
  intro s
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by have := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by have := Real.pi_lt_d4; linarith
  have he_hi : Real.exp 1 < (272 / 100 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hs_lo : (38 / 1000 : ℝ) ≤ s := by
    dsimp only [s]
    have h1 : ((304 : ℝ) / 1000) ^ 2 ≤ 2 * Real.pi / 65 := by nlinarith
    have h2 : (304 / 1000 : ℝ) ≤ Real.sqrt (2 * Real.pi / 65) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr h1
    linarith
  have hp_loR : (257 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_lo
  have hp_hiR : (p : ℝ) ≤ (2 : ℝ) ^ 143 := by exact_mod_cast hp_hi
  have hps_lo : (257 : ℝ) * (38 / 1000 : ℝ) ≤ (p : ℝ) * s := by nlinarith
  have hfac1 : 1 + (601 / 100 : ℝ) / ((p : ℝ) * s) ≤ (162 / 100 : ℝ) := by
    have hdiv : (601 / 100 : ℝ) / ((p : ℝ) * s) ≤ (601 / 100 : ℝ) / ((257 : ℝ) * (38 / 1000 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hps_lo
    linarith
  have hfac2 : Real.sqrt (2 * Real.pi * Real.exp 1 / 65) * (1 / 8 : ℝ) ≤ (65 / 1000 : ℝ) := by
    have hsq : 2 * Real.pi * Real.exp 1 / 65 ≤ ((52 / 100 : ℝ)) ^ 2 := by nlinarith [Real.exp_pos 1]
    have hrt : Real.sqrt (2 * Real.pi * Real.exp 1 / 65) ≤ (52 / 100 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
    linarith
  have hprod_le : (1 + (601 / 100 : ℝ) / ((p : ℝ) * s)) *
      (Real.sqrt (2 * Real.pi * Real.exp 1 / 65) * (1 / 8 : ℝ)) ≤ (11 / 100 : ℝ) := by
    have h1 : (1 + (601 / 100 : ℝ) / ((p : ℝ) * s)) *
        (Real.sqrt (2 * Real.pi * Real.exp 1 / 65) * (1 / 8 : ℝ)) ≤
        (162 / 100 : ℝ) * (65 / 1000 : ℝ) :=
      mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)
    linarith
  have hstep : (p : ℝ) * (1 + (601 / 100 : ℝ) / ((p : ℝ) * s)) ^ 65 *
      (Real.sqrt (2 * Real.pi * Real.exp 1 / 65) * (1 / 8 : ℝ)) ^ 65 ≤
      (2 : ℝ) ^ 143 * ((11 / 100 : ℝ) ^ 65) := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul hp_hiR (pow_le_pow_left₀ (by positivity) hprod_le 65) (by positivity) (by positivity)
  refine hstep.trans (by norm_num)

/-! ## Section 4: 3-Line `det + 0.99-LLL` `min_rk` Lower Bound (`B3 + S9`) -/

/-- **3-Line `det + 0.99-LLL` `min_rk` Lower Bound (`B3 + S9`):**
If positive GSO lengths `r : Fin k → ℝ` satisfy `∏ r_i = 1 / p`, `r_i ≤ b_max`, `r_0 ≥ r_min`,
and the fixed-point `0.99-LLL` Siegel condition `r_j² ≥ (100/136)^(j - i) * r_i²` (`i ≤ j`,
matching `FPCholeskyInvGen` `α = 136/100`), then any `lb > 0` satisfying at each `m : Fin k`
either the forward Siegel bound or the determinant contrapositive is a universal lower bound
`∀ m, lb ≤ r m`. -/
public theorem min_rk_det_lll_bound {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℝ)
    (hr_pos : ∀ i, 0 < r i) {p b_max r_min lb : ℝ}
    (hp : 0 < p) (hb : 0 < b_max) (hrmin : 0 < r_min) (hlb : 0 < lb)
    (hdet : (∏ i : Fin k, r i) = 1 / p)
    (hub : ∀ i : Fin k, r i ≤ b_max)
    (hr0 : r_min ≤ r ⟨0, hk⟩)
    (hsiegel : ∀ i j : Fin k, i ≤ j → (100 / 136 : ℝ) ^ (j.val - i.val) * (r i) ^ 2 ≤ (r j) ^ 2)
    (hcert : ∀ m : Fin k,
      lb ^ 2 ≤ (100 / 136 : ℝ) ^ m.val * r_min ^ 2 ∨
      (∏ j ∈ Finset.Iic m, min (b_max ^ 2) ((136 / 100 : ℝ) ^ (m.val - j.val) * lb ^ 2)) *
        (b_max ^ 2) ^ (k - 1 - m.val) * p ^ 2 < 1) :
    ∀ m : Fin k, lb ≤ r m := by
  intro m
  rcases hcert m with hfwd | hback
  · have h1 : (100 / 136 : ℝ) ^ m.val * r_min ^ 2 ≤ (r m) ^ 2 := by
      have hs := hsiegel ⟨0, hk⟩ m (Fin.mk_le_mk.mpr (Nat.zero_le m.val))
      have hsq : r_min ^ 2 ≤ (r ⟨0, hk⟩) ^ 2 := sq_le_sq' (by linarith) hr0
      have h0 : m.val - 0 = m.val := Nat.sub_zero m.val
      rw [h0] at hs
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hs
    have hlb_sq : lb ^ 2 ≤ (r m) ^ 2 := hfwd.trans h1
    nlinarith [hr_pos m]
  · by_contra hlt
    push Not at hlt
    have hlt_sq : (r m) ^ 2 ≤ lb ^ 2 := sq_le_sq' (by linarith [hr_pos m]) hlt.le
    have hprod_split :
        (∏ i : Fin k, (r i) ^ 2) =
          (∏ j ∈ Finset.Iic m, (r j) ^ 2) * (∏ j ∈ Finset.Ioi m, (r j) ^ 2) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
        exact not_lt.mpr (Finset.mem_Iic.mp hj1) (Finset.mem_Ioi.mp hj2))]
      congr 1
      ext j; simp [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, le_or_gt]
    have hleft_le : (∏ j ∈ Finset.Iic m, (r j) ^ 2) ≤
        ∏ j ∈ Finset.Iic m, min (b_max ^ 2) ((136 / 100 : ℝ) ^ (m.val - j.val) * lb ^ 2) := by
      refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj => ?_
      have hjm : j ≤ m := Finset.mem_Iic.mp hj
      refine le_min (sq_le_sq' (by linarith [hr_pos j]) (hub j)) ?_
      have hs := hsiegel j m hjm
      have hinv : (136 / 100 : ℝ) ^ (m.val - j.val) * (100 / 136 : ℝ) ^ (m.val - j.val) = 1 := by
        rw [← mul_pow]; norm_num
      have h1 : (r j) ^ 2 ≤ (136 / 100 : ℝ) ^ (m.val - j.val) * (r m) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (136 / 100 : ℝ) ^ (m.val - j.val))
        rw [← mul_assoc, hinv, one_mul] at hmul
        exact hmul
      exact h1.trans (mul_le_mul_of_nonneg_left hlt_sq (by positivity))
    have hright_card : (Finset.Ioi m).card = k - 1 - m.val := by
      rw [← Finset.card_range (k - 1 - m.val)]
      refine Finset.card_bij (fun j _ => j.val - m.val - 1) ?_ ?_ ?_
      · intro j hj
        have hm : m < j := Finset.mem_Ioi.mp hj
        have : m.val < j.val := hm
        exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq
        have h1 : m < j1 := Finset.mem_Ioi.mp hj1
        have h2 : m < j2 := Finset.mem_Ioi.mp hj2
        have : m.val < j1.val := h1
        have : m.val < j2.val := h2
        exact Fin.ext (by omega)
      · intro d hd
        have hd_lt : d < k - 1 - m.val := Finset.mem_range.mp hd
        refine ⟨⟨m.val + 1 + d, by omega⟩, Finset.mem_Ioi.mpr ?_, by dsimp; omega⟩
        show m.val < m.val + 1 + d; omega
    have hright_le : (∏ j ∈ Finset.Ioi m, (r j) ^ 2) ≤ (b_max ^ 2) ^ (k - 1 - m.val) := by
      calc (∏ j ∈ Finset.Ioi m, (r j) ^ 2)
          ≤ ∏ _j ∈ Finset.Ioi m, b_max ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ =>
              sq_le_sq' (by linarith [hr_pos j]) (hub j)
        _ = (b_max ^ 2) ^ (Finset.Ioi m).card := by rw [Finset.prod_const]
        _ = (b_max ^ 2) ^ (k - 1 - m.val) := by rw [hright_card]
    have hdet_sq : (∏ i : Fin k, (r i) ^ 2) = 1 / p ^ 2 := by
      rw [Finset.prod_pow, hdet, div_pow, one_pow]
    have hprod_le : 1 / p ^ 2 ≤
        (∏ j ∈ Finset.Iic m, min (b_max ^ 2) ((136 / 100 : ℝ) ^ (m.val - j.val) * lb ^ 2)) *
          (b_max ^ 2) ^ (k - 1 - m.val) := by
      rw [← hdet_sq, hprod_split]
      exact mul_le_mul hleft_le hright_le (Finset.prod_nonneg fun _ _ => sq_nonneg _)
        (Finset.prod_nonneg fun _ _ => le_min (sq_nonneg _) (by positivity))
    have h1_le : 1 ≤
        (∏ j ∈ Finset.Iic m, min (b_max ^ 2) ((136 / 100 : ℝ) ^ (m.val - j.val) * lb ^ 2)) *
          (b_max ^ 2) ^ (k - 1 - m.val) * p ^ 2 := by
      have := mul_le_mul_of_nonneg_right hprod_le (sq_pos_of_pos hp).le
      rwa [one_div_mul_cancel (sq_pos_of_pos hp).ne'] at this
    linarith

/-! ### Certified `k = 65` Light & Heavy `min_rk`, `Tier1Safe` `ρ_H`, and `D_min(H)` -/

private def checkMinRkGo (bNum bDen lbDen : Nat) : Nat → Nat → Nat → Bool
  | 0, num, den => num < den
  | rem + 1, num, den =>
    let d := rem
    let tNum := 136 ^ d
    let tDen := 100 ^ d * lbDen ^ 2
    if bNum ^ 2 * tDen ≤ tNum * bDen ^ 2 then
      checkMinRkGo bNum bDen lbDen rem (num * bNum ^ 2) (den * bDen ^ 2)
    else
      checkMinRkGo bNum bDen lbDen rem (num * tNum) (den * tDen)

private def checkMinRkStep (k pLog2 bNum bDen lbDen m : Nat) : Bool :=
  if 64 * 136 ^ m ≤ 100 ^ m * lbDen ^ 2 then true
  else
    let initNum : Nat := (bNum ^ 2) ^ (k - 1 - m) * 2 ^ (2 * pLog2)
    let initDen : Nat := (bDen ^ 2) ^ (k - 1 - m)
    checkMinRkGo bNum bDen lbDen (m + 1) initNum initDen

private theorem checkMinRkGo_sound (bNum bDen lbDen : Nat)
    (hbD : 0 < bDen) (hlbD : 0 < lbDen) :
    ∀ rem num den, 0 < den →
      checkMinRkGo bNum bDen lbDen rem num den = true →
      ((num : ℝ) / (den : ℝ)) *
        (∏ d ∈ Finset.range rem,
          min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
            ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / (lbDen : ℝ)) ^ 2)) < 1 := by
  intro rem
  induction rem with
  | zero =>
    intro num den hden hgo
    simp only [checkMinRkGo, decide_eq_true_eq] at hgo
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    exact (div_lt_one (by exact_mod_cast hden)).mpr (by exact_mod_cast hgo)
  | succ rem ih =>
    intro num den hden hgo
    unfold checkMinRkGo at hgo
    dsimp only at hgo
    rw [Finset.prod_range_succ]
    have hbDR : (0 : ℝ) < (bDen : ℝ) := by exact_mod_cast hbD
    have hlbDR : (0 : ℝ) < (lbDen : ℝ) := by exact_mod_cast hlbD
    split_ifs at hgo with hcmp
    · have hden' : 0 < den * bDen ^ 2 := Nat.mul_pos hden (pow_pos hbD 2)
      have hih := ih (num * bNum ^ 2) (den * bDen ^ 2) hden' hgo
      have hmin_le : min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
          ((136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ 2 :=
        min_le_left _ _
      have hprod_nn : 0 ≤ ∏ d ∈ Finset.range rem,
          min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
            ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) :=
        Finset.prod_nonneg fun _ _ => le_min (sq_nonneg _) (by positivity)
      have hrew : ((num : ℝ) / (den : ℝ)) * (((bNum : ℝ) / (bDen : ℝ)) ^ 2) =
          (((num * bNum ^ 2 : Nat) : ℝ) / ((den * bDen ^ 2 : Nat) : ℝ)) := by
        push_cast; rw [div_pow, div_mul_div_comm]
      calc ((num : ℝ) / (den : ℝ)) *
            ((∏ d ∈ Finset.range rem, _) *
              min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
                ((136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2))
          ≤ ((num : ℝ) / (den : ℝ)) *
            ((∏ d ∈ Finset.range rem, _) * (((bNum : ℝ) / (bDen : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le hprod_nn) (by positivity)
        _ = (((num * bNum ^ 2 : Nat) : ℝ) / ((den * bDen ^ 2 : Nat) : ℝ)) *
            (∏ d ∈ Finset.range rem, _) := by rw [← hrew]; ring
        _ < 1 := hih
    · have hden' : 0 < den * (100 ^ rem * lbDen ^ 2) :=
        Nat.mul_pos hden (Nat.mul_pos (pow_pos (by decide) rem) (pow_pos hlbD 2))
      have hih := ih (num * 136 ^ rem) (den * (100 ^ rem * lbDen ^ 2)) hden' hgo
      have hmin_le : min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
          ((136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) ≤
          (136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2 :=
        min_le_right _ _
      have hprod_nn : 0 ≤ ∏ d ∈ Finset.range rem,
          min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
            ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) :=
        Finset.prod_nonneg fun _ _ => le_min (sq_nonneg _) (by positivity)
      have hrew : ((num : ℝ) / (den : ℝ)) * ((136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) =
          (((num * 136 ^ rem : Nat) : ℝ) / ((den * (100 ^ rem * lbDen ^ 2) : Nat) : ℝ)) := by
        push_cast; rw [div_pow, div_pow, one_pow, div_mul_div_comm, div_mul_div_comm]; ring
      calc ((num : ℝ) / (den : ℝ)) *
            ((∏ d ∈ Finset.range rem, _) *
              min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
                ((136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2))
          ≤ ((num : ℝ) / (den : ℝ)) *
            ((∏ d ∈ Finset.range rem, _) * ((136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le hprod_nn) (by positivity)
        _ = (((num * 136 ^ rem : Nat) : ℝ) / ((den * (100 ^ rem * lbDen ^ 2) : Nat) : ℝ)) *
            (∏ d ∈ Finset.range rem, _) := by rw [← hrew]; ring
        _ < 1 := hih

private theorem checkMinRkStep_sound {k pLog2 bNum bDen lbDen : Nat}
    (hbD : 0 < bDen) (hlbD : 0 < lbDen)
    (m : Fin k) (hchk : checkMinRkStep k pLog2 bNum bDen lbDen m.val = true)
    {p : ℝ} (hp : 0 < p) (hp_le : p ≤ (2 : ℝ) ^ pLog2) :
    ((1 : ℝ) / (lbDen : ℝ)) ^ 2 ≤ (100 / 136 : ℝ) ^ m.val * ((1 : ℝ) / 8) ^ 2 ∨
    (∏ j ∈ Finset.Iic m,
        min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
          ((136 / 100 : ℝ) ^ (m.val - j.val) * ((1 : ℝ) / (lbDen : ℝ)) ^ 2)) *
      (((bNum : ℝ) / (bDen : ℝ)) ^ 2) ^ (k - 1 - m.val) * p ^ 2 < 1 := by
  unfold checkMinRkStep at hchk
  dsimp only at hchk
  split_ifs at hchk with hfwd
  · left
    have hnatR : ((64 * 136 ^ m.val : Nat) : ℝ) ≤ ((100 ^ m.val * lbDen ^ 2 : Nat) : ℝ) := by
      exact_mod_cast hfwd
    push_cast at hnatR
    have hlbDR : (0 : ℝ) < (lbDen : ℝ) := by exact_mod_cast hlbD
    rw [div_pow, div_pow, div_pow, one_pow, div_mul_div_comm,
      div_le_div_iff₀ (sq_pos_of_pos hlbDR) (by positivity)]
    linarith
  · right
    have hden0 : 0 < (bDen ^ 2) ^ (k - 1 - m.val) := pow_pos (pow_pos hbD 2) _
    have hgo := checkMinRkGo_sound bNum bDen lbDen hbD hlbD (m.val + 1) _ _ hden0 hchk
    have hprod_bij :
        (∏ j ∈ Finset.Iic m,
          min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
            ((136 / 100 : ℝ) ^ (m.val - j.val) * ((1 : ℝ) / (lbDen : ℝ)) ^ 2)) =
        ∏ d ∈ Finset.range (m.val + 1),
          min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
            ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) := by
      refine Finset.prod_bij (fun j _ => m.val - j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hjm : j ≤ m := Finset.mem_Iic.mp hj
        have : j.val ≤ m.val := hjm
        exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq
        have h1 : j1 ≤ m := Finset.mem_Iic.mp hj1
        have h2 : j2 ≤ m := Finset.mem_Iic.mp hj2
        have : j1.val ≤ m.val := h1
        have : j2.val ≤ m.val := h2
        exact Fin.ext (by omega)
      · intro d hd
        have hd_le : d ≤ m.val := by have := Finset.mem_range.mp hd; omega
        exact ⟨⟨m.val - d, by omega⟩, Finset.mem_Iic.mpr (by show m.val - d ≤ m.val; omega), by dsimp; omega⟩
      · intro _ _; rfl
    rw [hprod_bij]
    have hp_sq : p ^ 2 ≤ ((2 : ℝ) ^ pLog2) ^ 2 := sq_le_sq' (by linarith) hp_le
    have hinit :
        ((((bNum ^ 2) ^ (k - 1 - m.val) * 2 ^ (2 * pLog2) : Nat) : ℝ) /
          (((bDen ^ 2) ^ (k - 1 - m.val) : Nat) : ℝ)) =
        (((bNum : ℝ) / (bDen : ℝ)) ^ 2) ^ (k - 1 - m.val) * ((2 : ℝ) ^ pLog2) ^ 2 := by
      push_cast
      rw [div_pow, div_pow, ← pow_mul (2 : ℝ) pLog2 2, mul_comm pLog2 2]
      ring
    rw [hinit] at hgo
    have hprod_nn : 0 ≤ ∏ d ∈ Finset.range (m.val + 1),
        min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
          ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) :=
      Finset.prod_nonneg fun _ _ => le_min (sq_nonneg _) (by positivity)
    calc (∏ d ∈ Finset.range (m.val + 1), _) *
          (((bNum : ℝ) / (bDen : ℝ)) ^ 2) ^ (k - 1 - m.val) * p ^ 2
        ≤ (∏ d ∈ Finset.range (m.val + 1), _) *
          (((bNum : ℝ) / (bDen : ℝ)) ^ 2) ^ (k - 1 - m.val) * ((2 : ℝ) ^ pLog2) ^ 2 :=
          mul_le_mul_of_nonneg_left hp_sq (mul_nonneg hprod_nn (by positivity))
      _ = (((bNum : ℝ) / (bDen : ℝ)) ^ 2) ^ (k - 1 - m.val) * ((2 : ℝ) ^ pLog2) ^ 2 *
          (∏ d ∈ Finset.range (m.val + 1), _) := by ring
      _ < 1 := hgo

private theorem checkMinRk65_light_ok :
    (List.range 65).all (checkMinRkStep 65 24 60089 10000 251) = true := by
  decide

private theorem checkMinRk65_heavy_ok :
    (List.range 65).all (checkMinRkStep 65 143 60089 10000 1197) = true := by
  decide

/-- Certified `k = 65` Light-prime (`p ≤ 2^24`) `min_rk` lower bound (`B3 + S9`, `r_min = 1/8`,
Siegel `α = 136/100`): every GSO length satisfies `r_m ≥ 1 / 251` (`> 2^{-7.98}`). -/
public theorem min_rk_65_light (r : Fin 65 → ℝ) (hr_pos : ∀ i, 0 < r i)
    {p : ℝ} (hp : 0 < p) (hp_le : p ≤ (2 : ℝ) ^ 24)
    (hdet : (∏ i : Fin 65, r i) = 1 / p)
    (hub : ∀ i : Fin 65, r i ≤ (60089 : ℝ) / 10000)
    (hr0 : (1 : ℝ) / 8 ≤ r ⟨0, by decide⟩)
    (hsiegel : ∀ i j : Fin 65, i ≤ j → (100 / 136 : ℝ) ^ (j.val - i.val) * (r i) ^ 2 ≤ (r j) ^ 2) :
    ∀ m : Fin 65, (1 : ℝ) / 251 ≤ r m := by
  refine min_rk_det_lll_bound (by decide) r hr_pos hp (by norm_num) (by norm_num) (by norm_num)
    hdet hub hr0 hsiegel fun m => ?_
  have hmem : m.val ∈ List.range 65 := List.mem_range.mpr m.isLt
  have hchk := List.all_eq_true.mp checkMinRk65_light_ok m.val hmem
  exact checkMinRkStep_sound (by decide) (by decide) m hchk hp hp_le

/-- Certified `k = 65` Heavy-prime (`p ≤ 2^143`) `min_rk` lower bound (`B3 + S9`, `r_min = 1/8`,
Siegel `α = 136/100`): every GSO length satisfies `r_m ≥ 1 / 1197` (`> 2^{-10.23}`). -/
public theorem min_rk_65_heavy (r : Fin 65 → ℝ) (hr_pos : ∀ i, 0 < r i)
    {p : ℝ} (hp : 0 < p) (hp_le : p ≤ (2 : ℝ) ^ 143)
    (hdet : (∏ i : Fin 65, r i) = 1 / p)
    (hub : ∀ i : Fin 65, r i ≤ (60089 : ℝ) / 10000)
    (hr0 : (1 : ℝ) / 8 ≤ r ⟨0, by decide⟩)
    (hsiegel : ∀ i j : Fin 65, i ≤ j → (100 / 136 : ℝ) ^ (j.val - i.val) * (r i) ^ 2 ≤ (r j) ^ 2) :
    ∀ m : Fin 65, (1 : ℝ) / 1197 ≤ r m := by
  refine min_rk_det_lll_bound (by decide) r hr_pos hp (by norm_num) (by norm_num) (by norm_num)
    hdet hub hr0 hsiegel fun m => ?_
  have hmem : m.val ∈ List.range 65 := List.mem_range.mpr m.isLt
  have hchk := List.all_eq_true.mp checkMinRk65_heavy_ok m.val hmem
  exact checkMinRkStep_sound (by decide) (by decide) m hchk hp hp_le

private theorem pow_300000_le_2_182 : (300000 : ℝ) ≤ (2 : ℝ) ^ ((182 : ℝ) / 10) := by
  have h10 : (300000 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ ((182 : ℝ) / 10)) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 10, ← Real.rpow_mul (by norm_num),
      show ((182 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((182 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  by_contra hgt; push Not at hgt
  have := pow_lt_pow_left₀ hgt (by positivity) (by decide : 10 ≠ 0)
  linarith

private theorem pow_4090B_le_2_419 : (4090000000000 : ℝ) ≤ (2 : ℝ) ^ ((419 : ℝ) / 10) := by
  have h10 : (4090000000000 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ ((419 : ℝ) / 10)) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 10, ← Real.rpow_mul (by norm_num),
      show ((419 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((419 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  by_contra hgt; push Not at hgt
  have := pow_lt_pow_left₀ hgt (by positivity) (by decide : 10 ≠ 0)
  linarith

/-- Certified `Tier1Safe` Babai radius ratio `ρ_H ≤ 2^{18.20} < 2^{22.72}` and `D_min(H) ≥ 3,088`
from `min_rk ≥ 1 / 1197` at `k = 65` (Siegel `α = 136/100`) for real tower scales `s_eff ≤ 32`
(covering Heavy `28.06` and Light Scale-A `30.48`, `dim65-spec.md §§2.2, 3.3, 8.2`). -/
public theorem tier1_rho_and_Dmin_65 {min_rk s_eff : ℝ}
    (hrk : (1 : ℝ) / 1197 ≤ min_rk) (hs_pos : 0 < s_eff) (hs_le : s_eff ≤ 32) :
    ((19 : ℝ) / 20) * Real.sqrt 65 * s_eff / min_rk ≤ (2 : ℝ) ^ ((182 : ℝ) / 10) ∧
    (2 : ℝ) ^ ((182 : ℝ) / 10) < (2 : ℝ) ^ ((2272 : ℝ) / 100) ∧
    (3088 : ℝ) ≤ min_rk ^ 2 * (2 : ℝ) ^ ((419 : ℝ) / 10) / (((19 : ℝ) / 20) * s_eff) ^ 2 := by
  have hsqrt65 : Real.sqrt 65 ≤ (807 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · have hnum : ((19 : ℝ) / 20) * Real.sqrt 65 * s_eff ≤ ((19 : ℝ) / 20) * ((807 : ℝ) / 100) * 32 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt65 (by norm_num)) hs_le hs_pos.le (by norm_num)
    have hdiv : ((19 : ℝ) / 20) * Real.sqrt 65 * s_eff / min_rk ≤
        (((19 : ℝ) / 20) * ((807 : ℝ) / 100) * 32) / ((1 : ℝ) / 1197) :=
      div_le_div₀ (by norm_num) hnum (by norm_num) hrk
    linarith [pow_300000_le_2_182]
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  · have hnum : ((1 : ℝ) / 1197) ^ 2 * 4090000000000 ≤
        min_rk ^ 2 * (2 : ℝ) ^ ((419 : ℝ) / 10) :=
      mul_le_mul (sq_le_sq' (by linarith) hrk) pow_4090B_le_2_419 (by norm_num) (sq_nonneg _)
    have hden : (((19 : ℝ) / 20) * s_eff) ^ 2 ≤ (((19 : ℝ) / 20) * 32) ^ 2 :=
      sq_le_sq' (by nlinarith) (by nlinarith)
    have hdiv : (((1 : ℝ) / 1197) ^ 2 * 4090000000000) / (((19 : ℝ) / 20) * 32) ^ 2 ≤
        min_rk ^ 2 * (2 : ℝ) ^ ((419 : ℝ) / 10) / (((19 : ℝ) / 20) * s_eff) ^ 2 :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hval : (3088 : ℝ) ≤ (((1 : ℝ) / 1197) ^ 2 * 4090000000000) / (((19 : ℝ) / 20) * 32) ^ 2 := by
      norm_num
    exact hval.trans hdiv

/-! ### Certified 26-Dimension Table (`40 ≤ k ≤ 65`) for `RiscvPrefixCertificate 65` -/

/-- Certified per-dimension Step 1 parameters for `40 ≤ k ≤ 65` (Siegel `α = 136/100`):
`b_max ≤ bNum / 10000`, active Heavy primes `p ≤ 2^pLog2H`, `min_rk_L ≥ 1/lbDenL`,
`min_rk_H ≥ 1/lbDenH`, real tower scale cap `s_eff ≤ sEffMax`, and anti-concentration
witnesses `sLoNum / 1000 ≤ s_k`, `√(2πe/k)/8 ≤ f2Num / 10000`. -/
public structure SuperlatticeDimEntry where
  k : ℕ
  bNum : ℕ
  pLog2H : ℕ
  lbDenL : ℕ
  lbDenH : ℕ
  sEffMax : ℕ
  sLoNum : ℕ
  f2Num : ℕ
deriving Repr, DecidableEq

/-- Exact 26-entry table for all DGS dimensions `40 ≤ k ≤ 65` (Siegel `α = 136/100`). -/
@[expose] public def superlatticeDimTable : List SuperlatticeDimEntry :=
  [ ⟨40, 29628,  76,  60,  153, 38, 49, 817⟩,
    ⟨41, 30464,  78,  62,  174, 38, 48, 807⟩,
    ⟨42, 31325,  80,  69,  177, 38, 48, 798⟩,
    ⟨43, 32210,  82,  69,  202, 38, 47, 788⟩,
    ⟨44, 33120,  85,  73,  210, 38, 47, 779⟩,
    ⟨45, 34056,  87,  81,  236, 38, 46, 771⟩,
    ⟨46, 35019,  89,  81,  242, 38, 46, 762⟩,
    ⟨47, 36010,  92,  88,  275, 38, 45, 754⟩,
    ⟨48, 37029,  94,  94,  286, 38, 45, 746⟩,
    ⟨49, 38078,  97,  94,  321, 38, 44, 738⟩,
    ⟨50, 39158,  99, 106,  338, 38, 44, 731⟩,
    ⟨51, 40270, 102, 110,  374, 38, 43, 724⟩,
    ⟨52, 41415, 104, 114,  398, 38, 43, 717⟩,
    ⟨53, 42594, 107, 128,  436, 38, 43, 710⟩,
    ⟨54, 43810, 109, 128,  467, 38, 42, 703⟩,
    ⟨55, 45063, 112, 138,  509, 38, 42, 697⟩,
    ⟨56, 46355, 115, 149,  561, 38, 41, 691⟩,
    ⟨57, 47688, 117, 150,  593, 38, 41, 685⟩,
    ⟨58, 49064, 120, 170,  657, 38, 41, 679⟩,
    ⟨59, 50485, 123, 174,  691, 38, 40, 673⟩,
    ⟨60, 51953, 126, 185,  785, 38, 40, 667⟩,
    ⟨61, 53471, 129, 202,  810, 38, 40, 662⟩,
    ⟨62, 55040, 132, 202,  936, 38, 39, 657⟩,
    ⟨63, 56664, 135, 229,  966, 38, 39, 651⟩,
    ⟨64, 58346, 137, 236, 1091, 34, 39, 646⟩,
    ⟨65, 60089, 143, 251, 1197, 32, 38, 641⟩ ]

/-- Lookup certified Step 1 parameters for dimension `k ∈ [40, 65]`. -/
@[expose] public def dimEntry (k : ℕ) : SuperlatticeDimEntry :=
  superlatticeDimTable.getD (k - 40) ⟨65, 60089, 143, 251, 1197, 32, 38, 641⟩

private def checkDimLight (e : SuperlatticeDimEntry) : Bool :=
  decide (1 ≤ e.k) && decide (0 < e.bNum) && decide (0 < e.lbDenL) &&
    (List.range e.k).all (checkMinRkStep e.k 24 e.bNum 10000 e.lbDenL)

private def checkDimHeavy (e : SuperlatticeDimEntry) : Bool :=
  decide (1 ≤ e.k) && decide (0 < e.bNum) && decide (0 < e.lbDenH) &&
    (List.range e.k).all (checkMinRkStep e.k e.pLog2H e.bNum 10000 e.lbDenH)

private def checkDimAnti (e : SuperlatticeDimEntry) : Bool :=
  decide (1 ≤ e.k) && decide (0 < e.sLoNum) && decide (0 < e.f2Num) &&
    decide ((8 * e.sLoNum) ^ 2 * e.k * 10000 ≤ 2 * 31415 * 1000000) &&
    decide (2 * 31416 * 27183 ≤ 64 * e.f2Num ^ 2 * e.k) &&
    decide (2 ^ 16 * ((2570 * e.sLoNum + e.bNum) * e.f2Num) ^ e.k * 10 ^ 18 ≤
            (2570 * e.sLoNum * 10000) ^ e.k) &&
    decide (2 ^ e.pLog2H * ((655360 * e.sLoNum + e.bNum) * e.f2Num) ^ e.k * 10 ^ 18 ≤
            (655360 * e.sLoNum * 10000) ^ e.k)

private def checkDimTier1 (e : SuperlatticeDimEntry) : Bool :=
  decide (0 < e.lbDenH) && decide (0 < e.sEffMax) &&
    decide ((19 * e.sEffMax * e.lbDenH) ^ 2 * e.k ≤ (20 * 300000) ^ 2) &&
    decide (3000 * (e.lbDenH * 19 * e.sEffMax) ^ 2 ≤ 400 * 4090000000000)

private theorem dimTable_k_ok :
    (List.range 26).all (fun i => decide ((dimEntry (40 + i)).k = 40 + i)) = true := by decide

private theorem dimTable_light_ok :
    (List.range 26).all (fun i => checkDimLight (dimEntry (40 + i))) = true := by decide

private theorem dimTable_heavy_ok :
    (List.range 26).all (fun i => checkDimHeavy (dimEntry (40 + i))) = true := by decide

private theorem dimTable_anti_ok :
    (List.range 26).all (fun i => checkDimAnti (dimEntry (40 + i))) = true := by decide

private theorem dimTable_tier1_ok :
    (List.range 26).all (fun i => checkDimTier1 (dimEntry (40 + i))) = true := by decide

public theorem dimEntry_k {k : ℕ} (h40 : 40 ≤ k) (h65 : k ≤ 65) : (dimEntry k).k = k := by
  have hi : k - 40 ∈ List.range 26 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp dimTable_k_ok (k - 40) hi
  simp only [decide_eq_true_eq] at h
  have h40k : 40 + (k - 40) = k := by omega
  rwa [h40k] at h

private theorem anticonc_branch_sound {k bNum sLoNum f2Num p pLo pHi : ℕ}
    (hpLo_pos : 0 < pLo) (hsLo_pos : 0 < sLoNum)
    (hp_lo : pLo ≤ p) (hp_hi : p ≤ pHi)
    {s f2 : ℝ} (hs_lo : (sLoNum : ℝ) / 1000 ≤ s)
    (hf2_nn : 0 ≤ f2) (hf2_le : f2 ≤ (f2Num : ℝ) / 10000)
    (hnat : pHi * ((10 * pLo * sLoNum + bNum) * f2Num) ^ k * 10 ^ 18 ≤
            (10 * pLo * sLoNum * 10000) ^ k) :
    (p : ℝ) * (1 + ((bNum : ℝ) / 10000) / ((p : ℝ) * s)) ^ k * f2 ^ k ≤ (10 : ℝ) ^ (-18 : ℤ) := by
  have hpLoR : (0 : ℝ) < (pLo : ℝ) := by exact_mod_cast hpLo_pos
  have hsLoR : (0 : ℝ) < (sLoNum : ℝ) := by exact_mod_cast hsLo_pos
  have hp_loR : (pLo : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_lo
  have hp_hiR : (p : ℝ) ≤ (pHi : ℝ) := by exact_mod_cast hp_hi
  have hps_lo : (pLo : ℝ) * ((sLoNum : ℝ) / 1000) ≤ (p : ℝ) * s :=
    mul_le_mul hp_loR hs_lo (by positivity) (by positivity)
  have hden1_pos : (0 : ℝ) < 10 * (pLo : ℝ) * (sLoNum : ℝ) := by positivity
  have hfac1 : 1 + ((bNum : ℝ) / 10000) / ((p : ℝ) * s) ≤
      (10 * (pLo : ℝ) * (sLoNum : ℝ) + (bNum : ℝ)) / (10 * (pLo : ℝ) * (sLoNum : ℝ)) := by
    have hdiv : ((bNum : ℝ) / 10000) / ((p : ℝ) * s) ≤
        ((bNum : ℝ) / 10000) / ((pLo : ℝ) * ((sLoNum : ℝ) / 1000)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hps_lo
    have hrew : 1 + ((bNum : ℝ) / 10000) / ((pLo : ℝ) * ((sLoNum : ℝ) / 1000)) =
        (10 * (pLo : ℝ) * (sLoNum : ℝ) + (bNum : ℝ)) / (10 * (pLo : ℝ) * (sLoNum : ℝ)) := by
      field_simp [hpLoR.ne', hsLoR.ne']; ring
    linarith
  have hprod : (1 + ((bNum : ℝ) / 10000) / ((p : ℝ) * s)) * f2 ≤
      ((10 * (pLo : ℝ) * (sLoNum : ℝ) + (bNum : ℝ)) * (f2Num : ℝ)) /
        (10 * (pLo : ℝ) * (sLoNum : ℝ) * 10000) := by
    have h1 := mul_le_mul hfac1 hf2_le hf2_nn (by positivity)
    have hrew : (10 * (pLo : ℝ) * (sLoNum : ℝ) + (bNum : ℝ)) / (10 * (pLo : ℝ) * (sLoNum : ℝ)) *
        ((f2Num : ℝ) / 10000) =
        ((10 * (pLo : ℝ) * (sLoNum : ℝ) + (bNum : ℝ)) * (f2Num : ℝ)) /
          (10 * (pLo : ℝ) * (sLoNum : ℝ) * 10000) := by ring
    linarith
  have hstep : (p : ℝ) * (1 + ((bNum : ℝ) / 10000) / ((p : ℝ) * s)) ^ k * f2 ^ k ≤
      (pHi : ℝ) * (((10 * (pLo : ℝ) * (sLoNum : ℝ) + (bNum : ℝ)) * (f2Num : ℝ)) /
        (10 * (pLo : ℝ) * (sLoNum : ℝ) * 10000)) ^ k := by
    have hps_pos : 0 < (p : ℝ) * s := lt_of_lt_of_le (by positivity) hps_lo
    have hfac_nn : 0 ≤ (1 + ((bNum : ℝ) / 10000) / ((p : ℝ) * s)) * f2 :=
      mul_nonneg (by positivity) hf2_nn
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul hp_hiR (pow_le_pow_left₀ hfac_nn hprod k) (pow_nonneg hfac_nn k) (by positivity)
  refine hstep.trans ?_
  have hnatR : ((pHi * ((10 * pLo * sLoNum + bNum) * f2Num) ^ k * 10 ^ 18 : ℕ) : ℝ) ≤
      (((10 * pLo * sLoNum * 10000) ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hnatR
  rw [_root_.zpow_neg, show ((10 : ℝ) ^ (18 : ℤ)) = (10 : ℝ) ^ (18 : ℕ) from rfl, ← one_div,
    div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  simpa [show (10 : ℝ) ^ (18 : ℕ) = 1000000000000000000 by norm_num] using hnatR

/-- Certified 26-dimension (`40 ≤ k ≤ 65`) anti-concentration bound (`S9`, `r_min = 1/8`):
for ALL `40 ≤ k ≤ 65` and ALL `257 ≤ p ≤ 2^(dimEntry k).pLog2H`, the RHS is `≤ 10^{-18}`. -/
public theorem anticonc_dim_le_1e18 {k p : ℕ} (h40 : 40 ≤ k) (h65 : k ≤ 65)
    (hp_lo : 257 ≤ p) (hp_hi : p ≤ 2 ^ (dimEntry k).pLog2H) :
    let e := dimEntry k
    let s : ℝ := (1 / 8 : ℝ) * Real.sqrt (2 * Real.pi / (k : ℝ))
    (p : ℝ) * (1 + ((e.bNum : ℝ) / 10000) / ((p : ℝ) * s)) ^ k *
      (Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * (1 / 8 : ℝ)) ^ k ≤ (10 : ℝ) ^ (-18 : ℤ) := by
  intro e s
  have he_k : e.k = k := dimEntry_k h40 h65
  have hchk : checkDimAnti e = true := by
    have hi : k - 40 ∈ List.range 26 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp dimTable_anti_ok (k - 40) hi
    have h40k : 40 + (k - 40) = k := by omega
    rwa [h40k] at h
  unfold checkDimAnti at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hk1, hsLo_pos⟩, hf2_pos⟩, hsLo_nat⟩, hf2_nat⟩, hbr1⟩, hbr2⟩
  rw [he_k] at hk1 hsLo_nat hf2_nat hbr1 hbr2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by have := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by have := Real.pi_lt_d4; linarith
  have he_hi : Real.exp 1 < (27183 / 10000 : ℝ) := by have := Real.exp_one_lt_d9; linarith
  have hs_lo : (e.sLoNum : ℝ) / 1000 ≤ s := by
    have hnatR : (((8 * e.sLoNum) ^ 2 * k * 10000 : ℕ) : ℝ) ≤ ((2 * 31415 * 1000000 : ℕ) : ℝ) := by
      exact_mod_cast hsLo_nat
    push_cast at hnatR
    have h1 : (8 * (e.sLoNum : ℝ) / 1000) ^ 2 ≤ 2 * (31415 / 10000 : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have hrew : (8 * (e.sLoNum : ℝ) / 1000) ^ 2 * (k : ℝ) =
          ((8 * (e.sLoNum : ℝ)) ^ 2 * (k : ℝ) * 10000) / (1000000 * 10000) := by ring
      rw [hrew, div_le_iff₀ (by norm_num)]
      linarith
    have h2 : 2 * (31415 / 10000 : ℝ) / (k : ℝ) ≤ 2 * Real.pi / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hk_pos.le
    have h3 : 8 * (e.sLoNum : ℝ) / 1000 ≤ Real.sqrt (2 * Real.pi / (k : ℝ)) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (h1.trans h2)
    dsimp only [s]; linarith
  have hf2_le : Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) * (1 / 8 : ℝ) ≤
      (e.f2Num : ℝ) / 10000 := by
    have hnatR : ((2 * 31416 * 27183 : ℕ) : ℝ) ≤ ((64 * e.f2Num ^ 2 * k : ℕ) : ℝ) := by
      exact_mod_cast hf2_nat
    push_cast at hnatR
    have hnum : 2 * Real.pi * Real.exp 1 ≤ 2 * (31416 / 10000 : ℝ) * (27183 / 10000 : ℝ) :=
      mul_le_mul (by linarith) he_hi.le (Real.exp_pos 1).le (by norm_num)
    have hsq : 2 * Real.pi * Real.exp 1 / (k : ℝ) ≤ (8 * (e.f2Num : ℝ) / 10000) ^ 2 := by
      rw [div_le_iff₀ hk_pos]
      have hrew : (8 * (e.f2Num : ℝ) / 10000) ^ 2 * (k : ℝ) =
          (64 * (e.f2Num : ℝ) ^ 2 * (k : ℝ)) / (10000 * 10000) := by ring
      rw [hrew, le_div_iff₀ (by norm_num)]
      linarith
    have hrt : Real.sqrt (2 * Real.pi * Real.exp 1 / (k : ℝ)) ≤ 8 * (e.f2Num : ℝ) / 10000 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    linarith
  by_cases hp16 : p ≤ 2 ^ 16
  · exact anticonc_branch_sound (by decide : 0 < 257) hsLo_pos hp_lo hp16 hs_lo
      (by positivity) hf2_le (by simpa only [show 10 * 257 = 2570 from rfl] using hbr1)
  · have hp_ge16 : 65536 ≤ p := by omega
    exact anticonc_branch_sound (by decide : 0 < 65536) hsLo_pos hp_ge16 hp_hi hs_lo
      (by positivity) hf2_le (by simpa only [show 10 * 65536 = 655360 from rfl] using hbr2)

/-- Certified 26-dimension (`40 ≤ k ≤ 65`) Light-prime (`p ≤ 2^24`) `min_rk` lower bound (`B3 + S9`, Siegel `α = 136/100`). -/
public theorem min_rk_dim_light {k : ℕ} (h40 : 40 ≤ k) (h65 : k ≤ 65)
    (r : Fin k → ℝ) (hr_pos : ∀ i, 0 < r i)
    {p : ℝ} (hp : 0 < p) (hp_le : p ≤ (2 : ℝ) ^ 24)
    (hdet : (∏ i : Fin k, r i) = 1 / p)
    (hub : ∀ i : Fin k, r i ≤ ((dimEntry k).bNum : ℝ) / 10000)
    (hr0 : (1 : ℝ) / 8 ≤ r ⟨0, by omega⟩)
    (hsiegel : ∀ i j : Fin k, i ≤ j → (100 / 136 : ℝ) ^ (j.val - i.val) * (r i) ^ 2 ≤ (r j) ^ 2) :
    ∀ m : Fin k, (1 : ℝ) / ((dimEntry k).lbDenL : ℝ) ≤ r m := by
  have he_k : (dimEntry k).k = k := dimEntry_k h40 h65
  have hchk : checkDimLight (dimEntry k) = true := by
    have hi : k - 40 ∈ List.range 26 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp dimTable_light_ok (k - 40) hi
    have h40k : 40 + (k - 40) = k := by omega
    rwa [h40k] at h
  unfold checkDimLight at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hk1, hbN⟩, hlbL⟩, hall⟩
  rw [he_k] at hk1 hall
  refine min_rk_det_lll_bound hk1 r hr_pos hp (div_pos (by exact_mod_cast hbN) (by norm_num))
    (by norm_num) (div_pos one_pos (by exact_mod_cast hlbL)) hdet hub hr0 hsiegel fun m => ?_
  have hmem : m.val ∈ List.range k := List.mem_range.mpr m.isLt
  exact checkMinRkStep_sound (by decide) hlbL m (List.all_eq_true.mp hall m.val hmem) hp hp_le

/-- Certified 26-dimension (`40 ≤ k ≤ 65`) Heavy-prime (`p ≤ 2^(dimEntry k).pLog2H`) `min_rk` lower bound (`B3 + S9`, Siegel `α = 136/100`). -/
public theorem min_rk_dim_heavy {k : ℕ} (h40 : 40 ≤ k) (h65 : k ≤ 65)
    (r : Fin k → ℝ) (hr_pos : ∀ i, 0 < r i)
    {p : ℝ} (hp : 0 < p) (hp_le : p ≤ (2 : ℝ) ^ (dimEntry k).pLog2H)
    (hdet : (∏ i : Fin k, r i) = 1 / p)
    (hub : ∀ i : Fin k, r i ≤ ((dimEntry k).bNum : ℝ) / 10000)
    (hr0 : (1 : ℝ) / 8 ≤ r ⟨0, by omega⟩)
    (hsiegel : ∀ i j : Fin k, i ≤ j → (100 / 136 : ℝ) ^ (j.val - i.val) * (r i) ^ 2 ≤ (r j) ^ 2) :
    ∀ m : Fin k, (1 : ℝ) / ((dimEntry k).lbDenH : ℝ) ≤ r m := by
  have he_k : (dimEntry k).k = k := dimEntry_k h40 h65
  have hchk : checkDimHeavy (dimEntry k) = true := by
    have hi : k - 40 ∈ List.range 26 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp dimTable_heavy_ok (k - 40) hi
    have h40k : 40 + (k - 40) = k := by omega
    rwa [h40k] at h
  unfold checkDimHeavy at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hk1, hbN⟩, hlbH⟩, hall⟩
  rw [he_k] at hk1 hall
  refine min_rk_det_lll_bound hk1 r hr_pos hp (div_pos (by exact_mod_cast hbN) (by norm_num))
    (by norm_num) (div_pos one_pos (by exact_mod_cast hlbH)) hdet hub hr0 hsiegel fun m => ?_
  have hmem : m.val ∈ List.range k := List.mem_range.mpr m.isLt
  exact checkMinRkStep_sound (by decide) hlbH m (List.all_eq_true.mp hall m.val hmem) hp hp_le

/-- Certified 26-dimension (`40 ≤ k ≤ 65`) `Tier1Safe` (`ρ_H ≤ 2^{18.20} < 2^{22.72}`) and
`D_min(H) ≥ 3,000` (Siegel `α = 136/100`) for real tower scales `s_eff ≤ (dimEntry k).sEffMax`
(`38` for `40..63`, `34` for `64`, `32` for `65`). -/
public theorem tier1_rho_and_Dmin_dim {k : ℕ} (h40 : 40 ≤ k) (h65 : k ≤ 65)
    {min_rk s_eff : ℝ}
    (hrk : (1 : ℝ) / ((dimEntry k).lbDenH : ℝ) ≤ min_rk)
    (hs_pos : 0 < s_eff) (hs_le : s_eff ≤ ((dimEntry k).sEffMax : ℝ)) :
    ((19 : ℝ) / 20) * Real.sqrt k * s_eff / min_rk ≤ (2 : ℝ) ^ ((182 : ℝ) / 10) ∧
    (2 : ℝ) ^ ((182 : ℝ) / 10) < (2 : ℝ) ^ ((2272 : ℝ) / 100) ∧
    (3000 : ℝ) ≤ min_rk ^ 2 * (2 : ℝ) ^ ((419 : ℝ) / 10) / (((19 : ℝ) / 20) * s_eff) ^ 2 := by
  let e := dimEntry k
  have he_k : e.k = k := dimEntry_k h40 h65
  have hchk : checkDimTier1 e = true := by
    have hi : k - 40 ∈ List.range 26 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp dimTable_tier1_ok (k - 40) hi
    have h40k : 40 + (k - 40) = k := by omega
    rwa [h40k] at h
  unfold checkDimTier1 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hlbH, hsMax⟩, hrho_nat⟩, hDmin_nat⟩
  rw [he_k] at hrho_nat
  have hlbHR : (0 : ℝ) < (e.lbDenH : ℝ) := by exact_mod_cast hlbH
  have hsMaxR : (0 : ℝ) < (e.sEffMax : ℝ) := by exact_mod_cast hsMax
  refine ⟨?_, ?_, ?_⟩
  · have hdiv : ((19 : ℝ) / 20) * Real.sqrt k * s_eff / min_rk ≤
        (((19 : ℝ) / 20) * Real.sqrt k * (e.sEffMax : ℝ)) / ((1 : ℝ) / (e.lbDenH : ℝ)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) hrk
      exact mul_le_mul_of_nonneg_left hs_le (by positivity)
    have hsq_le : ((((19 : ℝ) / 20) * Real.sqrt k * (e.sEffMax : ℝ)) /
        ((1 : ℝ) / (e.lbDenH : ℝ))) ^ 2 ≤ (300000 : ℝ) ^ 2 := by
      have hnatR : (((19 * e.sEffMax * e.lbDenH) ^ 2 * k : ℕ) : ℝ) ≤ (((20 * 300000) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hrho_nat
      push_cast at hnatR
      have hrew : ((((19 : ℝ) / 20) * Real.sqrt k * (e.sEffMax : ℝ)) /
          ((1 : ℝ) / (e.lbDenH : ℝ))) ^ 2 =
          ((19 * (e.sEffMax : ℝ) * (e.lbDenH : ℝ)) ^ 2 * (k : ℝ)) / (20 : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        field_simp [hlbHR.ne']
      rw [hrew, div_le_iff₀ (by norm_num)]
      linarith
    have h300 : (((19 : ℝ) / 20) * Real.sqrt k * (e.sEffMax : ℝ)) / ((1 : ℝ) / (e.lbDenH : ℝ)) ≤ 300000 := by
      nlinarith [show (0 : ℝ) ≤ (((19 : ℝ) / 20) * Real.sqrt k * (e.sEffMax : ℝ)) /
        ((1 : ℝ) / (e.lbDenH : ℝ)) by positivity]
    exact (hdiv.trans h300).trans pow_300000_le_2_182
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  · have hnum : ((1 : ℝ) / (e.lbDenH : ℝ)) ^ 2 * 4090000000000 ≤
        min_rk ^ 2 * (2 : ℝ) ^ ((419 : ℝ) / 10) :=
      mul_le_mul (sq_le_sq' (by linarith [one_div_pos.mpr hlbHR]) hrk) pow_4090B_le_2_419
        (by norm_num) (sq_nonneg _)
    have hden : (((19 : ℝ) / 20) * s_eff) ^ 2 ≤ (((19 : ℝ) / 20) * (e.sEffMax : ℝ)) ^ 2 :=
      sq_le_sq' (by nlinarith) (by nlinarith)
    have hdiv : (((1 : ℝ) / (e.lbDenH : ℝ)) ^ 2 * 4090000000000) /
          (((19 : ℝ) / 20) * (e.sEffMax : ℝ)) ^ 2 ≤
        min_rk ^ 2 * (2 : ℝ) ^ ((419 : ℝ) / 10) / (((19 : ℝ) / 20) * s_eff) ^ 2 :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hval : (3000 : ℝ) ≤ (((1 : ℝ) / (e.lbDenH : ℝ)) ^ 2 * 4090000000000) /
        (((19 : ℝ) / 20) * (e.sEffMax : ℝ)) ^ 2 := by
      have hnatR : ((3000 * (e.lbDenH * 19 * e.sEffMax) ^ 2 : ℕ) : ℝ) ≤
          ((400 * 4090000000000 : ℕ) : ℝ) := by exact_mod_cast hDmin_nat
      push_cast at hnatR
      have hrew : (((1 : ℝ) / (e.lbDenH : ℝ)) ^ 2 * 4090000000000) /
          (((19 : ℝ) / 20) * (e.sEffMax : ℝ)) ^ 2 =
          (400 * 4090000000000) / ((e.lbDenH : ℝ) * 19 * (e.sEffMax : ℝ)) ^ 2 := by
        field_simp [hlbHR.ne', hsMaxR.ne']; ring
      rw [hrew, le_div_iff₀ (by positivity)]
      linarith
    exact hval.trans hdiv

/-- **Bundled Step 1 Master Specification (`dim65-spec.md §8.2`):**
Packages the 5-line `theta3_le_one_add_inv`, Step 1 random superlattice Markov bound
(`e_0 = 7/100, δ_0 = 34/100`), `S9` `r_min = 1/8` anti-concentration (`≤ 10^{-18}`),
and `B3` `det + 0.99-LLL` (Siegel `α = 136/100`) `min_rk` / `Tier1Safe` (`ρ_H ≤ 2^{18.20} < 2^{22.72}`) /
`D_min ≥ 3,088` for real tower scales (`s_eff ≤ 32` at `k = 65`; see `anticonc_dim_le_1e18`,
`min_rk_dim_light`, `min_rk_dim_heavy`, and `tier1_rho_and_Dmin_dim` for all 26 dimensions `40 ≤ k ≤ 65`). -/
public theorem superlattice_markov_anticonc_minrk :
    (∀ {a : ℝ}, 0 < a →
      (∑' n : ℤ, Real.exp (-Real.pi * a ^ 2 * (n : ℝ) ^ 2)) ≤ 1 + 1 / a) ∧
    (∀ {p k : ℕ} (hp : Nat.Prime p), 1 ≤ k → ∀ (f : (Fin k → ℤ) → ℝ),
      (∀ w, 0 ≤ f w) → Summable f →
      (∑' u : Fin k → ℤ, f (fun i => (p : ℤ) * u i)) +
          (1 / (p : ℝ)) * (∑' w : Fin k → ℤ, f w) ≤ ((34 : ℝ) / 100) * ((7 : ℝ) / 100) →
      haveI : NeZero p := ⟨hp.ne_zero⟩
      (((nonzeroZMod p k).filter fun z =>
          ((7 : ℝ) / 100) < ∑' w : Fin k → ℤ, if dualSuperlatticePred p z w then f w else 0).card : ℝ) /
        ((p ^ k - 1 : ℕ) : ℝ) ≤ (34 : ℝ) / 100) ∧
    (∀ {p : ℕ}, 257 ≤ p → p ≤ 2 ^ 143 →
      let s : ℝ := (1 / 8 : ℝ) * Real.sqrt (2 * Real.pi / 65)
      (p : ℝ) * (1 + (601 / 100 : ℝ) / ((p : ℝ) * s)) ^ 65 *
        (Real.sqrt (2 * Real.pi * Real.exp 1 / 65) * (1 / 8 : ℝ)) ^ 65 ≤ (10 : ℝ) ^ (-18 : ℤ)) ∧
    (∀ {min_rk s_eff : ℝ}, (1 : ℝ) / 1197 ≤ min_rk → 0 < s_eff → s_eff ≤ 32 →
      ((19 : ℝ) / 20) * Real.sqrt 65 * s_eff / min_rk ≤ (2 : ℝ) ^ ((182 : ℝ) / 10) ∧
      (2 : ℝ) ^ ((182 : ℝ) / 10) < (2 : ℝ) ^ ((2272 : ℝ) / 100) ∧
      (3088 : ℝ) ≤ min_rk ^ 2 * (2 : ℝ) ^ ((419 : ℝ) / 10) / (((19 : ℝ) / 20) * s_eff) ^ 2) :=
  ⟨fun ha => theta3_le_one_add_inv ha,
   fun hp hk f hf_nn hf_sum hE => superlattice_dual_markov hp hk f hf_nn hf_sum (by norm_num) hE,
   fun hlo hhi => anticonc_65_le_1e18 hlo hhi,
   fun hrk hs0 hs32 => tier1_rho_and_Dmin_65 hrk hs0 hs32⟩

end Submission.Math.SuperlatticeStep1
