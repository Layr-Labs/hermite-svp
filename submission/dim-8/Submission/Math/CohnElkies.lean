import Challenge
import Submission.Math.GramSchmidt
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formally Verified Cohn–Elkies Radial Laguerre–Gaussian LP Bound (`1 ≤ k ≤ 8`)

Proves that every full-rank integer lattice `B : Basis k` (`1 ≤ k ≤ 8`) admits a nonzero
lattice vector `v ∈ L(B)` satisfying `‖v‖ ≤ γ · |det B|^(1/k)` with `γ = 177 / 125 = 1.416`
(within `0.13%` of the `E_8` theoretical optimum `√2 ≈ 1.414214`).
-/

namespace HermiteSVP.LLL.CohnElkies

open HermiteSVP HermiteSVP.LLL.Math Real MeasureTheory Filter Set
open scoped BigOperators Topology

/-! ## 1. 1-D Shifted & Modulated Gaussian Poisson Summation -/

private lemma summable_int_inv_sq : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else ((n : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    simpa [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr one_lt_two
  have hint : Summable (fun n : ℤ => ((n : ℝ) ^ 2)⁻¹) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat, hnat.congr fun n => by simp⟩
  refine hint.congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra h0; exact hn (by simp [h0])

private lemma summable_rexp_neg_quad_shift {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a * ((n : ℝ) + s) ^ 2)) := by
  set c : ℝ := Real.pi * a / 2
  have hc : 0 < c := by positivity
  set M : ℝ := Real.exp (Real.pi * a * s ^ 2) * max 1 c⁻¹
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_ (summable_int_inv_sq.mul_left M)
  intro n
  have hquad : c * (n : ℝ) ^ 2 - Real.pi * a * s ^ 2 ≤ Real.pi * a * ((n : ℝ) + s) ^ 2 := by
    dsimp only [c]; nlinarith [sq_nonneg ((n : ℝ) + 2 * s), mul_pos Real.pi_pos ha]
  have hexp1 : Real.exp (-Real.pi * a * ((n : ℝ) + s) ^ 2) ≤
      Real.exp (Real.pi * a * s ^ 2) * Real.exp (-c * (n : ℝ) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  by_cases hn : n = 0
  · subst hn; simp only [ite_true, mul_one, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      Real.exp_zero, mul_one] at hexp1 ⊢
    exact le_trans hexp1 (le_mul_of_one_le_right (Real.exp_nonneg _) (le_max_left 1 c⁻¹))
  · simp only [hn, ite_false]
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
    have hexp2 : Real.exp (-c * (n : ℝ) ^ 2) ≤ c⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
      have h1 : c * (n : ℝ) ^ 2 ≤ Real.exp (c * (n : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp (c * (n : ℝ) ^ 2)]
      have h2 : (Real.exp (c * (n : ℝ) ^ 2))⁻¹ ≤ (c * (n : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (mul_pos hc hn2) h1
      rw [← Real.exp_neg, mul_inv] at h2
      simpa [neg_mul] using h2
    calc Real.exp (-Real.pi * a * ((n : ℝ) + s) ^ 2)
        ≤ Real.exp (Real.pi * a * s ^ 2) * (c⁻¹ * ((n : ℝ) ^ 2)⁻¹) :=
          le_trans hexp1 (mul_le_mul_of_nonneg_left hexp2 (Real.exp_nonneg _))
      _ = (Real.exp (Real.pi * a * s ^ 2) * c⁻¹) * ((n : ℝ) ^ 2)⁻¹ := by ring
      _ ≤ M * ((n : ℝ) ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (le_max_right 1 c⁻¹) (Real.exp_nonneg _)

private lemma norm_cexp_shift_mod (a s c : ℝ) (n : ℤ) :
    ‖Complex.exp (-↑Real.pi * ↑a * ((n : ℂ) + ↑s) ^ 2 +
      2 * ↑Real.pi * Complex.I * ↑c * (n : ℂ))‖ =
    Real.exp (-Real.pi * a * ((n : ℝ) + s) ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  have h1 : (-↑Real.pi * ↑a * ((n : ℂ) + ↑s) ^ 2) = ((-Real.pi * a * ((n : ℝ) + s) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have h2 : (2 * ↑Real.pi * Complex.I * ↑c * (n : ℂ)) = Complex.I * ((2 * Real.pi * c * (n : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma norm_cexp_dual_mod (a s c : ℝ) (m : ℤ) :
    ‖Complex.exp (-↑Real.pi / ↑a * ((m : ℂ) - ↑c) ^ 2 +
      2 * ↑Real.pi * Complex.I * ((m : ℂ) - ↑c) * ↑s)‖ =
    Real.exp (-Real.pi / a * ((m : ℝ) - c) ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  have h1 : (-↑Real.pi / ↑a * ((m : ℂ) - ↑c) ^ 2) = ((-Real.pi / a * ((m : ℝ) - c) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have h2 : (2 * ↑Real.pi * Complex.I * ((m : ℂ) - ↑c) * ↑s) =
      Complex.I * ((2 * Real.pi * ((m : ℝ) - c) * s : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma summable_cexp_neg_sq_shift_mod {a : ℝ} (ha : 0 < a) (s c : ℝ) :
    Summable (fun n : ℤ => Complex.exp (-↑Real.pi * ↑a * ((n : ℂ) + ↑s) ^ 2 +
      2 * ↑Real.pi * Complex.I * ↑c * (n : ℂ))) := by
  apply Summable.of_norm
  refine (summable_rexp_neg_quad_shift ha s).congr fun n => (norm_cexp_shift_mod a s c n).symm

private lemma tsum_cexp_neg_sq_shift_mod {a : ℝ} (ha : 0 < a) (s c : ℝ) :
    (∑' n : ℤ, Complex.exp (-↑Real.pi * ↑a * ((n : ℂ) + ↑s) ^ 2 +
      2 * ↑Real.pi * Complex.I * ↑c * (n : ℂ))) =
    ((Real.sqrt a : ℂ)⁻¹) *
    (∑' m : ℤ, Complex.exp (-↑Real.pi / ↑a * ((m : ℂ) - ↑c) ^ 2 +
      2 * ↑Real.pi * Complex.I * ((m : ℂ) - ↑c) * ↑s)) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hq := Complex.tsum_exp_neg_quadratic haC (-(a : ℂ) * (s : ℂ) + Complex.I * (c : ℂ))
  have hmul := congrArg (fun z => Complex.exp (-↑Real.pi * ↑a * (s : ℂ) ^ 2) * z) hq
  rw [← tsum_mul_left] at hmul
  have hlhs : (∑' n : ℤ, Complex.exp (-↑Real.pi * ↑a * (s : ℂ) ^ 2) *
      Complex.exp (-↑Real.pi * ↑a * (n : ℂ) ^ 2 + 2 * ↑Real.pi * (-(a : ℂ) * (s : ℂ) + Complex.I * (c : ℂ)) * (n : ℂ))) =
      (∑' n : ℤ, Complex.exp (-↑Real.pi * ↑a * ((n : ℂ) + ↑s) ^ 2 +
        2 * ↑Real.pi * Complex.I * ↑c * (n : ℂ))) := by
    congr 1; ext n; rw [← Complex.exp_add]; congr 1; ring
  have hsqrt : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt a : ℂ)⁻¹) := by
    rw [one_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]; push_cast; rfl
  have hrhs : Complex.exp (-↑Real.pi * ↑a * (s : ℂ) ^ 2) *
      (1 / (a : ℂ) ^ (1 / 2 : ℂ) * ∑' m : ℤ, Complex.exp (-↑Real.pi / ↑a * ((m : ℂ) + Complex.I * (-(a : ℂ) * (s : ℂ) + Complex.I * (c : ℂ))) ^ 2)) =
      ((Real.sqrt a : ℂ)⁻¹) *
      (∑' m : ℤ, Complex.exp (-↑Real.pi / ↑a * ((m : ℂ) - ↑c) ^ 2 +
        2 * ↑Real.pi * Complex.I * ((m : ℂ) - ↑c) * ↑s)) := by
    rw [hsqrt, mul_left_comm]
    congr 1
    rw [← tsum_mul_left]
    congr 1; ext m; rw [← Complex.exp_add]; congr 1
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hinner : (m : ℂ) + Complex.I * (-(a : ℂ) * (s : ℂ) + Complex.I * (c : ℂ)) =
        ((m : ℂ) - (c : ℂ)) - Complex.I * (a : ℂ) * (s : ℂ) := by
      calc (m : ℂ) + Complex.I * (-(a : ℂ) * (s : ℂ) + Complex.I * (c : ℂ))
          = (m : ℂ) - Complex.I * (a : ℂ) * (s : ℂ) + (Complex.I * Complex.I) * (c : ℂ) := by ring
        _ = (m : ℂ) - Complex.I * (a : ℂ) * (s : ℂ) + (-1) * (c : ℂ) := by rw [Complex.I_mul_I]
        _ = ((m : ℂ) - (c : ℂ)) - Complex.I * (a : ℂ) * (s : ℂ) := by ring
    rw [hinner]
    have hsq : (((m : ℂ) - (c : ℂ)) - Complex.I * (a : ℂ) * (s : ℂ)) ^ 2 =
        ((m : ℂ) - (c : ℂ)) ^ 2 - 2 * Complex.I * (a : ℂ) * ((m : ℂ) - (c : ℂ)) * (s : ℂ) - (a : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
      calc (((m : ℂ) - (c : ℂ)) - Complex.I * (a : ℂ) * (s : ℂ)) ^ 2
          = ((m : ℂ) - (c : ℂ)) ^ 2 - 2 * Complex.I * (a : ℂ) * ((m : ℂ) - (c : ℂ)) * (s : ℂ) +
              (Complex.I * Complex.I) * (a : ℂ) ^ 2 * (s : ℂ) ^ 2 := by ring
        _ = ((m : ℂ) - (c : ℂ)) ^ 2 - 2 * Complex.I * (a : ℂ) * ((m : ℂ) - (c : ℂ)) * (s : ℂ) - (a : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
            rw [Complex.I_mul_I]; ring
    rw [hsq]; field_simp [ha0]; ring
  rw [← hlhs, hmul, hrhs]

private lemma tsum_rexp_neg_quad_shift_le {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (∑' n : ℤ, Real.exp (-Real.pi * a * ((n : ℝ) + s) ^ 2)) ≤
    (Real.sqrt a)⁻¹ * (∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2)) := by
  have hps := tsum_cexp_neg_sq_shift_mod ha s 0
  have hre := congrArg Complex.re hps
  have hlhs_re : (∑' n : ℤ, Complex.exp (-↑Real.pi * ↑a * ((n : ℂ) + ↑s) ^ 2 +
      2 * ↑Real.pi * Complex.I * ↑(0 : ℝ) * (n : ℂ))).re =
      ∑' n : ℤ, Real.exp (-Real.pi * a * ((n : ℝ) + s) ^ 2) := by
    rw [Complex.re_tsum (summable_cexp_neg_sq_shift_mod ha s 0)]
    apply tsum_congr; intro n
    have hcast : Complex.exp (-↑Real.pi * ↑a * ((n : ℂ) + ↑s) ^ 2 +
        2 * ↑Real.pi * Complex.I * ↑(0 : ℝ) * (n : ℂ)) =
        ((Real.exp (-Real.pi * a * ((n : ℝ) + s) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hlhs_re] at hre
  rw [hre]
  have hsumM_norm : Summable (fun m : ℤ => ‖Complex.exp (-↑Real.pi / ↑a * ((m : ℂ) - ↑(0 : ℝ)) ^ 2 +
      2 * ↑Real.pi * Complex.I * ((m : ℂ) - ↑(0 : ℝ)) * ↑s)‖) := by
    refine (summable_rexp_neg_quad_shift (inv_pos.mpr ha) 0).congr fun m => ?_
    rw [norm_cexp_dual_mod]; simp [div_eq_mul_inv]
  set S : ℂ := ∑' m : ℤ, Complex.exp (-↑Real.pi / ↑a * ((m : ℂ) - ↑(0 : ℝ)) ^ 2 +
      2 * ↑Real.pi * Complex.I * ((m : ℂ) - ↑(0 : ℝ)) * ↑s)
  have hre_mul : (((Real.sqrt a : ℂ)⁻¹) * S).re = (Real.sqrt a)⁻¹ * S.re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hre_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc S.re
      ≤ ‖S‖ := Complex.re_le_norm S
    _ ≤ ∑' m : ℤ, ‖Complex.exp (-↑Real.pi / ↑a * ((m : ℂ) - ↑(0 : ℝ)) ^ 2 +
          2 * ↑Real.pi * Complex.I * ((m : ℂ) - ↑(0 : ℝ)) * ↑s)‖ := norm_tsum_le_tsum_norm hsumM_norm
    _ = ∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2) := by
        apply tsum_congr; intro m; rw [norm_cexp_dual_mod]; simp

/-! ## 2. `k`-Dimensional Upper-Triangular Lattice Jacobi Theta Identity -/

/-- Forward substitution solving `Uᵀ w = v` for an upper-triangular `U` with positive diagonal. -/
private noncomputable def triSolve : ∀ {k : ℕ}, Matrix (Fin k) (Fin k) ℝ → (Fin k → ℝ) → (Fin k → ℝ)
  | 0, _, _ => Fin.elim0
  | k + 1, U, v =>
    let w0 := v 0 / U 0 0
    let U' : Matrix (Fin k) (Fin k) ℝ := fun i j => U i.succ j.succ
    let v' : Fin k → ℝ := fun j => v j.succ - U 0 j.succ * w0
    Fin.cons w0 (triSolve U' v')

private lemma triSolve_zero : ∀ {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ),
    triSolve U 0 = 0
  | 0, _ => by ext i; exact Fin.elim0 i
  | k + 1, U => by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [triSolve]
    · intro j
      have hv : (fun j : Fin k => (0 : Fin (k + 1) → ℝ) j.succ - U 0 j.succ * (0 / U 0 0)) = 0 := by
        ext l; simp
      change triSolve (fun i j => U i.succ j.succ) (fun j => (0 : Fin (k + 1) → ℝ) j.succ - U 0 j.succ * (0 / U 0 0)) j = 0
      rw [hv]; exact congrFun (triSolve_zero _) j

private lemma triSolve_cons_normSq {k : ℕ} (U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (φ : Fin (k + 1) → ℝ) (z0 : ℤ) (z' : Fin k → ℤ) :
    (∑ i : Fin (k + 1), (triSolve U (fun j => ((Fin.cons z0 z' : Fin (k + 1) → ℤ) j : ℝ) - φ j) i) ^ 2) =
    (((z0 : ℝ) - φ 0) / U 0 0) ^ 2 +
    ∑ i : Fin k, (triSolve (fun a b => U a.succ b.succ)
      (fun j => (z' j : ℝ) - (φ j.succ + U 0 j.succ * ((z0 : ℝ) - φ 0) / U 0 0)) i) ^ 2 := by
  rw [Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  simp only [triSolve, Fin.cons_zero, Fin.cons_succ]
  have hv : (fun j : Fin k => (z' j : ℝ) - φ j.succ - U 0 j.succ * (((z0 : ℝ) - φ 0) / U 0 0)) =
      fun j => (z' j : ℝ) - (φ j.succ + U 0 j.succ * ((z0 : ℝ) - φ 0) / U 0 0) := by
    ext j; ring
  rw [hv]

private lemma tri_cons_normSq {k : ℕ} (U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hdiag0 : U 0 0 ≠ 0) (hupper : ∀ i : Fin k, U i.succ 0 = 0)
    (y0 : ℤ) (y' : Fin k → ℤ) :
    (∑ i : Fin (k + 1), (∑ j : Fin (k + 1), U i j * ((Fin.cons y0 y' : Fin (k + 1) → ℤ) j : ℝ)) ^ 2) =
    (U 0 0) ^ 2 * ((y0 : ℝ) + (∑ j : Fin k, U 0 j.succ * (y' j : ℝ)) / U 0 0) ^ 2 +
    ∑ i : Fin k, (∑ j : Fin k, U i.succ j.succ * (y' j : ℝ)) ^ 2 := by
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← mul_pow]; congr 1; field_simp [hdiag0]
  · apply Finset.sum_congr rfl; intro i _
    congr 1; rw [Fin.sum_univ_succ]
    simp only [hupper i, zero_mul, zero_add, Fin.cons_succ]

private lemma summable_tri_rexp : ∀ (k : ℕ) (U : Matrix (Fin k) (Fin k) ℝ)
    (hdiag : ∀ i, 0 < U i i) (hupper : ∀ i j : Fin k, j < i → U i j = 0)
    {t : ℝ} (ht : 0 < t),
    Summable (fun y : Fin k → ℤ =>
      Real.exp (-Real.pi * t * ∑ i : Fin k, (∑ j : Fin k, U i j * (y j : ℝ)) ^ 2))
  | 0, _, _, _, _, _ => Summable.of_finite
  | k + 1, U, hdiag, hupper, t, ht => by
    let U' : Matrix (Fin k) (Fin k) ℝ := fun i j => U i.succ j.succ
    have ih := summable_tri_rexp k U' (fun i => hdiag i.succ)
      (fun i j h => hupper i.succ j.succ (Fin.succ_lt_succ_iff.mpr h)) ht
    let e : (Fin k → ℤ) × ℤ ≃ (Fin (k + 1) → ℤ) :=
      (Equiv.prodComm (Fin k → ℤ) ℤ).trans (Fin.consEquiv (fun _ : Fin (k + 1) => ℤ))
    have ha0 : 0 < t * (U 0 0) ^ 2 := mul_pos ht (sq_pos_of_pos (hdiag 0))
    let f1 : (Fin k → ℤ) → ℤ → ℝ := fun y' y0 =>
      Real.exp (-Real.pi * (t * (U 0 0) ^ 2) *
        ((y0 : ℝ) + (∑ j : Fin k, U 0 j.succ * (y' j : ℝ)) / U 0 0) ^ 2)
    let f2 : (Fin k → ℤ) → ℝ := fun y' =>
      Real.exp (-Real.pi * t * ∑ i : Fin k, (∑ j : Fin k, U' i j * (y' j : ℝ)) ^ 2)
    have hsplit : ∀ p : (Fin k → ℤ) × ℤ,
        Real.exp (-Real.pi * t * ∑ i : Fin (k + 1), (∑ j : Fin (k + 1), U i j * (e p j : ℝ)) ^ 2) =
        f1 p.1 p.2 * f2 p.1 := by
      intro ⟨y', y0⟩
      dsimp only [f1, f2]
      rw [← Real.exp_add]; apply congrArg Real.exp
      dsimp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Fin.consEquiv_apply, Prod.swap_prod_mk]
      rw [tri_cons_normSq U (hdiag 0).ne' (fun i => hupper i.succ 0 (Fin.succ_pos i)) y0 y']
      ring
    have hsum_row : ∀ y' : Fin k → ℤ, Summable (fun y0 : ℤ => f1 y' y0 * f2 y') := fun y' =>
      (summable_rexp_neg_quad_shift ha0 _).mul_right (f2 y')
    set C : ℝ := (Real.sqrt (t * (U 0 0) ^ 2))⁻¹ * (∑' m : ℤ, Real.exp (-Real.pi / (t * (U 0 0) ^ 2) * (m : ℝ) ^ 2))
    have hsum_outer : Summable (fun y' : Fin k → ℤ => ∑' y0 : ℤ, f1 y' y0 * f2 y') :=
      Summable.of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        (fun y' => by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (tsum_rexp_neg_quad_shift_le ha0 _) (Real.exp_nonneg _))
        (ih.mul_left C)
    have hprod_sum : Summable (fun p : (Fin k → ℤ) × ℤ => f1 p.1 p.2 * f2 p.1) :=
      (summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).mpr ⟨hsum_row, hsum_outer⟩
    exact e.summable_iff.mp (hprod_sum.congr fun p => (hsplit p).symm)

private lemma summable_triSolve_rexp_le : ∀ (k : ℕ) (U : Matrix (Fin k) (Fin k) ℝ)
    (hdiag : ∀ i, 0 < U i i) {s : ℝ} (hs : 0 < s),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Fin k → ℝ,
      Summable (fun z : Fin k → ℤ =>
        Real.exp (-Real.pi * s * ∑ i : Fin k, (triSolve U (fun j => (z j : ℝ) - φ j) i) ^ 2)) ∧
      (∑' z : Fin k → ℤ,
        Real.exp (-Real.pi * s * ∑ i : Fin k, (triSolve U (fun j => (z j : ℝ) - φ j) i) ^ 2)) ≤ C
  | 0, _, _, _, _ => by
    refine ⟨1, zero_le_one, fun _ => ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype]; simp
  | k + 1, U, hdiag, s, hs => by
    let U' : Matrix (Fin k) (Fin k) ℝ := fun i j => U i.succ j.succ
    obtain ⟨C', hC'0, hIH⟩ := summable_triSolve_rexp_le k U' (fun i => hdiag i.succ) hs
    have ha0 : 0 < s / (U 0 0) ^ 2 := div_pos hs (sq_pos_of_pos (hdiag 0))
    set C0 := (Real.sqrt (s / (U 0 0) ^ 2))⁻¹ * (∑' m : ℤ, Real.exp (-Real.pi / (s / (U 0 0) ^ 2) * (m : ℝ) ^ 2))
    have hC0_nn : 0 ≤ C0 := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (tsum_nonneg fun _ => Real.exp_nonneg _)
    refine ⟨C0 * C', mul_nonneg hC0_nn hC'0, fun φ => ?_⟩
    let e : ℤ × (Fin k → ℤ) ≃ (Fin (k + 1) → ℤ) := Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)
    let f1 : ℤ → ℝ := fun z0 => Real.exp (-Real.pi * (s / (U 0 0) ^ 2) * ((z0 : ℝ) + (-φ 0)) ^ 2)
    let f2 : ℤ → (Fin k → ℤ) → ℝ := fun z0 z' =>
      Real.exp (-Real.pi * s * ∑ i : Fin k,
        (triSolve U' (fun j => (z' j : ℝ) - (φ j.succ + U 0 j.succ * ((z0 : ℝ) - φ 0) / U 0 0)) i) ^ 2)
    have hsplit : ∀ p : ℤ × (Fin k → ℤ),
        Real.exp (-Real.pi * s * ∑ i : Fin (k + 1), (triSolve U (fun j => (e p j : ℝ) - φ j) i) ^ 2) =
        f1 p.1 * f2 p.1 p.2 := by
      intro ⟨z0, z'⟩
      dsimp only [f1, f2, e, Fin.consEquiv_apply]
      rw [← Real.exp_add]; congr 1
      rw [triSolve_cons_normSq U φ z0 z']
      ring
    have hsum_f1 : Summable f1 := summable_rexp_neg_quad_shift ha0 (-φ 0)
    have hsum_row : ∀ z0, Summable (fun z' => f1 z0 * f2 z0 z') := fun z0 => (hIH _).1.mul_left (f1 z0)
    have hsum_outer : Summable (fun z0 => ∑' z', f1 z0 * f2 z0 z') := by
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        (fun z0 => by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hIH _).2 (Real.exp_nonneg _))
        (hsum_f1.mul_right C')
    have hprod_sum : Summable (fun p : ℤ × (Fin k → ℤ) => f1 p.1 * f2 p.1 p.2) :=
      (summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).mpr ⟨hsum_row, hsum_outer⟩
    have hprod_sum' : Summable (fun p : ℤ × (Fin k → ℤ) =>
        Real.exp (-Real.pi * s * ∑ i : Fin (k + 1), (triSolve U (fun j => (e p j : ℝ) - φ j) i) ^ 2)) :=
      hprod_sum.congr fun p => (hsplit p).symm
    refine ⟨e.summable_iff.mp hprod_sum', ?_⟩
    rw [← e.tsum_eq]
    have htsum_eq : (∑' p : ℤ × (Fin k → ℤ),
        Real.exp (-Real.pi * s * ∑ i : Fin (k + 1), (triSolve U (fun j => (e p j : ℝ) - φ j) i) ^ 2)) =
        ∑' z0 : ℤ, f1 z0 * ∑' z' : Fin k → ℤ, f2 z0 z' := by
      simp_rw [hsplit]
      rw [hprod_sum.tsum_prod' hsum_row]
      simp_rw [tsum_mul_left]
    rw [htsum_eq]
    calc (∑' z0 : ℤ, f1 z0 * ∑' z' : Fin k → ℤ, f2 z0 z')
        ≤ ∑' z0 : ℤ, f1 z0 * C' := by
          apply Summable.tsum_le_tsum (fun z0 => mul_le_mul_of_nonneg_left (hIH _).2 (Real.exp_nonneg _))
          · exact hsum_outer.congr fun z0 => tsum_mul_left
          · exact hsum_f1.mul_right C'
      _ = (∑' z0 : ℤ, f1 z0) * C' := tsum_mul_right
      _ ≤ C0 * C' := mul_le_mul_of_nonneg_right (tsum_rexp_neg_quad_shift_le ha0 (-φ 0)) hC'0

private lemma norm_cexp_tri {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (φ : Fin k → ℝ) (y : Fin k → ℤ) :
    ‖Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U i j : ℂ) * (y j : ℂ)) ^ 2 +
      2 * ↑Real.pi * Complex.I * ∑ i : Fin k, (φ i : ℂ) * (y i : ℂ))‖ =
    Real.exp (-Real.pi * t * ∑ i : Fin k, (∑ j : Fin k, U i j * (y j : ℝ)) ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  have h1 : (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U i j : ℂ) * (y j : ℂ)) ^ 2) =
      ((-Real.pi * t * ∑ i : Fin k, (∑ j : Fin k, U i j * (y j : ℝ)) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have h2 : (2 * ↑Real.pi * Complex.I * ∑ i : Fin k, (φ i : ℂ) * (y i : ℂ)) =
      Complex.I * ((2 * Real.pi * ∑ i : Fin k, φ i * (y i : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]

private theorem tri_theta_eq : ∀ (k : ℕ) (U : Matrix (Fin k) (Fin k) ℝ)
    (hdiag : ∀ i, 0 < U i i) (hupper : ∀ i j : Fin k, j < i → U i j = 0)
    {t : ℝ} (ht : 0 < t) (φ : Fin k → ℝ),
    (∑' y : Fin k → ℤ, Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U i j : ℂ) * (y j : ℂ)) ^ 2 +
      2 * ↑Real.pi * Complex.I * ∑ i : Fin k, (φ i : ℂ) * (y i : ℂ))) =
    (∏ i : Fin k, ((Real.sqrt (t * (U i i) ^ 2) : ℂ)⁻¹)) *
    (∑' z : Fin k → ℤ, Complex.exp (-↑Real.pi / ↑t * ∑ i : Fin k,
      (triSolve U (fun j => (z j : ℝ) - φ j) i : ℂ) ^ 2))
  | 0, _, _, _, _, _, _ => by
    rw [tsum_fintype, tsum_fintype]; simp
  | k + 1, U, hdiag, hupper, t, ht, φ => by
    let U' : Matrix (Fin k) (Fin k) ℝ := fun i j => U i.succ j.succ
    have hdiag' : ∀ i, 0 < U' i i := fun i => hdiag i.succ
    have hupper' : ∀ i j : Fin k, j < i → U' i j = 0 := fun i j h => hupper i.succ j.succ (Fin.succ_lt_succ_iff.mpr h)
    have ha0 : 0 < t * (U 0 0) ^ 2 := mul_pos ht (sq_pos_of_pos (hdiag 0))
    have hU0R : U 0 0 ≠ 0 := (hdiag 0).ne'
    have hU0 : (U 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU0R
    let e : (Fin k → ℤ) × ℤ ≃ (Fin (k + 1) → ℤ) :=
      (Equiv.prodComm (Fin k → ℤ) ℤ).trans (Fin.consEquiv (fun _ : Fin (k + 1) => ℤ))
    let eZ : ℤ × (Fin k → ℤ) ≃ (Fin (k + 1) → ℤ) := Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)
    have hsumL : Summable (fun p : (Fin k → ℤ) × ℤ =>
        Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin (k + 1), (∑ j : Fin (k + 1), (U i j : ℂ) * (e p j : ℂ)) ^ 2 +
          2 * ↑Real.pi * Complex.I * ∑ i : Fin (k + 1), (φ i : ℂ) * (e p i : ℂ))) := by
      apply Summable.of_norm
      refine (e.summable_iff.mpr (summable_tri_rexp (k + 1) U hdiag hupper ht)).congr fun p =>
        (norm_cexp_tri U t φ (e p)).symm
    rw [← e.tsum_eq, hsumL.tsum_prod' (fun y' => hsumL.comp_injective (Prod.mk_right_injective y'))]
    -- Inner 1-D Poisson summation over y0
    let φ_next : ℤ → Fin k → ℝ := fun z0 j => φ j.succ + U 0 j.succ * ((z0 : ℝ) - φ 0) / U 0 0
    have hinner : ∀ y' : Fin k → ℤ,
        (∑' y0 : ℤ, Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin (k + 1), (∑ j : Fin (k + 1), (U i j : ℂ) * (e (y', y0) j : ℂ)) ^ 2 +
          2 * ↑Real.pi * Complex.I * ∑ i : Fin (k + 1), (φ i : ℂ) * (e (y', y0) i : ℂ))) =
        ((Real.sqrt (t * (U 0 0) ^ 2) : ℂ)⁻¹) *
        (∑' z0 : ℤ,
          Complex.exp (-↑Real.pi / ↑(t * (U 0 0) ^ 2) * ((z0 : ℂ) - ↑(φ 0)) ^ 2) *
          Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U' i j : ℂ) * (y' j : ℂ)) ^ 2 +
            2 * ↑Real.pi * Complex.I * ∑ j : Fin k, (φ_next z0 j : ℂ) * (y' j : ℂ))) := by
      intro y'
      set s_y : ℝ := (∑ j : Fin k, U 0 j.succ * (y' j : ℝ)) / U 0 0
      set tailC : ℂ := Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U' i j : ℂ) * (y' j : ℂ)) ^ 2 +
          2 * ↑Real.pi * Complex.I * ∑ j : Fin k, (φ j.succ : ℂ) * (y' j : ℂ))
      have hterm : ∀ y0 : ℤ,
          Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin (k + 1), (∑ j : Fin (k + 1), (U i j : ℂ) * (e (y', y0) j : ℂ)) ^ 2 +
            2 * ↑Real.pi * Complex.I * ∑ i : Fin (k + 1), (φ i : ℂ) * (e (y', y0) i : ℂ)) =
          tailC * Complex.exp (-↑Real.pi * ↑(t * (U 0 0) ^ 2) * ((y0 : ℂ) + ↑s_y) ^ 2 +
            2 * ↑Real.pi * Complex.I * ↑(φ 0) * (y0 : ℂ)) := by
        intro y0; dsimp only [tailC]; rw [← Complex.exp_add]; apply congrArg Complex.exp
        have hsqC : (∑ i : Fin (k + 1), (∑ j : Fin (k + 1), (U i j : ℂ) * (e (y', y0) j : ℂ)) ^ 2) =
            (U 0 0 : ℂ) ^ 2 * ((y0 : ℂ) + ↑s_y) ^ 2 +
            ∑ i : Fin k, (∑ j : Fin k, (U' i j : ℂ) * (y' j : ℂ)) ^ 2 := by
          have hR := tri_cons_normSq U hU0R (fun i => hupper i.succ 0 (Fin.succ_pos i)) y0 y'
          have hC := congrArg (Complex.ofReal : ℝ → ℂ) hR
          dsimp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Fin.consEquiv_apply, Prod.swap_prod_mk, U', s_y]
          simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul,
            Complex.ofReal_div, Complex.ofReal_intCast] at hC ⊢
          exact hC
        have hphC : (∑ i : Fin (k + 1), (φ i : ℂ) * (e (y', y0) i : ℂ)) =
            (φ 0 : ℂ) * (y0 : ℂ) + ∑ j : Fin k, (φ j.succ : ℂ) * (y' j : ℂ) := by
          rw [Fin.sum_univ_succ]; simp [e]
        rw [hsqC, hphC]; push_cast; ring
      simp_rw [hterm]
      rw [tsum_mul_left, tsum_cexp_neg_sq_shift_mod ha0 s_y (φ 0), mul_left_comm]
      refine congrArg (HMul.hMul _) ?_
      rw [← tsum_mul_left]
      apply tsum_congr; intro z0
      dsimp only [tailC]; rw [← Complex.exp_add, ← Complex.exp_add]; apply congrArg Complex.exp
      have hphase : 2 * ↑Real.pi * Complex.I * ((z0 : ℂ) - ↑(φ 0)) * ↑s_y +
          2 * ↑Real.pi * Complex.I * ∑ j : Fin k, (φ j.succ : ℂ) * (y' j : ℂ) =
          2 * ↑Real.pi * Complex.I * ∑ j : Fin k, (φ_next z0 j : ℂ) * (y' j : ℂ) := by
        dsimp only [s_y, φ_next]; push_cast
        rw [mul_assoc (2 * ↑Real.pi * Complex.I), ← mul_add]; refine congrArg (HMul.hMul _) ?_
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      linear_combination hphase
    simp_rw [hinner, tsum_mul_left]
    -- Commute ∑' y' and ∑' z0
    have hsum_mid : Summable (Function.uncurry fun (y' : Fin k → ℤ) (z0 : ℤ) =>
        Complex.exp (-↑Real.pi / ↑(t * (U 0 0) ^ 2) * ((z0 : ℂ) - ↑(φ 0)) ^ 2) *
        Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U' i j : ℂ) * (y' j : ℂ)) ^ 2 +
          2 * ↑Real.pi * Complex.I * ∑ j : Fin k, (φ_next z0 j : ℂ) * (y' j : ℂ))) := by
      apply Summable.of_norm
      have h1 : Summable (fun z0 : ℤ => Real.exp (-Real.pi * (t * (U 0 0) ^ 2)⁻¹ * ((z0 : ℝ) + -φ 0) ^ 2)) :=
        summable_rexp_neg_quad_shift (inv_pos.mpr ha0) (-φ 0)
      have h2 := summable_tri_rexp k U' hdiag' hupper' ht
      refine (h2.mul_of_nonneg h1 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)).congr fun ⟨y', z0⟩ => ?_
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_cexp_tri U' t (φ_next z0) y', mul_comm]
      apply congrArg (· * _)
      rw [Complex.norm_exp]; apply congrArg Real.exp
      have hcast : (-↑Real.pi / ↑(t * (U 0 0) ^ 2) * ((z0 : ℂ) - ↑(φ 0)) ^ 2) =
          ((-Real.pi * (t * (U 0 0) ^ 2)⁻¹ * ((z0 : ℝ) + -φ 0) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [← hsum_mid.tsum_comm]
    have hstep_ih : (∑' z0 : ℤ, ∑' y' : Fin k → ℤ,
        Complex.exp (-↑Real.pi / ↑(t * (U 0 0) ^ 2) * ((z0 : ℂ) - ↑(φ 0)) ^ 2) *
        Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U' i j : ℂ) * (y' j : ℂ)) ^ 2 +
          2 * ↑Real.pi * Complex.I * ∑ j : Fin k, (φ_next z0 j : ℂ) * (y' j : ℂ))) =
        (∏ i : Fin k, ((Real.sqrt (t * (U' i i) ^ 2) : ℂ)⁻¹)) *
        ∑' z0 : ℤ, Complex.exp (-↑Real.pi / ↑(t * (U 0 0) ^ 2) * ((z0 : ℂ) - ↑(φ 0)) ^ 2) *
          ∑' z' : Fin k → ℤ, Complex.exp (-↑Real.pi / ↑t * ∑ i : Fin k,
            (triSolve U' (fun j => (z' j : ℝ) - φ_next z0 j) i : ℂ) ^ 2) := by
      rw [← tsum_mul_left]
      apply tsum_congr; intro z0
      rw [tsum_mul_left, tri_theta_eq k U' hdiag' hupper' ht (φ_next z0)]
      ring
    rw [hstep_ih, ← mul_assoc, Fin.prod_univ_succ]
    refine congrArg (HMul.hMul _) ?_
    -- Recombine z0 and z' via eZ!
    have hsumR_real := (summable_triSolve_rexp_le (k + 1) U hdiag (inv_pos.mpr ht)).choose_spec.2 φ |>.1
    have hsumR_C : Summable (fun p : ℤ × (Fin k → ℤ) =>
        Complex.exp (-↑Real.pi / ↑t * ∑ i : Fin (k + 1),
          (triSolve U (fun j => (eZ p j : ℝ) - φ j) i : ℂ) ^ 2)) := by
      apply Summable.of_norm
      refine (eZ.summable_iff.mpr hsumR_real).congr fun p => ?_
      dsimp only [Function.comp_apply]
      rw [Complex.norm_exp]; apply congrArg Real.exp
      have hcast : (-↑Real.pi / ↑t * ∑ i : Fin (k + 1),
          (triSolve U (fun j => (eZ p j : ℝ) - φ j) i : ℂ) ^ 2) =
          ((-Real.pi * t⁻¹ * ∑ i : Fin (k + 1),
            (triSolve U (fun j => (eZ p j : ℝ) - φ j) i) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [← eZ.tsum_eq, hsumR_C.tsum_prod' (fun z0 => hsumR_C.comp_injective (Prod.mk_right_injective z0))]
    apply tsum_congr; intro z0
    rw [← tsum_mul_left]; apply tsum_congr; intro z'
    rw [← Complex.exp_add]; apply congrArg Complex.exp
    have hsqR := triSolve_cons_normSq U φ z0 z'
    have hsqC := congrArg (Complex.ofReal : ℝ → ℂ) hsqR
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_intCast] at hsqC
    dsimp only [eZ, Fin.consEquiv_apply]
    rw [hsqC]
    dsimp only [U', φ_next]
    set S_tri : ℂ := ∑ i : Fin k, (triSolve (fun a b => U a.succ b.succ)
      (fun j => (z' j : ℝ) - (φ j.succ + U 0 j.succ * ((z0 : ℝ) - φ 0) / U 0 0)) i : ℂ) ^ 2
    push_cast
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [ht0, hU0]
    ring

/-- Pure-real `k`-dimensional lattice Jacobi theta identity for any invertible `B : Basis k`! -/
theorem lattice_theta_real {k : ℕ} (B : Basis k) (hdet : B.det ≠ 0) :
    ∃ w : (Fin k → ℤ) → ℝ, w 0 = 0 ∧ (∀ z, 0 ≤ w z) ∧
      (∀ t : ℝ, 0 < t → Summable (fun y : Fin k → ℤ =>
        Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ)))) ∧
      (∀ t : ℝ, 0 < t → Summable (fun z : Fin k → ℤ => Real.exp (-Real.pi * t * w z))) ∧
      (∀ t : ℝ, 0 < t →
        (∑' y : Fin k → ℤ, Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ))) =
        |(B.det : ℝ)|⁻¹ * t ^ (-(k : ℝ) / 2) *
        (∑' z : Fin k → ℤ, Real.exp (-Real.pi / t * w z))) := by
  let U : Matrix (Fin k) (Fin k) ℝ := fun i j =>
    if i.val < j.val then mu B j i * Real.sqrt (normSq (gs B i))
    else if i = j then Real.sqrt (normSq (gs B i))
    else 0
  have hdiag : ∀ i : Fin k, 0 < U i i := fun i => by
    have : U i i = Real.sqrt (normSq (gs B i)) := by simp [U]
    rw [this]; exact Real.sqrt_pos.mpr (gs_normSq_pos B hdet i)
  have hupper : ∀ i j : Fin k, j < i → U i j = 0 := fun i j hji => by
    have h1 : ¬ (i.val < j.val) := Nat.not_lt.mpr (le_of_lt hji)
    have h2 : i ≠ j := ne_of_gt hji
    dsimp only [U]
    rw [if_neg h1, if_neg h2]
  -- Show ‖B y‖² = ∑ i, (∑ j, U i j * y j)² using Gram-Schmidt orthogonality!
  have hnorm_eq : ∀ y : Fin k → ℤ,
      (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ) =
      ∑ i : Fin k, (∑ j : Fin k, U i j * (y j : ℝ)) ^ 2 := by
    intro y
    let coeff : Fin k → ℝ := fun i => ∑ j : Fin k, (if i.val < j.val then mu B j i else if i = j then 1 else 0) * (y j : ℝ)
    have hvec : (fun r => ((∑ c : Fin k, B r c * y c : ℤ) : ℝ)) =
        fun r => ∑ i : Fin k, coeff i * gs B i r := by
      funext r
      push_cast
      have hcol : ∀ c : Fin k, (B r c : ℝ) =
          ∑ i : Fin k, (if i.val < c.val then mu B c i else if i = c then 1 else 0) * gs B i r := by
        intro c
        have hgs := congrFun (gs_eq B c) r
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hgs
        have hsum_eq : (∑ x : Fin c.val, mu B c ⟨x.val, lt_trans x.isLt c.isLt⟩ * gs B ⟨x.val, lt_trans x.isLt c.isLt⟩ r) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < c.val), mu B c i * gs B i r := by
          refine Finset.sum_nbij (fun x : Fin c.val => (⟨x.val, lt_trans x.isLt c.isLt⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro x _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact x.isLt
          · intro x1 _ x2 _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
          · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact ⟨⟨i.val, hi.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro _ _; rfl
        have h1 : (B r c : ℝ) = gs B c r + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < c.val), mu B c i * gs B i r := by
          rw [← hsum_eq]; linarith
        rw [h1]
        have hsplit : ∑ i : Fin k, (if i.val < c.val then mu B c i else if i = c then 1 else 0) * gs B i r =
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < c.val), mu B c i * gs B i r) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ (i.val < c.val)), (if i = c then 1 else 0) * gs B i r) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < c.val)]
          congr 1
          · apply Finset.sum_congr rfl; intro i hi
            rw [Finset.mem_filter] at hi; rw [if_pos hi.2]
          · apply Finset.sum_congr rfl; intro i hi
            rw [Finset.mem_filter] at hi; rw [if_neg hi.2]
        rw [hsplit]
        have hsing : (∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ (i.val < c.val)),
            (if i = c then 1 else 0) * gs B i r) = gs B c r := by
          rw [Finset.sum_eq_single c]
          · simp
          · intro i _ hne; simp [hne]
          · intro hc; exfalso; apply hc; simp [Finset.mem_filter]
        rw [hsing]; ring
      calc ∑ c : Fin k, (B r c : ℝ) * (y c : ℝ)
          = ∑ c : Fin k, (∑ i : Fin k, (if i.val < c.val then mu B c i else if i = c then 1 else 0) * gs B i r) * (y c : ℝ) := by
            apply Finset.sum_congr rfl; intro c _; rw [hcol c]
        _ = ∑ c : Fin k, ∑ i : Fin k, ((if i.val < c.val then mu B c i else if i = c then 1 else 0) * (y c : ℝ)) * gs B i r := by
            apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
        _ = ∑ i : Fin k, ∑ c : Fin k, ((if i.val < c.val then mu B c i else if i = c then 1 else 0) * (y c : ℝ)) * gs B i r :=
            Finset.sum_comm
        _ = ∑ i : Fin k, coeff i * gs B i r := by
            apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_mul]
    have hsq_eq : (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ) =
        dot (fun r => ∑ i : Fin k, coeff i * gs B i r) (fun r => ∑ i : Fin k, coeff i * gs B i r) := by
      unfold squaredNorm dot; push_cast
      apply Finset.sum_congr rfl; intro r _
      have := congrFun hvec r; push_cast at this; rw [this, sq]
    rw [hsq_eq]
    have horth_sum : dot (fun r => ∑ i : Fin k, coeff i * gs B i r) (fun r => ∑ j : Fin k, coeff j * gs B j r) =
        ∑ i : Fin k, (coeff i) ^ 2 * normSq (gs B i) := by
      unfold dot normSq
      calc ∑ r : Fin k, (∑ i : Fin k, coeff i * gs B i r) * (∑ j : Fin k, coeff j * gs B j r)
          = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, coeff i * coeff j * (gs B i r * gs B j r) := by
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ i : Fin k, ∑ j : Fin k, coeff i * coeff j * (∑ r : Fin k, gs B i r * gs B j r) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
            rw [← Finset.mul_sum]
        _ = ∑ i : Fin k, (coeff i) ^ 2 * (∑ r : Fin k, gs B i r * gs B i r) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_eq_single i]
            · ring
            · intro j _ hne
              have h0 : dot (gs B i) (gs B j) = 0 := gs_orthog_ne B hdet hne.symm
              unfold dot at h0; rw [h0, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [horth_sum]
    apply Finset.sum_congr rfl; intro i _
    have hUi : ∑ j : Fin k, U i j * (y j : ℝ) = coeff i * Real.sqrt (normSq (gs B i)) := by
      dsimp only [coeff, U]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : i.val < j.val
      · simp only [h1, ite_true]; ring
      · by_cases h2 : i = j
        · subst h2; simp; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    rw [hUi, mul_pow, Real.sq_sqrt (normSq_nonneg _)]
  have hprodU : ∏ i : Fin k, U i i = |(B.det : ℝ)| := by
    have hsq : (∏ i : Fin k, U i i) ^ 2 = |(B.det : ℝ)| ^ 2 := by
      rw [← Finset.prod_pow, sq_abs]
      have h1 : ∏ i : Fin k, (U i i) ^ 2 = ∏ i : Fin k, normSq (gs B i) := by
        apply Finset.prod_congr rfl; intro i _
        have hUi : U i i = Real.sqrt (normSq (gs B i)) := by simp [U]
        rw [hUi, Real.sq_sqrt (normSq_nonneg _)]
      rw [h1]
      have h2 := gramDet_eq_prod_gs B hdet k le_rfl
      rw [gramDet_full] at h2
      exact_mod_cast h2.symm
    have hnn1 : 0 ≤ ∏ i : Fin k, U i i := Finset.prod_nonneg fun i _ => (hdiag i).le
    have hnn2 : 0 ≤ |(B.det : ℝ)| := abs_nonneg _
    nlinarith [sq_nonneg ((∏ i : Fin k, U i i) - |(B.det : ℝ)|)]
  let w : (Fin k → ℤ) → ℝ := fun z => ∑ i : Fin k, (triSolve U (fun j => (z j : ℝ)) i) ^ 2
  refine ⟨w, ?_, fun z => Finset.sum_nonneg fun i _ => sq_nonneg _, ?_, ?_, ?_⟩
  · dsimp only [w]
    have h0 : (fun j : Fin k => ((0 : Fin k → ℤ) j : ℝ)) = 0 := by ext j; simp
    rw [h0, triSolve_zero]; simp
  · intro t ht
    exact (summable_tri_rexp k U hdiag hupper ht).congr fun y => by rw [hnorm_eq y]
  · intro t ht
    refine ((summable_triSolve_rexp_le k U hdiag ht).choose_spec.2 0 |>.1).congr fun z => ?_
    dsimp only [w]; simp only [Pi.zero_apply, sub_zero]
  · intro t ht
    have hC := tri_theta_eq k U hdiag hupper ht 0
    have hre := congrArg Complex.re hC
    have hsumL_R : Summable (fun y : Fin k → ℤ =>
        Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ))) :=
      (summable_tri_rexp k U hdiag hupper ht).congr fun y => by rw [hnorm_eq y]
    have hsumR_R : Summable (fun z : Fin k → ℤ => Real.exp (-Real.pi / t * w z)) := by
      refine ((summable_triSolve_rexp_le k U hdiag (inv_pos.mpr ht)).choose_spec.2 0 |>.1).congr fun z => ?_
      dsimp only [w]; simp only [Pi.zero_apply, sub_zero]; rfl
    have hlhs : (∑' y : Fin k → ℤ, Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U i j : ℂ) * (y j : ℂ)) ^ 2 +
        2 * ↑Real.pi * Complex.I * ∑ i : Fin k, ((0 : Fin k → ℝ) i : ℂ) * (y i : ℂ))).re =
        ∑' y : Fin k → ℤ, Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ)) := by
      have hcast : ∀ y : Fin k → ℤ,
          Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin k, (∑ j : Fin k, (U i j : ℂ) * (y j : ℂ)) ^ 2 +
            2 * ↑Real.pi * Complex.I * ∑ i : Fin k, ((0 : Fin k → ℝ) i : ℂ) * (y i : ℂ)) =
          ((Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ)) : ℝ) : ℂ) := by
        intro y; rw [hnorm_eq y]; simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
          mul_zero, add_zero, Complex.ofReal_exp]; push_cast; rfl
      simp_rw [hcast]
      rw [Complex.re_tsum (Complex.summable_ofReal.mpr hsumL_R)]
      simp only [Complex.ofReal_re]
    have hpref : (∏ i : Fin k, ((Real.sqrt (t * (U i i) ^ 2) : ℂ)⁻¹)) =
        ((|(B.det : ℝ)|⁻¹ * t ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
      have hprod_R : (∏ i : Fin k, (Real.sqrt (t * (U i i) ^ 2))⁻¹) = |(B.det : ℝ)|⁻¹ * t ^ (-(k : ℝ) / 2) := by
        have hterm : ∀ i : Fin k, (Real.sqrt (t * (U i i) ^ 2))⁻¹ = (Real.sqrt t)⁻¹ * (U i i)⁻¹ := fun i => by
          rw [Real.sqrt_mul ht.le, Real.sqrt_sq (hdiag i).le, mul_inv]
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_inv_distrib, hprodU, mul_comm]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        congr 1; ring
      rw [← hprod_R]; push_cast; rfl
    have hrhs : ((∏ i : Fin k, ((Real.sqrt (t * (U i i) ^ 2) : ℂ)⁻¹)) *
        ∑' z : Fin k → ℤ, Complex.exp (-↑Real.pi / ↑t * ∑ i : Fin k,
          (triSolve U (fun j => (z j : ℝ) - (0 : Fin k → ℝ) j) i : ℂ) ^ 2)).re =
        |(B.det : ℝ)|⁻¹ * t ^ (-(k : ℝ) / 2) * ∑' z : Fin k → ℤ, Real.exp (-Real.pi / t * w z) := by
      rw [hpref]
      have hcast : ∀ z : Fin k → ℤ,
          Complex.exp (-↑Real.pi / ↑t * ∑ i : Fin k,
            (triSolve U (fun j => (z j : ℝ) - (0 : Fin k → ℝ) j) i : ℂ) ^ 2) =
          ((Real.exp (-Real.pi / t * w z) : ℝ) : ℂ) := by
        intro z; dsimp only [w]
        have h0' : (fun j : Fin k => (z j : ℝ) - (0 : Fin k → ℝ) j) = fun j => (z j : ℝ) := by ext j; simp
        rw [h0', Complex.ofReal_exp]; push_cast; rfl
      simp_rw [hcast]
      rw [Complex.re_ofReal_mul, Complex.re_tsum (Complex.summable_ofReal.mpr hsumR_R)]
      simp only [Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    exact hre

/-! ## 3. Rational Polynomials, Laguerre Dual Recurrence, and `m`-Fold Differentiation -/

def evalR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalR cs x

def polyDerivAux (idx : ℕ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => ((idx : ℚ) * c) :: polyDerivAux (idx + 1) cs

def polyDeriv : List ℚ → List ℚ
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

def polyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (s : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: as => (s * a) :: polyScale s as

def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def lagPoly (a : ℚ) : ℕ → List ℚ
  | 0 => [1]
  | m + 1 =>
    let prev := lagPoly a m
    polyAdd (polyMul [a + (m : ℚ), -1] prev) (0 :: polyDeriv prev)

def dualPolyAux (a : ℚ) (m : ℕ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => polyAdd (polyScale c (lagPoly a m)) (dualPolyAux a (m + 1) cs)

def dualPoly (a : ℚ) (p : List ℚ) : List ℚ := dualPolyAux a 0 p

lemma evalR_add (p q : List ℚ) (x : ℝ) : evalR (polyAdd p q) x = evalR p x + evalR q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalR]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, evalR]
    | cons b bs => simp [polyAdd, evalR, ih bs]; ring

lemma evalR_scale (s : ℚ) (p : List ℚ) (x : ℝ) : evalR (polyScale s p) x = (s : ℝ) * evalR p x := by
  induction p with
  | nil => simp [polyScale, evalR]
  | cons a as ih => simp [polyScale, evalR, ih]; ring

lemma evalR_mul (p q : List ℚ) (x : ℝ) : evalR (polyMul p q) x = evalR p x * evalR q x := by
  induction p with
  | nil => simp [polyMul, evalR]
  | cons a as ih => simp [polyMul, evalR_add, evalR_scale, evalR, ih]; ring

private lemma hasDerivAt_evalR_pos (p : List ℚ) : ∀ (n : ℕ) (x : ℝ),
    HasDerivAt (fun x => x ^ (n + 1) * evalR p x) (x ^ n * evalR (polyDerivAux (n + 1) p) x) x := by
  induction p with
  | nil =>
    intro n x; simp [evalR, polyDerivAux]; exact hasDerivAt_const x 0
  | cons c cs ih =>
    intro n x
    have hfun : (fun y : ℝ => y ^ (n + 1) * evalR (c :: cs) y) =
        fun y => (c : ℝ) * y ^ (n + 1) + y ^ (n + 2) * evalR cs y := by
      ext y; simp only [evalR, pow_succ]; ring
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ => (c : ℝ) * y ^ (n + 1)) ((c : ℝ) * ((n + 1 : ℕ) * x ^ n)) x :=
      (hasDerivAt_pow (n + 1) x).const_mul (c : ℝ)
    have h2 := ih (n + 1) x
    convert h1.add h2 using 1
    simp only [polyDerivAux, evalR, Rat.cast_mul, Rat.cast_natCast, pow_succ]
    ring

lemma hasDerivAt_evalR (p : List ℚ) (x : ℝ) :
    HasDerivAt (fun y => evalR p y) (evalR (polyDeriv p) x) x := by
  cases p with
  | nil => simpa [evalR, polyDeriv] using hasDerivAt_const x 0
  | cons c cs =>
    have hfun : (fun y : ℝ => evalR (c :: cs) y) = fun y => (c : ℝ) + y ^ 1 * evalR cs y := by
      ext y; simp [evalR]
    rw [hfun]
    have h1 := hasDerivAt_const x (c : ℝ)
    have h2 := hasDerivAt_evalR_pos cs 0 x
    convert h1.add h2 using 1
    simp [polyDeriv]

private lemma hasDerivAt_lhs_term (c : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun u => (-c) ^ m * Real.exp (-c * u)) ((-c) ^ (m + 1) * Real.exp (-c * t)) t := by
  have h1 : HasDerivAt (fun u => -c * u) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 : HasDerivAt (fun u => Real.exp (-c * u)) (Real.exp (-c * t) * (-c)) t :=
    (Real.hasDerivAt_exp (-c * t)).comp t h1
  convert h2.const_mul ((-c) ^ m) using 1
  rw [pow_succ]; ring

private lemma hasDerivAt_rhs_term (a : ℚ) (c : ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => (-1 : ℝ) ^ m * u ^ (-(a : ℝ) - (m : ℝ)) * evalR (lagPoly a m) (c / u) * Real.exp (-c / u))
      ((-1 : ℝ) ^ (m + 1) * t ^ (-(a : ℝ) - ((m + 1 : ℕ) : ℝ)) * evalR (lagPoly a (m + 1)) (c / t) * Real.exp (-c / t)) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hpow : HasDerivAt (fun u => u ^ (-(a : ℝ) - (m : ℝ)))
      ((-(a : ℝ) - (m : ℝ)) * t ^ (-(a : ℝ) - (m : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0)
  have hinv : HasDerivAt (fun u => c / u) (-c / t ^ 2) t := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht0).const_mul c
  have heval : HasDerivAt (fun u => evalR (lagPoly a m) (c / u))
      (evalR (polyDeriv (lagPoly a m)) (c / t) * (-c / t ^ 2)) t :=
    (hasDerivAt_evalR (lagPoly a m) (c / t)).comp t hinv
  have hexp_arg : HasDerivAt (fun u => -c / u) (c / t ^ 2) t := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht0).const_mul (-c)
  have hexp : HasDerivAt (fun u => Real.exp (-c / u)) (Real.exp (-c / t) * (c / t ^ 2)) t :=
    (Real.hasDerivAt_exp (-c / t)).comp t hexp_arg
  have hmul1 : HasDerivAt (fun u => (-1 : ℝ) ^ m * u ^ (-(a : ℝ) - (m : ℝ)) * evalR (lagPoly a m) (c / u))
      (((-1 : ℝ) ^ m * ((-(a : ℝ) - (m : ℝ)) * t ^ (-(a : ℝ) - (m : ℝ) - 1))) * evalR (lagPoly a m) (c / t) +
        ((-1 : ℝ) ^ m * t ^ (-(a : ℝ) - (m : ℝ))) * (evalR (polyDeriv (lagPoly a m)) (c / t) * (-c / t ^ 2))) t :=
    (hpow.const_mul ((-1 : ℝ) ^ m)).mul heval
  have hmul2 := hmul1.mul hexp
  convert hmul2 using 1
  have hlag : evalR (lagPoly a (m + 1)) (c / t) =
      ((a : ℝ) + (m : ℝ) - c / t) * evalR (lagPoly a m) (c / t) + (c / t) * evalR (polyDeriv (lagPoly a m)) (c / t) := by
    simp only [lagPoly, evalR_add, evalR_mul, evalR]
    push_cast; ring
  have hrpow_step : t ^ (-(a : ℝ) - ((m + 1 : ℕ) : ℝ)) = t ^ (-(a : ℝ) - (m : ℝ) - 1) := by
    congr 1; push_cast; ring
  have hrpow_t : t ^ (-(a : ℝ) - (m : ℝ)) = t ^ (-(a : ℝ) - (m : ℝ) - 1) * t := by
    rw [← Real.rpow_add_one ht0]; congr 1; ring
  rw [hlag, hrpow_step, hrpow_t, pow_succ]
  field_simp [ht0]
  ring

private lemma evalR_mul_exp_bounded (p : List ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |evalR p x| * Real.exp (-x / 4) ≤ C := by
  have hpow : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ^ n * Real.exp (-x / 4) ≤ C := by
    intro n
    refine ⟨(4 : ℝ) ^ n * (n.factorial : ℝ), by positivity, fun x hx => ?_⟩
    have hexp_ge : (x / 4) ^ n / (n.factorial : ℝ) ≤ Real.exp (x / 4) :=
      Real.pow_div_factorial_le_exp (x / 4) (by positivity) n
    have hpos : 0 < Real.exp (x / 4) := Real.exp_pos _
    have h1 : (x / 4) ^ n ≤ (n.factorial : ℝ) * Real.exp (x / 4) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hexp_ge
    have h2 : x ^ n ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x / 4) := by
      rw [div_pow] at h1
      have h4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have := (div_le_iff₀ h4).mp h1
      linarith
    have hneg : Real.exp (-x / 4) = (Real.exp (x / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, mul_inv_le_iff₀ hpos]
    exact h2
  have hpoly_le : ∀ (q : List ℚ), ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 ≤ x → |evalR q x| ≤ A * (1 + x ^ q.length) := by
    intro q
    induction q with
    | nil => exact ⟨0, le_rfl, fun _ _ => by simp [evalR]⟩
    | cons b bs ihb =>
      obtain ⟨A, hA0, hA⟩ := ihb
      refine ⟨|(b : ℝ)| + A + A, by positivity, fun x hx => ?_⟩
      simp only [evalR, List.length_cons]
      have h1 : |(b : ℝ) + x * evalR bs x| ≤ |(b : ℝ)| + x * |evalR bs x| := by
        calc |(b : ℝ) + x * evalR bs x|
            ≤ |(b : ℝ)| + |x * evalR bs x| := abs_add_le _ _
          _ = |(b : ℝ)| + x * |evalR bs x| := by rw [abs_mul, abs_of_nonneg hx]
      have h2 : x * |evalR bs x| ≤ A * (x + x ^ (bs.length + 1)) := by
        calc x * |evalR bs x|
            ≤ x * (A * (1 + x ^ bs.length)) := mul_le_mul_of_nonneg_left (hA x hx) hx
          _ = A * (x + x ^ (bs.length + 1)) := by rw [pow_succ]; ring
      have hx_le : x ≤ 1 + x ^ (bs.length + 1) := by
        by_cases hx1 : x ≤ 1
        · linarith [pow_nonneg hx (bs.length + 1)]
        · push Not at hx1
          have : x ^ 1 ≤ x ^ (bs.length + 1) := pow_le_pow_right₀ hx1.le (by omega)
          rw [pow_one] at this; linarith
      have hpow_nn : 0 ≤ x ^ (bs.length + 1) := pow_nonneg hx _
      nlinarith [abs_nonneg (b : ℝ)]
  obtain ⟨A, hA0, hA⟩ := hpoly_le p
  obtain ⟨C0, _, h0⟩ := hpow 0
  obtain ⟨Cd, _, hd⟩ := hpow p.length
  refine ⟨A * (C0 + Cd), by positivity, fun x hx => ?_⟩
  calc |evalR p x| * Real.exp (-x / 4)
      ≤ A * (1 + x ^ p.length) * Real.exp (-x / 4) :=
        mul_le_mul_of_nonneg_right (hA x hx) (Real.exp_nonneg _)
    _ = A * (x ^ 0 * Real.exp (-x / 4) + x ^ p.length * Real.exp (-x / 4)) := by simp; ring
    _ ≤ A * (C0 + Cd) := mul_le_mul_of_nonneg_left (add_le_add (h0 x hx) (hd x hx)) hA0

/-- Clean abstract `m`-fold differentiation helper for any two nonnegative-weight theta series! -/
private lemma abstract_theta_deriv_eq {α β : Type*} (qL : α → ℝ) (qR : β → ℝ)
    (a : ℚ) (pref : ℝ)
    (hqL_nn : ∀ y, 0 ≤ qL y) (hqR_nn : ∀ z, 0 ≤ qR z) (ha_nn : 0 ≤ (a : ℝ))
    (hsumL_dom : Summable (fun y => Real.exp (-qL y / 4)))
    (hsumR_dom : Summable (fun z => Real.exp (-qR z / 4)))
    (hbase : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 2,
      Summable (fun y => Real.exp (-qL y * t)) ∧
      Summable (fun z => t ^ (-(a : ℝ)) * Real.exp (-qR z / t)) ∧
      (∑' y, Real.exp (-qL y * t)) = pref * (∑' z, t ^ (-(a : ℝ)) * Real.exp (-qR z / t))) :
    ∀ m : ℕ,
      Summable (fun y => (qL y) ^ m * Real.exp (-qL y)) ∧
      Summable (fun z => evalR (lagPoly a m) (qR z) * Real.exp (-qR z)) ∧
      (∑' y, (qL y) ^ m * Real.exp (-qL y)) =
      pref * (∑' z, evalR (lagPoly a m) (qR z) * Real.exp (-qR z)) := by
  have hmain : ∀ m : ℕ, ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 2,
      Summable (fun y => (-qL y) ^ m * Real.exp (-qL y * t)) ∧
      Summable (fun z => (-1 : ℝ) ^ m * t ^ (-(a : ℝ) - (m : ℝ)) * evalR (lagPoly a m) (qR z / t) * Real.exp (-qR z / t)) ∧
      (∑' y, (-qL y) ^ m * Real.exp (-qL y * t)) =
      pref * (∑' z, (-1 : ℝ) ^ m * t ^ (-(a : ℝ) - (m : ℝ)) * evalR (lagPoly a m) (qR z / t) * Real.exp (-qR z / t)) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      obtain ⟨hSL, hSR, hEq⟩ := hbase t ht
      refine ⟨hSL.congr fun y => by simp, hSR.congr fun z => by simp [lagPoly, evalR], ?_⟩
      simpa [lagPoly, evalR] using hEq
    | succ m ih =>
      obtain ⟨CL, _, hCL⟩ := evalR_mul_exp_bounded (List.replicate (m + 1) 0 ++ [1])
      have hpow_bd : ∀ x : ℝ, 0 ≤ x → x ^ (m + 1) * Real.exp (-x / 4) ≤ CL := by
        intro x hx
        have heval_rep : ∀ n : ℕ, evalR (List.replicate n 0 ++ [1]) x = x ^ n := by
          intro n; induction n with
          | zero => simp [evalR]
          | succ n ih' => simp [List.replicate_succ, evalR, ih', pow_succ']
        have h := hCL x hx
        rwa [heval_rep (m + 1), abs_of_nonneg (pow_nonneg hx _)] at h
      have hdomL : ∀ y (u : ℝ), u ∈ Set.Ioo (1 / 2 : ℝ) 2 →
          ‖(-qL y) ^ (m + 1) * Real.exp (-qL y * u)‖ ≤ CL * Real.exp (-qL y / 4) := by
        intro y u hu
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (hqL_nn y), abs_of_nonneg (Real.exp_nonneg _)]
        have hexp_le : Real.exp (-qL y * u) ≤ Real.exp (-qL y / 4) * Real.exp (-qL y / 4) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hu.1, hqL_nn y]
        calc (qL y) ^ (m + 1) * Real.exp (-qL y * u)
            ≤ (qL y) ^ (m + 1) * (Real.exp (-qL y / 4) * Real.exp (-qL y / 4)) :=
              mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (hqL_nn y) _)
          _ = ((qL y) ^ (m + 1) * Real.exp (-qL y / 4)) * Real.exp (-qL y / 4) := by ring
          _ ≤ CL * Real.exp (-qL y / 4) := mul_le_mul_of_nonneg_right (hpow_bd (qL y) (hqL_nn y)) (Real.exp_nonneg _)
      obtain ⟨CR, _, hCR⟩ := evalR_mul_exp_bounded (lagPoly a (m + 1))
      set M_t : ℝ := (1 / 2 : ℝ) ^ (-(a : ℝ) - ((m + 1 : ℕ) : ℝ))
      have hM_nn : 0 ≤ M_t := by positivity
      have hdomR : ∀ z (u : ℝ), u ∈ Set.Ioo (1 / 2 : ℝ) 2 →
          ‖(-1 : ℝ) ^ (m + 1) * u ^ (-(a : ℝ) - ((m + 1 : ℕ) : ℝ)) *
            evalR (lagPoly a (m + 1)) (qR z / u) * Real.exp (-qR z / u)‖ ≤
          (M_t * CR) * Real.exp (-qR z / 4) := by
        intro z u hu
        have hu0 : 0 < u := lt_trans (by norm_num) hu.1
        have hneg_exp : -(a : ℝ) - ((m + 1 : ℕ) : ℝ) ≤ 0 := by
          have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have hu_rpow : u ^ (-(a : ℝ) - ((m + 1 : ℕ) : ℝ)) ≤ M_t :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1.le hneg_exp
        have hq_u : 0 ≤ qR z / u := div_nonneg (hqR_nn z) hu0.le
        have hexp_split : Real.exp (-qR z / u) ≤ Real.exp (-(qR z / u) / 4) * Real.exp (-qR z / 4) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have h1 : 1 / 4 + 1 / (4 * u) ≤ 1 / u := by
            have : (1 / u - 1 / 4 - 1 / (4 * u)) = (3 - u) / (4 * u) := by field_simp [hu0.ne']; ring
            have : 0 ≤ (3 - u) / (4 * u) := div_nonneg (by linarith [hu.2]) (by positivity)
            linarith
          have h2 : qR z * (1 / 4 + 1 / (4 * u)) ≤ qR z * (1 / u) := mul_le_mul_of_nonneg_left h1 (hqR_nn z)
          have hl : -(qR z / u) / 4 + -qR z / 4 = -(qR z * (1 / 4 + 1 / (4 * u))) := by ring
          have hr : -qR z / u = -(qR z * (1 / u)) := by ring
          rw [hl, hr]; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Real.rpow_nonneg hu0.le _), abs_of_nonneg (Real.exp_nonneg _)]
        calc u ^ (-(a : ℝ) - ((m + 1 : ℕ) : ℝ)) * |evalR (lagPoly a (m + 1)) (qR z / u)| * Real.exp (-qR z / u)
            ≤ M_t * |evalR (lagPoly a (m + 1)) (qR z / u)| * (Real.exp (-(qR z / u) / 4) * Real.exp (-qR z / 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hu_rpow (abs_nonneg _)) hexp_split
                (Real.exp_nonneg _) (mul_nonneg hM_nn (abs_nonneg _))
          _ = M_t * (|evalR (lagPoly a (m + 1)) (qR z / u)| * Real.exp (-(qR z / u) / 4)) * Real.exp (-qR z / 4) := by ring
          _ ≤ (M_t * CR) * Real.exp (-qR z / 4) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCR (qR z / u) hq_u) hM_nn) (Real.exp_nonneg _)
      intro t ht
      have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 2 := by constructor <;> norm_num
      let gL : α → ℝ → ℝ := fun y u => (-qL y) ^ m * Real.exp (-qL y * u)
      let gL' : α → ℝ → ℝ := fun y u => (-qL y) ^ (m + 1) * Real.exp (-qL y * u)
      have hderivL : HasDerivAt (fun u => ∑' y, gL y u) (∑' y, gL' y t) t :=
        hasDerivAt_tsum_of_isPreconnected (hsumL_dom.mul_left CL) isOpen_Ioo isPreconnected_Ioo
          (fun y u _ => hasDerivAt_lhs_term (qL y) m u) hdomL h1_mem (ih 1 h1_mem).1 ht
      let gR : β → ℝ → ℝ := fun z u => (-1 : ℝ) ^ m * u ^ (-(a : ℝ) - (m : ℝ)) * evalR (lagPoly a m) (qR z / u) * Real.exp (-qR z / u)
      let gR' : β → ℝ → ℝ := fun z u => (-1 : ℝ) ^ (m + 1) * u ^ (-(a : ℝ) - ((m + 1 : ℕ) : ℝ)) * evalR (lagPoly a (m + 1)) (qR z / u) * Real.exp (-qR z / u)
      have hderivR0 : HasDerivAt (fun u => ∑' z, gR z u) (∑' z, gR' z t) t :=
        hasDerivAt_tsum_of_isPreconnected (hsumR_dom.mul_left (M_t * CR)) isOpen_Ioo isPreconnected_Ioo
          (fun z u hu => hasDerivAt_rhs_term a (qR z) m (lt_trans (by norm_num) hu.1))
          hdomR h1_mem (ih 1 h1_mem).2.1 ht
      have heq_nhds : (fun u => ∑' y, gL y u) =ᶠ[𝓝 t] (fun u => pref * ∑' z, gR z u) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (1 / 2 : ℝ) 2, isOpen_Ioo.mem_nhds ht, fun u hu => (ih u hu).2.2⟩
      exact ⟨Summable.of_norm_bounded (hsumL_dom.mul_left CL) (fun y => hdomL y t ht),
             Summable.of_norm_bounded (hsumR_dom.mul_left (M_t * CR)) (fun z => hdomR z t ht),
             (hderivL.congr_of_eventuallyEq heq_nhds.symm).unique (hderivR0.const_mul pref)⟩
  intro m
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  obtain ⟨hSL, hSR, hEq⟩ := hmain m 1 h1_mem
  have hSL' : Summable (fun y => (qL y) ^ m * Real.exp (-qL y)) :=
    (hSL.mul_left ((-1 : ℝ) ^ m)).congr fun y => by
      rw [mul_one, ← mul_assoc, ← mul_pow]; simp
  have hSR' : Summable (fun z => evalR (lagPoly a m) (qR z) * Real.exp (-qR z)) :=
    (hSR.mul_left ((-1 : ℝ) ^ m)).congr fun z => by
      simp only [Real.one_rpow, mul_one, div_one]
      rw [← mul_assoc, ← mul_assoc, ← mul_pow]; simp
  refine ⟨hSL', hSR', ?_⟩
  have hcancel := congrArg (fun x => (-1 : ℝ) ^ m * x) hEq
  rw [← tsum_mul_left, mul_left_comm, ← tsum_mul_left] at hcancel
  have hL : (∑' y, (-1 : ℝ) ^ m * ((-qL y) ^ m * Real.exp (-qL y * 1))) =
      ∑' y, (qL y) ^ m * Real.exp (-qL y) := by
    congr 1; ext y; rw [mul_one, ← mul_assoc, ← mul_pow]; simp
  have hR : (∑' z, (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (1 : ℝ) ^ (-(a : ℝ) - (m : ℝ)) *
      evalR (lagPoly a m) (qR z / 1) * Real.exp (-qR z / 1))) =
      ∑' z, evalR (lagPoly a m) (qR z) * Real.exp (-qR z) := by
    congr 1; ext z; simp only [Real.one_rpow, mul_one, div_one]
    rw [← mul_assoc, ← mul_assoc, ← mul_pow]; simp
  rw [hL, hR] at hcancel
  exact hcancel

/-! ## 4. General Cohn–Elkies Shortest-Vector Bound Theorem -/

private lemma cohn_elkies_algebra_contra {k : ℕ} (hk0 : 0 < k)
    {x0 R D P0 Q0 : ℝ} (hx0 : 0 < x0) (hR_pos : 0 < R) (hD : 0 < D) (hP0 : 0 < P0) (hQ0 : 0 < Q0)
    (hcomb : (D * (x0 / (Real.pi * R ^ 2 * D ^ ((2 : ℝ) / (k : ℝ)))) ^ ((k : ℝ) / 2))⁻¹ * Q0 ≤ P0)
    (hR : (x0 / Real.pi) ^ k * (P0 / Q0) ^ 2 < R ^ (2 * k)) : False := by
  have hs2_mul : D * (x0 / (Real.pi * R ^ 2 * D ^ ((2 : ℝ) / (k : ℝ)))) ^ ((k : ℝ) / 2) =
      (x0 / (Real.pi * R ^ 2)) ^ ((k : ℝ) / 2) := by
    have hsplit : x0 / (Real.pi * R ^ 2 * D ^ ((2 : ℝ) / (k : ℝ))) =
        (x0 / (Real.pi * R ^ 2)) * (D ^ ((2 : ℝ) / (k : ℝ)))⁻¹ := by ring
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg hD.le, ← Real.rpow_mul hD.le]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
    have hexp : -((2 : ℝ) / (k : ℝ)) * ((k : ℝ) / 2) = -1 := by field_simp [hk_ne]
    rw [hexp, Real.rpow_neg_one, ← mul_assoc, mul_comm D, mul_assoc, mul_inv_cancel₀ hD.ne', mul_one]
  rw [hs2_mul, inv_mul_le_iff₀ (by positivity)] at hcomb
  have hdiv : Q0 / P0 ≤ (x0 / (Real.pi * R ^ 2)) ^ ((k : ℝ) / 2) := by
    rw [div_le_iff₀ hP0]; exact hcomb
  have hsq : (Q0 / P0) ^ 2 ≤ (x0 / (Real.pi * R ^ 2)) ^ k := by
    have h1 : (Q0 / P0) ^ 2 ≤ ((x0 / (Real.pi * R ^ 2)) ^ ((k : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    have hrhs_eq : ((x0 / (Real.pi * R ^ 2)) ^ ((k : ℝ) / 2)) ^ 2 = (x0 / (Real.pi * R ^ 2)) ^ k := by
      rw [← Real.rpow_natCast ((x0 / (Real.pi * R ^ 2)) ^ ((k : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
      simp only [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    rwa [hrhs_eq] at h1
  have hsplit : (x0 / (Real.pi * R ^ 2)) ^ k = (x0 / Real.pi) ^ k / R ^ (2 * k) := by
    rw [div_mul_eq_div_div, div_pow, ← pow_mul, mul_comm 2 k]
  rw [hsplit] at hsq
  have h1 := (le_div_iff₀ (by positivity : 0 < R ^ (2 * k))).mp hsq
  have h2 : (P0 / Q0) ^ 2 * ((Q0 / P0) ^ 2 * R ^ (2 * k)) ≤ (P0 / Q0) ^ 2 * (x0 / Real.pi) ^ k :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hinv : (P0 / Q0) ^ 2 * (Q0 / P0) ^ 2 = 1 := by field_simp [hP0.ne', hQ0.ne']
  rw [← mul_assoc, hinv, one_mul, mul_comm ((P0 / Q0) ^ 2)] at h2
  exact absurd h2 (not_le.mpr hR)

/-- General Cohn–Elkies LP theorem for any dimension `k ≥ 1` and any rational polynomial `P : List ℚ`:
    if `0 < P(0)`, `0 < Q(0)` (`Q = dualPoly (k/2) P`), `P(x) ≤ 0` for `x ≥ x0`, and `Q(y) ≥ 0`
    for `y ≥ 0`, then for any `gammaNum / gammaDen` with
    `((x0 / π) ^ k) * (P(0) / Q(0)) ^ 2 < (gammaNum / gammaDen) ^ (2 * k)`,
    there exists a nonzero lattice vector `v ∈ L(B)` with `‖v‖ ≤ (gammaNum / gammaDen) · |det B|^(1/k)`. -/
theorem cohn_elkies_shortest_vector {k : ℕ} (hk0 : 0 < k) (B : Basis k) (hdet : B.det ≠ 0)
    (P : List ℚ) (x0 : ℚ) (hx0 : (0 : ℝ) < (x0 : ℝ))
    (hP0 : 0 < evalR P 0) (hQ0 : 0 < evalR (dualPoly ((k : ℚ) / 2) P) 0)
    (hPneg : ∀ x : ℝ, (x0 : ℝ) ≤ x → evalR P x ≤ 0)
    (hQpos : ∀ y : ℝ, 0 ≤ y → 0 ≤ evalR (dualPoly ((k : ℚ) / 2) P) y)
    {gammaNum gammaDen : ℕ} (hgn : 0 < gammaNum) (hgd : 0 < gammaDen)
    (hR : ((x0 : ℝ) / Real.pi) ^ k * (evalR P 0 / evalR (dualPoly ((k : ℚ) / 2) P) 0) ^ 2 <
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ (2 * k)) :
    ∃ v : Vector k, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound gammaNum gammaDen B v := by
  set R : ℝ := (gammaNum : ℝ) / (gammaDen : ℝ)
  have hR_pos : 0 < R := div_pos (Nat.cast_pos.mpr hgn) (Nat.cast_pos.mpr hgd)
  have hdet_pos : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
  by_contra hnone
  push Not at hnone
  set s2 : ℝ := (x0 : ℝ) / (Real.pi * R ^ 2 * |(B.det : ℝ)| ^ ((2 : ℝ) / (k : ℝ)))
  have hs2 : 0 < s2 := by positivity
  obtain ⟨w, hw0, hwnn, hsumL_base, hsumR_base, htheta⟩ := lattice_theta_real B hdet
  let qL : (Fin k → ℤ) → ℝ := fun y => Real.pi * s2 * (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ)
  let qR : (Fin k → ℤ) → ℝ := fun z => Real.pi * w z / s2
  have hqL_nn : ∀ y, 0 ≤ qL y := fun y => by
    dsimp only [qL]
    have hsq : 0 ≤ (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ) := by
      unfold squaredNorm; push_cast; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_nonneg (mul_nonneg Real.pi_pos.le hs2.le) hsq
  have hqR_nn : ∀ z, 0 ≤ qR z := fun z => div_nonneg (mul_nonneg Real.pi_pos.le (hwnn z)) hs2.le
  let a : ℚ := (k : ℚ) / 2
  have haR : (a : ℝ) = (k : ℝ) / 2 := by dsimp only [a]; push_cast; rfl
  have hderiv := abstract_theta_deriv_eq qL qR a ((|(B.det : ℝ)| * s2 ^ ((k : ℝ) / 2))⁻¹)
    hqL_nn hqR_nn (by rw [haR]; positivity)
    ((hsumL_base (s2 / 4) (by positivity)).congr fun y => by dsimp only [qL]; apply congrArg Real.exp; ring)
    ((hsumR_base (1 / (4 * s2)) (by positivity)).congr fun z => by dsimp only [qR]; apply congrArg Real.exp; ring)
    (fun t ht => by
      have ht0 : 0 < t := lt_trans (by norm_num) ht.1
      refine ⟨(hsumL_base (s2 * t) (mul_pos hs2 ht0)).congr fun y => by dsimp only [qL]; apply congrArg Real.exp; ring,
        ((hsumR_base (1 / (s2 * t)) (by positivity)).mul_left (t ^ (-(a : ℝ)))).congr fun z => by
          dsimp only [qR]; apply congrArg (fun x => t ^ (-(a : ℝ)) * Real.exp x); ring, ?_⟩
      have h := htheta (s2 * t) (mul_pos hs2 ht0)
      have hL : (∑' y : Fin k → ℤ, Real.exp (-qL y * t)) =
          ∑' y : Fin k → ℤ, Real.exp (-Real.pi * (s2 * t) * (squaredNorm (fun r => ∑ c : Fin k, B r c * y c) : ℝ)) := by
        apply tsum_congr; intro y; dsimp only [qL]; apply congrArg Real.exp; ring
      have hpow : (|(B.det : ℝ)| * s2 ^ ((k : ℝ) / 2))⁻¹ * t ^ (-(a : ℝ)) =
          |(B.det : ℝ)|⁻¹ * (s2 * t) ^ (-(k : ℝ) / 2) := by
        rw [haR, mul_inv, Real.mul_rpow hs2.le ht0.le, neg_div, Real.rpow_neg hs2.le, Real.rpow_neg ht0.le]; ring
      rw [hL, h, tsum_mul_left, ← mul_assoc, hpow]
      refine congrArg (HMul.hMul _) ?_; apply tsum_congr; intro z; dsimp only [qR]; apply congrArg Real.exp; ring)
  have hlin : ∀ (cs : List ℚ) (m : ℕ),
      Summable (fun y => evalR cs (qL y) * (qL y) ^ m * Real.exp (-qL y)) ∧
      Summable (fun z => evalR (dualPolyAux a m cs) (qR z) * Real.exp (-qR z)) ∧
      (∑' y, evalR cs (qL y) * (qL y) ^ m * Real.exp (-qL y)) =
      (|(B.det : ℝ)| * s2 ^ ((k : ℝ) / 2))⁻¹ *
      (∑' z, evalR (dualPolyAux a m cs) (qR z) * Real.exp (-qR z)) := by
    intro cs
    induction cs with
    | nil => intro m; simp [evalR, dualPolyAux]
    | cons c cs ih =>
      intro m
      obtain ⟨hSLm, hSRm, hEqm⟩ := hderiv m
      obtain ⟨hSLr, hSRr, hEqr⟩ := ih (m + 1)
      have hSL_eq : (fun y => evalR (c :: cs) (qL y) * (qL y) ^ m * Real.exp (-qL y)) =
          fun y => (c : ℝ) * ((qL y) ^ m * Real.exp (-qL y)) +
            evalR cs (qL y) * (qL y) ^ (m + 1) * Real.exp (-qL y) := by
        ext y; simp only [evalR, pow_succ]; ring
      have hSR_eq : (fun z => evalR (dualPolyAux a m (c :: cs)) (qR z) * Real.exp (-qR z)) =
          fun z => (c : ℝ) * (evalR (lagPoly a m) (qR z) * Real.exp (-qR z)) +
            evalR (dualPolyAux a (m + 1) cs) (qR z) * Real.exp (-qR z) := by
        ext z; simp only [dualPolyAux, evalR_add, evalR_scale]; ring
      rw [hSL_eq, hSR_eq]
      refine ⟨(hSLm.mul_left (c : ℝ)).add hSLr, (hSRm.mul_left (c : ℝ)).add hSRr, ?_⟩
      rw [(hSLm.mul_left (c : ℝ)).tsum_add hSLr, tsum_mul_left,
          (hSRm.mul_left (c : ℝ)).tsum_add hSRr, tsum_mul_left, mul_add, hEqm, hEqr]
      ring
  obtain ⟨hsumP, hsumQ, hPoisson⟩ := hlin P 0
  simp only [pow_zero, mul_one] at hsumP hPoisson
  have hLHS_le : (∑' y, evalR P (qL y) * Real.exp (-qL y)) ≤ evalR P 0 := by
    rw [hsumP.tsum_eq_add_tsum_ite (0 : Fin k → ℤ)]
    have hqL0 : qL 0 = 0 := by dsimp only [qL, squaredNorm]; simp
    have h0_term : evalR P (qL 0) * Real.exp (-qL 0) = evalR P 0 := by rw [hqL0]; simp
    rw [h0_term]
    have hrest_le : (∑' y : Fin k → ℤ, if y = 0 then (0 : ℝ) else evalR P (qL y) * Real.exp (-qL y)) ≤ 0 := by
      apply tsum_nonpos; intro y; split
      · exact le_rfl
      · rename_i hy0
        apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_nonneg _)
        apply hPneg
        let v : Vector k := fun r => ∑ c : Fin k, B r c * y c
        have hv_ne : v ≠ 0 := by
          intro hv0; apply hy0
          have hvec0 : Matrix.mulVec (B.map (Int.castRingHom ℝ)) (fun c => (y c : ℝ)) = 0 := by
            ext r; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.zero_apply]
            have hr := congrFun hv0 r; dsimp only [v, Pi.zero_apply] at hr; exact_mod_cast hr
          have hdetR : (B.map (Int.castRingHom ℝ)).det ≠ 0 := by
            rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
            exact Int.cast_ne_zero.mpr hdet
          have hyR := Matrix.eq_zero_of_mulVec_eq_zero hdetR hvec0
          ext c; exact Int.cast_eq_zero.mp (congrFun hyR c)
        have hnot_bd : ¬ HermiteLengthBound gammaNum gammaDen B v := hnone v hv_ne ⟨y, fun _ => rfl⟩
        unfold HermiteLengthBound at hnot_bd; push Not at hnot_bd
        have hsq_nn : 0 ≤ (squaredNorm v : ℝ) := by
          unfold squaredNorm; push_cast; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsq_gt : R ^ 2 * |(B.det : ℝ)| ^ ((2 : ℝ) / (k : ℝ)) < (squaredNorm v : ℝ) := by
          have h1 : (R * |(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ 2 < (Real.sqrt (squaredNorm v : ℝ)) ^ 2 :=
            pow_lt_pow_left₀ hnot_bd (by positivity) (by decide)
          rw [Real.sq_sqrt hsq_nn, mul_pow, ← Real.rpow_natCast (|(B.det : ℝ)| ^ ((k : ℝ)⁻¹)) 2,
              ← Real.rpow_mul hdet_pos.le] at h1
          simpa [div_eq_mul_inv, mul_comm] using h1
        have hqL_gt : (x0 : ℝ) < qL y := by
          dsimp only [qL, s2]
          have hden_pos : 0 < Real.pi * R ^ 2 * |(B.det : ℝ)| ^ ((2 : ℝ) / (k : ℝ)) := by positivity
          calc (x0 : ℝ)
              = Real.pi * ((x0 : ℝ) / (Real.pi * R ^ 2 * |(B.det : ℝ)| ^ ((2 : ℝ) / (k : ℝ)))) *
                  (R ^ 2 * |(B.det : ℝ)| ^ ((2 : ℝ) / (k : ℝ))) := by field_simp [hden_pos.ne']
            _ < Real.pi * ((x0 : ℝ) / (Real.pi * R ^ 2 * |(B.det : ℝ)| ^ ((2 : ℝ) / (k : ℝ)))) *
                  (squaredNorm v : ℝ) := mul_lt_mul_of_pos_left hsq_gt (by positivity)
        exact hqL_gt.le
    linarith
  have hRHS_ge : evalR (dualPolyAux a 0 P) 0 ≤ ∑' z, evalR (dualPolyAux a 0 P) (qR z) * Real.exp (-qR z) := by
    rw [hsumQ.tsum_eq_add_tsum_ite (0 : Fin k → ℤ)]
    have hqR0 : qR 0 = 0 := by dsimp only [qR]; rw [hw0]; simp
    have h0_term : evalR (dualPolyAux a 0 P) (qR 0) * Real.exp (-qR 0) = evalR (dualPolyAux a 0 P) 0 := by rw [hqR0]; simp
    rw [h0_term]
    have hrest_ge : 0 ≤ ∑' z : Fin k → ℤ,
        if z = 0 then (0 : ℝ) else evalR (dualPolyAux a 0 P) (qR z) * Real.exp (-qR z) := by
      apply tsum_nonneg; intro z; split
      · exact le_rfl
      · exact mul_nonneg (hQpos _ (hqR_nn z)) (Real.exp_nonneg _)
    linarith
  have hcomb : (|(B.det : ℝ)| * s2 ^ ((k : ℝ) / 2))⁻¹ * evalR (dualPoly a P) 0 ≤ evalR P 0 := by
    change (|(B.det : ℝ)| * s2 ^ ((k : ℝ) / 2))⁻¹ * evalR (dualPolyAux a 0 P) 0 ≤ evalR P 0
    calc (|(B.det : ℝ)| * s2 ^ ((k : ℝ) / 2))⁻¹ * evalR (dualPolyAux a 0 P) 0
        ≤ (|(B.det : ℝ)| * s2 ^ ((k : ℝ) / 2))⁻¹ * (∑' z, evalR (dualPolyAux a 0 P) (qR z) * Real.exp (-qR z)) :=
          mul_le_mul_of_nonneg_left hRHS_ge (by positivity)
      _ = ∑' y, evalR P (qL y) * Real.exp (-qL y) := hPoisson.symm
      _ ≤ evalR P 0 := hLHS_le
  exact cohn_elkies_algebra_contra hk0 hx0 hR_pos hdet_pos hP0 hQ0 hcomb hR

/-- Real-valued Poisson summation / theta identity for any `m`-column prefix sublattice (`1 ≤ m ≤ k`)
    of an invertible integer basis `B : Basis k`, with `det = ∏_{i < m} ‖b_i*‖`. -/
private lemma sublattice_theta_real {k m : ℕ} (hmk : m ≤ k) (B : Basis k) (hdet : B.det ≠ 0) :
    let D : ℝ := ∏ i : Fin m, Real.sqrt (normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩))
    ∃ w : (Fin m → ℤ) → ℝ, w 0 = 0 ∧ (∀ z, 0 ≤ w z) ∧
      (∀ t : ℝ, 0 < t → Summable (fun y : Fin m → ℤ =>
        Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin m, B r ⟨c.val, lt_of_lt_of_le c.isLt hmk⟩ * y c) : ℝ)))) ∧
      (∀ t : ℝ, 0 < t → Summable (fun z : Fin m → ℤ => Real.exp (-Real.pi * t * w z))) ∧
      ∀ t : ℝ, 0 < t →
        (∑' y : Fin m → ℤ, Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin m, B r ⟨c.val, lt_of_lt_of_le c.isLt hmk⟩ * y c) : ℝ))) =
        D⁻¹ * t ^ (-(m : ℝ) / 2) * ∑' z : Fin m → ℤ, Real.exp (-Real.pi / t * w z) := by
  intro D
  let emb : Fin m → Fin k := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩
  let U : Matrix (Fin m) (Fin m) ℝ := fun i j =>
    if i.val < j.val then mu B (emb j) (emb i) * Real.sqrt (normSq (gs B (emb i)))
    else if i = j then Real.sqrt (normSq (gs B (emb i)))
    else 0
  have hdiag : ∀ i : Fin m, 0 < U i i := fun i => by
    dsimp only [U]; simp only [lt_irrefl, ↓reduceIte]
    exact Real.sqrt_pos.mpr (gs_normSq_pos B hdet (emb i))
  have hupper : ∀ i j : Fin m, j.val < i.val → U i j = 0 := fun i j hji => by
    dsimp only [U]
    have h1 : ¬ (i.val < j.val) := by omega
    have h2 : i ≠ j := fun h => by subst h; omega
    rw [if_neg h1, if_neg h2]
  have hnorm_eq : ∀ y : Fin m → ℤ,
      (squaredNorm (fun r => ∑ c : Fin m, B r (emb c) * y c) : ℝ) =
      ∑ i : Fin m, (∑ j : Fin m, U i j * (y j : ℝ)) ^ 2 := by
    intro y
    let coeff : Fin m → ℝ := fun i => ∑ j : Fin m, (if i.val < j.val then mu B (emb j) (emb i) else if i = j then 1 else 0) * (y j : ℝ)
    have hvec : (fun r => ((∑ c : Fin m, B r (emb c) * y c : ℤ) : ℝ)) =
        fun r => ∑ i : Fin m, coeff i * gs B (emb i) r := by
      funext r; push_cast
      have hcol : ∀ c : Fin m, (B r (emb c) : ℝ) =
          ∑ i : Fin m, (if i.val < c.val then mu B (emb c) (emb i) else if i = c then 1 else 0) * gs B (emb i) r := by
        intro c
        have hgs := congrFun (gs_eq B (emb c)) r
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hgs
        have hsum_eq : (∑ x : Fin (emb c).val, mu B (emb c) ⟨x.val, lt_trans x.isLt (emb c).isLt⟩ *
              gs B ⟨x.val, lt_trans x.isLt (emb c).isLt⟩ r) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < c.val), mu B (emb c) (emb i) * gs B (emb i) r := by
          refine Finset.sum_nbij (fun x : Fin (emb c).val => (⟨x.val, lt_trans x.isLt c.isLt⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro x _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact x.isLt
          · intro x1 _ x2 _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
          · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact ⟨⟨i.val, hi.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro _ _; rfl
        have h1 : (B r (emb c) : ℝ) = gs B (emb c) r +
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < c.val), mu B (emb c) (emb i) * gs B (emb i) r := by
          rw [← hsum_eq]; linarith
        rw [h1]
        have hsplit : ∑ i : Fin m, (if i.val < c.val then mu B (emb c) (emb i) else if i = c then 1 else 0) * gs B (emb i) r =
            (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < c.val), mu B (emb c) (emb i) * gs B (emb i) r) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i.val < c.val)), (if i = c then 1 else 0) * gs B (emb i) r) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < c.val)]
          congr 1
          · apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_filter] at hi; rw [if_pos hi.2]
          · apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_filter] at hi; rw [if_neg hi.2]
        rw [hsplit]
        have hsing : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i.val < c.val)),
            (if i = c then 1 else 0) * gs B (emb i) r) = gs B (emb c) r := by
          rw [Finset.sum_eq_single c]
          · simp
          · intro i _ hne; simp [hne]
          · intro hc; exfalso; apply hc; simp [Finset.mem_filter]
        rw [hsing]; ring
      calc ∑ c : Fin m, (B r (emb c) : ℝ) * (y c : ℝ)
          = ∑ c : Fin m, (∑ i : Fin m, (if i.val < c.val then mu B (emb c) (emb i) else if i = c then 1 else 0) * gs B (emb i) r) * (y c : ℝ) := by
            apply Finset.sum_congr rfl; intro c _; rw [hcol c]
        _ = ∑ c : Fin m, ∑ i : Fin m, ((if i.val < c.val then mu B (emb c) (emb i) else if i = c then 1 else 0) * (y c : ℝ)) * gs B (emb i) r := by
            apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
        _ = ∑ i : Fin m, ∑ c : Fin m, ((if i.val < c.val then mu B (emb c) (emb i) else if i = c then 1 else 0) * (y c : ℝ)) * gs B (emb i) r :=
            Finset.sum_comm
        _ = ∑ i : Fin m, coeff i * gs B (emb i) r := by
            apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_mul]
    have hsq_eq : (squaredNorm (fun r => ∑ c : Fin m, B r (emb c) * y c) : ℝ) =
        dot (fun r => ∑ i : Fin m, coeff i * gs B (emb i) r) (fun r => ∑ i : Fin m, coeff i * gs B (emb i) r) := by
      unfold squaredNorm dot; push_cast
      apply Finset.sum_congr rfl; intro r _
      have := congrFun hvec r; push_cast at this; rw [this, sq]
    rw [hsq_eq]
    have horth_sum : dot (fun r => ∑ i : Fin m, coeff i * gs B (emb i) r) (fun r => ∑ j : Fin m, coeff j * gs B (emb j) r) =
        ∑ i : Fin m, (coeff i) ^ 2 * normSq (gs B (emb i)) := by
      unfold dot normSq
      calc ∑ r : Fin k, (∑ i : Fin m, coeff i * gs B (emb i) r) * (∑ j : Fin m, coeff j * gs B (emb j) r)
          = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin m, coeff i * coeff j * (gs B (emb i) r * gs B (emb j) r) := by
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ i : Fin m, ∑ j : Fin m, coeff i * coeff j * (∑ r : Fin k, gs B (emb i) r * gs B (emb j) r) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
            rw [← Finset.mul_sum]
        _ = ∑ i : Fin m, (coeff i) ^ 2 * (∑ r : Fin k, gs B (emb i) r * gs B (emb i) r) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_eq_single i]
            · ring
            · intro j _ hne
              have hne' : emb i ≠ emb j := fun h => hne (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h.symm))
              have h0 : dot (gs B (emb i)) (gs B (emb j)) = 0 := gs_orthog_ne B hdet hne'
              unfold dot at h0; rw [h0, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [horth_sum]
    apply Finset.sum_congr rfl; intro i _
    have hUi : ∑ j : Fin m, U i j * (y j : ℝ) = coeff i * Real.sqrt (normSq (gs B (emb i))) := by
      dsimp only [coeff, U]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : i.val < j.val
      · simp only [h1, ite_true]; ring
      · by_cases h2 : i = j
        · subst h2; simp; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    rw [hUi, mul_pow, Real.sq_sqrt (normSq_nonneg _)]
  have hprodU : ∏ i : Fin m, U i i = D := by
    apply Finset.prod_congr rfl; intro i _; simp [U, emb]
  let w : (Fin m → ℤ) → ℝ := fun z => ∑ i : Fin m, (triSolve U (fun j => (z j : ℝ)) i) ^ 2
  refine ⟨w, ?_, fun z => Finset.sum_nonneg fun i _ => sq_nonneg _, ?_, ?_, ?_⟩
  · dsimp only [w]
    have h0 : (fun j : Fin m => ((0 : Fin m → ℤ) j : ℝ)) = 0 := by ext j; simp
    rw [h0, triSolve_zero]; simp
  · intro t ht
    exact (summable_tri_rexp m U hdiag hupper ht).congr fun y => by rw [hnorm_eq y]
  · intro t ht
    refine ((summable_triSolve_rexp_le m U hdiag ht).choose_spec.2 0 |>.1).congr fun z => ?_
    dsimp only [w]; simp only [Pi.zero_apply, sub_zero]
  · intro t ht
    have hC := tri_theta_eq m U hdiag hupper ht 0
    have hre := congrArg Complex.re hC
    have hsumL_R : Summable (fun y : Fin m → ℤ =>
        Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin m, B r (emb c) * y c) : ℝ))) :=
      (summable_tri_rexp m U hdiag hupper ht).congr fun y => by rw [hnorm_eq y]
    have hsumR_R : Summable (fun z : Fin m → ℤ => Real.exp (-Real.pi / t * w z)) := by
      refine ((summable_triSolve_rexp_le m U hdiag (inv_pos.mpr ht)).choose_spec.2 0 |>.1).congr fun z => ?_
      dsimp only [w]; simp only [Pi.zero_apply, sub_zero]; rfl
    have hlhs : (∑' y : Fin m → ℤ, Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin m, (∑ j : Fin m, (U i j : ℂ) * (y j : ℂ)) ^ 2 +
        2 * ↑Real.pi * Complex.I * ∑ i : Fin m, ((0 : Fin m → ℝ) i : ℂ) * (y i : ℂ))).re =
        ∑' y : Fin m → ℤ, Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin m, B r (emb c) * y c) : ℝ)) := by
      have hcast : ∀ y : Fin m → ℤ,
          Complex.exp (-↑Real.pi * ↑t * ∑ i : Fin m, (∑ j : Fin m, (U i j : ℂ) * (y j : ℂ)) ^ 2 +
            2 * ↑Real.pi * Complex.I * ∑ i : Fin m, ((0 : Fin m → ℝ) i : ℂ) * (y i : ℂ)) =
          ((Real.exp (-Real.pi * t * (squaredNorm (fun r => ∑ c : Fin m, B r (emb c) * y c) : ℝ)) : ℝ) : ℂ) := by
        intro y; rw [hnorm_eq y]; simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
          mul_zero, add_zero, Complex.ofReal_exp]; push_cast; rfl
      simp_rw [hcast]
      rw [Complex.re_tsum (Complex.summable_ofReal.mpr hsumL_R)]
      simp only [Complex.ofReal_re]
    have hpref : (∏ i : Fin m, ((Real.sqrt (t * (U i i) ^ 2) : ℂ)⁻¹)) =
        ((D⁻¹ * t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) := by
      have hprod_R : (∏ i : Fin m, (Real.sqrt (t * (U i i) ^ 2))⁻¹) = D⁻¹ * t ^ (-(m : ℝ) / 2) := by
        have hterm : ∀ i : Fin m, (Real.sqrt (t * (U i i) ^ 2))⁻¹ = (Real.sqrt t)⁻¹ * (U i i)⁻¹ := fun i => by
          rw [Real.sqrt_mul ht.le, Real.sqrt_sq (hdiag i).le, mul_inv]
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_inv_distrib, hprodU, mul_comm]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        congr 1; ring
      rw [← hprod_R]; push_cast; rfl
    have hrhs : ((∏ i : Fin m, ((Real.sqrt (t * (U i i) ^ 2) : ℂ)⁻¹)) *
        ∑' z : Fin m → ℤ, Complex.exp (-↑Real.pi / ↑t * ∑ i : Fin m,
          (triSolve U (fun j => (z j : ℝ) - (0 : Fin m → ℝ) j) i : ℂ) ^ 2)).re =
        D⁻¹ * t ^ (-(m : ℝ) / 2) * ∑' z : Fin m → ℤ, Real.exp (-Real.pi / t * w z) := by
      rw [hpref]
      have hcast : ∀ z : Fin m → ℤ,
          Complex.exp (-↑Real.pi / ↑t * ∑ i : Fin m,
            (triSolve U (fun j => (z j : ℝ) - (0 : Fin m → ℝ) j) i : ℂ) ^ 2) =
          ((Real.exp (-Real.pi / t * w z) : ℝ) : ℂ) := by
        intro z; dsimp only [w]
        have h0' : (fun j : Fin m => (z j : ℝ) - (0 : Fin m → ℝ) j) = fun j => (z j : ℝ) := by ext j; simp
        rw [h0', Complex.ofReal_exp]; push_cast; rfl
      simp_rw [hcast]
      rw [Complex.re_ofReal_mul, Complex.re_tsum (Complex.summable_ofReal.mpr hsumR_R)]
      simp only [Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    exact hre

/-- Cohn–Elkies shortest-vector theorem for any `m`-column prefix sublattice (`1 ≤ m ≤ k`)
    of an invertible integer basis `B : Basis k`. -/
theorem cohn_elkies_sublattice_shortest {k m : ℕ} (hm0 : 0 < m) (hmk : m ≤ k)
    (B : Basis k) (hdet : B.det ≠ 0)
    (P : List ℚ) (x0 : ℚ) (hx0 : (0 : ℝ) < (x0 : ℝ))
    (hP0 : 0 < evalR P 0) (hQ0 : 0 < evalR (dualPoly ((m : ℚ) / 2) P) 0)
    (hPneg : ∀ x : ℝ, (x0 : ℝ) ≤ x → evalR P x ≤ 0)
    (hQpos : ∀ y : ℝ, 0 ≤ y → 0 ≤ evalR (dualPoly ((m : ℚ) / 2) P) y)
    {gammaNum gammaDen : ℕ} (hgn : 0 < gammaNum) (hgd : 0 < gammaDen)
    (hR : ((x0 : ℝ) / Real.pi) ^ m * (evalR P 0 / evalR (dualPoly ((m : ℚ) / 2) P) 0) ^ 2 <
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ (2 * m)) :
    ∃ v : Vector k, v ≠ 0 ∧ InLattice B v ∧
      ((squaredNorm v : ℝ)) ^ m ≤
        (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) ^ m *
          (∏ i : Fin m, normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩)) := by
  let emb : Fin m → Fin k := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩
  set R : ℝ := (gammaNum : ℝ) / (gammaDen : ℝ)
  have hR_pos : 0 < R := div_pos (Nat.cast_pos.mpr hgn) (Nat.cast_pos.mpr hgd)
  set D : ℝ := ∏ i : Fin m, Real.sqrt (normSq (gs B (emb i)))
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (gs_normSq_pos B hdet (emb i))
  have hD_sq : D ^ 2 = ∏ i : Fin m, normSq (gs B (emb i)) := by
    dsimp only [D]; rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro i _
    exact Real.sq_sqrt (normSq_nonneg _)
  by_contra hnone
  push Not at hnone
  set s2 : ℝ := (x0 : ℝ) / (Real.pi * R ^ 2 * D ^ ((2 : ℝ) / (m : ℝ)))
  have hs2 : 0 < s2 := by positivity
  obtain ⟨w, hw0, hwnn, hsumL_base, hsumR_base, htheta⟩ := sublattice_theta_real hmk B hdet
  let qL : (Fin m → ℤ) → ℝ := fun y => Real.pi * s2 * (squaredNorm (fun r => ∑ c : Fin m, B r (emb c) * y c) : ℝ)
  let qR : (Fin m → ℤ) → ℝ := fun z => Real.pi * w z / s2
  have hqL_nn : ∀ y, 0 ≤ qL y := fun y => by
    dsimp only [qL]
    have hsq : 0 ≤ (squaredNorm (fun r => ∑ c : Fin m, B r (emb c) * y c) : ℝ) := by
      unfold squaredNorm; push_cast; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_nonneg (mul_nonneg Real.pi_pos.le hs2.le) hsq
  have hqR_nn : ∀ z, 0 ≤ qR z := fun z => div_nonneg (mul_nonneg Real.pi_pos.le (hwnn z)) hs2.le
  let a : ℚ := (m : ℚ) / 2
  have haR : (a : ℝ) = (m : ℝ) / 2 := by dsimp only [a]; push_cast; rfl
  have hderiv := abstract_theta_deriv_eq qL qR a ((D * s2 ^ ((m : ℝ) / 2))⁻¹)
    hqL_nn hqR_nn (by rw [haR]; positivity)
    ((hsumL_base (s2 / 4) (by positivity)).congr fun y => by dsimp only [qL]; apply congrArg Real.exp; ring)
    ((hsumR_base (1 / (4 * s2)) (by positivity)).congr fun z => by dsimp only [qR]; apply congrArg Real.exp; ring)
    (fun t ht => by
      have ht0 : 0 < t := lt_trans (by norm_num) ht.1
      refine ⟨(hsumL_base (s2 * t) (mul_pos hs2 ht0)).congr fun y => by dsimp only [qL]; apply congrArg Real.exp; ring,
        ((hsumR_base (1 / (s2 * t)) (by positivity)).mul_left (t ^ (-(a : ℝ)))).congr fun z => by
          dsimp only [qR]; apply congrArg (fun x => t ^ (-(a : ℝ)) * Real.exp x); ring, ?_⟩
      have h := htheta (s2 * t) (mul_pos hs2 ht0)
      have hL : (∑' y : Fin m → ℤ, Real.exp (-qL y * t)) =
          ∑' y : Fin m → ℤ, Real.exp (-Real.pi * (s2 * t) * (squaredNorm (fun r => ∑ c : Fin m, B r (emb c) * y c) : ℝ)) := by
        apply tsum_congr; intro y; dsimp only [qL]; apply congrArg Real.exp; ring
      have hpow : (D * s2 ^ ((m : ℝ) / 2))⁻¹ * t ^ (-(a : ℝ)) =
          D⁻¹ * (s2 * t) ^ (-(m : ℝ) / 2) := by
        rw [haR, mul_inv, Real.mul_rpow hs2.le ht0.le, neg_div, Real.rpow_neg hs2.le, Real.rpow_neg ht0.le]; ring
      rw [hL, h, tsum_mul_left, ← mul_assoc, hpow]
      refine congrArg (HMul.hMul _) ?_; apply tsum_congr; intro z; dsimp only [qR]; apply congrArg Real.exp; ring)
  have hlin : ∀ (cs : List ℚ) (n : ℕ),
      Summable (fun y => evalR cs (qL y) * (qL y) ^ n * Real.exp (-qL y)) ∧
      Summable (fun z => evalR (dualPolyAux a n cs) (qR z) * Real.exp (-qR z)) ∧
      (∑' y, evalR cs (qL y) * (qL y) ^ n * Real.exp (-qL y)) =
      (D * s2 ^ ((m : ℝ) / 2))⁻¹ *
      (∑' z, evalR (dualPolyAux a n cs) (qR z) * Real.exp (-qR z)) := by
    intro cs
    induction cs with
    | nil => intro n; simp [evalR, dualPolyAux]
    | cons c cs ih =>
      intro n
      obtain ⟨hSLn, hSRn, hEqn⟩ := hderiv n
      obtain ⟨hSLr, hSRr, hEqr⟩ := ih (n + 1)
      have hSL_eq : (fun y => evalR (c :: cs) (qL y) * (qL y) ^ n * Real.exp (-qL y)) =
          fun y => (c : ℝ) * ((qL y) ^ n * Real.exp (-qL y)) +
            evalR cs (qL y) * (qL y) ^ (n + 1) * Real.exp (-qL y) := by
        ext y; simp only [evalR, pow_succ]; ring
      have hSR_eq : (fun z => evalR (dualPolyAux a n (c :: cs)) (qR z) * Real.exp (-qR z)) =
          fun z => (c : ℝ) * (evalR (lagPoly a n) (qR z) * Real.exp (-qR z)) +
            evalR (dualPolyAux a (n + 1) cs) (qR z) * Real.exp (-qR z) := by
        ext z; simp only [dualPolyAux, evalR_add, evalR_scale]; ring
      rw [hSL_eq, hSR_eq]
      refine ⟨(hSLn.mul_left (c : ℝ)).add hSLr, (hSRn.mul_left (c : ℝ)).add hSRr, ?_⟩
      rw [(hSLn.mul_left (c : ℝ)).tsum_add hSLr, tsum_mul_left,
          (hSRn.mul_left (c : ℝ)).tsum_add hSRr, tsum_mul_left, mul_add, hEqn, hEqr]
      ring
  obtain ⟨hsumP, hsumQ, hPoisson⟩ := hlin P 0
  simp only [pow_zero, mul_one] at hsumP hPoisson
  have hLHS_le : (∑' y, evalR P (qL y) * Real.exp (-qL y)) ≤ evalR P 0 := by
    rw [hsumP.tsum_eq_add_tsum_ite (0 : Fin m → ℤ)]
    have hqL0 : qL 0 = 0 := by dsimp only [qL, squaredNorm]; simp
    have h0_term : evalR P (qL 0) * Real.exp (-qL 0) = evalR P 0 := by rw [hqL0]; simp
    rw [h0_term]
    have hrest_le : (∑' y : Fin m → ℤ, if y = 0 then (0 : ℝ) else evalR P (qL y) * Real.exp (-qL y)) ≤ 0 := by
      apply tsum_nonpos; intro y; split
      · exact le_rfl
      · rename_i hy0
        apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_nonneg _)
        apply hPneg
        let yExt : Fin k → ℤ := fun c => if h : c.val < m then y ⟨c.val, h⟩ else 0
        let v : Vector k := fun r => ∑ c : Fin m, B r (emb c) * y c
        have hv_ext : ∀ r : Fin k, v r = ∑ c : Fin k, B r c * yExt c := by
          intro r
          dsimp only [v, yExt]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin k => c.val < m)]
          have hzero : ∑ c ∈ Finset.univ.filter (fun c : Fin k => ¬ c.val < m),
              B r c * (if h : c.val < m then y ⟨c.val, h⟩ else 0) = 0 := by
            apply Finset.sum_eq_zero; intro c hc
            rw [Finset.mem_filter] at hc; simp [hc.2]
          rw [hzero, add_zero]
          refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
          · intro c _; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, emb]; exact c.isLt
          · intro c1 _ c2 _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
          · intro c hc; rw [Finset.mem_coe, Finset.mem_filter] at hc
            exact ⟨⟨c.val, hc.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro c _; simp [emb, c.isLt]
        have hv_ne : v ≠ 0 := by
          intro hv0; apply hy0
          have hvec0 : Matrix.mulVec (B.map (Int.castRingHom ℝ)) (fun c => (yExt c : ℝ)) = 0 := by
            ext r; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.zero_apply]
            have hr := (hv_ext r).symm.trans (congrFun hv0 r); dsimp only [Pi.zero_apply] at hr; exact_mod_cast hr
          have hdetR : (B.map (Int.castRingHom ℝ)).det ≠ 0 := by
            rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
            exact Int.cast_ne_zero.mpr hdet
          have hyR := Matrix.eq_zero_of_mulVec_eq_zero hdetR hvec0
          ext c
          have hc0 := Int.cast_eq_zero.mp (congrFun hyR (emb c))
          simpa [yExt, emb, c.isLt] using hc0
        have hgt_pow : (R ^ 2) ^ m * D ^ 2 < (squaredNorm v : ℝ) ^ m := by
          rw [hD_sq]; exact hnone v hv_ne ⟨yExt, hv_ext⟩
        have hsq_nn : 0 ≤ (squaredNorm v : ℝ) := by
          unfold squaredNorm; push_cast; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsq_gt : R ^ 2 * D ^ ((2 : ℝ) / (m : ℝ)) < (squaredNorm v : ℝ) := by
          by_contra hle; push Not at hle
          have hpow := pow_le_pow_left₀ hsq_nn hle m
          have hpow_rhs : (R ^ 2 * D ^ ((2 : ℝ) / (m : ℝ))) ^ m = (R ^ 2) ^ m * D ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (D ^ ((2 : ℝ) / (m : ℝ))) m, ← Real.rpow_mul hD_pos.le]
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
            rw [div_mul_cancel₀ _ hm_ne]; norm_cast
          linarith
        have hqL_gt : (x0 : ℝ) < qL y := by
          dsimp only [qL, s2]
          have hden_pos : 0 < Real.pi * R ^ 2 * D ^ ((2 : ℝ) / (m : ℝ)) := by positivity
          calc (x0 : ℝ)
              = Real.pi * ((x0 : ℝ) / (Real.pi * R ^ 2 * D ^ ((2 : ℝ) / (m : ℝ)))) *
                  (R ^ 2 * D ^ ((2 : ℝ) / (m : ℝ))) := by field_simp [hden_pos.ne']
            _ < Real.pi * ((x0 : ℝ) / (Real.pi * R ^ 2 * D ^ ((2 : ℝ) / (m : ℝ)))) *
                  (squaredNorm v : ℝ) := mul_lt_mul_of_pos_left hsq_gt (by positivity)
        exact hqL_gt.le
    linarith
  have hRHS_ge : evalR (dualPolyAux a 0 P) 0 ≤ ∑' z, evalR (dualPolyAux a 0 P) (qR z) * Real.exp (-qR z) := by
    rw [hsumQ.tsum_eq_add_tsum_ite (0 : Fin m → ℤ)]
    have hqR0 : qR 0 = 0 := by dsimp only [qR]; rw [hw0]; simp
    have h0_term : evalR (dualPolyAux a 0 P) (qR 0) * Real.exp (-qR 0) = evalR (dualPolyAux a 0 P) 0 := by rw [hqR0]; simp
    rw [h0_term]
    have hrest_ge : 0 ≤ ∑' z : Fin m → ℤ,
        if z = 0 then (0 : ℝ) else evalR (dualPolyAux a 0 P) (qR z) * Real.exp (-qR z) := by
      apply tsum_nonneg; intro z; split
      · exact le_rfl
      · exact mul_nonneg (hQpos _ (hqR_nn z)) (Real.exp_nonneg _)
    linarith
  have hcomb : (D * s2 ^ ((m : ℝ) / 2))⁻¹ * evalR (dualPoly a P) 0 ≤ evalR P 0 := by
    change (D * s2 ^ ((m : ℝ) / 2))⁻¹ * evalR (dualPolyAux a 0 P) 0 ≤ evalR P 0
    calc (D * s2 ^ ((m : ℝ) / 2))⁻¹ * evalR (dualPolyAux a 0 P) 0
        ≤ (D * s2 ^ ((m : ℝ) / 2))⁻¹ * (∑' z, evalR (dualPolyAux a 0 P) (qR z) * Real.exp (-qR z)) :=
          mul_le_mul_of_nonneg_left hRHS_ge (by positivity)
      _ = ∑' y, evalR P (qL y) * Real.exp (-qL y) := hPoisson.symm
      _ ≤ evalR P 0 := hLHS_le
  exact cohn_elkies_algebra_contra hm0 hx0 hR_pos hD_pos hP0 hQ0 hcomb hR

end HermiteSVP.LLL.CohnElkies
