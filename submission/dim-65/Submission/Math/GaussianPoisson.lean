module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted $d$-Dimensional Lattice Gaussian Poisson Summation & Banaszczyk Tail (`GaussianPoisson`)

Clean `module`-native foundation for shifted $d$-dimensional discrete Gaussian sums over
full-rank real lattices `L = B ℤ^d` (and positive-definite quadratic forms `G`), providing:
1. **Shifted $d$-dim Poisson Summation (`theta_shifted_posDef`, `theta_shifted_lattice`):**
   ```
   ∑_{z : Fin d → ℤ} exp(-π Q(G, z + b))
     = (1 / √(det G)) * ∑_{w : Fin d → ℤ} exp(-π Q(G⁻¹, w)) * cos(2π ⟨b, w⟩)
   ```
   and for full-rank `B` (`B.det ≠ 0`), `s > 0`, `c : Fin d → ℝ`:
   ```
   ρ_s(B ℤ^d + c) = (s^d / |det B|) * ∑_{w : Fin d → ℤ} ρ_{1/s}(B⁻ᵀ w) * cos(2π ⟨c, B⁻ᵀ w⟩)
   ```
   proved directly by Schur-complement induction from Mathlib's 1D complex Gaussian Poisson
   summation (`Complex.tsum_exp_neg_quadratic`), keeping this file a Lean 4.36.0 `module`.
2. **Smoothing Inequalities (`latticeGaussianMass_shift_bounds`, `smoothing_ratio_bounds`,
   `smoothing_two_shifts_ratio`, `smoothing_1D_bounds`):**
   - `ρ_s(L + c) ≤ ρ_s(L)` unconditionally,
   - `ρ_s(L + c) / ρ_s(L) ∈ [(1 - ε)/(1 + ε), (1 + ε)/(1 - ε)]` for any `ε ≥ ρ_{1/s}(L^* \ {0})`, `ε < 1`,
   - 1D specialization: `σ (1 - δ) ≤ ∑'_{k : ℤ} exp(-π (k + c)^2 / σ^2) ≤ σ (1 + δ)` with
     `δ = 2 exp(-π σ^2) / (1 - exp(-π σ^2))`.
3. **Dual Monotonicity Helper (`dualGaussianMassNonzero_sqrt2_le_sq`):**
   Deterministic `ρ_{1/(√2 s)}(L^* \ {0}) ≤ (ρ_{1/s}(L^* \ {0}))^2` (used by `FlagHom` `B7`).
4. **Banaszczyk's Lemma & Euclidean-Ball Tail (`banaszczyk_ball_tail_general`, `banaszczyk_ball_tail`,
   `banaszczyk_second_moment`):**
   For global constant `c_B = 19/20` (`S9`):
   ```
   Pr_{X ~ D_{L, s}}[‖X‖ > (19/20) √d s] ≤ (2π e (19/20)^2 exp(-2π (19/20)^2))^(d / 2).
   ```

Zero `sorry`, zero `native_decide`, strictly `[propext, Quot.sound, Classical.choice]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

@[expose] public section

namespace Submission.Math.GaussianPoisson

open scoped BigOperators
open Real Matrix

/-! ## Section 1: Core Definitions -/

/-- Squared Euclidean norm `‖v‖₂² = ∑ i, (v i)²`. -/
def vecSqNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (v i) ^ 2

/-- Quadratic form `xᵀ G x`. -/
def quadForm {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ x)

/-- Embed integer lattice coordinates into `ℝ^d`. -/
def liftZ {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (z i : ℝ)

/-- Pointwise Gaussian weight `ρ_s(v) = exp(-π ‖v‖₂² / s²)`. -/
noncomputable def gaussianRho (s : ℝ) {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.exp (-Real.pi * vecSqNorm v / s ^ 2)

/-- 1D Gaussian weight `ρ_σ(x) = exp(-π x² / σ²)`. -/
noncomputable def gaussianRho1D (σ x : ℝ) : ℝ :=
  Real.exp (-Real.pi * x ^ 2 / σ ^ 2)

/-- Shifted lattice Gaussian mass `ρ_s(B ℤ^d + c) = ∑'_{z ∈ ℤ^d} ρ_s(B z + c)`. -/
noncomputable def latticeGaussianMass {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (c : Fin d → ℝ) : ℝ :=
  ∑' z : Fin d → ℤ, gaussianRho s (B.mulVec (liftZ z) + c)

/-- Dual nonzero Gaussian mass `ρ_{1/s}(L^* \ {0}) = ∑'_{w ≠ 0} ρ_{1/s}(B⁻ᵀ w)`. -/
noncomputable def dualGaussianMassNonzero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) : ℝ :=
  ∑' w : Fin d → ℤ, if w = 0 then 0 else gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))

/-- Discrete Gaussian probability mass function `D_{B ℤ^d + c, s}(z)`. -/
noncomputable def latticeGaussianPMF {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (c : Fin d → ℝ) (z : Fin d → ℤ) : ℝ :=
  gaussianRho s (B.mulVec (liftZ z) + c) / latticeGaussianMass B s c

/-- Banaszczyk per-2-dimension base constant `2π e c_B² exp(-2π c_B²)`. -/
noncomputable def banaszczykBase (c_B : ℝ) : ℝ :=
  2 * Real.pi * Real.exp 1 * c_B ^ 2 * Real.exp (-2 * Real.pi * c_B ^ 2)

theorem vecSqNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecSqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem vecSqNorm_zero {d : ℕ} : vecSqNorm (0 : Fin d → ℝ) = 0 := by
  simp [vecSqNorm]

theorem vecSqNorm_smul {d : ℕ} (a : ℝ) (v : Fin d → ℝ) :
    vecSqNorm (a • v) = a ^ 2 * vecSqNorm v := by
  simp only [vecSqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem gaussianRho_pos (s : ℝ) {d : ℕ} (v : Fin d → ℝ) : 0 < gaussianRho s v :=
  Real.exp_pos _

theorem gaussianRho_zero (s : ℝ) {d : ℕ} : gaussianRho s (0 : Fin d → ℝ) = 1 := by
  simp [gaussianRho, vecSqNorm_zero]

/-! ## Section 2: Schur-Complement Shifted $d$-Dim Poisson Summation Engine -/

section PoissonEngine

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Z (n : ℕ) := Fin n → ℤ
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def join {n : ℕ} {α : Type} (t : α) (x : Fin n → α) : Fin (n + 1) → α :=
  Fin.cons t x

@[simp] private lemma join_zero {n : ℕ} {α : Type} (t : α) (x : Fin n → α) :
    join t x 0 = t := rfl

@[simp] private lemma join_succ {n : ℕ} {α : Type} (t : α) (x : Fin n → α) (i : Fin n) :
    join t x i.succ = x i := by simp [join]

private lemma dot_join {n : ℕ} (s t : ℝ) (x y : V n) :
    join s x ⬝ᵥ join t y = s * t + x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succ]

private def col0 {n : ℕ} (G : M (n + 1)) : V n := fun i => G i.succ 0
private def minorG {n : ℕ} (G : M (n + 1)) : M n := G.submatrix Fin.succ Fin.succ
private noncomputable def schur {n : ℕ} (G : M (n + 1)) : M n :=
  Matrix.of fun i j => minorG G i j - col0 G i / G 0 0 * col0 G j

private lemma symmG {n : ℕ} {G : M n} (h : G.PosDef) (i j : Fin n) : G i j = G j i := by
  simpa using h.1.apply j i

private lemma mat_join {n : ℕ} {G : M (n + 1)} (h : G.PosDef) (t : ℝ) (x : V n) :
    G *ᵥ join t x = join (G 0 0 * t + col0 G ⬝ᵥ x) (t • col0 G + minorG G *ᵥ x) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, col0, symmG h 0]
  | succ i =>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, col0, minorG, mul_comm]

private lemma schur_mul {n : ℕ} (G : M (n + 1)) (x : V n) :
    schur G *ᵥ x = minorG G *ᵥ x - ((col0 G ⬝ᵥ x) / G 0 0) • col0 G := by
  funext i
  simp only [mulVec, dotProduct, schur, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

private lemma quad_join {n : ℕ} {G : M (n + 1)} (h : G.PosDef) (t : ℝ) (x : V n) :
    quadForm G (join t x) = G 0 0 * t ^ 2 + 2 * (col0 G ⬝ᵥ x) * t + quadForm (minorG G) x := by
  rw [quadForm, mat_join h, dot_join, dotProduct_add, dotProduct_smul, dotProduct_comm x (col0 G)]
  simp only [smul_eq_mul, quadForm]
  ring

private lemma quad_schur {n : ℕ} (G : M (n + 1)) (x : V n) :
    quadForm (schur G) x = quadForm (minorG G) x - (col0 G ⬝ᵥ x) ^ 2 / G 0 0 := by
  rw [quadForm, schur_mul, dotProduct_sub, dotProduct_smul, dotProduct_comm x (col0 G)]
  simp only [smul_eq_mul, quadForm]
  ring

private lemma complete_sq {n : ℕ} {G : M (n + 1)} (h : G.PosDef) (t : ℝ) (x : V n) :
    quadForm G (join t x) = G 0 0 * (t + (col0 G ⬝ᵥ x) / G 0 0) ^ 2 + quadForm (schur G) x := by
  have ha : G 0 0 ≠ 0 := h.diag_pos.ne'
  rw [quad_join h, quad_schur]
  field_simp
  ring

private lemma schur_pos {n : ℕ} {G : M (n + 1)} (h : G.PosDef) : (schur G).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [conjTranspose_apply, star_trivial, schur, Matrix.of_apply, minorG, submatrix_apply]
    rw [symmG h j.succ i.succ]
    ring
  · intro x hx
    let t := -(col0 G ⬝ᵥ x / G 0 0)
    have hn : join t x ≠ 0 := by
      intro e
      apply hx
      funext i
      simpa using congrFun e i.succ
    have hp : 0 < quadForm G (join t x) := by
      simpa [quadForm] using h.dotProduct_mulVec_pos hn
    rw [complete_sq h] at hp
    simpa [t, quadForm] using hp

private lemma det_schur {n : ℕ} {G : M (n + 1)} (h : G.PosDef) :
    G.det = G 0 0 * (schur G).det := by
  let L : M (n + 1) := Matrix.of (Fin.cons (join 1 (0 : V n))
    (fun i : Fin n => join (-(col0 G i / G 0 0)) ((1 : M n) i)))
  have L0 (j) : L 0 j = join 1 (0 : V n) j := rfl
  have Ls (i : Fin n) (j) : L i.succ j =
      join (-(col0 G i / G 0 0)) ((1 : M n) i) j := by simp [L]
  have d : L.det = 1 := by
    have sub : L.submatrix Fin.succ Fin.succ = 1 := by ext; simp [Ls]
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    simp [L0, Fin.succAbove_zero, sub]
  have prod (i : Fin n) (j) : (L * G) i.succ j =
      -(col0 G i / G 0 0) * G 0 j + G i.succ j := by
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Ls, Matrix.one_apply]
  have first : (L * G) 0 0 = G 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_succ, L0]
  have rest (i : Fin n) : (L * G) i.succ 0 = 0 := by
    rw [prod, neg_mul, div_mul_cancel₀ _ (show G 0 0 ≠ 0 from h.diag_pos.ne')]
    exact neg_add_cancel _
  have sub : (L * G).submatrix Fin.succ Fin.succ = schur G := by
    ext i j
    rw [submatrix_apply, prod, symmG h 0 j.succ]
    simp [schur, minorG, col0, sub_eq_add_neg, add_comm]
  calc
    G.det = (L * G).det := by rw [det_mul, d, one_mul]
    _ = G 0 0 * (schur G).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simp [first, rest, Fin.succAbove_zero, sub]

private lemma dual_join {n : ℕ} {G : M (n + 1)} (h : G.PosDef) (s : ℝ) (y : V n) :
    quadForm G⁻¹ (join s y) = s ^ 2 / G 0 0 +
      quadForm (schur G)⁻¹ (y - (s / G 0 0) • col0 G) := by
  have ha : G 0 0 ≠ 0 := h.diag_pos.ne'
  let b := y - (s / G 0 0) • col0 G
  let x := (schur G)⁻¹ *ᵥ b
  let t := (s - col0 G ⬝ᵥ x) / G 0 0
  have hx : schur G *ᵥ x = b := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (schur_pos h).det_pos.ne'),
      one_mulVec]
  have eq : G *ᵥ join t x = join s y := by
    rw [mat_join h]
    congr 1
    · unfold t
      field_simp
      ring
    · rw [schur_mul] at hx
      rw [eq_add_of_sub_eq hx]
      unfold b t
      rw [sub_div, sub_smul]
      abel
  have inv : G⁻¹ *ᵥ join s y = join t x := by
    rw [← eq, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
      one_mulVec]
  rw [quadForm, inv, dot_join]
  change s * t + y ⬝ᵥ x = _ + b ⬝ᵥ x
  unfold b t
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private noncomputable def gauss (a t : ℝ) : ℝ := Real.exp (-π * a * t ^ 2)

private lemma gauss_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ b : ℝ, Summable (fun m : ℤ => gauss a (m + b)) ∧
      (∑' m : ℤ, gauss a (m + b)) ≤ C := by
  let f : ℤ → ℝ := fun m => Real.exp (π * a * 2) * Real.exp (-π * a * |(m : ℝ)|)
  have hs : Summable f := by
    have hn := summable_geometric_of_lt_one (Real.exp_pos (-π * a)).le
      (Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith : -π * a < 0))
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm] using hn.mul_left (Real.exp (π * a * 2))
  refine ⟨∑' m, f m, fun b => ?_⟩
  let e := Equiv.subRight (⌊b⌋ : ℤ)
  let g : ℤ → ℝ := fun m => gauss a ((e m : ℝ) + b)
  have hle (m : ℤ) : g m ≤ f m := by
    have hl := Int.floor_le b
    have hu := Int.lt_floor_add_one b
    have h : |(m : ℝ)| - 2 ≤ ((m : ℝ) - ⌊b⌋ + b) ^ 2 := by
      rcases le_total 0 (m : ℝ) with hm | hm
      · rw [abs_of_nonneg hm]
        nlinarith [sq_nonneg ((m : ℝ) - ⌊b⌋ + b - 1 / 2)]
      · rw [abs_of_nonpos hm]
        nlinarith [sq_nonneg ((m : ℝ) - ⌊b⌋ + b + 1 / 2)]
    simp only [g, gauss, f, e, Equiv.subRight_apply, Int.cast_sub, ← Real.exp_add,
      Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_pos Real.pi_pos ha).le]
  have hg : Summable g := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hs
  refine ⟨e.summable_iff.mp hg, ?_⟩
  rw [← e.tsum_eq (fun m : ℤ => gauss a (m + b))]
  exact hg.tsum_le_tsum hle hs

private def splitZ (n : ℕ) : Z n × ℤ ≃ Z (n + 1) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => ℤ))

private lemma split_lift {n : ℕ} (z : Z n) (m : ℤ) (s : ℝ) (x : V n) :
    liftZ (splitZ n (z, m)) + join s x = join (m + s) (liftZ z + x) := by
  funext i
  cases i using Fin.cases <;> simp [liftZ, splitZ, join]

/-- Summability of a shifted positive-definite lattice Gaussian series. -/
theorem summable_quadGaussian {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (h : G.PosDef)
    (b : Fin n → ℝ) :
    Summable (fun z : Fin n → ℤ => Real.exp (-Real.pi * quadForm G (liftZ z + b))) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let x : V n := fun i => b i.succ
    have hb : b = join (b 0) x := by
      funext i
      cases i using Fin.cases <;> simp [x]
    let F (z : Z n) := Real.exp (-π * quadForm (schur G) (liftZ z + x))
    let r (z : Z n) := b 0 + col0 G ⬝ᵥ (liftZ z + x) / G 0 0
    obtain ⟨C, hC⟩ := gauss_bound (show 0 < G 0 0 from h.diag_pos)
    have hs : Summable F := ih (schur_pos h) x
    rw [← (splitZ n).summable_iff]
    have he : (fun p : Z n × ℤ => Real.exp (-π * quadForm G (liftZ (splitZ n p) + b))) =
        fun p => gauss (G 0 0) (p.2 + r p.1) * F p.1 := by
      funext ⟨z, m⟩
      dsimp only [r, F, gauss]
      conv_lhs => rw [hb, split_lift, complete_sq h]
      rw [← Real.exp_add]
      congr 1
      ring
    change Summable (fun p : Z n × ℤ => Real.exp (-π * quadForm G (liftZ (splitZ n p) + b)))
    rw [he]
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le)).mpr
    refine ⟨fun z => ((hC (r z)).1.mul_right (F z)), ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (fun z => ?_) (hs.mul_left C)
    change (∑' y : ℤ, gauss (G 0 0) (y + r z) * F z) ≤ C * F z
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hC (r z)).2 (Real.exp_pos _).le

private noncomputable def wave (x y : ℝ) : ℂ :=
  Complex.exp (-π * (x : ℂ) - 2 * π * Complex.I * (y : ℂ))

private lemma norm_wave (x y : ℝ) : ‖wave x y‖ = Real.exp (-π * x) := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma wave_re (x y : ℝ) : (wave x y).re = Real.exp (-π * x) * Real.cos (2 * π * y) := by
  have h1 : (-π * (x : ℂ) - 2 * π * Complex.I * (y : ℂ)).re = -π * x := by
    simp [Complex.sub_re, Complex.mul_re]
  have h2 : (-π * (x : ℂ) - 2 * π * Complex.I * (y : ℂ)).im = -(2 * π * y) := by
    simp [Complex.sub_im, Complex.mul_im]
  rw [wave, Complex.exp_re, h1, h2, Real.cos_neg]

private lemma wave_zero (x : ℝ) : wave x 0 = (Real.exp (-π * x) : ℂ) := by
  simp [wave, Complex.ofReal_exp]

private lemma wave_add (x y u v : ℝ) :
    wave (x + u) (y + v) = wave x y * wave u v := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

open Complex (I) in
private lemma poisson_one {a : ℝ} (ha : 0 < a) (u s : ℝ) :
    (∑' m : ℤ, wave (a * (m + u / a) ^ 2) (s * m)) =
    (1 / (Real.sqrt a : ℂ)) *
      ∑' m : ℤ, wave (((m : ℝ) + s) ^ 2 / a) (-((m : ℝ) + s) / a * u) := by
  let c := Complex.exp (-π * (u : ℂ) ^ 2 / a)
  let b : ℂ := -u - I * s
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have L (m : ℤ) : wave (a * (m + u / a) ^ 2) (s * m) =
      c * Complex.exp (-π * (a : ℂ) * m ^ 2 + 2 * π * b * m) := by
    unfold wave c b
    rw [← Complex.exp_add]
    push_cast
    congr 1
    field_simp
    ring
  have R (m : ℤ) : wave (((m : ℝ) + s) ^ 2 / a) (-((m : ℝ) + s) / a * u) =
      c * Complex.exp (-π / (a : ℂ) * (m + I * b) ^ 2) := by
    have hb : I * b = (s : ℂ) - I * u := by
      unfold b
      linear_combination -(s : ℂ) * Complex.I_sq
    unfold wave c
    rw [← Complex.exp_add, hb]
    push_cast
    congr 1
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hp : (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    push_cast
    rfl
  simp_rw [L, R, tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) b, hp]
  ring

private noncomputable def primal {n : ℕ} (G : M n) (b : V n) (z : Z n) : ℂ :=
  wave (quadForm G (liftZ z)) (b ⬝ᵥ liftZ z)

private noncomputable def dual {n : ℕ} (G : M n) (b : V n) (z : Z n) : ℂ :=
  wave (quadForm G⁻¹ (liftZ z + b)) 0

private lemma sum_primal {n : ℕ} {G : M n} (h : G.PosDef) (b : V n) :
    Summable (primal G b) := by
  apply Summable.of_norm
  simpa [primal, norm_wave] using summable_quadGaussian h 0

private lemma sum_dual {n : ℕ} {G : M n} (h : G.PosDef) (b : V n) :
    Summable (dual G b) := by
  apply Summable.of_norm
  simpa [dual, norm_wave] using summable_quadGaussian h.inv b

private lemma sum_split {n : ℕ} {f : Z (n + 1) → ℂ} (hf : Summable f) :
    (∑' z, f z) = ∑' z : Z n, ∑' m : ℤ, f (splitZ n (z, m)) := by
  rw [← (splitZ n).tsum_eq f]
  exact ((splitZ n).summable_iff.mpr hf).tsum_prod

private noncomputable def freq {n : ℕ} (G : M (n + 1)) (s : ℝ) (b : V n) (m : ℤ) : V n :=
  b - (((m : ℝ) + s) / G 0 0) • col0 G

private noncomputable def weight (a s : ℝ) (m : ℤ) : ℂ :=
  wave (((m : ℝ) + s) ^ 2 / a) 0

private lemma sum_weight {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Summable (fun m => ‖weight a s m‖) := by
  obtain ⟨_, hc⟩ := gauss_bound (inv_pos.mpr ha)
  refine (hc s).1.congr fun m => ?_
  rw [weight, norm_wave, gauss]
  congr 1
  ring

private lemma partial_poisson {n : ℕ} {G : M (n + 1)} (h : G.PosDef) (s : ℝ) (b : V n) (z : Z n) :
    (∑' m : ℤ, primal G (join s b) (splitZ n (z, m))) =
    (1 / (Real.sqrt (G 0 0) : ℂ)) *
      ∑' m : ℤ, primal (schur G) (freq G s b m) z * weight (G 0 0) s m := by
  let x := liftZ z
  let u := col0 G ⬝ᵥ x
  let c := wave (quadForm (schur G) x) (b ⬝ᵥ x)
  have L (m : ℤ) : primal G (join s b) (splitZ n (z, m)) =
      wave (G 0 0 * (m + u / G 0 0) ^ 2) (s * m) * c := by
    have hz : liftZ (splitZ n (z, m)) = join (m : ℝ) x := by
      simpa [x, show join (0 : ℝ) (0 : V n) = 0 by
        funext i; cases i using Fin.cases <;> simp] using split_lift z m 0 0
    rw [primal, hz, complete_sq h, dot_join, wave_add]
  have R (m : ℤ) : primal (schur G) (freq G s b m) z * weight (G 0 0) s m =
      wave (((m : ℝ) + s) ^ 2 / G 0 0) (-((m : ℝ) + s) / G 0 0 * u) * c := by
    unfold primal freq weight c u x
    rw [← wave_add, ← wave_add, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    congr 1 <;> ring
  simp_rw [L, R, tsum_mul_right]
  rw [poisson_one h.diag_pos]
  ring

private lemma split_dual {n : ℕ} {G : M (n + 1)} (h : G.PosDef) (s : ℝ) (b : V n)
    (z : Z n) (m : ℤ) :
    dual G (join s b) (splitZ n (z, m)) =
      dual (schur G) (freq G s b m) z * weight (G 0 0) s m := by
  unfold dual weight freq
  rw [split_lift, dual_join h, ← wave_add, add_zero, add_comm (_ ^ 2 / _), add_sub_assoc]

private lemma theta_complex {n : ℕ} {G : M n} (h : G.PosDef) (b : V n) :
    (∑' z, primal G b z) = (1 / (Real.sqrt G.det : ℂ)) * ∑' z, dual G b z := by
  induction n with
  | zero =>
    simp [primal, dual, quadForm, dotProduct, wave, Matrix.det_fin_zero]
  | succ n ih =>
    suffices ∀ s : ℝ, ∀ x : V n, (∑' z, primal G (join s x) z) =
        (1 / (Real.sqrt G.det : ℂ)) * ∑' z, dual G (join s x) z by
      have hb : join (b 0) (fun i => b i.succ) = b := by
        funext i; cases i using Fin.cases <;> simp
      simpa only [hb] using this (b 0) (fun i => b i.succ)
    intro s x
    have hs := schur_pos h
    let F (z : Z n) (m : ℤ) := primal (schur G) (freq G s x m) z * weight (G 0 0) s m
    have hf : Summable (fun p : Z n × ℤ => F p.1 p.2) := by
      apply Summable.of_norm
      have hp := (sum_primal hs 0).norm
      have hw := sum_weight (show 0 < G 0 0 from h.diag_pos) s
      refine (hp.mul_of_nonneg hw (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr ?_
      intro p
      simp only [F, norm_mul, primal, norm_wave]
    have hd := (splitZ n).summable_iff.mpr (sum_dual h (join s x))
    rw [sum_split (sum_primal h _), sum_split (sum_dual h _)]
    simp_rw [partial_poisson h, tsum_mul_left]
    rw [show (∑' z, ∑' m, F z m) = ∑' m, ∑' z, F z m from (Summable.tsum_comm (f := F) hf).symm,
      ← Summable.tsum_comm (f := fun z m => dual G (join s x) (splitZ n (z, m))) hd]
    simp_rw [F, split_dual h, tsum_mul_right, ih hs, mul_assoc, tsum_mul_left]
    rw [det_schur h, Real.sqrt_mul h.diag_pos.le, Complex.ofReal_mul]
    ring

/-- **Real Shifted $d$-Dim Poisson Summation for Positive-Definite Matrices (`theta_shifted_posDef`):**
`∑'_{z : Fin d → ℤ} exp(-π Q(G, z + b)) = (1 / √(det G)) * ∑'_{w : Fin d → ℤ} exp(-π Q(G⁻¹, w)) * cos(2π ⟨b, w⟩)`. -/
theorem theta_shifted_posDef {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (b : Fin d → ℝ) :
    (∑' z : Fin d → ℤ, Real.exp (-Real.pi * quadForm G (liftZ z + b))) =
      (1 / Real.sqrt G.det) *
        (∑' w : Fin d → ℤ,
          Real.exp (-Real.pi * quadForm G⁻¹ (liftZ w)) *
            Real.cos (2 * Real.pi * (b ⬝ᵥ liftZ w))) := by
  have hdet_pos : 0 < G.det := hG.det_pos
  have hsqrt_pos : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hdet_pos
  have hinv_inv : (G⁻¹)⁻¹ = G := nonsing_inv_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have hdet_inv : (G⁻¹).det = G.det⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv]
  have hsqrt_inv : Real.sqrt (G⁻¹).det = (Real.sqrt G.det)⁻¹ := by
    rw [hdet_inv, Real.sqrt_inv]
  have ht := theta_complex hG.inv b
  have hdual_eq : (∑' z : Fin d → ℤ, dual G⁻¹ b z) =
      ((∑' z : Fin d → ℤ, Real.exp (-Real.pi * quadForm G (liftZ z + b)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; funext z
    simp [dual, hinv_inv, wave_zero]
  have hre := congrArg Complex.re ht
  rw [hdual_eq] at hre
  have hprimal_re : (∑' w : Fin d → ℤ, primal G⁻¹ b w).re =
      ∑' w : Fin d → ℤ,
        Real.exp (-Real.pi * quadForm G⁻¹ (liftZ w)) *
          Real.cos (2 * Real.pi * (b ⬝ᵥ liftZ w)) := by
    rw [Complex.re_tsum (sum_primal hG.inv b)]
    congr 1; funext w
    exact wave_re (quadForm G⁻¹ (liftZ w)) (b ⬝ᵥ liftZ w)
  rw [hprimal_re, hsqrt_inv] at hre
  have hrhs_re : ((1 / (((Real.sqrt G.det)⁻¹ : ℝ) : ℂ)) *
      ((∑' z : Fin d → ℤ, Real.exp (-Real.pi * quadForm G (liftZ z + b)) : ℝ) : ℂ)).re =
      Real.sqrt G.det * ∑' z : Fin d → ℤ, Real.exp (-Real.pi * quadForm G (liftZ z + b)) := by
    have h1 : (1 / (((Real.sqrt G.det)⁻¹ : ℝ) : ℂ)) = (Real.sqrt G.det : ℂ) := by
      rw [Complex.ofReal_inv, one_div, inv_inv]
    rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs_re] at hre
  have hmul : Real.sqrt G.det *
      (∑' z : Fin d → ℤ, Real.exp (-Real.pi * quadForm G (liftZ z + b))) =
      ∑' w : Fin d → ℤ,
        Real.exp (-Real.pi * quadForm G⁻¹ (liftZ w)) *
          Real.cos (2 * Real.pi * (b ⬝ᵥ liftZ w)) := hre.symm
  rw [one_div, ← hmul, inv_mul_cancel_left₀ hsqrt_pos.ne']

end PoissonEngine

/-! ## Section 3: Lattice Gram Specialization & Shifted Lattice Poisson Summation -/

private noncomputable def gramScale {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (s⁻¹) ^ 2 • (Bᵀ * B)

private lemma gramScale_pos {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) : (gramScale B s).PosDef := by
  have h := PosDef.conjTranspose_mul_self B (mulVec_injective_of_det_ne_zero hdet)
  simpa [gramScale] using h.smul (pow_pos (inv_pos.mpr hs) 2)

private lemma gramScale_quad {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (x : Fin d → ℝ) :
    quadForm (gramScale B s) x = vecSqNorm (B *ᵥ x) / s ^ 2 := by
  rw [quadForm, gramScale, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp only [smul_eq_mul, vecSqNorm, dotProduct, mulVec, sq, div_eq_mul_inv]
  ring

private lemma gramScale_inv {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) : (gramScale B s)⁻¹ = gramScale (B⁻¹)ᵀ (1 / s) := by
  let _ := invertibleOfNonzero (pow_ne_zero 2 (inv_ne_zero hs.ne'))
  have hu : IsUnit (Bᵀ * B).det := by
    rw [det_mul, det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hdet hdet)
  rw [gramScale, gramScale, Matrix.inv_smul _ _ hu, invOf_eq_inv, Matrix.mul_inv_rev,
    transpose_transpose, transpose_nonsing_inv, inv_pow, one_div, inv_inv, inv_inv]

private lemma gramScale_sqrt_det {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {s : ℝ} (hs : 0 < s) :
    Real.sqrt (gramScale B s).det = |B.det| / s ^ d := by
  rw [gramScale, det_smul, Fintype.card_fin, det_mul, det_transpose, ← sq,
    ← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, Real.sqrt_sq_eq_abs,
    abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hs) _), inv_pow, div_eq_mul_inv, mul_comm]

theorem summable_latticeGaussian {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → ℝ) :
    Summable (fun z : Fin d → ℤ => gaussianRho s (B.mulVec (liftZ z) + c)) := by
  let b := B⁻¹ *ᵥ c
  have hBb : B *ᵥ b = c := by
    simp only [b, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  refine (summable_quadGaussian (gramScale_pos hdet hs) b).congr fun z => ?_
  rw [gramScale_quad, mulVec_add, hBb]
  simp only [gaussianRho, mul_div_assoc]

theorem summable_dualGaussian_cos {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → ℝ) :
    Summable (fun w : Fin d → ℤ =>
      gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w)) *
        Real.cos (2 * Real.pi * (c ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ w))))) := by
  have hdet_inv : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hdet
  have hs_dom : Summable (fun w : Fin d → ℤ => gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))) := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hdet_inv (one_div_pos.mpr hs) 0
  refine Summable.of_norm_bounded hs_dom fun w => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianRho_pos _ _)]
  exact mul_le_of_le_one_right (gaussianRho_pos _ _).le (Real.abs_cos_le_one _)

theorem latticeGaussianMass_pos {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → ℝ) : 0 < latticeGaussianMass B s c := by
  have hsum := summable_latticeGaussian B hdet hs c
  have h0 : 0 < gaussianRho s (B.mulVec (liftZ (0 : Fin d → ℤ)) + c) := gaussianRho_pos _ _
  have hle : gaussianRho s (B.mulVec (liftZ (0 : Fin d → ℤ)) + c) ≤ latticeGaussianMass B s c :=
    hsum.le_tsum (0 : Fin d → ℤ) (fun z _ => (gaussianRho_pos _ _).le)
  linarith

/-- **Shifted Lattice Poisson Summation Formula (`theta_shifted_lattice`):**
`ρ_s(B ℤ^d + c) = (s^d / |det B|) * ∑'_{w ∈ ℤ^d} ρ_{1/s}(B⁻ᵀ w) * cos(2π ⟨c, B⁻ᵀ w⟩)`. -/
theorem theta_shifted_lattice {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → ℝ) :
    latticeGaussianMass B s c =
      (s ^ d / |B.det|) *
        (∑' w : Fin d → ℤ,
          gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w)) *
            Real.cos (2 * Real.pi * (c ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ w))))) := by
  let b := B⁻¹ *ᵥ c
  have hBb : B *ᵥ b = c := by
    simp only [b, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have hth := theta_shifted_posDef (gramScale_pos hdet hs) b
  have hlhs : latticeGaussianMass B s c =
      ∑' z : Fin d → ℤ, Real.exp (-Real.pi * quadForm (gramScale B s) (liftZ z + b)) := by
    unfold latticeGaussianMass
    congr 1; funext z
    rw [gramScale_quad, mulVec_add, hBb, gaussianRho, mul_div_assoc]
  rw [hlhs, hth, gramScale_sqrt_det B hs, one_div_div, gramScale_inv hdet hs]
  congr 1; congr 1; funext w
  rw [gramScale_quad]
  have hdot : b ⬝ᵥ liftZ w = c ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ w)) := by
    simp only [b, dotProduct_mulVec, vecMul_transpose]
  rw [hdot, gaussianRho, mul_div_assoc]

/-- Unshifted lattice Poisson summation: `ρ_s(L) = (s^d / |det B|) * ρ_{1/s}(L^*)`. -/
theorem poisson_lattice_unshifted {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    latticeGaussianMass B s 0 =
      (s ^ d / |B.det|) * latticeGaussianMass (B⁻¹)ᵀ (1 / s) 0 := by
  rw [theta_shifted_lattice B hdet hs 0]
  unfold latticeGaussianMass
  congr 1; congr 1; funext w
  simp [Real.cos_zero]

theorem dualGaussianMassNonzero_nonneg {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    0 ≤ dualGaussianMassNonzero B s := by
  refine tsum_nonneg fun w => ?_
  split_ifs
  · exact le_rfl
  · exact (gaussianRho_pos _ _).le

theorem summable_dualGaussianNonzero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    Summable (fun w : Fin d → ℤ =>
      if w = 0 then (0 : ℝ) else gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))) := by
  have hdet_inv : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hdet
  have hsum : Summable (fun w : Fin d → ℤ => gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))) := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hdet_inv (one_div_pos.mpr hs) 0
  refine Summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
    (fun w => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]) hsum

/-- `ρ_{1/s}(L^*) = 1 + ρ_{1/s}(L^* \ {0})`. -/
theorem dual_mass_eq_one_add_nonzero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    latticeGaussianMass (B⁻¹)ᵀ (1 / s) 0 = 1 + dualGaussianMassNonzero B s := by
  have hdet_inv : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hdet
  have hsum : Summable (fun w : Fin d → ℤ => gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))) := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hdet_inv (one_div_pos.mpr hs) 0
  have hnz := summable_dualGaussianNonzero B hdet hs
  have hzero : Summable (fun w : Fin d → ℤ => if w = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun w hw => by simp [Finset.mem_singleton.not.mp hw])
  have hsplit : (fun w : Fin d → ℤ => gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))) =
      fun w => (if w = 0 then (1 : ℝ) else 0) +
        (if w = 0 then 0 else gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))) := by
    funext w
    by_cases hw : w = 0
    · subst hw
      have hlift : liftZ (0 : Fin d → ℤ) = 0 := by funext i; simp [liftZ]
      simp [hlift, gaussianRho_zero]
    · simp [hw]
  unfold latticeGaussianMass dualGaussianMassNonzero
  simp only [add_zero]
  rw [hsplit, hzero.tsum_add hnz, tsum_ite_eq]

theorem poisson_lattice_unshifted_nonzero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    latticeGaussianMass B s 0 = (s ^ d / |B.det|) * (1 + dualGaussianMassNonzero B s) := by
  rw [poisson_lattice_unshifted B hdet hs, dual_mass_eq_one_add_nonzero B hdet hs]

/-! ## Section 4: Shifted Mass Bounds, Smoothing Inequality & Dual Monotonicity -/

/-- Unconditional shift inequality: `ρ_s(L + c) ≤ ρ_s(L)`. -/
theorem latticeGaussianMass_shift_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (c : Fin d → ℝ) :
    latticeGaussianMass B s c ≤ latticeGaussianMass B s 0 := by
  rw [theta_shifted_lattice B hdet hs c, poisson_lattice_unshifted B hdet hs]
  have hfac : 0 ≤ s ^ d / |B.det| := div_nonneg (pow_pos hs d).le (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hfac
  have hdet_inv : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hdet
  have hsum_rhs : Summable (fun w : Fin d → ℤ => gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))) := by
    simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hdet_inv (one_div_pos.mpr hs) 0
  have hsum_lhs := summable_dualGaussian_cos B hdet hs c
  unfold latticeGaussianMass
  simp only [add_zero]
  exact hsum_lhs.tsum_le_tsum (fun w => mul_le_of_le_one_right (gaussianRho_pos _ _).le (Real.cos_le_one _)) hsum_rhs

/-- Two-sided Poisson smoothing bounds for any shift `c` and any `ε ≥ ρ_{1/s}(L^* \ {0})`. -/
theorem latticeGaussianMass_shift_bounds {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s ε : ℝ} (hs : 0 < s) (hε : dualGaussianMassNonzero B s ≤ ε) (c : Fin d → ℝ) :
    (s ^ d / |B.det|) * (1 - ε) ≤ latticeGaussianMass B s c ∧
      latticeGaussianMass B s c ≤ (s ^ d / |B.det|) * (1 + ε) := by
  have hfac : 0 ≤ s ^ d / |B.det| := div_nonneg (pow_pos hs d).le (abs_nonneg _)
  have hsum_cos := summable_dualGaussian_cos B hdet hs c
  have hnz := summable_dualGaussianNonzero B hdet hs
  have hzero : Summable (fun w : Fin d → ℤ => if w = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun w hw => by simp [Finset.mem_singleton.not.mp hw])
  constructor
  · rw [theta_shifted_lattice B hdet hs c]
    apply mul_le_mul_of_nonneg_left _ hfac
    have hlow : 1 - dualGaussianMassNonzero B s ≤
        ∑' w : Fin d → ℤ,
          gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w)) *
            Real.cos (2 * Real.pi * (c ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ w)))) := by
      have hsub : (1 : ℝ) - dualGaussianMassNonzero B s =
          ∑' w : Fin d → ℤ, ((if w = 0 then (1 : ℝ) else 0) -
            (if w = 0 then 0 else gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w)))) := by
        rw [hzero.tsum_sub hnz, tsum_ite_eq]; rfl
      rw [hsub]
      refine (hzero.sub hnz).tsum_le_tsum (fun w => ?_) hsum_cos
      by_cases hw : w = 0
      · subst hw
        have hlift : liftZ (0 : Fin d → ℤ) = 0 := by funext i; simp [liftZ]
        simp [hlift, gaussianRho_zero, Real.cos_zero]
      · simp only [hw, ↓reduceIte, zero_sub]
        have hneg := Real.neg_one_le_cos (2 * Real.pi * (c ⬝ᵥ ((B⁻¹)ᵀ.mulVec (liftZ w))))
        nlinarith [gaussianRho_pos (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))]
    linarith
  · calc latticeGaussianMass B s c
        ≤ latticeGaussianMass B s 0 := latticeGaussianMass_shift_le B hdet hs c
      _ = (s ^ d / |B.det|) * (1 + dualGaussianMassNonzero B s) :=
          poisson_lattice_unshifted_nonzero B hdet hs
      _ ≤ (s ^ d / |B.det|) * (1 + ε) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac

/-- **Standard Smoothing Ratio Inequality:**
For any `ε ≥ ρ_{1/s}(L^* \ {0})` with `ε < 1`,
`(1 - ε)/(1 + ε) ≤ ρ_s(L + c) / ρ_s(L) ≤ (1 + ε)/(1 - ε)` (in fact `≤ 1`). -/
theorem smoothing_ratio_bounds {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s ε : ℝ} (hs : 0 < s) (hε : dualGaussianMassNonzero B s ≤ ε) (hε_lt : ε < 1)
    (c : Fin d → ℝ) :
    (1 - ε) / (1 + ε) ≤ latticeGaussianMass B s c / latticeGaussianMass B s 0 ∧
      latticeGaussianMass B s c / latticeGaussianMass B s 0 ≤ (1 + ε) / (1 - ε) := by
  have hε_nn : 0 ≤ ε := le_trans (dualGaussianMassNonzero_nonneg B s) hε
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  have hfac_pos : 0 < s ^ d / |B.det| := div_pos (pow_pos hs d) (abs_pos.mpr hdet)
  have h0_pos : 0 < latticeGaussianMass B s 0 := latticeGaussianMass_pos B hdet hs 0
  obtain ⟨hlo, _⟩ := latticeGaussianMass_shift_bounds B hdet hs hε c
  have h0_le : latticeGaussianMass B s 0 ≤ (s ^ d / |B.det|) * (1 + ε) := by
    rw [poisson_lattice_unshifted_nonzero B hdet hs]
    exact mul_le_mul_of_nonneg_left (by linarith) hfac_pos.le
  constructor
  · rw [div_le_div_iff₀ h1p_pos h0_pos]
    calc (1 - ε) * latticeGaussianMass B s 0
        ≤ (1 - ε) * ((s ^ d / |B.det|) * (1 + ε)) := mul_le_mul_of_nonneg_left h0_le h1m_pos.le
      _ = ((s ^ d / |B.det|) * (1 - ε)) * (1 + ε) := by ring
      _ ≤ latticeGaussianMass B s c * (1 + ε) := mul_le_mul_of_nonneg_right hlo h1p_pos.le
  · have hle1 : latticeGaussianMass B s c / latticeGaussianMass B s 0 ≤ 1 :=
      (div_le_one h0_pos).mpr (latticeGaussianMass_shift_le B hdet hs c)
    have h1le : (1 : ℝ) ≤ (1 + ε) / (1 - ε) := (one_le_div h1m_pos).mpr (by linarith)
    linarith

/-- Two-shift smoothing ratio: for ANY `c₁, c₂`, `ρ_s(L + c₁) / ρ_s(L + c₂) ∈ [(1-ε)/(1+ε), (1+ε)/(1-ε)]`. -/
theorem smoothing_two_shifts_ratio {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s ε : ℝ} (hs : 0 < s) (hε : dualGaussianMassNonzero B s ≤ ε) (hε_lt : ε < 1)
    (c₁ c₂ : Fin d → ℝ) :
    (1 - ε) / (1 + ε) ≤ latticeGaussianMass B s c₁ / latticeGaussianMass B s c₂ ∧
      latticeGaussianMass B s c₁ / latticeGaussianMass B s c₂ ≤ (1 + ε) / (1 - ε) := by
  have hε_nn : 0 ≤ ε := le_trans (dualGaussianMassNonzero_nonneg B s) hε
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  have hfac_pos : 0 < s ^ d / |B.det| := div_pos (pow_pos hs d) (abs_pos.mpr hdet)
  have hc2_pos : 0 < latticeGaussianMass B s c₂ := latticeGaussianMass_pos B hdet hs c₂
  obtain ⟨hlo1, hhi1⟩ := latticeGaussianMass_shift_bounds B hdet hs hε c₁
  obtain ⟨hlo2, hhi2⟩ := latticeGaussianMass_shift_bounds B hdet hs hε c₂
  constructor
  · rw [div_le_div_iff₀ h1p_pos hc2_pos]
    calc (1 - ε) * latticeGaussianMass B s c₂
        ≤ (1 - ε) * ((s ^ d / |B.det|) * (1 + ε)) := mul_le_mul_of_nonneg_left hhi2 h1m_pos.le
      _ = ((s ^ d / |B.det|) * (1 - ε)) * (1 + ε) := by ring
      _ ≤ latticeGaussianMass B s c₁ * (1 + ε) := mul_le_mul_of_nonneg_right hlo1 h1p_pos.le
  · rw [div_le_div_iff₀ hc2_pos h1m_pos]
    calc latticeGaussianMass B s c₁ * (1 - ε)
        ≤ ((s ^ d / |B.det|) * (1 + ε)) * (1 - ε) := mul_le_mul_of_nonneg_right hhi1 h1m_pos.le
      _ = (1 + ε) * ((s ^ d / |B.det|) * (1 - ε)) := by ring
      _ ≤ (1 + ε) * latticeGaussianMass B s c₂ := mul_le_mul_of_nonneg_left hlo2 h1p_pos.le

/-- **Deterministic Dual Monotonicity (`B7` helper):**
`ρ_{1/(√2 s)}(L^* \ {0}) ≤ (ρ_{1/s}(L^* \ {0}))^2`. -/
theorem dualGaussianMassNonzero_sqrt2_le_sq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hdet : B.det ≠ 0) {s : ℝ} (hs : 0 < s) :
    dualGaussianMassNonzero B (Real.sqrt 2 * s) ≤ (dualGaussianMassNonzero B s) ^ 2 := by
  let f : (Fin d → ℤ) → ℝ := fun w =>
    if w = 0 then 0 else gaussianRho (1 / s) ((B⁻¹)ᵀ.mulVec (liftZ w))
  have hf_nn : ∀ w, 0 ≤ f w := fun w => by
    dsimp only [f]; split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]
  have hf_sum : Summable f := summable_dualGaussianNonzero B hdet hs
  have hsq_eq : (fun w : Fin d → ℤ =>
      if w = 0 then (0 : ℝ) else gaussianRho (1 / (Real.sqrt 2 * s)) ((B⁻¹)ᵀ.mulVec (liftZ w))) =
      fun w => (f w) ^ 2 := by
    funext w
    dsimp only [f]
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte, gaussianRho]
      rw [sq (Real.exp _), ← Real.exp_add]
      congr 1
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hs.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [h2]; ring
  have hle_pt : ∀ w, (f w) ^ 2 ≤ f w * (∑' u, f u) := fun w => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hf_sum.le_tsum w fun u _ => hf_nn u) (hf_nn w)
  have hsum_sq : Summable (fun w => (f w) ^ 2) := by
    rw [← hsq_eq]
    exact summable_dualGaussianNonzero B hdet (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hs)
  unfold dualGaussianMassNonzero
  rw [hsq_eq]
  calc ∑' w, (f w) ^ 2
      ≤ ∑' w, f w * (∑' u, f u) := hsum_sq.tsum_le_tsum hle_pt (hf_sum.mul_right _)
    _ = (∑' w, f w) ^ 2 := by rw [tsum_mul_right, sq]

/-! ## Section 5: 1D Shifted Gaussian Smoothing Bound (for `Klein1D` & `KleinND`) -/

/-- Exact 1D shifted Gaussian summability. -/
theorem summable_gaussianRho1D {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    Summable (fun k : ℤ => gaussianRho1D σ ((k : ℝ) + c)) := by
  have h := summable_latticeGaussian (1 : Matrix (Fin 1) (Fin 1) ℝ) (by simp) hσ (fun _ => c)
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  refine (e.summable_iff.mpr h).congr fun k => ?_
  simp [e, gaussianRho, gaussianRho1D, vecSqNorm, liftZ]

/-- Exact 1D shifted Gaussian smoothing inequality:
for `σ > 0` and any `c : ℝ`, with `δ = 2 exp(-π σ²) / (1 - exp(-π σ²))`,
`σ * (1 - δ) ≤ ∑'_{k : ℤ} exp(-π (k + c)² / σ²) ≤ σ * (1 + δ)`. -/
theorem smoothing_1D_bounds {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    let δ := 2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2))
    σ * (1 - δ) ≤ (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) + c)) ∧
      (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) + c)) ≤ σ * (1 + δ) := by
  intro δ
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hdet : B.det ≠ 0 := by simp [B]
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have hmass_eq : latticeGaussianMass B σ (fun _ => c) =
      ∑' k : ℤ, gaussianRho1D σ ((k : ℝ) + c) := by
    unfold latticeGaussianMass
    rw [← e.tsum_eq]
    congr 1; funext k
    simp [B, e, gaussianRho, gaussianRho1D, vecSqNorm, liftZ]
  have hdual_le : dualGaussianMassNonzero B σ ≤ δ := by
    let r := Real.exp (-Real.pi * σ ^ 2)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, sq_pos_of_pos hσ])
    have hgeom : Summable (fun m : ℕ => r ^ (m + 1)) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).comp_injective Nat.succ_injective
    have hgeom_sum : (∑' m : ℕ, r ^ (m + 1)) = r / (1 - r) := by
      have h1 : (fun m : ℕ => r ^ (m + 1)) = fun m => r * r ^ m := by funext m; rw [pow_succ']
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, div_eq_mul_inv]
    have hrew : dualGaussianMassNonzero B σ =
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 * σ ^ 2) := by
      unfold dualGaussianMassNonzero
      rw [← e.tsum_eq]
      congr 1; funext k
      have hk0 : (e k = 0) ↔ k = 0 := by
        constructor
        · intro h; simpa [e] using congrFun h 0
        · intro h; subst h; funext i; simp [e]
      by_cases hk : k = 0
      · subst hk
        have he0 : e 0 = 0 := hk0.mpr rfl
        simp only [he0, ↓reduceIte]
      · have hek : e k ≠ 0 := mt hk0.mp hk
        have heval : e k 0 = k := rfl
        simp only [hek, hk, ↓reduceIte, B, inv_one, transpose_one, one_mulVec,
          gaussianRho, vecSqNorm, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          liftZ, heval]
        congr 1
        field_simp [hσ.ne']
    rw [hrew]
    have hterm_le : ∀ m : ℕ,
        Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2) ≤ r ^ (m + 1) := by
      intro m
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hsq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hc : 0 ≤ Real.pi * σ ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg σ)
      have hmul := mul_le_mul_of_nonneg_right hsq hc
      linarith
    have hpos_sum : Summable (fun m : ℕ => Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2)) :=
      Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hterm_le hgeom
    have hnat_sum : Summable (fun n : ℕ =>
        if (n : ℤ) = 0 then (0 : ℝ) else Real.exp (-Real.pi * ((n : ℤ) : ℝ) ^ 2 * σ ^ 2)) := by
      rw [← summable_nat_add_iff 1]
      refine hpos_sum.congr fun m => ?_
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Int.cast_natCast]
    have hneg_sum : Summable (fun m : ℕ =>
        if (-((m : ℤ) + 1)) = 0 then (0 : ℝ)
        else Real.exp (-Real.pi * ((-((m : ℤ) + 1) : ℤ) : ℝ) ^ 2 * σ ^ 2)) := by
      refine hpos_sum.congr fun m => ?_
      have hne : (-((m : ℤ) + 1)) ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        neg_sq, Nat.cast_add, Nat.cast_one]
    have hsplit_int :
        (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 * σ ^ 2)) =
        2 * ∑' m : ℕ, Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2) := by
      rw [tsum_of_nat_of_neg_add_one hnat_sum hneg_sum]
      have hnat : (∑' n : ℕ,
          if (n : ℤ) = 0 then (0 : ℝ) else Real.exp (-Real.pi * ((n : ℤ) : ℝ) ^ 2 * σ ^ 2)) =
          ∑' m : ℕ, Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2) := by
        rw [hnat_sum.tsum_eq_zero_add]
        simp only [Nat.cast_zero, ↓reduceIte, zero_add]
        refine tsum_congr fun m => ?_
        have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Int.cast_natCast]
      have hneg : (∑' m : ℕ,
          if (-((m : ℤ) + 1)) = 0 then (0 : ℝ)
          else Real.exp (-Real.pi * ((-((m : ℤ) + 1) : ℤ) : ℝ) ^ 2 * σ ^ 2)) =
          ∑' m : ℕ, Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2) := by
        congr 1; funext m
        have hne : (-((m : ℤ) + 1)) ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
          neg_sq, Nat.cast_add, Nat.cast_one]
      rw [hnat, hneg]; ring
    rw [hsplit_int]
    have hle_sum : (∑' m : ℕ, Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2)) ≤
        ∑' m : ℕ, r ^ (m + 1) :=
      hpos_sum.tsum_le_tsum hterm_le hgeom
    calc 2 * ∑' m : ℕ, Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * σ ^ 2)
        ≤ 2 * ∑' m : ℕ, r ^ (m + 1) := by linarith
      _ = 2 * (r / (1 - r)) := by rw [hgeom_sum]
      _ = δ := by dsimp only [δ, r]; ring
  have hbounds := latticeGaussianMass_shift_bounds B hdet hσ hdual_le (fun _ => c)
  rw [hmass_eq] at hbounds
  simpa [B] using hbounds

/-! ## Section 6: Banaszczyk's Lemma & Euclidean-Ball Tail (`S9`) -/

/-- **Banaszczyk's Scaling Inequality:**
For any `0 < lam < 1` and any shift `c`,
`ρ_{s / √(1 - lam)}(L + c) ≤ (1 / √(1 - lam))^d * ρ_s(L)`. -/
theorem banaszczyk_scale_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s lam : ℝ} (hs : 0 < s) (hlam0 : 0 < lam) (hlam1 : lam < 1) (c : Fin d → ℝ) :
    latticeGaussianMass B (s / Real.sqrt (1 - lam)) c ≤
      (1 / Real.sqrt (1 - lam)) ^ d * latticeGaussianMass B s 0 := by
  have h1m_pos : 0 < 1 - lam := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - lam) := Real.sqrt_pos.mpr h1m_pos
  have hs'_pos : 0 < s / Real.sqrt (1 - lam) := div_pos hs hsq_pos
  have hdet_inv : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hdet
  have hle_shift := latticeGaussianMass_shift_le B hdet hs'_pos c
  rw [poisson_lattice_unshifted B hdet hs'_pos] at hle_shift
  rw [poisson_lattice_unshifted B hdet hs]
  have hdual_le : latticeGaussianMass (B⁻¹)ᵀ (1 / (s / Real.sqrt (1 - lam))) 0 ≤
      latticeGaussianMass (B⁻¹)ᵀ (1 / s) 0 := by
    have hsum1 := summable_latticeGaussian (B⁻¹)ᵀ hdet_inv (one_div_pos.mpr hs'_pos) 0
    have hsum2 := summable_latticeGaussian (B⁻¹)ᵀ hdet_inv (one_div_pos.mpr hs) 0
    refine hsum1.tsum_le_tsum (fun w => ?_) hsum2
    simp only [add_zero, gaussianRho, Real.exp_le_exp]
    have hsq2 : (Real.sqrt (1 - lam)) ^ 2 = 1 - lam := Real.sq_sqrt h1m_pos.le
    have hinv_le : s ^ 2 ≤ (s / Real.sqrt (1 - lam)) ^ 2 := by
      rw [div_pow, hsq2, le_div_iff₀ h1m_pos]
      nlinarith [sq_pos_of_pos hs]
    have hrew1 : -Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) / (1 / (s / Real.sqrt (1 - lam))) ^ 2 =
        -Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) * (s / Real.sqrt (1 - lam)) ^ 2 := by
      field_simp [hs'_pos.ne']
    have hrew2 : -Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) / (1 / s) ^ 2 =
        -Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) * s ^ 2 := by
      field_simp [hs.ne']
    rw [hrew1, hrew2]
    have hv : 0 ≤ Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) :=
      mul_nonneg Real.pi_pos.le (vecSqNorm_nonneg _)
    nlinarith
  have hfac_eq : (s / Real.sqrt (1 - lam)) ^ d / |B.det| =
      (1 / Real.sqrt (1 - lam)) ^ d * (s ^ d / |B.det|) := by
    rw [div_pow, one_div, inv_pow]; ring
  calc latticeGaussianMass B (s / Real.sqrt (1 - lam)) c
      ≤ ((s / Real.sqrt (1 - lam)) ^ d / |B.det|) *
          latticeGaussianMass (B⁻¹)ᵀ (1 / (s / Real.sqrt (1 - lam))) 0 := hle_shift
    _ ≤ ((s / Real.sqrt (1 - lam)) ^ d / |B.det|) *
          latticeGaussianMass (B⁻¹)ᵀ (1 / s) 0 :=
        mul_le_mul_of_nonneg_left hdual_le (div_nonneg (pow_pos hs'_pos d).le (abs_nonneg _))
    _ = (1 / Real.sqrt (1 - lam)) ^ d *
          ((s ^ d / |B.det|) * latticeGaussianMass (B⁻¹)ᵀ (1 / s) 0) := by
        rw [hfac_eq, mul_assoc]

/-- **General Banaszczyk Euclidean-Ball Tail Bound:**
For any `c_B > 0` with `1 < 2π c_B²`, any full-rank `B`, `s > 0`, and any shift `c`:
```
  (∑'_{z : ‖B z + c‖ > c_B √d s} ρ_s(B z + c)) / ρ_s(L)
    ≤ (2π e c_B² exp(-2π c_B²))^(d / 2).
``` -/
theorem banaszczyk_ball_tail_general {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s c_B : ℝ} (hs : 0 < s) (hcB : 0 < c_B) (hu : 1 < 2 * Real.pi * c_B ^ 2)
    (c : Fin d → ℝ) :
    (∑' z : Fin d → ℤ,
      if (c_B * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z) + c)
      then gaussianRho s (B.mulVec (liftZ z) + c) else 0) /
        latticeGaussianMass B s 0 ≤
      (banaszczykBase c_B) ^ ((d : ℝ) / 2) := by
  let u : ℝ := 2 * Real.pi * c_B ^ 2
  have hu_pos : 0 < u := by linarith
  let lam : ℝ := 1 - 1 / u
  have hlam0 : 0 < lam := by
    dsimp only [lam]
    have : 1 / u < 1 := (div_lt_one hu_pos).mpr hu
    linarith
  have hlam1 : lam < 1 := by
    dsimp only [lam]
    have : 0 < 1 / u := one_div_pos.mpr hu_pos
    linarith
  have h1m : 1 - lam = 1 / u := by dsimp only [lam]; ring
  have hsq_pos : 0 < Real.sqrt (1 - lam) := Real.sqrt_pos.mpr (by linarith)
  have hs'_pos : 0 < s / Real.sqrt (1 - lam) := div_pos hs hsq_pos
  have hsum_all := summable_latticeGaussian B hdet hs c
  have hsum_scaled := summable_latticeGaussian B hdet hs'_pos c
  have hsum_tail : Summable (fun z : Fin d → ℤ =>
      if (c_B * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z) + c)
      then gaussianRho s (B.mulVec (liftZ z) + c) else 0) :=
    Summable.of_nonneg_of_le
      (fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun z => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le]) hsum_all
  let E_fac : ℝ := Real.exp (-lam * Real.pi * c_B ^ 2 * (d : ℝ))
  have hE_pos : 0 < E_fac := Real.exp_pos _
  have hpt : ∀ z : Fin d → ℤ,
      (if (c_B * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z) + c)
       then gaussianRho s (B.mulVec (liftZ z) + c) else 0) ≤
        E_fac * gaussianRho (s / Real.sqrt (1 - lam)) (B.mulVec (liftZ z) + c) := by
    intro z
    by_cases hz : (c_B * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z) + c)
    · simp only [hz, ↓reduceIte, E_fac, gaussianRho, ← Real.exp_add, Real.exp_le_exp]
      have hsq_1m : (Real.sqrt (1 - lam)) ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
      have hsq_d : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      have hrad : c_B ^ 2 * (d : ℝ) * s ^ 2 < vecSqNorm (B.mulVec (liftZ z) + c) := by
        calc c_B ^ 2 * (d : ℝ) * s ^ 2
            = (c_B * Real.sqrt d * s) ^ 2 := by rw [mul_pow, mul_pow, hsq_d]
          _ < vecSqNorm (B.mulVec (liftZ z) + c) := hz
      have hdiv_rad : c_B ^ 2 * (d : ℝ) ≤ vecSqNorm (B.mulVec (liftZ z) + c) / s ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hs)]
        exact hrad.le
      have hrew : -Real.pi * vecSqNorm (B.mulVec (liftZ z) + c) / (s / Real.sqrt (1 - lam)) ^ 2 =
          -(1 - lam) * (Real.pi * vecSqNorm (B.mulVec (liftZ z) + c) / s ^ 2) := by
        rw [div_pow, hsq_1m]
        field_simp [hs.ne', (show 1 - lam ≠ 0 by linarith)]
      rw [hrew]
      have hrew_lhs : -Real.pi * vecSqNorm (B.mulVec (liftZ z) + c) / s ^ 2 =
          -(Real.pi * vecSqNorm (B.mulVec (liftZ z) + c) / s ^ 2) := by ring
      rw [hrew_lhs]
      have hmul_le : lam * Real.pi * (c_B ^ 2 * (d : ℝ)) ≤
          lam * (Real.pi * vecSqNorm (B.mulVec (liftZ z) + c) / s ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hdiv_rad (mul_pos hlam0 Real.pi_pos).le
        have hreq : lam * Real.pi * (vecSqNorm (B.mulVec (liftZ z) + c) / s ^ 2) =
            lam * (Real.pi * vecSqNorm (B.mulVec (liftZ z) + c) / s ^ 2) := by ring
        linarith
      linarith
    · simp only [hz, ↓reduceIte]
      exact mul_nonneg hE_pos.le (gaussianRho_pos _ _).le
  have htsum_le :
      (∑' z : Fin d → ℤ,
        if (c_B * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z) + c)
        then gaussianRho s (B.mulVec (liftZ z) + c) else 0) ≤
      E_fac * latticeGaussianMass B (s / Real.sqrt (1 - lam)) c := by
    calc _ ≤ ∑' z, E_fac * gaussianRho (s / Real.sqrt (1 - lam)) (B.mulVec (liftZ z) + c) :=
          hsum_tail.tsum_le_tsum hpt (hsum_scaled.mul_left E_fac)
      _ = E_fac * latticeGaussianMass B (s / Real.sqrt (1 - lam)) c := by
          rw [tsum_mul_left]; rfl
  have hscale := banaszczyk_scale_le B hdet hs hlam0 hlam1 c
  have h0_pos : 0 < latticeGaussianMass B s 0 := latticeGaussianMass_pos B hdet hs 0
  have hbase_pos : 0 < banaszczykBase c_B := by
    unfold banaszczykBase
    positivity
  have hconst_eq : E_fac * (1 / Real.sqrt (1 - lam)) ^ d = (banaszczykBase c_B) ^ ((d : ℝ) / 2) := by
    have hE_direct : E_fac = (Real.exp ((1 - u) / 2)) ^ d := by
      rw [← Real.exp_nat_mul]
      dsimp only [E_fac, lam, u]
      congr 1
      field_simp [hu_pos.ne']
      ring
    have hsqrt_u' : 1 / Real.sqrt (1 - lam) = Real.sqrt u := by
      rw [h1m, one_div, one_div, Real.sqrt_inv, inv_inv]
    have hbase_eq : banaszczykBase c_B = u * Real.exp (1 - u) := by
      unfold banaszczykBase
      dsimp only [u]
      rw [sub_eq_add_neg, Real.exp_add]
      have hneg : -(2 * Real.pi * c_B ^ 2) = -2 * Real.pi * c_B ^ 2 := by ring
      rw [hneg]; ring
    have hsqrt_base : Real.sqrt (banaszczykBase c_B) = Real.exp ((1 - u) / 2) * Real.sqrt u := by
      rw [hbase_eq, Real.sqrt_mul hu_pos.le, mul_comm]
      congr 1
      have h1 : Real.exp (1 - u) = (Real.exp ((1 - u) / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [h1, Real.sqrt_sq (Real.exp_pos _).le]
    have hrpow_eq : (banaszczykBase c_B) ^ ((d : ℝ) / 2) = (Real.sqrt (banaszczykBase c_B)) ^ d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      congr 1; ring
    rw [hrpow_eq, hsqrt_base, mul_pow, hE_direct, hsqrt_u']
  rw [div_le_iff₀ h0_pos]
  calc (∑' z : Fin d → ℤ,
          if (c_B * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z) + c)
          then gaussianRho s (B.mulVec (liftZ z) + c) else 0)
      ≤ E_fac * latticeGaussianMass B (s / Real.sqrt (1 - lam)) c := htsum_le
    _ ≤ E_fac * ((1 / Real.sqrt (1 - lam)) ^ d * latticeGaussianMass B s 0) :=
        mul_le_mul_of_nonneg_left hscale hE_pos.le
    _ = (E_fac * (1 / Real.sqrt (1 - lam)) ^ d) * latticeGaussianMass B s 0 := by ring
    _ = (banaszczykBase c_B) ^ ((d : ℝ) / 2) * latticeGaussianMass B s 0 := by rw [hconst_eq]

/-- **Frozen `S9` Banaszczyk Euclidean-Ball Tail (`c_B = 19/20`):**
```
  Pr_{X ~ D_{L, s}}[‖X‖ > (19/20) √d s]
    ≤ (2π e (19/20)² exp(-2π (19/20)²))^(d / 2).
``` -/
theorem banaszczyk_ball_tail {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (∑' z : Fin d → ℤ,
      if ((19 / 20 : ℝ) * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z))
      then latticeGaussianPMF B s 0 z else 0) ≤
      (2 * Real.pi * Real.exp 1 * (19 / 20 : ℝ) ^ 2 *
        Real.exp (-2 * Real.pi * (19 / 20 : ℝ) ^ 2)) ^ ((d : ℝ) / 2) := by
  have hu : (1 : ℝ) < 2 * Real.pi * (19 / 20 : ℝ) ^ 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hgen := banaszczyk_ball_tail_general B hdet hs (by norm_num : (0 : ℝ) < 19 / 20) hu 0
  have hrew : (∑' z : Fin d → ℤ,
      if ((19 / 20 : ℝ) * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z))
      then latticeGaussianPMF B s 0 z else 0) =
      (∑' z : Fin d → ℤ,
        if ((19 / 20 : ℝ) * Real.sqrt d * s) ^ 2 < vecSqNorm (B.mulVec (liftZ z) + 0)
        then gaussianRho s (B.mulVec (liftZ z) + 0) else 0) /
          latticeGaussianMass B s 0 := by
    rw [← tsum_div_const]
    congr 1; funext z
    simp only [add_zero, latticeGaussianPMF]
    split_ifs <;> simp
  rw [hrew]
  exact hgen

/-- **Banaszczyk Second-Moment Bound (`S7` / `tail_combined` helper):**
`E_{X ~ D_{L, s}}[‖X‖²] ≤ (d / (2π)) * s²`. -/
theorem banaszczyk_second_moment {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (∑' z : Fin d → ℤ, vecSqNorm (B.mulVec (liftZ z)) * latticeGaussianPMF B s 0 z) ≤
      (d : ℝ) / (2 * Real.pi) * s ^ 2 := by
  have h0_pos : 0 < latticeGaussianMass B s 0 := latticeGaussianMass_pos B hdet hs 0
  -- For every lam ∈ (0, 1), lam * (π ‖x‖² / s²) * ρ_s(x) ≤ ρ_{s/√(1-lam)}(x) - ρ_s(x)
  have hbound_lam : ∀ lam : ℝ, 0 < lam → lam < 1 →
      (∑' z : Fin d → ℤ, vecSqNorm (B.mulVec (liftZ z)) * gaussianRho s (B.mulVec (liftZ z))) ≤
        (s ^ 2 / Real.pi) * (((1 / Real.sqrt (1 - lam)) ^ d - 1) / lam) *
          latticeGaussianMass B s 0 := by
    intro lam hlam0 hlam1
    have h1m_pos : 0 < 1 - lam := by linarith
    have hsq_pos : 0 < Real.sqrt (1 - lam) := Real.sqrt_pos.mpr h1m_pos
    have hs'_pos : 0 < s / Real.sqrt (1 - lam) := div_pos hs hsq_pos
    have hsum0 := summable_latticeGaussian B hdet hs 0
    have hsum1 := summable_latticeGaussian B hdet hs'_pos 0
    have hpt : ∀ z : Fin d → ℤ,
        lam * (Real.pi / s ^ 2) * (vecSqNorm (B.mulVec (liftZ z)) * gaussianRho s (B.mulVec (liftZ z))) ≤
          gaussianRho (s / Real.sqrt (1 - lam)) (B.mulVec (liftZ z)) -
            gaussianRho s (B.mulVec (liftZ z)) := by
      intro z
      set t : ℝ := Real.pi * vecSqNorm (B.mulVec (liftZ z)) / s ^ 2
      have hsq2 : (Real.sqrt (1 - lam)) ^ 2 = 1 - lam := Real.sq_sqrt h1m_pos.le
      have hexp_eq : gaussianRho (s / Real.sqrt (1 - lam)) (B.mulVec (liftZ z)) =
          Real.exp (lam * t) * gaussianRho s (B.mulVec (liftZ z)) := by
        simp only [gaussianRho, ← Real.exp_add, t]
        congr 1
        rw [div_pow, hsq2]
        field_simp [hs.ne', h1m_pos.ne']
        ring
      have h1 : lam * t ≤ Real.exp (lam * t) - 1 := by
        linarith [Real.add_one_le_exp (lam * t)]
      rw [hexp_eq]
      have hmul := mul_le_mul_of_nonneg_right h1 (gaussianRho_pos s (B.mulVec (liftZ z))).le
      have hrew : lam * t * gaussianRho s (B.mulVec (liftZ z)) =
          lam * (Real.pi / s ^ 2) *
            (vecSqNorm (B.mulVec (liftZ z)) * gaussianRho s (B.mulVec (liftZ z))) := by
        dsimp only [t]; ring
      linarith
    have hsum_lhs : Summable (fun z : Fin d → ℤ =>
        lam * (Real.pi / s ^ 2) *
          (vecSqNorm (B.mulVec (liftZ z)) * gaussianRho s (B.mulVec (liftZ z)))) := by
      refine Summable.of_nonneg_of_le (fun z => ?_) hpt (by
        simpa only [add_zero] using hsum1.sub hsum0)
      exact mul_nonneg (mul_nonneg hlam0.le (div_nonneg Real.pi_pos.le (sq_nonneg s)))
        (mul_nonneg (vecSqNorm_nonneg _) (gaussianRho_pos _ _).le)
    have htsum_ineq :
        lam * (Real.pi / s ^ 2) *
          (∑' z : Fin d → ℤ, vecSqNorm (B.mulVec (liftZ z)) * gaussianRho s (B.mulVec (liftZ z))) ≤
        latticeGaussianMass B (s / Real.sqrt (1 - lam)) 0 - latticeGaussianMass B s 0 := by
      rw [← tsum_mul_left]
      calc _ ≤ ∑' z, (gaussianRho (s / Real.sqrt (1 - lam)) (B.mulVec (liftZ z)) -
                gaussianRho s (B.mulVec (liftZ z))) :=
            hsum_lhs.tsum_le_tsum hpt (by simpa only [add_zero] using hsum1.sub hsum0)
        _ = latticeGaussianMass B (s / Real.sqrt (1 - lam)) 0 - latticeGaussianMass B s 0 := by
            unfold latticeGaussianMass
            simpa only [add_zero] using hsum1.tsum_sub hsum0
    have hscale := banaszczyk_scale_le B hdet hs hlam0 hlam1 0
    have hcomb : lam * (Real.pi / s ^ 2) *
        (∑' z : Fin d → ℤ, vecSqNorm (B.mulVec (liftZ z)) * gaussianRho s (B.mulVec (liftZ z))) ≤
        ((1 / Real.sqrt (1 - lam)) ^ d - 1) * latticeGaussianMass B s 0 := by linarith
    have hc_pos : 0 < lam * (Real.pi / s ^ 2) :=
      mul_pos hlam0 (div_pos Real.pi_pos (sq_pos_of_pos hs))
    have hdiv := (le_div_iff₀' hc_pos).mpr hcomb
    calc _ ≤ ((1 / Real.sqrt (1 - lam)) ^ d - 1) * latticeGaussianMass B s 0 /
            (lam * (Real.pi / s ^ 2)) := hdiv
      _ = (s ^ 2 / Real.pi) * (((1 / Real.sqrt (1 - lam)) ^ d - 1) / lam) *
            latticeGaussianMass B s 0 := by
          field_simp [hs.ne', Real.pi_pos.ne', hlam0.ne']
  -- Show (∑' z, ‖B z‖² * ρ_s(B z)) ≤ (d / (2π)) * s² * ρ_s(L) by taking lam → 0⁺!
  set S : ℝ := ∑' z : Fin d → ℤ, vecSqNorm (B.mulVec (liftZ z)) * gaussianRho s (B.mulVec (liftZ z))
  have hS_le : S ≤ (d : ℝ) / (2 * Real.pi) * s ^ 2 * latticeGaussianMass B s 0 := by
    by_contra hgt
    push Not at hgt
    have hstep : ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 4 →
        1 / Real.sqrt (1 - lam) ≤ 1 + lam / 2 + lam ^ 2 := by
      intro lam hlam0 hlam4
      have h1m_pos : 0 < 1 - lam := by linarith
      have hsq_pos : 0 < Real.sqrt (1 - lam) := Real.sqrt_pos.mpr h1m_pos
      rw [div_le_iff₀ hsq_pos]
      have hsq_le : (1 : ℝ) ^ 2 ≤ ((1 + lam / 2 + lam ^ 2) * Real.sqrt (1 - lam)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1m_pos.le]
        have hpoly : (1 + lam / 2 + lam ^ 2) ^ 2 * (1 - lam) - 1 =
            lam ^ 2 * (5 / 4 - (5 / 4) * lam - lam ^ 3) := by ring
        have hinner : 0 ≤ 5 / 4 - (5 / 4) * lam - lam ^ 3 := by nlinarith [sq_nonneg lam]
        nlinarith [sq_nonneg lam]
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1 + lam / 2 + lam ^ 2) hsq_pos.le]
    have hpow_inv : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (k : ℝ) * x < 1 →
        (1 + x) ^ k ≤ 1 / (1 - (k : ℝ) * x) := by
      intro k x hx hdx
      have h1m : 0 < 1 - (k : ℝ) * x := by linarith
      rw [le_div_iff₀ h1m]
      clear hdx h1m
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        have hprod : (1 + x) * (1 - ((k : ℝ) + 1) * x) ≤ 1 - (k : ℝ) * x := by
          nlinarith [sq_nonneg x]
        calc (1 + x) ^ k * (1 + x) * (1 - ((k : ℝ) + 1) * x)
            = (1 + x) ^ k * ((1 + x) * (1 - ((k : ℝ) + 1) * x)) := by ring
          _ ≤ (1 + x) ^ k * (1 - (k : ℝ) * x) :=
              mul_le_mul_of_nonneg_left hprod (pow_nonneg (by linarith) k)
          _ ≤ 1 := ih
    -- Pick small lam > 0 so that ((1/(1 - d*(lam/2 + lam^2)) - 1)/lam) - d/2 < eps!
    set gap : ℝ := S - (d : ℝ) / (2 * Real.pi) * s ^ 2 * latticeGaussianMass B s 0
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    set M : ℝ := (s ^ 2 / Real.pi) * latticeGaussianMass B s 0
    have hM_pos : 0 < M := mul_pos (div_pos (sq_pos_of_pos hs) Real.pi_pos) h0_pos
    set eps : ℝ := gap / (2 * M)
    have heps_pos : 0 < eps := div_pos hgap_pos (by linarith)
    set lam : ℝ := min (1 / 4) (min (1 / (4 * ((d : ℝ) + 1))) (eps / (4 * ((d : ℝ) + 1) ^ 2)))
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hlam0 : 0 < lam := by
      dsimp only [lam]
      exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hlam4 : lam ≤ 1 / 4 := min_le_left _ _
    have hlam_d : lam ≤ 1 / (4 * ((d : ℝ) + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hlam_eps : lam ≤ eps / (4 * ((d : ℝ) + 1) ^ 2) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    set x : ℝ := lam / 2 + lam ^ 2
    have hx_nn : 0 ≤ x := by positivity
    have hx_le : x ≤ lam := by dsimp only [x]; nlinarith
    have hdx_le : (d : ℝ) * x ≤ 1 / 4 := by
      have h1 : (d : ℝ) * lam ≤ (d : ℝ) / (4 * ((d : ℝ) + 1)) := by
        calc (d : ℝ) * lam ≤ (d : ℝ) * (1 / (4 * ((d : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hlam_d (Nat.cast_nonneg d)
          _ = (d : ℝ) / (4 * ((d : ℝ) + 1)) := by ring
      have h2 : (d : ℝ) / (4 * ((d : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h3 : (d : ℝ) * x ≤ (d : ℝ) * lam :=
        mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg d)
      linarith
    have hdx_lt : (d : ℝ) * x < 1 := by linarith
    have h1m_dx : 3 / 4 ≤ 1 - (d : ℝ) * x := by linarith
    have hbase_step : (1 / Real.sqrt (1 - lam)) ^ d ≤ 1 / (1 - (d : ℝ) * x) := by
      have h1x : 1 / Real.sqrt (1 - lam) ≤ 1 + x := by
        have := hstep lam hlam0 hlam4
        dsimp only [x]; linarith
      exact le_trans (pow_le_pow_left₀ (by positivity) h1x d) (hpow_inv d x hx_nn hdx_lt)
    have hquot : ((1 / Real.sqrt (1 - lam)) ^ d - 1) / lam ≤ (d : ℝ) / 2 + eps := by
      have hdiff : (1 / Real.sqrt (1 - lam)) ^ d - 1 ≤ (d : ℝ) * x / (1 - (d : ℝ) * x) := by
        have hrew : 1 / (1 - (d : ℝ) * x) - 1 = (d : ℝ) * x / (1 - (d : ℝ) * x) := by
          field_simp [(show 1 - (d : ℝ) * x ≠ 0 by linarith)]
          ring
        linarith
      have h1 : ((1 / Real.sqrt (1 - lam)) ^ d - 1) / lam ≤
          ((d : ℝ) * (1 / 2 + lam)) / (1 - (d : ℝ) * x) := by
        calc ((1 / Real.sqrt (1 - lam)) ^ d - 1) / lam
            ≤ ((d : ℝ) * x / (1 - (d : ℝ) * x)) / lam :=
              div_le_div_of_nonneg_right hdiff hlam0.le
          _ = ((d : ℝ) * (1 / 2 + lam)) / (1 - (d : ℝ) * x) := by
              dsimp only [x]; field_simp [hlam0.ne', (show 1 - (d : ℝ) * x ≠ 0 by linarith)]
      have h2 : ((d : ℝ) * (1 / 2 + lam)) / (1 - (d : ℝ) * x) - (d : ℝ) / 2 ≤ eps := by
        have hrew2 : ((d : ℝ) * (1 / 2 + lam)) / (1 - (d : ℝ) * x) - (d : ℝ) / 2 =
            ((d : ℝ) * lam + (d : ℝ) ^ 2 * x / 2) / (1 - (d : ℝ) * x) := by
          field_simp [(show 1 - (d : ℝ) * x ≠ 0 by linarith)]
          ring
        rw [hrew2]
        have hnum_le : (d : ℝ) * lam + (d : ℝ) ^ 2 * x / 2 ≤ 2 * ((d : ℝ) + 1) ^ 2 * lam := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          have hsqx : (d : ℝ) ^ 2 * x ≤ (d : ℝ) ^ 2 * lam :=
            mul_le_mul_of_nonneg_left hx_le (sq_nonneg _)
          nlinarith
        have hnum_eps : 2 * ((d : ℝ) + 1) ^ 2 * lam ≤ eps / 2 := by
          have h := mul_le_mul_of_nonneg_left hlam_eps (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1) ^ 2)
          have hsimp : 2 * ((d : ℝ) + 1) ^ 2 * (eps / (4 * ((d : ℝ) + 1) ^ 2)) = eps / 2 := by
            field_simp [hd1_pos.ne']; ring
          linarith
        have hden : (1 / 2 : ℝ) ≤ 1 - (d : ℝ) * x := by linarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hS_bound := hbound_lam lam hlam0 (by linarith)
    have hcontr : S ≤ ((d : ℝ) / 2 + eps) * M := by
      have hmul := mul_le_mul_of_nonneg_right hquot hM_pos.le
      calc S ≤ (s ^ 2 / Real.pi) * (((1 / Real.sqrt (1 - lam)) ^ d - 1) / lam) *
              latticeGaussianMass B s 0 := hS_bound
        _ = (((1 / Real.sqrt (1 - lam)) ^ d - 1) / lam) * M := by dsimp only [M]; ring
        _ ≤ ((d : ℝ) / 2 + eps) * M := hmul
    have heq_M : ((d : ℝ) / 2 + eps) * M =
        (d : ℝ) / (2 * Real.pi) * s ^ 2 * latticeGaussianMass B s 0 + gap / 2 := by
      dsimp only [M, eps]
      field_simp [Real.pi_pos.ne', hM_pos.ne']
    linarith
  have hrew_pmf : (∑' z : Fin d → ℤ, vecSqNorm (B.mulVec (liftZ z)) * latticeGaussianPMF B s 0 z) =
      S / latticeGaussianMass B s 0 := by
    rw [← tsum_div_const]
    congr 1; funext z
    simp only [latticeGaussianPMF, add_zero, mul_div_assoc]
  rw [hrew_pmf, div_le_iff₀ h0_pos]
  exact hS_le

end Submission.Math.GaussianPoisson
