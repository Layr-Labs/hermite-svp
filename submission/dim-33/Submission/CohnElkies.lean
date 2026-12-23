import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Pure-Gaussian Cohn–Elkies Linear Programming Bounds for Hermite's Constant

This module formalizes the lattice specialization of the **Cohn–Elkies (2003)** Fourier
linear-programming upper bound on Hermite's constant using **finite rational combinations
of pure Gaussians**:
```
  f(x)     = ∑ j, C_j * exp(-π * q_j² * ‖x‖²)
  f_hat(y) = ∑ j, (C_j / q_j^k) * exp(-π * ‖y‖² / q_j²)
```
with rational scale widths `q_j ∈ ℚ_{>0}` and rational weights `C_j ∈ ℚ`.

### Why Pure Gaussians Avoid Multidimensional Schwartz / Modular-Form Machinery
1. Because `q_j ∈ ℚ_{>0}`, the dual Gaussian multiplier `(q_j²)^(-k/2) = 1 / q_j^k` is an
   **exact rational** for *every* dimension `k` (both even and odd).
2. The lattice theta transformation
   `∑_{z : Fin k → ℤ} exp(-π * q² * ‖B z‖²) = (1 / (q^k * |B.det|)) * ∑_{w : Fin k → ℤ} exp(-π * ‖B⁻ᵀ w‖² / q²)`
   follows directly by induction on `k` from Mathlib's 1D complex-shifted Gaussian Poisson
   summation theorem (`Complex.tsum_exp_neg_quadratic`) via a real frequency character twist
   and the `(1, k)` block Schur complement of the positive-definite Gram matrix `G = q² • (Bᵀ * B)`
   — requiring zero multidimensional Lebesgue integration, zero Schwartz distribution theory,
   and zero Laguerre eigenfunctions.
3. By enforcing a strict rational margin `u0 ^ k * f(0)² < (a / b) ^ (2 * k) * f_hat(0)²`,
   existence of a nonzero lattice vector `v = B * z` with `‖v‖₂ ≤ (a / b) * |det B|^(1/k)`
   follows by a direct scaling contradiction without needing lattice-ball compactness or
   fractional-power certificate arithmetic.

### Future Extension Notes
1. **Laguerre × Gaussian + Sum-of-Squares (Full Cohn–Elkies LP)**:
   Because `tsum_lattice_gaussian_eq_dual` below already holds for arbitrary positive scale
   `t = q² > 0`, future contributors can upgrade from pure-Gaussian combinations to the full
   Cohn–Elkies (2003) **polynomial × Gaussian** basis `f(x) = P(‖x‖²) * exp(-π * ‖x‖²)`
   (Laguerre eigenfunctions) by differentiating `tsum_lattice_gaussian_eq_dual` `m` times with
   respect to `t` at `t = 1` (justified by uniform exponential domination on `t ∈ [1/2, 3/2]`).
   Positivity on `[u0, ∞)` and `[0, ∞)` then reduces to univariate polynomial Sum-of-Squares
   identities `-P(u0 + t) = ∑ a_i s_i(t)² + t * ∑ b_j r_j(t)²`, verifiable in `< 1s` by `ring`
   and `positivity` with no interval arithmetic — reaching the full Cohn–Elkies LP optimum
   (`~1.414214` in `dim-8`, `~1.718` in `dim-16`, `~2.0001` in `dim-24`).
2. **Porting Stronger / Exact Hermite Constant Bounds (Including Existing Formalizations)**:
   Even tighter (and in low dimensions, sharp/exact) upper bounds on Hermite's constant `γ_k`
   — such as exact low-dimensional constants (`γ_3 = 2^(1/3)`, `γ_4 = √2`, `γ_8 = 2`,
   `γ_24 = 4`), Rogers' simplex bound, and Kabatyanskii–Levenshtein / Viazovska-style magic
   functions — can be plugged directly into the same `exists_short_vector` /
   `gammaBarRatHermite` interface. Several of these results already have partial or complete
   Lean formalizations in the literature (e.g., `γ_4 = √2` and the ongoing SpherePacking
   formalizations for `dim-8` / `dim-24`) that could be ported over with zero RV64IM changes.

### Attribution
- Mathematical theorem: Henry Cohn and Noam Elkies, *"New upper bounds on sphere packings I"*,
  Annals of Mathematics **157** (2003), 689–714 (Theorem 3.1 specialized to full-rank lattices
  with finite pure-Gaussian test functions), together with the classical multivariate Jacobi
  theta / lattice Gaussian Poisson summation formula.
- 1D Gaussian Poisson summation engine: David Loeffler (`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`).
- Downstream RV64IM SVP integration target: designed as a zero-assembly drop-in upgrade for
  `grittygrease`'s verified Bareiss-LLL + Fincke–Pohst submissions (`4e052455` on `dim-8`,
  `847d0499` on `dim-16`) and `hashsmasher420`'s Primal BKZ block-SVP constant tables.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HermiteSVP.CohnElkies

open scoped BigOperators
open Real Matrix

/-- Squared Euclidean norm of a real vector `Fin k → ℝ`. -/
def vecSqNorm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (v i) ^ 2

theorem vecSqNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ vecSqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem vecSqNorm_smul {k : ℕ} (s : ℝ) (v : Fin k → ℝ) :
    vecSqNorm (s • v) = s ^ 2 * vecSqNorm v := by
  simp only [vecSqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- Primal pure-Gaussian combination `f(u) = ∑ (q, C) ∈ terms, C * exp(-π * q² * u)`,
evaluated as a function of squared length `u = ‖x‖²`. -/
noncomputable def evalPrimal (terms : List (ℚ × ℚ)) (u : ℝ) : ℝ :=
  (terms.map fun p => (p.2 : ℝ) * Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * u)).sum

/-- Dual pure-Gaussian combination `f_hat(v) = ∑ (q, C) ∈ terms, (C / q^k) * exp(-π * v / q²)`,
evaluated as a function of dual squared length `v = ‖y‖²`. -/
noncomputable def evalDual (k : ℕ) (terms : List (ℚ × ℚ)) (v : ℝ) : ℝ :=
  (terms.map fun p =>
    ((p.2 / p.1 ^ k : ℚ) : ℝ) * Real.exp (-Real.pi * v / (p.1 : ℝ) ^ 2)).sum

/-- Rational value `f(0) = ∑ (q, C) ∈ terms, C`. -/
def primalAtZero (terms : List (ℚ × ℚ)) : ℚ :=
  (terms.map Prod.snd).sum

/-- Rational value `f_hat(0) = ∑ (q, C) ∈ terms, C / q^k`. -/
def dualAtZero (k : ℕ) (terms : List (ℚ × ℚ)) : ℚ :=
  (terms.map fun p => p.2 / p.1 ^ k).sum

private theorem map_sum_rat_cast {α : Type} (f : α → ℚ) (l : List α) :
    (l.map fun x => (f x : ℝ)).sum = ((l.map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      rfl

theorem evalPrimal_zero (terms : List (ℚ × ℚ)) :
    evalPrimal terms 0 = (primalAtZero terms : ℝ) := by
  unfold evalPrimal primalAtZero
  convert map_sum_rat_cast Prod.snd terms using 1; simp [Real.exp_zero]

theorem evalDual_zero (k : ℕ) (terms : List (ℚ × ℚ)) :
    evalDual k terms 0 = (dualAtZero k terms : ℝ) := by
  unfold evalDual dualAtZero
  convert map_sum_rat_cast (fun p => p.2 / p.1 ^ k) terms using 1; simp [Real.exp_zero]

/-! ## $k$-Dimensional Lattice Gaussian Poisson Summation (Theta Transformation) -/

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Z (n : ℕ) := Fin n → ℤ
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private def Q (G : M n) (x : V n) := x ⬝ᵥ (G *ᵥ x)
private def liftZ (z : Z n) : V n := fun i => z i
private def join {α : Type} (t : α) (x : Fin n → α) : Fin (n+1) → α := Fin.cons t x

@[simp] private lemma join_zero {α : Type} (t : α) (x : Fin n → α) :
    join t x 0 = t := rfl
@[simp] private lemma join_succ {α : Type} (t : α) (x : Fin n → α) (i : Fin n) :
    join t x i.succ = x i := by simp [join]

private lemma dot_join (s t : ℝ) (x y : V n) :
    join s x ⬝ᵥ join t y = s*t + x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succ]

private def col0 (G : M (n+1)) : V n := fun i => G i.succ 0
private def minorG (G : M (n+1)) : M n := G.submatrix Fin.succ Fin.succ
private def schur (G : M (n+1)) : M n :=
  of fun i j => minorG G i j - col0 G i / G 0 0 * col0 G j

private lemma symmG {G : M n} (h : G.PosDef) (i j : Fin n) : G i j = G j i := by
  simpa using h.1.apply j i

private lemma mat_join {G : M (n+1)} (h : G.PosDef) (t : ℝ) (x : V n) :
    G *ᵥ join t x = join (G 0 0*t + col0 G ⬝ᵥ x) (t • col0 G + minorG G *ᵥ x) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, col0, symmG h 0]
  | succ i =>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, col0, minorG, mul_comm]

private lemma schur_mul (G : M (n+1)) (x : V n) :
    schur G *ᵥ x = minorG G *ᵥ x - ((col0 G ⬝ᵥ x) / G 0 0) • col0 G := by
  funext i
  simp only [mulVec, dotProduct, schur, of_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

private lemma quad_join {G : M (n+1)} (h : G.PosDef) (t : ℝ) (x : V n) :
    Q G (join t x) = G 0 0 * t^2 + 2 * (col0 G ⬝ᵥ x) * t + Q (minorG G) x := by
  rw [Q, mat_join h, dot_join, dotProduct_add, dotProduct_smul, dotProduct_comm x (col0 G)]
  simp only [smul_eq_mul, Q]
  ring

private lemma quad_schur (G : M (n+1)) (x : V n) :
    Q (schur G) x = Q (minorG G) x - (col0 G ⬝ᵥ x)^2 / G 0 0 := by
  rw [Q, schur_mul, dotProduct_sub, dotProduct_smul, dotProduct_comm x (col0 G)]
  simp only [smul_eq_mul, Q]
  ring

private lemma complete_sq {G : M (n+1)} (h : G.PosDef) (t : ℝ) (x : V n) :
    Q G (join t x) = G 0 0 * (t + (col0 G ⬝ᵥ x) / G 0 0)^2 + Q (schur G) x := by
  have ha : G 0 0 ≠ 0 := h.diag_pos.ne'
  rw [quad_join h, quad_schur]
  field_simp
  ring

private lemma schur_pos {G : M (n+1)} (h : G.PosDef) : (schur G).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [conjTranspose_apply, star_trivial, schur, of_apply, minorG, submatrix_apply]
    rw [symmG h j.succ i.succ]
    ring
  · intro x hx
    let t := -(col0 G ⬝ᵥ x / G 0 0)
    have hn : join t x ≠ 0 := by
      intro e
      apply hx
      funext i
      simpa using congrFun e i.succ
    have hp : 0 < Q G (join t x) := by
      simpa [Q] using h.dotProduct_mulVec_pos hn
    rw [complete_sq h] at hp
    simpa [t, Q] using hp

private lemma det_schur {G : M (n+1)} (h : G.PosDef) :
    G.det = G 0 0 * (schur G).det := by
  let L : M (n+1) := of (Fin.cons (join 1 (0 : V n))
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
    _ = (L * G).det := by rw [det_mul, d, one_mul]
    _ = _ := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simp [first, rest, Fin.succAbove_zero, sub]

/-- Solve the block linear system to evaluate the inverse quadratic form. -/
private lemma dual_join {G : M (n+1)} (h : G.PosDef) (s : ℝ) (y : V n) :
    Q G⁻¹ (join s y) = s^2 / G 0 0 +
      Q (schur G)⁻¹ (y - (s / G 0 0) • col0 G) := by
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
  rw [Q, inv, dot_join]
  change s*t + y ⬝ᵥ x = _ + b ⬝ᵥ x
  unfold b t
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private def gauss (a t : ℝ) := Real.exp (-π * a * t^2)

/-- A uniform bound in the shift, obtained by reindexing by its integer part. -/
private lemma gauss_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ b : ℝ, Summable (fun m : ℤ => gauss a (m + b)) ∧
      (∑' m : ℤ, gauss a (m + b)) ≤ C := by
  let f : ℤ → ℝ := fun m => Real.exp (π*a*2) * Real.exp (-π*a*|(m : ℝ)|)
  have hs : Summable f := by
    have hn := summable_geometric_of_lt_one (Real.exp_pos (-π*a)).le
      (Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith : -π*a < 0))
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm] using hn.mul_left (Real.exp (π*a*2))
  refine ⟨∑' m, f m, fun b => ?_⟩
  let e := Equiv.subRight (⌊b⌋ : ℤ)
  let g : ℤ → ℝ := fun m => gauss a ((e m : ℝ) + b)
  have hle (m : ℤ) : g m ≤ f m := by
    have hl := Int.floor_le b
    have hu := Int.lt_floor_add_one b
    have h : |(m : ℝ)| - 2 ≤ ((m : ℝ) - ⌊b⌋ + b)^2 := by
      rcases le_total 0 (m : ℝ) with hm | hm
      · rw [abs_of_nonneg hm]
        nlinarith [sq_nonneg ((m : ℝ) - ⌊b⌋ + b - 1/2)]
      · rw [abs_of_nonpos hm]
        nlinarith [sq_nonneg ((m : ℝ) - ⌊b⌋ + b + 1/2)]
    simp only [g, gauss, f, e, Equiv.subRight_apply, Int.cast_sub, ← Real.exp_add,
      Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_pos Real.pi_pos ha).le]
  have hg : Summable g := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hs
  refine ⟨e.summable_iff.mp hg, ?_⟩
  rw [← e.tsum_eq (fun m : ℤ => gauss a (m + b))]
  exact hg.tsum_le_tsum hle hs

private def splitZ (n : ℕ) : Z n × ℤ ≃ Z (n+1) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => ℤ))

private lemma split_lift (z : Z n) (m : ℤ) (s : ℝ) (x : V n) :
    liftZ (splitZ n (z,m)) + join s x = join (m + s) (liftZ z + x) := by
  funext i
  cases i using Fin.cases <;> simp [liftZ, splitZ, join]

/-- Complete one square at a time and use the uniform bound on the inner sum. -/
private lemma sum_shift {G : M n} (h : G.PosDef) (b : V n) :
    Summable (fun z : Z n => Real.exp (-π * Q G (liftZ z + b))) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let x : V n := fun i => b i.succ
    have hb : b = join (b 0) x := by
      funext i
      cases i using Fin.cases <;> simp [x]
    let F (z : Z n) := Real.exp (-π * Q (schur G) (liftZ z + x))
    let r (z : Z n) := b 0 + col0 G ⬝ᵥ (liftZ z + x) / G 0 0
    obtain ⟨C,hC⟩ := gauss_bound (show 0 < G 0 0 from h.diag_pos)
    have hs : Summable F := ih (schur_pos h) x
    rw [← (splitZ n).summable_iff]
    have he : (fun p : Z n × ℤ => Real.exp (-π * Q G (liftZ (splitZ n p) + b))) =
        fun p => gauss (G 0 0) (p.2 + r p.1) * F p.1 := by
      funext ⟨z,m⟩
      dsimp only [r,F,gauss]
      conv_lhs => rw [hb, split_lift, complete_sq h]
      rw [← Real.exp_add]
      congr 1
      ring
    change Summable (fun p : Z n × ℤ => Real.exp (-π * Q G (liftZ (splitZ n p) + b)))
    rw [he]
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le)).mpr
    refine ⟨fun z => ((hC (r z)).1.mul_right (F z)), ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (fun z => ?_) (hs.mul_left C)
    change (∑' y : ℤ, gauss (G 0 0) (y + r z) * F z) ≤ C * F z
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hC (r z)).2 (Real.exp_pos _).le

private def wave (x y : ℝ) : ℂ :=
  Complex.exp (-π * (x : ℂ) - 2 * π * Complex.I * (y : ℂ))

private lemma norm_wave (x y : ℝ) : ‖wave x y‖ = Real.exp (-π*x) := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma wave_add (x y u v : ℝ) :
    wave (x+u) (y+v) = wave x y * wave u v := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

open Complex (I) in
/-- David Loeffler’s one-dimensional formula with a real shift and a character. -/
private lemma poisson_one {a : ℝ} (ha : 0 < a) (u s : ℝ) :
    (∑' m : ℤ, wave (a * (m + u/a)^2) (s*m)) =
    (1 / (Real.sqrt a : ℂ)) *
      ∑' m : ℤ, wave (((m : ℝ)+s)^2 / a) (-((m : ℝ)+s)/a*u) := by
  let c := Complex.exp (-π * (u : ℂ)^2 / a)
  let b : ℂ := -u - I*s
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have L (m : ℤ) : wave (a * (m + u/a)^2) (s*m) =
      c * Complex.exp (-π * (a : ℂ) * m^2 + 2*π*b*m) := by
    unfold wave c b
    rw [← Complex.exp_add]
    push_cast
    congr 1
    field_simp
    ring
  have R (m : ℤ) : wave (((m : ℝ)+s)^2 / a) (-((m : ℝ)+s)/a*u) =
      c * Complex.exp (-π / (a : ℂ) * (m + I*b)^2) := by
    have hb : I*b = (s : ℂ) - I*u := by
      unfold b
      linear_combination - (s : ℂ) * Complex.I_sq
    unfold wave c
    rw [← Complex.exp_add, hb]
    push_cast
    congr 1
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hp : (a : ℂ)^(1/2 : ℂ) = (Real.sqrt a : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    push_cast
    rfl
  simp_rw [L, R, tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) b, hp]
  ring

private def primal (G : M n) (b : V n) (z : Z n) :=
  wave (Q G (liftZ z)) (b ⬝ᵥ liftZ z)

private def dual (G : M n) (b : V n) (z : Z n) :=
  wave (Q G⁻¹ (liftZ z + b)) 0

private lemma sum_primal {G : M n} (h : G.PosDef) (b : V n) :
    Summable (primal G b) := by
  apply Summable.of_norm
  simpa [primal, norm_wave] using sum_shift h 0

private lemma sum_dual {G : M n} (h : G.PosDef) (b : V n) :
    Summable (dual G b) := by
  apply Summable.of_norm
  simpa [dual, norm_wave] using sum_shift h.inv b

private lemma sum_split {f : Z (n+1) → ℂ} (hf : Summable f) :
    (∑' z, f z) = ∑' z : Z n, ∑' m : ℤ, f (splitZ n (z,m)) := by
  rw [← (splitZ n).tsum_eq f]
  exact ((splitZ n).summable_iff.mpr hf).tsum_prod

private def freq (G : M (n+1)) (s : ℝ) (b : V n) (m : ℤ) :=
  b - (((m : ℝ) + s) / G 0 0) • col0 G

private def weight (a s : ℝ) (m : ℤ) := wave (((m : ℝ)+s)^2/a) 0

private lemma sum_weight {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Summable (fun m => ‖weight a s m‖) := by
  obtain ⟨_,hc⟩ := gauss_bound (inv_pos.mpr ha)
  refine (hc s).1.congr fun m => ?_
  rw [weight, norm_wave, gauss]
  congr 1
  ring

private lemma partial_poisson {G : M (n+1)} (h : G.PosDef) (s : ℝ) (b : V n) (z : Z n) :
    (∑' m : ℤ, primal G (join s b) (splitZ n (z,m))) =
    (1 / (Real.sqrt (G 0 0) : ℂ)) *
      ∑' m : ℤ, primal (schur G) (freq G s b m) z * weight (G 0 0) s m := by
  let x := liftZ z
  let u := col0 G ⬝ᵥ x
  let c := wave (Q (schur G) x) (b ⬝ᵥ x)
  have L (m : ℤ) : primal G (join s b) (splitZ n (z,m)) =
      wave (G 0 0 * (m + u/G 0 0)^2) (s*m) * c := by
    have hz : liftZ (splitZ n (z,m)) = join (m : ℝ) x := by
      simpa [x, show join (0 : ℝ) (0 : V n) = 0 by
        funext i; cases i using Fin.cases <;> simp] using split_lift z m 0 0
    rw [primal, hz, complete_sq h, dot_join, wave_add]
  have R (m : ℤ) : primal (schur G) (freq G s b m) z * weight (G 0 0) s m =
      wave (((m : ℝ)+s)^2 / G 0 0) (-((m : ℝ)+s)/G 0 0*u) * c := by
    unfold primal freq weight c u x
    rw [← wave_add, ← wave_add, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    congr 1 <;> ring
  simp_rw [L,R,tsum_mul_right]
  rw [poisson_one h.diag_pos]
  ring

private lemma split_dual {G : M (n+1)} (h : G.PosDef) (s : ℝ) (b : V n)
    (z : Z n) (m : ℤ) :
    dual G (join s b) (splitZ n (z,m)) =
      dual (schur G) (freq G s b m) z * weight (G 0 0) s m := by
  unfold dual weight freq
  rw [split_lift, dual_join h, ← wave_add, add_zero, add_comm (_^2 / _), add_sub_assoc]

/-- The theta transformation for a positive definite Gram matrix with arbitrary frequency. -/
private lemma theta {G : M n} (h : G.PosDef) (b : V n) :
    (∑' z, primal G b z) = (1 / (Real.sqrt G.det : ℂ)) * ∑' z, dual G b z := by
  induction n with
  | zero =>
    simp [primal, dual, Q, dotProduct, wave, Matrix.det_fin_zero]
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
      ← Summable.tsum_comm (f := fun z m => dual G (join s x) (splitZ n (z,m))) hd]
    simp_rw [F, split_dual h, tsum_mul_right, ih hs, mul_assoc, tsum_mul_left]
    rw [det_schur h, Real.sqrt_mul h.diag_pos.le, Complex.ofReal_mul]
    ring

private def gram (B : M n) (q : ℝ) := q^2 • (Bᵀ * B)

private lemma gram_pos {B : M n} (hd : B.det ≠ 0) {q : ℝ} (hq : 0 < q) :
    (gram B q).PosDef := by
  have h := PosDef.conjTranspose_mul_self B (mulVec_injective_of_det_ne_zero hd)
  simpa [gram] using h.smul (pow_pos hq 2)

private lemma gram_q (B : M n) (q : ℝ) (x : V n) :
    Q (gram B q) x = q^2 * vecSqNorm (B *ᵥ x) := by
  rw [Q, gram, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  simp [vecSqNorm, dotProduct, sq, mulVec]

private lemma gram_inv {B : M n} (hd : B.det ≠ 0) {q : ℝ} (hq : 0 < q) :
    (gram B q)⁻¹ = gram (B⁻¹)ᵀ q⁻¹ := by
  let _ := invertibleOfNonzero (pow_ne_zero 2 hq.ne')
  have hu : IsUnit (Bᵀ * B).det := by
    rw [det_mul, det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd hd)
  rw [gram, gram, Matrix.inv_smul _ _ hu, invOf_eq_inv, Matrix.mul_inv_rev,
    transpose_transpose, transpose_nonsing_inv, inv_pow]

private lemma gram_det (B : M n) {q : ℝ} (hq : 0 < q) :
    Real.sqrt (gram B q).det = q^n * |B.det| := by
  rw [gram, det_smul, Fintype.card_fin, det_mul, det_transpose, ← sq,
    ← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, Real.sqrt_sq_eq_abs,
    abs_mul, abs_of_pos (pow_pos hq _)]

private lemma wave_zero (x : ℝ) : wave x 0 = (Real.exp (-π*x) : ℂ) := by
  simp [wave, Complex.ofReal_exp]

end

/-- Summability of a single Gaussian over a full-rank real lattice `B * ℤ^k`. -/
theorem summable_lattice_gaussian {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hdet : B.det ≠ 0) {q : ℝ} (hq : 0 < q) :
    Summable (fun z : Fin k → ℤ =>
      Real.exp (-Real.pi * q ^ 2 * vecSqNorm (B.mulVec fun j => (z j : ℝ)))) := by
  have hs := sum_shift (gram_pos hdet hq) 0
  simp only [add_zero, gram_q, ← mul_assoc] at hs
  exact hs

/-- **$k$-Dimensional Lattice Gaussian Poisson Summation (Theta Transformation)**. -/
theorem tsum_lattice_gaussian_eq_dual {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hdet : B.det ≠ 0) {q : ℝ} (hq : 0 < q) :
    (∑' z : Fin k → ℤ,
        Real.exp (-Real.pi * q ^ 2 * vecSqNorm (B.mulVec fun j => (z j : ℝ)))) =
      (1 / (q ^ k * |B.det|)) *
        (∑' w : Fin k → ℤ,
          Real.exp (-Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec fun j => (w j : ℝ)) / q ^ 2)) := by
  have ht := theta (gram_pos hdet hq) 0
  simp only [primal, dual, zero_dotProduct, add_zero, wave_zero, gram_det B hq,
    gram_inv hdet hq, gram_q, ← Complex.ofReal_tsum] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  simp only [div_eq_mul_inv, inv_pow, mul_assoc, mul_comm, mul_left_comm] at ht ⊢
  exact ht

/-- Linearity of `tsum` lifts `tsum_lattice_gaussian_eq_dual` to any finite pure-Gaussian list. -/
theorem tsum_evalPrimal_eq_dual {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hdet : B.det ≠ 0) (terms : List (ℚ × ℚ)) (hq : ∀ p ∈ terms, (0 : ℚ) < p.1) :
    Summable (fun z : Fin k → ℤ => evalPrimal terms (vecSqNorm (B.mulVec fun j => (z j : ℝ)))) ∧
    Summable (fun w : Fin k → ℤ => evalDual k terms (vecSqNorm ((B⁻¹)ᵀ.mulVec fun j => (w j : ℝ)))) ∧
    (∑' z : Fin k → ℤ, evalPrimal terms (vecSqNorm (B.mulVec fun j => (z j : ℝ)))) =
      (1 / |B.det|) *
        (∑' w : Fin k → ℤ, evalDual k terms (vecSqNorm ((B⁻¹)ᵀ.mulVec fun j => (w j : ℝ)))) := by
  induction terms with
  | nil => simp [evalPrimal, evalDual]
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hq
    obtain ⟨hs,hd,he⟩ := ih ht
    have h : 0 < (p.1 : ℝ) := by exact_mod_cast hp
    have hi : (B⁻¹)ᵀ.det ≠ 0 := by
      rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hdet
    have hs' := (summable_lattice_gaussian B hdet h).mul_left (p.2 : ℝ)
    have hd' : Summable (fun w : Fin k → ℤ =>
        ((p.2 / p.1 ^ k : ℚ) : ℝ) * Real.exp
          (-π * vecSqNorm ((B⁻¹)ᵀ.mulVec fun j => (w j : ℝ)) / (p.1 : ℝ)^2)) := by
      refine ((summable_lattice_gaussian _ hi (inv_pos.mpr h)).mul_left
        ((p.2 / p.1 ^ k : ℚ) : ℝ)).congr fun w => ?_
      rw [inv_pow, div_eq_mul_inv]
      congr 2
      ring
    refine ⟨hs'.add hs, hd'.add hd, ?_⟩
    simp only [evalPrimal, evalDual, List.map_cons, List.sum_cons] at he hs hd ⊢
    rw [hs'.tsum_add hs, hd'.tsum_add hd, he, tsum_mul_left, tsum_mul_left,
      tsum_lattice_gaussian_eq_dual B hdet h]
    push_cast
    ring

/-! ## Certified Pure-Gaussian Cohn–Elkies Short-Vector Theorem -/

/-- A rational Pure-Gaussian Cohn–Elkies certificate proving `√γ_k ≤ a / b`. -/
structure GaussianHermiteCert (k : ℕ) (a b : ℕ) where
  u0 : ℚ
  terms : List (ℚ × ℚ)
  hq_pos : ∀ p ∈ terms, (0 : ℚ) < p.1
  hu0_pos : 0 < u0
  hf0_pos : 0 < primalAtZero terms
  hfh0_pos : 0 < dualAtZero k terms
  hprimal_nonpos : ∀ u : ℝ, (u0 : ℝ) ≤ u → evalPrimal terms u ≤ 0
  hdual_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ evalDual k terms v
  /-- Pure rational certificate inequality `u0^k * f(0)^2 < (a/b)^(2k) * f_hat(0)^2`. -/
  hratio_lt : u0 ^ k * (primalAtZero terms) ^ 2 < ((a : ℚ) / (b : ℚ)) ^ (2 * k) * (dualAtZero k terms) ^ 2

/-- **Main Pure-Gaussian Cohn–Elkies Hermite Theorem**:
Given a valid `GaussianHermiteCert k a b` (`k ≥ 1`, `a, b > 0`), every invertible real `k × k`
matrix `B` admits a nonzero integer coordinate vector `c : Fin k → ℤ` with
`‖B c‖₂² ≤ (a / b)² * |B.det| ^ (2 / k)`. -/
theorem exists_short_vector_of_cert {k a b : ℕ} (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (cert : GaussianHermiteCert k a b)
    (B : Matrix (Fin k) (Fin k) ℝ) (hdet : B.det ≠ 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧
      vecSqNorm (B.mulVec fun j => (c j : ℝ)) ≤
        ((a : ℝ) / (b : ℝ)) ^ 2 * |B.det| ^ ((2 : ℝ) / (k : ℝ)) := by
  by_contra hno
  push Not at hno
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hab_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hdet_pos : (0 : ℝ) < |B.det| := abs_pos.mpr hdet
  have hu0R_pos : (0 : ℝ) < (cert.u0 : ℝ) := by exact_mod_cast cert.hu0_pos
  -- Rescale `B` to `B1 = s • B` so every nonzero lattice vector has squared norm `≥ u0`
  let D1k : ℝ := |B.det| ^ ((k : ℝ)⁻¹)
  have hD1k_pos : 0 < D1k := Real.rpow_pos_of_pos hdet_pos _
  let s : ℝ := Real.sqrt (cert.u0 : ℝ) / (((a : ℝ) / (b : ℝ)) * D1k)
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hu0R_pos) (mul_pos hab_pos hD1k_pos)
  let B1 : Matrix (Fin k) (Fin k) ℝ := s • B
  have hB1_det_eq : |B1.det| = s ^ k * |B.det| := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos hs_pos]
  have hB1_det : B1.det ≠ 0 := by
    intro h0
    have : |B1.det| = 0 := by simp [h0]
    linarith [hB1_det_eq, mul_pos (pow_pos hs_pos k) hdet_pos]
  -- Evaluate `s^k * |B.det| = (√u0)^k / (a/b)^k`
  have hD1k_pow : D1k ^ k = |B.det| := by
    dsimp [D1k]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le, inv_mul_cancel₀ hk_ne, Real.rpow_one]
  have hB1_det_val : |B1.det| = (Real.sqrt (cert.u0 : ℝ)) ^ k / ((a : ℝ) / (b : ℝ)) ^ k := by
    rw [hB1_det_eq]
    dsimp [s]
    rw [div_pow, mul_pow, hD1k_pow, div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hdet_pos)]
  -- Apply Poisson summation to `B1`
  obtain ⟨hsum_p, hsum_d, hpoisson⟩ := tsum_evalPrimal_eq_dual B1 hB1_det cert.terms cert.hq_pos
  -- Upper bound primal sum by `f(0)`: every `c ≠ 0` has `vecSqNorm (B1 c) ≥ u0`, hence `evalPrimal ≤ 0`
  have hprimal_le :
      (∑' z : Fin k → ℤ, evalPrimal cert.terms (vecSqNorm (B1.mulVec fun j => (z j : ℝ)))) ≤
        (primalAtZero cert.terms : ℝ) := by
    have hle_pt : ∀ z : Fin k → ℤ,
        evalPrimal cert.terms (vecSqNorm (B1.mulVec fun j => (z j : ℝ))) ≤
          if z = 0 then (primalAtZero cert.terms : ℝ) else 0 := by
      intro z
      by_cases hz : z = 0
      · subst hz
        have hzero_vec : (B1.mulVec (fun _ : Fin k => (0 : ℝ))) = 0 := by
          exact Matrix.mulVec_zero B1
        simp [hzero_vec, vecSqNorm, evalPrimal_zero]
      · simp only [hz, ↓reduceIte]
        apply cert.hprimal_nonpos
        have hgt := hno z hz
        have hmul : B1.mulVec (fun j => (z j : ℝ)) = s • B.mulVec (fun j => (z j : ℝ)) := by
          simp [B1, Matrix.smul_mulVec]
        rw [hmul, vecSqNorm_smul]
        have hD2k : |B.det| ^ ((2 : ℝ) / (k : ℝ)) = D1k ^ 2 := by
          dsimp [D1k]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
          congr 1; ring
        have hs_sq : s ^ 2 = (cert.u0 : ℝ) / (((a : ℝ) / (b : ℝ)) ^ 2 * D1k ^ 2) := by
          dsimp [s]
          rw [div_pow, Real.sq_sqrt hu0R_pos.le, mul_pow]
        rw [hs_sq]
        have hdenom_pos : 0 < ((a : ℝ) / (b : ℝ)) ^ 2 * D1k ^ 2 :=
          mul_pos (pow_pos hab_pos 2) (pow_pos hD1k_pos 2)
        rw [hD2k] at hgt
        have := (div_le_div_iff_of_pos_right hdenom_pos).mpr hgt.le
        field_simp [ne_of_gt hdenom_pos] at this ⊢
        linarith
    have hsum_ite : Summable (fun z : Fin k → ℤ => if z = 0 then (primalAtZero cert.terms : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun z hz => by
        have hz' : z ≠ 0 := by simpa using hz
        simp [hz'])
    calc (∑' z : Fin k → ℤ, evalPrimal cert.terms (vecSqNorm (B1.mulVec fun j => (z j : ℝ))))
        ≤ ∑' z : Fin k → ℤ, (if z = 0 then (primalAtZero cert.terms : ℝ) else 0) :=
          hsum_p.tsum_le_tsum hle_pt hsum_ite
        _ = (primalAtZero cert.terms : ℝ) := by
          simp
  -- Lower bound dual sum by `f_hat(0)`: every `w` has `evalDual ≥ 0`
  have hdual_ge :
      (dualAtZero k cert.terms : ℝ) ≤
        (∑' w : Fin k → ℤ, evalDual k cert.terms (vecSqNorm ((B1⁻¹)ᵀ.mulVec fun j => (w j : ℝ)))) := by
    have hge_pt : ∀ w : Fin k → ℤ,
        (if w = 0 then (dualAtZero k cert.terms : ℝ) else 0) ≤
          evalDual k cert.terms (vecSqNorm ((B1⁻¹)ᵀ.mulVec fun j => (w j : ℝ))) := by
      intro w
      by_cases hw : w = 0
      · subst hw
        have hzero_vec : ((B1⁻¹)ᵀ.mulVec (fun _ : Fin k => (0 : ℝ))) = 0 := by
          exact Matrix.mulVec_zero ((B1⁻¹)ᵀ)
        simp [hzero_vec, vecSqNorm, evalDual_zero]
      · simp only [hw, ↓reduceIte]
        exact cert.hdual_nonneg _ (vecSqNorm_nonneg _)
    have hsum_ite : Summable (fun w : Fin k → ℤ => if w = 0 then (dualAtZero k cert.terms : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun w hw => by
        have hw' : w ≠ 0 := by simpa using hw
        simp [hw'])
    calc (dualAtZero k cert.terms : ℝ)
        = ∑' w : Fin k → ℤ, (if w = 0 then (dualAtZero k cert.terms : ℝ) else 0) := by
          simp
      _ ≤ ∑' w : Fin k → ℤ, evalDual k cert.terms (vecSqNorm ((B1⁻¹)ᵀ.mulVec fun j => (w j : ℝ))) :=
          hsum_ite.tsum_le_tsum hge_pt hsum_d
  -- Combine with Poisson summation and square to contradict `cert.hratio_lt`
  have hB1_det_pos : 0 < |B1.det| := abs_pos.mpr hB1_det
  have hineq1 : (dualAtZero k cert.terms : ℝ) / |B1.det| ≤ (primalAtZero cert.terms : ℝ) := by
    calc
      (dualAtZero k cert.terms : ℝ) / |B1.det| =
          (1 / |B1.det|) * (dualAtZero k cert.terms : ℝ) := by ring
      _ ≤ (1 / |B1.det|) *
          (∑' w : Fin k → ℤ, evalDual k cert.terms
            (vecSqNorm ((B1⁻¹)ᵀ.mulVec fun j => (w j : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left hdual_ge (by positivity)
      _ = ∑' z : Fin k → ℤ, evalPrimal cert.terms
            (vecSqNorm (B1.mulVec fun j => (z j : ℝ))) := hpoisson.symm
      _ ≤ (primalAtZero cert.terms : ℝ) := hprimal_le
  have hineq2 : (dualAtZero k cert.terms : ℝ) * ((a : ℝ) / (b : ℝ)) ^ k ≤
      (primalAtZero cert.terms : ℝ) * (Real.sqrt (cert.u0 : ℝ)) ^ k := by
    have habk_pos : 0 < ((a : ℝ) / (b : ℝ)) ^ k := pow_pos hab_pos k
    have hmul : (dualAtZero k cert.terms : ℝ) ≤
        (primalAtZero cert.terms : ℝ) *
          (Real.sqrt (cert.u0 : ℝ)) ^ k / ((a : ℝ) / (b : ℝ)) ^ k := by
      calc
        (dualAtZero k cert.terms : ℝ) =
            ((dualAtZero k cert.terms : ℝ) / |B1.det|) * |B1.det| :=
              (div_mul_cancel₀ _ (ne_of_gt hB1_det_pos)).symm
        _ ≤ (primalAtZero cert.terms : ℝ) * |B1.det| :=
              mul_le_mul_of_nonneg_right hineq1 hB1_det_pos.le
        _ = _ := by rw [hB1_det_val]; ring
    calc
      _ ≤ ((primalAtZero cert.terms : ℝ) *
            (Real.sqrt (cert.u0 : ℝ)) ^ k / ((a : ℝ) / (b : ℝ)) ^ k) *
            ((a : ℝ) / (b : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right hmul habk_pos.le
      _ = _ := by field_simp [ne_of_gt habk_pos]
  -- Square both non-negative sides
  have hlhs_nn : 0 ≤ (dualAtZero k cert.terms : ℝ) * ((a : ℝ) / (b : ℝ)) ^ k :=
    mul_nonneg (by exact_mod_cast cert.hfh0_pos.le) (pow_pos hab_pos k).le
  have hsq : ((dualAtZero k cert.terms : ℝ) * ((a : ℝ) / (b : ℝ)) ^ k) ^ 2 ≤
      ((primalAtZero cert.terms : ℝ) * (Real.sqrt (cert.u0 : ℝ)) ^ k) ^ 2 :=
    pow_le_pow_left₀ hlhs_nn hineq2 2
  have hsqrt_pow_sq : ((Real.sqrt (cert.u0 : ℝ)) ^ k) ^ 2 = (cert.u0 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hu0R_pos.le]
  have hsq_expanded : ((a : ℝ) / (b : ℝ)) ^ (2 * k) * (dualAtZero k cert.terms : ℝ) ^ 2 ≤
      (cert.u0 : ℝ) ^ k * (primalAtZero cert.terms : ℝ) ^ 2 := by
    have hL : ((dualAtZero k cert.terms : ℝ) * ((a : ℝ) / (b : ℝ)) ^ k) ^ 2 =
        ((a : ℝ) / (b : ℝ)) ^ (2 * k) * (dualAtZero k cert.terms : ℝ) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]; ring
    have hR : ((primalAtZero cert.terms : ℝ) * (Real.sqrt (cert.u0 : ℝ)) ^ k) ^ 2 =
        (cert.u0 : ℝ) ^ k * (primalAtZero cert.terms : ℝ) ^ 2 := by
      rw [mul_pow, hsqrt_pow_sq]; ring
    linarith
  have hlt_real : (cert.u0 : ℝ) ^ k * (primalAtZero cert.terms : ℝ) ^ 2 <
      ((a : ℝ) / (b : ℝ)) ^ (2 * k) * (dualAtZero k cert.terms : ℝ) ^ 2 := by
    have hcast : (((cert.u0 ^ k * primalAtZero cert.terms ^ 2 : ℚ) : ℝ) <
        (((((a : ℚ) / (b : ℚ)) ^ (2 * k) * dualAtZero k cert.terms ^ 2 : ℚ) : ℝ))) := by
      exact_mod_cast cert.hratio_lt
    push_cast at hcast ⊢
    exact hcast
  linarith

end HermiteSVP.CohnElkies
