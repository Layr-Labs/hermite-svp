import Submission.BkzMath.CohnElkies

/-!
# Cohn–de Laat–Salmon (2022) Three-Point Lattice-Packing Bound (`arXiv:2206.15373`, Theorem 1.4)

This module proves the `2d`-dimensional coupled-Gaussian Poisson summation identity,
the rotated-Laguerre Fourier eigenfunction theorem for arbitrary rotations `(c, s)` with
`c² + s² = 1`, and the resulting three-point lattice-packing upper bound on Hermite's constant
for any upper-triangular basis `R : Fin d → Fin d → ℝ` with positive diagonal.

The entire proof uses ZERO spherical harmonics, ZERO Gegenbauer polynomials, ZERO Bessel
functions, and ZERO multivariate power series:
1. Coupled `2d`-dimensional Gaussian Poisson summation follows from TWO applications of
   `CohnElkies.complex_tsum_gaussian_upperTriangular` after completing the square.
2. For any `(c, s)` with `c² + s² = 1`, the rotated Laguerre functions
   `L_a^{(d/2-1)}(2π ‖c x + s y‖²) · L_b^{(d/2-1)}(2π ‖-s x + c y‖²) · exp(-π(‖x‖² + ‖y‖²))`
   have exact `2d`-dimensional Fourier eigenvalue `(-1)^(a+b)`, proved by TWO applications of
   `CohnElkies.laguerre_genfun` and TWO 1D power-series coefficient extractions.
3. Averaging over `±s` and `(a, b) ↔ (b, a)` yields `O(d)`-invariant symmetric polynomials in
   `(u, v, t) = (2π ‖x‖², 2π ‖y‖², (2π ⟨x, y⟩)²)` spanning the entire polynomial space.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.ThreePoint

open scoped BigOperators Nat
open Complex Real HermiteSVP.Bkz.CohnElkies

/-! ## Section 1: Primal/Dual Vectors, Inner Products, and Duality Identities -/

/-- Primal lattice vector `R v` for `v : Fin d → ℤ`. -/
def primalVec {d : Nat} (R : Fin d → Fin d → ℝ) (v : Fin d → ℤ) : Fin d → ℝ :=
  fun i => ∑ j : Fin d, R i j * (v j : ℝ)

/-- Primal Euclidean inner product `⟨R v₁, R v₂⟩`. -/
def primalDot {d : Nat} (R : Fin d → Fin d → ℝ) (v₁ v₂ : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, primalVec R v₁ i * primalVec R v₂ i

/-- Dual lattice vector `R⁻ᵀ w`. -/
noncomputable def dualVec {d : Nat} (R : Fin d → Fin d → ℝ) (w : Fin d → ℤ) : Fin d → ℝ :=
  dualCoord d R w 0

/-- Dual Euclidean inner product `⟨R⁻ᵀ w₁, R⁻ᵀ w₂⟩`. -/
noncomputable def dualDot {d : Nat} (R : Fin d → Fin d → ℝ) (w₁ w₂ : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, dualVec R w₁ i * dualVec R w₂ i

theorem primalSq_eq_sum_primalVec {d : Nat} (R : Fin d → Fin d → ℝ) (v : Fin d → ℤ) :
    primalSq R v 0 = ∑ i : Fin d, (primalVec R v i) ^ 2 := by
  unfold primalSq primalVec; simp

theorem primalSq_eq_primalDot {d : Nat} (R : Fin d → Fin d → ℝ) (v : Fin d → ℤ) :
    primalSq R v 0 = primalDot R v v := by
  rw [primalSq_eq_sum_primalVec]; unfold primalDot; refine Finset.sum_congr rfl fun i _ => sq _

theorem dualSq_eq_sum_dualVec {d : Nat} (R : Fin d → Fin d → ℝ) (w : Fin d → ℤ) :
    dualSq R w 0 = ∑ i : Fin d, (dualVec R w i) ^ 2 := rfl

theorem dualSq_eq_dualDot {d : Nat} (R : Fin d → Fin d → ℝ) (w : Fin d → ℤ) :
    dualSq R w 0 = dualDot R w w := by
  rw [dualSq_eq_sum_dualVec]; unfold dualDot; refine Finset.sum_congr rfl fun i _ => sq _

theorem primalSq_nonneg {d : Nat} (R : Fin d → Fin d → ℝ) (v : Fin d → ℤ) (c : Fin d → ℝ) :
    0 ≤ primalSq R v c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dualSq_nonneg {d : Nat} (R : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (ξ : Fin d → ℝ) :
    0 ≤ dualSq R w ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem primalDot_sq_le {d : Nat} (R : Fin d → Fin d → ℝ) (v₁ v₂ : Fin d → ℤ) :
    (primalDot R v₁ v₂) ^ 2 ≤ primalSq R v₁ 0 * primalSq R v₂ 0 := by
  rw [primalSq_eq_sum_primalVec, primalSq_eq_sum_primalVec]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (primalVec R v₁) (primalVec R v₂)

theorem dualDot_sq_le {d : Nat} (R : Fin d → Fin d → ℝ) (w₁ w₂ : Fin d → ℤ) :
    (dualDot R w₁ w₂) ^ 2 ≤ dualSq R w₁ 0 * dualSq R w₂ 0 := by
  rw [dualSq_eq_sum_dualVec, dualSq_eq_sum_dualVec]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (dualVec R w₁) (dualVec R w₂)

theorem primalVec_add {d : Nat} (R : Fin d → Fin d → ℝ) (v₁ v₂ : Fin d → ℤ) (i : Fin d) :
    primalVec R (v₁ + v₂) i = primalVec R v₁ i + primalVec R v₂ i := by
  unfold primalVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp [Int.cast_add, mul_add]

theorem primalVec_sub {d : Nat} (R : Fin d → Fin d → ℝ) (v₁ v₂ : Fin d → ℤ) (i : Fin d) :
    primalVec R (v₁ - v₂) i = primalVec R v₁ i - primalVec R v₂ i := by
  unfold primalVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp [Int.cast_sub, mul_sub]

theorem primalSq_add_eq {d : Nat} (R : Fin d → Fin d → ℝ) (v₁ v₂ : Fin d → ℤ) :
    primalSq R (v₁ + v₂) 0 = primalSq R v₁ 0 + primalSq R v₂ 0 + 2 * primalDot R v₁ v₂ := by
  rw [primalSq_eq_sum_primalVec, primalSq_eq_sum_primalVec, primalSq_eq_sum_primalVec]
  unfold primalDot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by rw [primalVec_add]; ring

theorem primalSq_sub_eq {d : Nat} (R : Fin d → Fin d → ℝ) (v₁ v₂ : Fin d → ℤ) :
    primalSq R (v₁ - v₂) 0 = primalSq R v₁ 0 + primalSq R v₂ 0 - 2 * primalDot R v₁ v₂ := by
  rw [primalSq_eq_sum_primalVec, primalSq_eq_sum_primalVec, primalSq_eq_sum_primalVec]
  unfold primalDot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by rw [primalVec_sub]; ring

theorem primalDot_neg_right {d : Nat} (R : Fin d → Fin d → ℝ) (v₁ v₂ : Fin d → ℤ) :
    primalDot R v₁ (-v₂) = -primalDot R v₁ v₂ := by
  unfold primalDot primalVec
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hneg : (∑ j : Fin d, R i j * ((-v₂ j : ℤ) : ℝ)) = -(∑ j : Fin d, R i j * (v₂ j : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [Pi.neg_apply]
  rw [hneg]; ring

theorem primalSq_neg {d : Nat} (R : Fin d → Fin d → ℝ) (v : Fin d → ℤ) :
    primalSq R (-v) 0 = primalSq R v 0 := by
  rw [primalSq_eq_sum_primalVec, primalSq_eq_sum_primalVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold primalVec
  have hneg : (∑ j : Fin d, R i j * ((-v j : ℤ) : ℝ)) = -(∑ j : Fin d, R i j * (v j : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [Pi.neg_apply]
  rw [hneg, neg_sq]

/-- Key duality identity: `⟨R v, R⁻ᵀ(w - ξ)⟩ = ⟨v, w - ξ⟩` for upper-triangular `R`. -/
theorem primalVec_dualCoord_dot :
    ∀ (d : Nat) (R : Fin d → Fin d → ℝ),
      (∀ i j, j < i → R i j = 0) → (∀ i, 0 < R i i) →
      ∀ (v w : Fin d → ℤ) (ξ : Fin d → ℝ),
        (∑ i : Fin d, primalVec R v i * dualCoord d R w ξ i) =
          ∑ j : Fin d, ((w j : ℝ) - ξ j) * (v j : ℝ)
  | 0, _, _, _, _, _, _ => by simp
  | k + 1, R, hR_upper, hR_pos, v, w, ξ => by
    have hR0 : R 0 0 ≠ 0 := (hR_pos 0).ne'
    let y0 : ℝ := ((w 0 : ℝ) - ξ 0) / R 0 0
    let ξ' : Fin k → ℝ := fun j => ξ j.succ + R 0 j.succ * y0
    have hIH := primalVec_dualCoord_dot k (tailMat R)
      (fun i j hij => hR_upper i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
      (fun i => hR_pos i.succ)
      (fun j => v j.succ) (fun j => w j.succ) ξ'
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail_eq :
        (∑ i : Fin k, primalVec R v i.succ * dualCoord (k + 1) R w ξ i.succ) =
          ∑ i : Fin k, primalVec (tailMat R) (fun j => v j.succ) i *
            dualCoord k (tailMat R) (fun j => w j.succ) ξ' i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      unfold primalVec tailMat
      rw [Fin.sum_univ_succ]
      have h0 : R i.succ 0 = 0 := hR_upper i.succ 0 (Fin.succ_pos i)
      simp [h0]
    rw [htail_eq, hIH]
    have hhead : primalVec R v 0 * dualCoord (k + 1) R w ξ 0 =
        ((w 0 : ℝ) - ξ 0) * (v 0 : ℝ) + ∑ j : Fin k, (R 0 j.succ * y0) * (v j.succ : ℝ) := by
      unfold primalVec
      rw [Fin.sum_univ_succ]
      change (R 0 0 * (v 0 : ℝ) + ∑ j : Fin k, R 0 j.succ * (v j.succ : ℝ)) * y0 = _
      rw [add_mul, Finset.sum_mul]
      congr 1
      · dsimp only [y0]; field_simp [hR0]
      · refine Finset.sum_congr rfl fun j _ => by ring
    rw [hhead, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [ξ']; ring

/-- Linearity of `dualCoord` under affine shifts of `ξ`:
`dualCoord R w₂ (ξ₂ + λ*(w₁ - ξ₁)) = dualCoord R w₂ ξ₂ - λ * dualCoord R w₁ ξ₁`. -/
theorem dualCoord_affine_sub :
    ∀ (d : Nat) (R : Fin d → Fin d → ℝ) (w₁ w₂ : Fin d → ℤ) (ξ₁ ξ₂ : Fin d → ℝ) (lam : ℝ) (i : Fin d),
      dualCoord d R w₂ (fun j => ξ₂ j + lam * ((w₁ j : ℝ) - ξ₁ j)) i =
        dualCoord d R w₂ ξ₂ i - lam * dualCoord d R w₁ ξ₁ i
  | 0, _, _, _, _, _, _, i => Fin.elim0 i
  | k + 1, R, w₁, w₂, ξ₁, ξ₂, lam, i => by
    let y1 : ℝ := ((w₁ 0 : ℝ) - ξ₁ 0) / R 0 0
    let y2 : ℝ := ((w₂ 0 : ℝ) - ξ₂ 0) / R 0 0
    have hy : ((w₂ 0 : ℝ) - (ξ₂ 0 + lam * ((w₁ 0 : ℝ) - ξ₁ 0))) / R 0 0 = y2 - lam * y1 := by
      dsimp only [y1, y2]; ring
    refine Fin.cases ?_ ?_ i
    · simpa [dualCoord] using hy
    · intro j
      simp only [dualCoord, Fin.cons_succ]
      rw [hy]
      have hξ_eq :
          (fun l : Fin k => (ξ₂ l.succ + lam * ((w₁ l.succ : ℝ) - ξ₁ l.succ)) +
            R 0 l.succ * (y2 - lam * y1)) =
          (fun l : Fin k => (ξ₂ l.succ + R 0 l.succ * y2) +
            lam * ((w₁ l.succ : ℝ) - (ξ₁ l.succ + R 0 l.succ * y1))) := by
        ext l; ring
      rw [hξ_eq]
      exact dualCoord_affine_sub k (tailMat R) (fun l => w₁ l.succ) (fun l => w₂ l.succ)
        (fun l => ξ₁ l.succ + R 0 l.succ * y1) (fun l => ξ₂ l.succ + R 0 l.succ * y2) lam j

theorem dualCoord_sub_mul_dualVec {d : Nat} (R : Fin d → Fin d → ℝ) (w₁ w₂ : Fin d → ℤ)
    (lam : ℝ) (i : Fin d) :
    dualCoord d R w₂ (fun j => lam * (w₁ j : ℝ)) i = dualVec R w₂ i - lam * dualVec R w₁ i := by
  have h := dualCoord_affine_sub d R w₁ w₂ 0 0 lam i
  simpa [dualVec] using h

private theorem dualCoord_zero_local : ∀ (m : Nat) (M : Fin m → Fin m → ℝ), dualCoord m M 0 0 = 0
  | 0, _ => by ext i; exact Fin.elim0 i
  | m + 1, M => by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [dualCoord]
    · intro j
      simp only [dualCoord, Fin.cons_succ]
      have hw : (fun l : Fin m => (0 : Fin (m + 1) → ℤ) l.succ) = 0 := by ext l; rfl
      have hξ : (fun l : Fin m => (0 : Fin (m + 1) → ℝ) l.succ +
          M 0 l.succ * ((((0 : Fin (m + 1) → ℤ) 0 : ℝ) - (0 : Fin (m + 1) → ℝ) 0) / M 0 0)) = 0 := by
        ext l; simp
      rw [hw, hξ, dualCoord_zero_local m (tailMat M)]
      rfl

theorem dualVec_zero {d : Nat} (R : Fin d → Fin d → ℝ) : dualVec R 0 = 0 :=
  dualCoord_zero_local d R

theorem dualSq_zero {d : Nat} (R : Fin d → Fin d → ℝ) : dualSq R 0 0 = 0 := by
  rw [dualSq_eq_sum_dualVec, dualVec_zero]; simp

theorem dualDot_zero_left {d : Nat} (R : Fin d → Fin d → ℝ) (w : Fin d → ℤ) :
    dualDot R 0 w = 0 := by
  unfold dualDot; rw [dualVec_zero]; simp

/-! ## Section 2: `2d`-Dimensional Coupled Gaussian Poisson Summation -/

/-- `2d`-dimensional coupled Gaussian Poisson summation for any upper-triangular `R` and
`2 × 2` positive definite matrix `[[a, b], [b, c]]` (`a > 0`, `Δ = a*c - b^2 > 0`). -/
theorem coupled_gaussian_poisson_upperTriangular {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {a b c : ℝ} (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2) :
    let Δ := a * c - b ^ 2
    Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      Real.exp (-Real.pi * (a * primalSq R p.1 0 + 2 * b * primalDot R p.1 p.2 + c * primalSq R p.2 0))) ∧
    Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) =>
      Real.exp (-Real.pi / Δ * (c * dualSq R q.1 0 - 2 * b * dualDot R q.1 q.2 + a * dualSq R q.2 0))) ∧
    (∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      Real.exp (-Real.pi * (a * primalSq R p.1 0 + 2 * b * primalDot R p.1 p.2 + c * primalSq R p.2 0))) =
      (1 / ((∏ i : Fin d, R i i) ^ 2 * Δ ^ ((d : ℝ) / 2))) *
        (∑' q : (Fin d → ℤ) × (Fin d → ℤ),
          Real.exp (-Real.pi / Δ * (c * dualSq R q.1 0 - 2 * b * dualDot R q.1 q.2 + a * dualSq R q.2 0))) := by
  intro Δ
  have hΔ_pos : 0 < Δ := hΔ
  have hΔa_pos : 0 < Δ / a := div_pos hΔ_pos ha
  have hdet_pos : 0 < ∏ i : Fin d, R i i := Finset.prod_pos fun i _ => hR_pos i
  -- Complete the square on primal side
  have hprimal_sq_id : ∀ v₁ v₂ : Fin d → ℤ,
      a * primalSq R v₁ 0 + 2 * b * primalDot R v₁ v₂ + c * primalSq R v₂ 0 =
        a * primalSq R v₁ (fun i => (b / a) * primalVec R v₂ i) + (Δ / a) * primalSq R v₂ 0 := by
    intro v₁ v₂
    rw [primalSq_eq_sum_primalVec, primalSq_eq_sum_primalVec]
    unfold primalSq primalDot
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change a * (primalVec R v₁ i) ^ 2 + 2 * b * (primalVec R v₁ i * primalVec R v₂ i) +
        c * (primalVec R v₂ i) ^ 2 =
      a * (primalVec R v₁ i + b / a * primalVec R v₂ i) ^ 2 + Δ / a * (primalVec R v₂ i) ^ 2
    dsimp only [Δ]; field_simp [ha.ne']; ring
  -- Complete the square on dual side
  have hdual_sq_id : ∀ w₁ w₂ : Fin d → ℤ,
      (c * dualSq R w₁ 0 - 2 * b * dualDot R w₁ w₂ + a * dualSq R w₂ 0) / Δ =
        (1 / a) * dualSq R w₁ 0 + (a / Δ) * dualSq R w₂ (fun j => (b / a) * (w₁ j : ℝ)) := by
    intro w₁ w₂
    rw [dualSq_eq_sum_dualVec, dualSq_eq_sum_dualVec]
    unfold dualSq dualDot
    have hcoord : ∀ i : Fin d,
        dualCoord d R w₂ (fun j => (b / a) * (w₁ j : ℝ)) i =
          dualVec R w₂ i - (b / a) * dualVec R w₁ i :=
      fun i => dualCoord_sub_mul_dualVec R w₁ w₂ (b / a) i
    simp_rw [hcoord]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hΔne : Δ ≠ 0 := hΔ_pos.ne'
    field_simp [ha.ne', hΔne]
    dsimp only [Δ]; ring
  -- Summability of primal double sum
  let fP : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p =>
    Real.exp (-Real.pi * (a * primalSq R p.1 0 + 2 * b * primalDot R p.1 p.2 + c * primalSq R p.2 0))
  have hfP_fac : ∀ v₁ v₂ : Fin d → ℤ,
      fP (v₁, v₂) =
        Real.exp (-Real.pi * (Δ / a) * primalSq R v₂ 0) *
        Real.exp (-Real.pi * a * primalSq R v₁ (fun i => (b / a) * primalVec R v₂ i)) := by
    intro v₁ v₂
    dsimp only [fP]
    rw [hprimal_sq_id, ← Real.exp_add]
    congr 1; ring
  have hsumP_swap : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) => fP (p.2, p.1)) := by
    refine (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr ⟨?_, ?_⟩
    · intro v₂
      change Summable (fun v₁ : Fin d → ℤ => fP (v₁, v₂))
      simp_rw [hfP_fac _ v₂]
      exact (primal_gaussian_summable_and_le d R hR_upper hR_pos ha
        (fun i => (b / a) * primalVec R v₂ i)).1.mul_left _
    · have houter_dom := (primal_gaussian_summable_and_le d R hR_upper hR_pos hΔa_pos 0).1.mul_right
        (primalGaussBound d R a)
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
        (fun v₂ => ?_) houter_dom
      change (∑' v₁ : Fin d → ℤ, fP (v₁, v₂)) ≤ _
      simp_rw [hfP_fac _ v₂, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (primal_gaussian_summable_and_le d R hR_upper hR_pos ha
          (fun i => (b / a) * primalVec R v₂ i)).2 (Real.exp_pos _).le
  have hsumP : Summable fP :=
    (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).summable_iff.mp hsumP_swap
  -- Summability of dual double sum
  let fD : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun q =>
    Real.exp (-Real.pi / Δ * (c * dualSq R q.1 0 - 2 * b * dualDot R q.1 q.2 + a * dualSq R q.2 0))
  have hfD_fac : ∀ w₁ w₂ : Fin d → ℤ,
      fD (w₁, w₂) =
        Real.exp (-Real.pi / a * dualSq R w₁ 0) *
        Real.exp (-Real.pi / (Δ / a) * dualSq R w₂ (fun j => (b / a) * (w₁ j : ℝ))) := by
    intro w₁ w₂
    dsimp only [fD]
    have hrew : -Real.pi / Δ * (c * dualSq R w₁ 0 - 2 * b * dualDot R w₁ w₂ + a * dualSq R w₂ 0) =
        -Real.pi * ((c * dualSq R w₁ 0 - 2 * b * dualDot R w₁ w₂ + a * dualSq R w₂ 0) / Δ) := by ring
    rw [hrew, hdual_sq_id, ← Real.exp_add]
    congr 1; field_simp [ha.ne', hΔ_pos.ne']; ring
  have hsumD : Summable fD := by
    refine (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr ⟨?_, ?_⟩
    · intro w₁
      change Summable (fun w₂ : Fin d → ℤ => fD (w₁, w₂))
      simp_rw [hfD_fac w₁]
      exact (dual_gaussian_summable_and_le d R hR_pos hΔa_pos
        (fun j => (b / a) * (w₁ j : ℝ))).1.mul_left _
    · have houter_dom := (dual_gaussian_summable_and_le d R hR_pos ha 0).1.mul_right
        (dualGaussBound d R (Δ / a))
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
        (fun w₁ => ?_) houter_dom
      change (∑' w₂ : Fin d → ℤ, fD (w₁, w₂)) ≤ _
      simp_rw [hfD_fac w₁, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (dual_gaussian_summable_and_le d R hR_pos hΔa_pos
          (fun j => (b / a) * (w₁ j : ℝ))).2 (Real.exp_pos _).le
  refine ⟨hsumP, hsumD, ?_⟩
  -- Prove the identity in ℂ via two applications of complex_tsum_gaussian_upperTriangular
  apply Complex.ofReal_injective
  have hL_split : (∑' p : (Fin d → ℤ) × (Fin d → ℤ), fP p) =
      ∑' v₂ : Fin d → ℤ, ∑' v₁ : Fin d → ℤ, fP (v₁, v₂) := by
    rw [← (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).tsum_eq fP]
    exact hsumP_swap.tsum_prod
  rw [hL_split, Complex.ofReal_tsum]
  -- Define intermediate complex kernel G(v₂, w₁)
  let G : (Fin d → ℤ) × (Fin d → ℤ) → ℂ := fun p =>
    Complex.exp (((-Real.pi * (Δ / a) * primalSq R p.1 0 : ℝ) : ℂ)) *
    Complex.exp (((-Real.pi / a * dualSq R p.2 0 : ℝ) : ℂ) +
      ((2 * Real.pi * ∑ j : Fin d, ((b / a) * (p.2 j : ℝ)) * (p.1 j : ℝ) : ℝ) : ℂ) * Complex.I)
  have hG_norm : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
      ‖G p‖ = Real.exp (-Real.pi * (Δ / a) * primalSq R p.1 0) *
              Real.exp (-Real.pi / a * dualSq R p.2 0) := by
    intro p
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp
  have hG_sum : Summable G := by
    refine Summable.of_norm ?_
    simp_rw [hG_norm]
    exact (primal_gaussian_summable_and_le d R hR_upper hR_pos hΔa_pos 0).1.mul_of_nonneg
      (dual_gaussian_summable_and_le d R hR_pos ha 0).1
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  -- Step 1: apply complex Poisson to inner sum over v₁
  have hstep1 : ∀ v₂ : Fin d → ℤ,
      ((∑' v₁ : Fin d → ℤ, fP (v₁, v₂) : ℝ) : ℂ) =
        (1 / (((∏ i : Fin d, R i i) * a ^ ((d : ℝ) / 2) : ℝ) : ℂ)) *
          ∑' w₁ : Fin d → ℤ, G (v₂, w₁) := by
    intro v₂
    rw [Complex.ofReal_tsum]
    have hpois1 := complex_tsum_gaussian_upperTriangular d R hR_upper hR_pos ha
      (fun i => (b / a) * primalVec R v₂ i) 0
    have hLHS1 : (∑' v₁ : Fin d → ℤ, ((fP (v₁, v₂) : ℝ) : ℂ)) =
        Complex.exp (((-Real.pi * (Δ / a) * primalSq R v₂ 0 : ℝ) : ℂ)) *
        ∑' v₁ : Fin d → ℤ, Complex.exp (((-Real.pi * a * primalSq R v₁ (fun i => (b / a) * primalVec R v₂ i) : ℝ) : ℂ) +
          ((2 * Real.pi * ∑ j : Fin d, (0 : Fin d → ℝ) j * (v₁ j : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun v₁ => ?_
      rw [hfP_fac v₁ v₂, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
      simp
    rw [hLHS1, hpois1, mul_left_comm, ← tsum_mul_left]
    refine congrArg ((1 / (((∏ i : Fin d, R i i) * a ^ ((d : ℝ) / 2) : ℝ) : ℂ)) * ·) ?_
    refine tsum_congr fun w₁ => ?_
    dsimp only [G]
    have hdot := primalVec_dualCoord_dot d R hR_upper hR_pos v₂ w₁ 0
    have hphase : (∑ i : Fin d, ((b / a) * primalVec R v₂ i) * dualCoord d R w₁ 0 i) =
        ∑ j : Fin d, ((b / a) * (w₁ j : ℝ)) * (v₂ j : ℝ) := by
      have h1 : (∑ i : Fin d, ((b / a) * primalVec R v₂ i) * dualCoord d R w₁ 0 i) =
          (b / a) * ∑ i : Fin d, primalVec R v₂ i * dualCoord d R w₁ 0 i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hdot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp; ring
    rw [hphase]
  simp_rw [hstep1, tsum_mul_left]
  -- Swap sums over v₂ and w₁
  have hG_comm : (∑' v₂ : Fin d → ℤ, ∑' w₁ : Fin d → ℤ, G (v₂, w₁)) =
      ∑' w₁ : Fin d → ℤ, ∑' v₂ : Fin d → ℤ, G (v₂, w₁) := by
    rw [← hG_sum.tsum_prod]
    have hswap : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) => G (q.2, q.1)) :=
      (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).summable_iff.mpr hG_sum
    rw [← hswap.tsum_prod]
    exact ((Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).tsum_eq G).symm
  rw [hG_comm]
  -- Step 2: apply complex Poisson to inner sum over v₂
  have hstep2 : ∀ w₁ : Fin d → ℤ,
      (∑' v₂ : Fin d → ℤ, G (v₂, w₁)) =
        (1 / (((∏ i : Fin d, R i i) * (Δ / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) *
          ∑' w₂ : Fin d → ℤ, ((fD (w₁, w₂) : ℝ) : ℂ) := by
    intro w₁
    have hpois2 := complex_tsum_gaussian_upperTriangular d R hR_upper hR_pos hΔa_pos
      0 (fun j => (b / a) * (w₁ j : ℝ))
    have hLHS2 : (∑' v₂ : Fin d → ℤ, G (v₂, w₁)) =
        Complex.exp (((-Real.pi / a * dualSq R w₁ 0 : ℝ) : ℂ)) *
        ∑' v₂ : Fin d → ℤ, Complex.exp (((-Real.pi * (Δ / a) * primalSq R v₂ 0 : ℝ) : ℂ) +
          ((2 * Real.pi * ∑ j : Fin d, ((b / a) * (w₁ j : ℝ)) * (v₂ j : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun v₂ => ?_
      dsimp only [G]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    rw [hLHS2, hpois2, mul_left_comm, ← tsum_mul_left]
    refine congrArg ((1 / (((∏ i : Fin d, R i i) * (Δ / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) * ·) ?_
    refine tsum_congr fun w₂ => ?_
    rw [hfD_fac w₁ w₂]
    simp [Complex.ofReal_mul, Complex.ofReal_exp]
  simp_rw [hstep2, tsum_mul_left]
  rw [← mul_assoc]
  have hR_split : (∑' w₁ : Fin d → ℤ, ∑' w₂ : Fin d → ℤ, ((fD (w₁, w₂) : ℝ) : ℂ)) =
      ((∑' q : (Fin d → ℤ) × (Fin d → ℤ), fD q : ℝ) : ℂ) := by
    rw [hsumD.tsum_prod, Complex.ofReal_tsum]
    refine tsum_congr fun w₁ => (Complex.ofReal_tsum _).symm
  rw [hR_split]
  have hpre :
      (1 / (((∏ i : Fin d, R i i) * a ^ ((d : ℝ) / 2) : ℝ) : ℂ)) *
        (1 / (((∏ i : Fin d, R i i) * (Δ / a) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
      ((1 / ((∏ i : Fin d, R i i) ^ 2 * Δ ^ ((d : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [one_div_mul_one_div, ← Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    congr 2
    have hrpow : a ^ ((d : ℝ) / 2) * (Δ / a) ^ ((d : ℝ) / 2) = Δ ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow ha.le hΔa_pos.le]
      congr 1; field_simp [ha.ne']
    calc (∏ i : Fin d, R i i) * a ^ ((d : ℝ) / 2) * ((∏ i : Fin d, R i i) * (Δ / a) ^ ((d : ℝ) / 2))
        = (∏ i : Fin d, R i i) ^ 2 * (a ^ ((d : ℝ) / 2) * (Δ / a) ^ ((d : ℝ) / 2)) := by ring
      _ = (∏ i : Fin d, R i i) ^ 2 * Δ ^ ((d : ℝ) / 2) := by rw [hrpow]
  rw [hpre, ← Complex.ofReal_mul]

/-! ## Section 3: Rotated-Laguerre Fourier Eigenfunction Theorem -/

/-- Elementary 1D power-series coefficient uniqueness on `(0, r]`. -/
private theorem power_series_coeff_eq {A B : Nat → ℝ} {r : ℝ} (hr : 0 < r)
    (hA : Summable (fun k => |A k| * r ^ k))
    (hB : Summable (fun k => |B k| * r ^ k))
    (heq : ∀ z : ℝ, 0 < z → z ≤ r → (∑' k, A k * z ^ k) = ∑' k, B k * z ^ k) :
    ∀ k : Nat, A k = B k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let D : Nat → ℝ := fun n => A n - B n
    have hD_sum : Summable (fun n => |D n| * r ^ n) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hA.add hB)
      calc |A n - B n| * r ^ n
          ≤ (|A n| + |B n|) * r ^ n := mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ = |A n| * r ^ n + |B n| * r ^ n := add_mul _ _ _
    have hD_zero_lt : ∀ j < k, D j = 0 := fun j hj => sub_eq_zero.mpr (ih j hj)
    have htail_sum : Summable (fun m => |D (k + 1 + m)| * r ^ m) := by
      have hshift : Summable (fun m => |D (m + (k + 1))| * r ^ (m + (k + 1))) :=
        (summable_nat_add_iff (k + 1)).mpr hD_sum
      have hrk : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
      have hdiv := hshift.mul_right ((r ^ (k + 1))⁻¹)
      refine hdiv.congr fun m => ?_
      rw [add_comm m (k + 1), pow_add]
      field_simp [hrk]
    let M : ℝ := ∑' m, |D (k + 1 + m)| * r ^ m
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ => by positivity
    have hbound : ∀ z : ℝ, 0 < z → z ≤ r → |D k| ≤ z * M := by
      intro z hz0 hzr
      have hAz : Summable (fun n => A n * z ^ n) :=
        Summable.of_norm_bounded hA fun n => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzr n) (abs_nonneg _)
      have hBz : Summable (fun n => B n * z ^ n) :=
        Summable.of_norm_bounded hB fun n => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzr n) (abs_nonneg _)
      have hDz : Summable (fun n => D n * z ^ n) := by
        simpa [D, sub_mul] using hAz.sub hBz
      have hDz_zero : (∑' n, D n * z ^ n) = 0 := by
        have : (fun n => D n * z ^ n) = fun n => A n * z ^ n - B n * z ^ n := by
          ext n; simp [D, sub_mul]
        rw [this, hAz.tsum_sub hBz, heq z hz0 hzr, sub_self]
      rw [← hDz.sum_add_tsum_nat_add (k + 1)] at hDz_zero
      have hhead : (∑ j ∈ Finset.range (k + 1), D j * z ^ j) = D k * z ^ k := by
        rw [Finset.sum_range_succ]
        have hzero : (∑ j ∈ Finset.range k, D j * z ^ j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hD_zero_lt j (Finset.mem_range.mp hj), zero_mul]
        rw [hzero, zero_add]
      rw [hhead] at hDz_zero
      have htail_eq : (∑' m, D (m + (k + 1)) * z ^ (m + (k + 1))) =
          z ^ (k + 1) * ∑' m, D (k + 1 + m) * z ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [add_comm m (k + 1), pow_add]; ring
      rw [htail_eq] at hDz_zero
      have hzk_pos : 0 < z ^ k := pow_pos hz0 k
      have hDk_eq : D k = -(z * ∑' m, D (k + 1 + m) * z ^ m) := by
        have hfac : z ^ k * (D k + z * ∑' m, D (k + 1 + m) * z ^ m) = 0 := by
          rw [← hDz_zero, pow_succ]; ring
        have := (mul_eq_zero.mp hfac).resolve_left hzk_pos.ne'
        linarith
      have htz_sum : Summable (fun m => D (k + 1 + m) * z ^ m) :=
        Summable.of_norm_bounded htail_sum fun m => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzr m) (abs_nonneg _)
      have habs_tail : |∑' m, D (k + 1 + m) * z ^ m| ≤ M := by
        have h1 := norm_tsum_le_tsum_norm htz_sum.norm
        simp only [Real.norm_eq_abs] at h1
        refine h1.trans (htz_sum.norm.tsum_le_tsum (fun m => ?_) htail_sum)
        rw [abs_mul, abs_pow, abs_of_pos hz0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzr m) (abs_nonneg _)
      calc |D k| = |-(z * ∑' m, D (k + 1 + m) * z ^ m)| := by rw [hDk_eq]
        _ = z * |∑' m, D (k + 1 + m) * z ^ m| := by rw [abs_neg, abs_mul, abs_of_pos hz0]
        _ ≤ z * M := mul_le_mul_of_nonneg_left habs_tail hz0.le
    have hDk0 : |D k| ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let z := min r (|D k| / (2 * (M + 1)))
      have hz0 : 0 < z := lt_min hr (div_pos hpos (by linarith))
      have hzr : z ≤ r := min_le_left _ _
      have hz_le : z ≤ |D k| / (2 * (M + 1)) := min_le_right _ _
      have hb := hbound z hz0 hzr
      have hlt : z * M < |D k| := by
        have h1 : z * M ≤ (|D k| / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hz_le hM_nn
        have h2 : (|D k| / (2 * (M + 1))) * M < |D k| := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (M + 1))]
          nlinarith
        exact lt_of_le_of_lt h1 h2
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hDk0)

/-- Rotated first norm-squared `c² u + s² v + 2 c s d_dot`. -/
def rotU (c s u v d_dot : ℝ) : ℝ :=
  c ^ 2 * u + s ^ 2 * v + 2 * c * s * d_dot

/-- Rotated second norm-squared `s² u + c² v - 2 c s d_dot`. -/
def rotV (c s u v d_dot : ℝ) : ℝ :=
  s ^ 2 * u + c ^ 2 * v - 2 * c * s * d_dot

theorem rotU_nonneg {c s u v d_dot : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hcs : d_dot ^ 2 ≤ u * v) :
    0 ≤ rotU c s u v d_dot := by
  unfold rotU
  have h1 : (2 * c * s * d_dot) ^ 2 ≤ (c ^ 2 * u + s ^ 2 * v) ^ 2 := by
    have hsq : 0 ≤ (c ^ 2 * u - s ^ 2 * v) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (c * s)]
  have h2 : 0 ≤ c ^ 2 * u + s ^ 2 * v := by positivity
  nlinarith [sq_abs (2 * c * s * d_dot), abs_le.mp (sq_le_sq.mp h1)]

theorem rotV_nonneg {c s u v d_dot : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hcs : d_dot ^ 2 ≤ u * v) :
    0 ≤ rotV c s u v d_dot := by
  have h := rotU_nonneg (c := s) (s := -c) hu hv hcs
  unfold rotU at h; unfold rotV; linarith

theorem rotU_add_rotV {c s u v d_dot : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rotU c s u v d_dot + rotV c s u v d_dot = u + v := by
  unfold rotU rotV
  linear_combination (u + v) * hcs

private theorem tsum_prod_mul_eq {f g : Nat → ℝ}
    (hf : Summable (fun m => |f m|)) (hg : Summable (fun m => |g m|)) :
    (∑' m : Nat × Nat, f m.1 * g m.2) = (∑' m₁ : Nat, f m₁) * (∑' m₂ : Nat, g m₂) := by
  have hprod_abs : Summable (fun m : Nat × Nat => |f m.1| * |g m.2|) :=
    hf.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hprod : Summable (fun m : Nat × Nat => f m.1 * g m.2) :=
    Summable.of_norm_bounded hprod_abs fun m => by rw [Real.norm_eq_abs, abs_mul]
  rw [hprod.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

private theorem rot_exp_primal_id {c s x y d_dot z₁ z₂ : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (h1z₁ : 1 - z₁ ≠ 0) (h1z₂ : 1 - z₂ ≠ 0) :
    -(rotU c s (2 * Real.pi * x) (2 * Real.pi * y) (2 * Real.pi * d_dot)) * z₁ / (1 - z₁) +
    -(rotV c s (2 * Real.pi * x) (2 * Real.pi * y) (2 * Real.pi * d_dot)) * z₂ / (1 - z₂) +
    -Real.pi * (x + y) =
    -Real.pi * ((c ^ 2 * ((1 + z₁) / (1 - z₁)) + s ^ 2 * ((1 + z₂) / (1 - z₂))) * x +
      2 * (c * s * ((1 + z₁) / (1 - z₁) - (1 + z₂) / (1 - z₂))) * d_dot +
      (s ^ 2 * ((1 + z₁) / (1 - z₁)) + c ^ 2 * ((1 + z₂) / (1 - z₂))) * y) := by
  unfold rotU rotV
  have hxy : x + y = (c ^ 2 + s ^ 2) * (x + y) := by rw [hcs, one_mul]
  conv_lhs => rw [hxy]
  field_simp [h1z₁, h1z₂]
  ring

private theorem rot_exp_dual_id {c s x y d_dot z₁ z₂ : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (h1z₁ : 1 - z₁ ≠ 0) (h1z₂ : 1 - z₂ ≠ 0)
    (h1pz₁ : 1 + z₁ ≠ 0) (h1pz₂ : 1 + z₂ ≠ 0) :
    -(rotU c s (2 * Real.pi * x) (2 * Real.pi * y) (2 * Real.pi * d_dot)) * (-z₁) / (1 + z₁) +
    -(rotV c s (2 * Real.pi * x) (2 * Real.pi * y) (2 * Real.pi * d_dot)) * (-z₂) / (1 + z₂) +
    -Real.pi * (x + y) =
    -Real.pi / (((1 + z₁) / (1 - z₁)) * ((1 + z₂) / (1 - z₂))) *
      ((s ^ 2 * ((1 + z₁) / (1 - z₁)) + c ^ 2 * ((1 + z₂) / (1 - z₂))) * x -
       2 * (c * s * ((1 + z₁) / (1 - z₁) - (1 + z₂) / (1 - z₂))) * d_dot +
       (c ^ 2 * ((1 + z₁) / (1 - z₁)) + s ^ 2 * ((1 + z₂) / (1 - z₂))) * y) := by
  unfold rotU rotV
  have hxy : x + y = (c ^ 2 + s ^ 2) * (x + y) := by rw [hcs, one_mul]
  conv_lhs => rw [hxy]
  field_simp [h1z₁, h1z₂, h1pz₁, h1pz₂]
  ring

private lemma summable_prod_swap {α β : Type*} {F : α × β → ℝ} (hF : Summable F) :
    Summable (fun y : β × α => F (y.2, y.1)) :=
  (Equiv.prodComm β α).summable_iff.mpr hF

private lemma tsum_prod_swap {α β : Type*} (F : α × β → ℝ) :
    (∑' y : β × α, F (y.2, y.1)) = ∑' x : α × β, F x :=
  Equiv.tsum_eq (Equiv.prodComm β α) F

set_option maxHeartbeats 4000000 in
/-- **Rotated-Laguerre `2d`-Dimensional Fourier Eigenfunction Theorem**:
For any rotation `(c, s)` with `c² + s² = 1` and any `(k₁, k₂) : ℕ × ℕ`,
`L_{k₁}^{(d/2-1)}(rotU c s u v d_dot) · L_{k₂}^{(d/2-1)}(rotV c s u v d_dot) · exp(-(u+v)/2)`
is an exact `2d`-dimensional Poisson eigenfunction with eigenvalue `(-1)^(k₁ + k₂)`. -/
theorem rotated_laguerre_poisson_upperTriangular {d : Nat} (hd : 0 < d)
    (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (k₁ k₂ : Nat) :
    let α : ℝ := (d : ℝ) / 2 - 1
    let gP : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p =>
      laguerrePoly α k₁ (rotU c s (2 * Real.pi * primalSq R p.1 0) (2 * Real.pi * primalSq R p.2 0)
          (2 * Real.pi * primalDot R p.1 p.2)) *
      laguerrePoly α k₂ (rotV c s (2 * Real.pi * primalSq R p.1 0) (2 * Real.pi * primalSq R p.2 0)
          (2 * Real.pi * primalDot R p.1 p.2)) *
      Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0))
    let gD : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun q =>
      laguerrePoly α k₁ (rotU c s (2 * Real.pi * dualSq R q.1 0) (2 * Real.pi * dualSq R q.2 0)
          (2 * Real.pi * dualDot R q.1 q.2)) *
      laguerrePoly α k₂ (rotV c s (2 * Real.pi * dualSq R q.1 0) (2 * Real.pi * dualSq R q.2 0)
          (2 * Real.pi * dualDot R q.1 q.2)) *
      Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0))
    Summable gP ∧ Summable gD ∧
    (∑' p, gP p) = ((-1 : ℝ) ^ (k₁ + k₂) / (∏ i : Fin d, R i i) ^ 2) * (∑' q, gD q) := by
  intro α
  have hα : 0 < α + 1 := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    dsimp [α]; linarith
  have hα1 : α + 1 = (d : ℝ) / 2 := by dsimp [α]; ring
  let r : ℝ := 1 / 4
  have hr_pos : 0 < r := by norm_num
  have hdet_pos : 0 < ∏ i : Fin d, R i i := Finset.prod_pos fun i _ => hR_pos i
  let uP : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p =>
    rotU c s (2 * Real.pi * primalSq R p.1 0) (2 * Real.pi * primalSq R p.2 0)
      (2 * Real.pi * primalDot R p.1 p.2)
  let vP : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p =>
    rotV c s (2 * Real.pi * primalSq R p.1 0) (2 * Real.pi * primalSq R p.2 0)
      (2 * Real.pi * primalDot R p.1 p.2)
  let uD : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun q =>
    rotU c s (2 * Real.pi * dualSq R q.1 0) (2 * Real.pi * dualSq R q.2 0)
      (2 * Real.pi * dualDot R q.1 q.2)
  let vD : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun q =>
    rotV c s (2 * Real.pi * dualSq R q.1 0) (2 * Real.pi * dualSq R q.2 0)
      (2 * Real.pi * dualDot R q.1 q.2)
  have huP_nn : ∀ p, 0 ≤ uP p := fun p =>
    rotU_nonneg (by positivity [primalSq_nonneg R p.1 0]) (by positivity [primalSq_nonneg R p.2 0])
      (by have := primalDot_sq_le R p.1 p.2; nlinarith [sq_nonneg (2 * Real.pi)])
  have hvP_nn : ∀ p, 0 ≤ vP p := fun p =>
    rotV_nonneg (by positivity [primalSq_nonneg R p.1 0]) (by positivity [primalSq_nonneg R p.2 0])
      (by have := primalDot_sq_le R p.1 p.2; nlinarith [sq_nonneg (2 * Real.pi)])
  have huD_nn : ∀ q, 0 ≤ uD q := fun q =>
    rotU_nonneg (by positivity [dualSq_nonneg R q.1 0]) (by positivity [dualSq_nonneg R q.2 0])
      (by have := dualDot_sq_le R q.1 q.2; nlinarith [sq_nonneg (2 * Real.pi)])
  have hvD_nn : ∀ q, 0 ≤ vD q := fun q =>
    rotV_nonneg (by positivity [dualSq_nonneg R q.1 0]) (by positivity [dualSq_nonneg R q.2 0])
      (by have := dualDot_sq_le R q.1 q.2; nlinarith [sq_nonneg (2 * Real.pi)])
  have huvP_sum : ∀ p, uP p + vP p = 2 * Real.pi * (primalSq R p.1 0 + primalSq R p.2 0) := fun p => by
    dsimp only [uP, vP]; rw [rotU_add_rotV hcs]; ring
  have huvD_sum : ∀ q, uD q + vD q = 2 * Real.pi * (dualSq R q.1 0 + dualSq R q.2 0) := fun q => by
    dsimp only [uD, vD]; rw [rotU_add_rotV hcs]; ring
  -- Term functions
  let TP : ((Fin d → ℤ) × (Fin d → ℤ)) → Nat → Nat → ℝ := fun p m₁ m₂ =>
    laguerrePoly α m₁ (uP p) * laguerrePoly α m₂ (vP p) *
      Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0))
  let TD : ((Fin d → ℤ) × (Fin d → ℤ)) → Nat → Nat → ℝ := fun q m₁ m₂ =>
    laguerrePoly α m₁ (uD q) * laguerrePoly α m₂ (vD q) *
      Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0))
  -- Joint absolute summability at (r, r) = (1/4, 1/4)
  have hC_pos : (0 : ℝ) < (1 / 3 : ℝ) := by norm_num
  have hP_gauss_13 : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      Real.exp (-Real.pi * (1 / 3 : ℝ) * primalSq R p.1 0) *
      Real.exp (-Real.pi * (1 / 3 : ℝ) * primalSq R p.2 0)) :=
    (primal_gaussian_summable_and_le d R hR_upper hR_pos hC_pos 0).1.mul_of_nonneg
      (primal_gaussian_summable_and_le d R hR_upper hR_pos hC_pos 0).1
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hD_gauss_13 : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) =>
      Real.exp (-Real.pi / (3 : ℝ) * dualSq R q.1 0) *
      Real.exp (-Real.pi / (3 : ℝ) * dualSq R q.2 0)) :=
    (dual_gaussian_summable_and_le d R hR_pos (by norm_num : (0 : ℝ) < 3) 0).1.mul_of_nonneg
      (dual_gaussian_summable_and_le d R hR_pos (by norm_num : (0 : ℝ) < 3) 0).1
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hr1 : |r| < 1 := by norm_num [r]
  have hjointP : Summable (fun x : ((Fin d → ℤ) × (Fin d → ℤ)) × (Nat × Nat) =>
      |TP x.1 x.2.1 x.2.2| * r ^ x.2.1 * r ^ x.2.2) := by
    refine (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨?_, ?_⟩
    · intro p
      have h1 := (laguerre_genfun hα (huP_nn p) hr1).2.2
      have h2 := (laguerre_genfun hα (hvP_nn p) hr1).2.2
      have hmul := (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).mul_right
        (Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0)))
      refine hmul.congr fun m => ?_
      dsimp only [TP]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr_pos]; ring
    · let K : ℝ := (1 / (1 - r) ^ (α + 1)) ^ 2
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun p => ?_)
        (hP_gauss_13.mul_left K)
      have h1 := laguerre_genfun hα (huP_nn p) hr1
      have h2 := laguerre_genfun hα (hvP_nn p) hr1
      have htsum_eq : (∑' m : Nat × Nat, |TP p m.1 m.2| * r ^ m.1 * r ^ m.2) =
          (∑' m₁ : Nat, |laguerrePoly α m₁ (uP p)| * |r| ^ m₁) *
          (∑' m₂ : Nat, |laguerrePoly α m₂ (vP p)| * |r| ^ m₂) *
          Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0)) := by
        have hmul_eq : (∑' m : Nat × Nat, |TP p m.1 m.2| * r ^ m.1 * r ^ m.2) =
            (∑' m : Nat × Nat, (|laguerrePoly α m.1 (uP p)| * |r| ^ m.1) *
              (|laguerrePoly α m.2 (vP p)| * |r| ^ m.2)) *
            Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0)) := by
          rw [← tsum_mul_right]
          refine tsum_congr fun m => ?_
          dsimp only [TP]
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr_pos]; ring
        rw [hmul_eq, tsum_prod_mul_eq
          (h1.2.2.congr fun k => (abs_of_nonneg (by positivity)).symm)
          (h2.2.2.congr fun k => (abs_of_nonneg (by positivity)).symm)]
      rw [htsum_eq]
      have hprod_le := mul_le_mul h1.2.1 h2.2.1 (tsum_nonneg fun _ => by positivity) (by positivity)
      calc _ ≤ ((1 / (1 - |r|) ^ (α + 1)) * Real.exp (uP p * |r| / (1 - |r|))) *
                ((1 / (1 - |r|) ^ (α + 1)) * Real.exp (vP p * |r| / (1 - |r|))) *
                Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0)) :=
              mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
        _ = K * (Real.exp (-Real.pi * (1 / 3 : ℝ) * primalSq R p.1 0) *
                 Real.exp (-Real.pi * (1 / 3 : ℝ) * primalSq R p.2 0)) := by
            rw [abs_of_pos hr_pos]
            have hexp : Real.exp (uP p * r / (1 - r)) * Real.exp (vP p * r / (1 - r)) *
                Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0)) =
                Real.exp (-Real.pi * (1 / 3 : ℝ) * primalSq R p.1 0) *
                Real.exp (-Real.pi * (1 / 3 : ℝ) * primalSq R p.2 0) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1
              have hfrac : uP p * r / (1 - r) + vP p * r / (1 - r) = (1 / 3 : ℝ) * (uP p + vP p) := by
                dsimp only [r]; ring
              rw [hfrac, huvP_sum p]; ring
            dsimp only [K]
            calc (1 / (1 - r) ^ (α + 1) * Real.exp (uP p * r / (1 - r))) *
                  (1 / (1 - r) ^ (α + 1) * Real.exp (vP p * r / (1 - r))) *
                  Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0))
                = (1 / (1 - r) ^ (α + 1)) ^ 2 *
                  (Real.exp (uP p * r / (1 - r)) * Real.exp (vP p * r / (1 - r)) *
                   Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0))) := by ring
              _ = _ := by rw [hexp]
  have hjointD : Summable (fun x : ((Fin d → ℤ) × (Fin d → ℤ)) × (Nat × Nat) =>
      |TD x.1 x.2.1 x.2.2| * r ^ x.2.1 * r ^ x.2.2) := by
    refine (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨?_, ?_⟩
    · intro q
      have h1 := (laguerre_genfun hα (huD_nn q) hr1).2.2
      have h2 := (laguerre_genfun hα (hvD_nn q) hr1).2.2
      have hmul := (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).mul_right
        (Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0)))
      refine hmul.congr fun m => ?_
      dsimp only [TD]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr_pos]; ring
    · let K : ℝ := (1 / (1 - r) ^ (α + 1)) ^ 2
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) (fun q => ?_)
        (hD_gauss_13.mul_left K)
      have h1 := laguerre_genfun hα (huD_nn q) hr1
      have h2 := laguerre_genfun hα (hvD_nn q) hr1
      have htsum_eq : (∑' m : Nat × Nat, |TD q m.1 m.2| * r ^ m.1 * r ^ m.2) =
          (∑' m₁ : Nat, |laguerrePoly α m₁ (uD q)| * |r| ^ m₁) *
          (∑' m₂ : Nat, |laguerrePoly α m₂ (vD q)| * |r| ^ m₂) *
          Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0)) := by
        have hmul_eq : (∑' m : Nat × Nat, |TD q m.1 m.2| * r ^ m.1 * r ^ m.2) =
            (∑' m : Nat × Nat, (|laguerrePoly α m.1 (uD q)| * |r| ^ m.1) *
              (|laguerrePoly α m.2 (vD q)| * |r| ^ m.2)) *
            Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0)) := by
          rw [← tsum_mul_right]
          refine tsum_congr fun m => ?_
          dsimp only [TD]
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr_pos]; ring
        rw [hmul_eq, tsum_prod_mul_eq
          (h1.2.2.congr fun k => (abs_of_nonneg (by positivity)).symm)
          (h2.2.2.congr fun k => (abs_of_nonneg (by positivity)).symm)]
      rw [htsum_eq]
      have hprod_le := mul_le_mul h1.2.1 h2.2.1 (tsum_nonneg fun _ => by positivity) (by positivity)
      calc _ ≤ ((1 / (1 - |r|) ^ (α + 1)) * Real.exp (uD q * |r| / (1 - |r|))) *
                ((1 / (1 - |r|) ^ (α + 1)) * Real.exp (vD q * |r| / (1 - |r|))) *
                Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0)) :=
              mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
        _ = K * (Real.exp (-Real.pi / (3 : ℝ) * dualSq R q.1 0) *
                 Real.exp (-Real.pi / (3 : ℝ) * dualSq R q.2 0)) := by
            rw [abs_of_pos hr_pos]
            have hexp : Real.exp (uD q * r / (1 - r)) * Real.exp (vD q * r / (1 - r)) *
                Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0)) =
                Real.exp (-Real.pi / (3 : ℝ) * dualSq R q.1 0) *
                Real.exp (-Real.pi / (3 : ℝ) * dualSq R q.2 0) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1
              have hfrac : uD q * r / (1 - r) + vD q * r / (1 - r) = (1 / 3 : ℝ) * (uD q + vD q) := by
                dsimp only [r]; ring
              rw [hfrac, huvD_sum q]; ring
            dsimp only [K]
            calc (1 / (1 - r) ^ (α + 1) * Real.exp (uD q * r / (1 - r))) *
                  (1 / (1 - r) ^ (α + 1) * Real.exp (vD q * r / (1 - r))) *
                  Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0))
                = (1 / (1 - r) ^ (α + 1)) ^ 2 *
                  (Real.exp (uD q * r / (1 - r)) * Real.exp (vD q * r / (1 - r)) *
                   Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0))) := by ring
              _ = _ := by rw [hexp]
  -- Swap product to (Nat × Nat) × ((Fin d → ℤ) × (Fin d → ℤ))
  have hjp_swap : Summable (fun x : (Nat × Nat) × ((Fin d → ℤ) × (Fin d → ℤ)) =>
      |TP x.2 x.1.1 x.1.2| * r ^ x.1.1 * r ^ x.1.2) :=
    (Equiv.prodComm (Nat × Nat) ((Fin d → ℤ) × (Fin d → ℤ))).summable_iff.mpr hjointP
  have hjd_swap : Summable (fun x : (Nat × Nat) × ((Fin d → ℤ) × (Fin d → ℤ)) =>
      |TD x.2 x.1.1 x.1.2| * r ^ x.1.1 * r ^ x.1.2) :=
    (Equiv.prodComm (Nat × Nat) ((Fin d → ℤ) × (Fin d → ℤ))).summable_iff.mpr hjointD
  -- Per-(m₁, m₂) summability
  have hTP_sum : ∀ m₁ m₂ : Nat, Summable (fun p => TP p m₁ m₂) := by
    intro m₁ m₂
    have hfac := hjp_swap.prod_factor (m₁, m₂)
    have hdiv := hfac.mul_right ((r ^ m₁ * r ^ m₂)⁻¹)
    refine Summable.of_norm (hdiv.congr fun p => ?_)
    rw [Real.norm_eq_abs]
    have hrne : r ^ m₁ * r ^ m₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hr_pos.ne') (pow_ne_zero _ hr_pos.ne')
    field_simp [hrne]
  have hTD_sum : ∀ m₁ m₂ : Nat, Summable (fun q => TD q m₁ m₂) := by
    intro m₁ m₂
    have hfac := hjd_swap.prod_factor (m₁, m₂)
    have hdiv := hfac.mul_right ((r ^ m₁ * r ^ m₂)⁻¹)
    refine Summable.of_norm (hdiv.congr fun q => ?_)
    rw [Real.norm_eq_abs]
    have hrne : r ^ m₁ * r ^ m₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hr_pos.ne') (pow_ne_zero _ hr_pos.ne')
    field_simp [hrne]
  -- Define 2D coefficient tables A(m₁, m₂) and B(m₁, m₂)
  let A : Nat → Nat → ℝ := fun m₁ m₂ => ∑' p, TP p m₁ m₂
  let B : Nat → Nat → ℝ := fun m₁ m₂ =>
    ((-1 : ℝ) ^ (m₁ + m₂) / (∏ i : Fin d, R i i) ^ 2) * ∑' q, TD q m₁ m₂
  have hA_joint : Summable (fun m : Nat × Nat => |A m.1 m.2| * r ^ m.1 * r ^ m.2) := by
    have houter : Summable (fun m : Nat × Nat => ∑' p, |TP p m.1 m.2| * r ^ m.1 * r ^ m.2) :=
      ((summable_prod_of_nonneg (fun _ => by positivity)).mp hjp_swap).2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) houter
    have hnorm : |∑' p, TP p m.1 m.2| ≤ ∑' p, |TP p m.1 m.2| := by
      have h1 := norm_tsum_le_tsum_norm (hTP_sum m.1 m.2).norm
      simpa only [Real.norm_eq_abs] using h1
    have hts : (∑' p, |TP p m.1 m.2| * r ^ m.1 * r ^ m.2) =
        (∑' p, |TP p m.1 m.2|) * r ^ m.1 * r ^ m.2 := by
      rw [tsum_mul_right, tsum_mul_right]
    change |∑' p, TP p m.1 m.2| * r ^ m.1 * r ^ m.2 ≤ ∑' p, |TP p m.1 m.2| * r ^ m.1 * r ^ m.2
    rw [hts]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (by positivity)) (by positivity)
  have hB_joint : Summable (fun m : Nat × Nat => |B m.1 m.2| * r ^ m.1 * r ^ m.2) := by
    have houter : Summable (fun m : Nat × Nat => ∑' q, |TD q m.1 m.2| * r ^ m.1 * r ^ m.2) :=
      ((summable_prod_of_nonneg (fun _ => by positivity)).mp hjd_swap).2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (houter.mul_left (1 / (∏ i : Fin d, R i i) ^ 2))
    dsimp only [B]
    have hnorm : |∑' q, TD q m.1 m.2| ≤ ∑' q, |TD q m.1 m.2| := by
      have h1 := norm_tsum_le_tsum_norm (hTD_sum m.1 m.2).norm
      simpa only [Real.norm_eq_abs] using h1
    have hBabs : |(-1 : ℝ) ^ (m.1 + m.2) / (∏ i : Fin d, R i i) ^ 2 * ∑' q, TD q m.1 m.2| =
        (1 / (∏ i : Fin d, R i i) ^ 2) * |∑' q, TD q m.1 m.2| := by
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (sq_pos_of_pos hdet_pos)]
    have hts : (∑' q, |TD q m.1 m.2| * r ^ m.1 * r ^ m.2) =
        (∑' q, |TD q m.1 m.2|) * r ^ m.1 * r ^ m.2 := by
      rw [tsum_mul_right, tsum_mul_right]
    change |(-1 : ℝ) ^ (m.1 + m.2) / (∏ i : Fin d, R i i) ^ 2 * ∑' q, TD q m.1 m.2| * r ^ m.1 * r ^ m.2 ≤
      (1 / (∏ i : Fin d, R i i) ^ 2) * ∑' q, |TD q m.1 m.2| * r ^ m.1 * r ^ m.2
    rw [hBabs, hts]
    calc (1 / (∏ i : Fin d, R i i) ^ 2) * |∑' q, TD q m.1 m.2| * r ^ m.1 * r ^ m.2
        = (1 / (∏ i : Fin d, R i i) ^ 2) * (|∑' q, TD q m.1 m.2| * r ^ m.1 * r ^ m.2) := by ring
      _ ≤ (1 / (∏ i : Fin d, R i i) ^ 2) * ((∑' q, |TD q m.1 m.2|) * r ^ m.1 * r ^ m.2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (by positivity)) (by positivity))
            (by positivity)
  -- Generating function identity for all z₁, z₂ ∈ (0, r]
  have hgen_eq : ∀ z₁ z₂ : ℝ, 0 < z₁ → z₁ ≤ r → 0 < z₂ → z₂ ≤ r →
      (∑' m₁ : Nat, (∑' m₂ : Nat, A m₁ m₂ * z₂ ^ m₂) * z₁ ^ m₁) =
        ∑' m₁ : Nat, (∑' m₂ : Nat, B m₁ m₂ * z₂ ^ m₂) * z₁ ^ m₁ := by
    intro z₁ z₂ hz₁0 hz₁r hz₂0 hz₂r
    have hz₁_le : z₁ ≤ 1 / 4 := hz₁r
    have hz₂_le : z₂ ≤ 1 / 4 := hz₂r
    have hz₁_abs : |z₁| < 1 := by rw [abs_of_pos hz₁0]; linarith
    have hz₂_abs : |z₂| < 1 := by rw [abs_of_pos hz₂0]; linarith
    have hnz₁_abs : |-z₁| < 1 := by simpa using hz₁_abs
    have hnz₂_abs : |-z₂| < 1 := by simpa using hz₂_abs
    have h1z₁ : 0 < 1 - z₁ := by linarith
    have h1z₂ : 0 < 1 - z₂ := by linarith
    have h1pz₁ : 0 < 1 + z₁ := by linarith
    have h1pz₂ : 0 < 1 + z₂ := by linarith
    let t₁ : ℝ := (1 + z₁) / (1 - z₁)
    let t₂ : ℝ := (1 + z₂) / (1 - z₂)
    have ht₁ : 0 < t₁ := div_pos h1pz₁ h1z₁
    have ht₂ : 0 < t₂ := div_pos h1pz₂ h1z₂
    let am : ℝ := c ^ 2 * t₁ + s ^ 2 * t₂
    let bm : ℝ := c * s * (t₁ - t₂)
    let cm : ℝ := s ^ 2 * t₁ + c ^ 2 * t₂
    have ham_pos : 0 < am := by
      dsimp only [am]
      have h1 : 0 ≤ c ^ 2 := sq_nonneg c
      have h2 : 0 ≤ s ^ 2 := sq_nonneg s
      by_cases hc0 : c = 0
      · have hs1 : s ^ 2 = 1 := by rw [hc0] at hcs; linarith
        rw [hc0, hs1]; linarith
      · have hcpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
        nlinarith
    have hΔ_eq : am * cm - bm ^ 2 = t₁ * t₂ := by
      dsimp only [am, bm, cm]
      have h1 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs]; norm_num
      linear_combination t₁ * t₂ * h1
    have hΔ_pos : 0 < am * cm - bm ^ 2 := by rw [hΔ_eq]; exact mul_pos ht₁ ht₂
    -- Evaluate LHS by Fubini
    let FP : ((Fin d → ℤ) × (Fin d → ℤ)) × (Nat × Nat) → ℝ :=
      fun x => TP x.1 x.2.1 x.2.2 * z₁ ^ x.2.1 * z₂ ^ x.2.2
    have hFP_sum : Summable FP :=
      Summable.of_norm_bounded hjointP fun x => by
        dsimp only [FP]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hz₁0, abs_of_pos hz₂0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁0.le hz₁r _) (abs_nonneg _))
          (pow_le_pow_left₀ hz₂0.le hz₂r _) (by positivity) (by positivity)
    have hFP_swap : Summable (fun y : (Nat × Nat) × ((Fin d → ℤ) × (Fin d → ℤ)) => FP (y.2, y.1)) :=
      summable_prod_swap hFP_sum
    have hA_z_sum : Summable (fun m : Nat × Nat => A m.1 m.2 * z₁ ^ m.1 * z₂ ^ m.2) :=
      Summable.of_norm_bounded hA_joint fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hz₁0, abs_of_pos hz₂0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁0.le hz₁r _) (abs_nonneg _))
          (pow_le_pow_left₀ hz₂0.le hz₂r _) (by positivity) (by positivity)
    have hLHS : (∑' m₁ : Nat, (∑' m₂ : Nat, A m₁ m₂ * z₂ ^ m₂) * z₁ ^ m₁) =
        (1 / ((1 - z₁) ^ ((d : ℝ) / 2) * (1 - z₂) ^ ((d : ℝ) / 2))) *
          ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
            Real.exp (-Real.pi * (am * primalSq R p.1 0 + 2 * bm * primalDot R p.1 p.2 + cm * primalSq R p.2 0)) := by
      have h1 : (∑' m₁ : Nat, (∑' m₂ : Nat, A m₁ m₂ * z₂ ^ m₂) * z₁ ^ m₁) =
          ∑' m : Nat × Nat, A m.1 m.2 * z₁ ^ m.1 * z₂ ^ m.2 := by
        rw [hA_z_sum.tsum_prod]
        refine tsum_congr fun m₁ => ?_
        rw [← tsum_mul_right]
        refine tsum_congr fun m₂ => by ring
      have h2 : (∑' m : Nat × Nat, A m.1 m.2 * z₁ ^ m.1 * z₂ ^ m.2) =
          ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ∑' m : Nat × Nat, FP (p, m) := by
        have h2a : (∑' m : Nat × Nat, A m.1 m.2 * z₁ ^ m.1 * z₂ ^ m.2) =
            ∑' m : Nat × Nat, ∑' p : (Fin d → ℤ) × (Fin d → ℤ), FP (p, m) := by
          refine tsum_congr fun m => ?_
          dsimp only [A, FP]; rw [← tsum_mul_right, ← tsum_mul_right]
        have hswap : (∑' y : (Nat × Nat) × ((Fin d → ℤ) × (Fin d → ℤ)), FP (y.2, y.1)) = ∑' x, FP x :=
          tsum_prod_swap FP
        rw [h2a, ← hFP_swap.tsum_prod, hswap, hFP_sum.tsum_prod]
      rw [h1, h2, ← tsum_mul_left]
      refine tsum_congr fun p => ?_
      have hg1 := laguerre_genfun hα (huP_nn p) hz₁_abs
      have hg2 := laguerre_genfun hα (hvP_nn p) hz₂_abs
      have hrew : (∑' m : Nat × Nat, FP (p, m)) =
          (∑' m₁, laguerrePoly α m₁ (uP p) * z₁ ^ m₁) *
          (∑' m₂, laguerrePoly α m₂ (vP p) * z₂ ^ m₂) *
          Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0)) := by
        have hmul_eq : (∑' m : Nat × Nat, FP (p, m)) =
            (∑' m : Nat × Nat, (laguerrePoly α m.1 (uP p) * z₁ ^ m.1) *
              (laguerrePoly α m.2 (vP p) * z₂ ^ m.2)) *
            Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0)) := by
          rw [← tsum_mul_right]
          refine tsum_congr fun m => by dsimp only [FP, TP]; ring
        have h1s : Summable fun k => |laguerrePoly α k (uP p) * z₁ ^ k| :=
          hg1.2.2.congr fun k => (by rw [abs_mul, abs_pow] : |laguerrePoly α k (uP p) * z₁ ^ k| = _).symm
        have h2s : Summable fun k => |laguerrePoly α k (vP p) * z₂ ^ k| :=
          hg2.2.2.congr fun k => (by rw [abs_mul, abs_pow] : |laguerrePoly α k (vP p) * z₂ ^ k| = _).symm
        rw [hmul_eq, tsum_prod_mul_eq h1s h2s]
      rw [hrew, hg1.1.tsum_eq, hg2.1.tsum_eq, hα1]
      have hexp_eq :
          Real.exp (-uP p * z₁ / (1 - z₁)) * Real.exp (-vP p * z₂ / (1 - z₂)) *
            Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0)) =
          Real.exp (-Real.pi * (am * primalSq R p.1 0 + 2 * bm * primalDot R p.1 p.2 + cm * primalSq R p.2 0)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (rot_exp_primal_id hcs h1z₁.ne' h1z₂.ne')
      calc (1 / (1 - z₁) ^ ((d : ℝ) / 2) * Real.exp (-uP p * z₁ / (1 - z₁))) *
            (1 / (1 - z₂) ^ ((d : ℝ) / 2) * Real.exp (-vP p * z₂ / (1 - z₂))) *
            Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0))
          = (1 / ((1 - z₁) ^ ((d : ℝ) / 2) * (1 - z₂) ^ ((d : ℝ) / 2))) *
            (Real.exp (-uP p * z₁ / (1 - z₁)) * Real.exp (-vP p * z₂ / (1 - z₂)) *
             Real.exp (-Real.pi * (primalSq R p.1 0 + primalSq R p.2 0))) := by ring
        _ = _ := by rw [hexp_eq]
    -- Evaluate RHS by Fubini
    let FD : ((Fin d → ℤ) × (Fin d → ℤ)) × (Nat × Nat) → ℝ :=
      fun x => TD x.1 x.2.1 x.2.2 * (-z₁) ^ x.2.1 * (-z₂) ^ x.2.2
    have hFD_sum : Summable FD :=
      Summable.of_norm_bounded hjointD fun x => by
        dsimp only [FD]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_neg,
            abs_of_pos hz₁0, abs_of_pos hz₂0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁0.le hz₁r _) (abs_nonneg _))
          (pow_le_pow_left₀ hz₂0.le hz₂r _) (by positivity) (by positivity)
    have hFD_swap : Summable (fun y : (Nat × Nat) × ((Fin d → ℤ) × (Fin d → ℤ)) => FD (y.2, y.1)) :=
      summable_prod_swap hFD_sum
    have hB_z_sum : Summable (fun m : Nat × Nat => B m.1 m.2 * z₁ ^ m.1 * z₂ ^ m.2) :=
      Summable.of_norm_bounded hB_joint fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hz₁0, abs_of_pos hz₂0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁0.le hz₁r _) (abs_nonneg _))
          (pow_le_pow_left₀ hz₂0.le hz₂r _) (by positivity) (by positivity)
    have hRHS : (∑' m₁ : Nat, (∑' m₂ : Nat, B m₁ m₂ * z₂ ^ m₂) * z₁ ^ m₁) =
        (1 / ((∏ i : Fin d, R i i) ^ 2 * ((1 + z₁) ^ ((d : ℝ) / 2) * (1 + z₂) ^ ((d : ℝ) / 2)))) *
          ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
            Real.exp (-Real.pi / (am * cm - bm ^ 2) *
              (cm * dualSq R q.1 0 - 2 * bm * dualDot R q.1 q.2 + am * dualSq R q.2 0)) := by
      have h1 : (∑' m₁ : Nat, (∑' m₂ : Nat, B m₁ m₂ * z₂ ^ m₂) * z₁ ^ m₁) =
          ∑' m : Nat × Nat, B m.1 m.2 * z₁ ^ m.1 * z₂ ^ m.2 := by
        rw [hB_z_sum.tsum_prod]
        refine tsum_congr fun m₁ => ?_
        rw [← tsum_mul_right]
        refine tsum_congr fun m₂ => by ring
      have h2 : (∑' m : Nat × Nat, B m.1 m.2 * z₁ ^ m.1 * z₂ ^ m.2) =
          (1 / (∏ i : Fin d, R i i) ^ 2) *
            ∑' q : (Fin d → ℤ) × (Fin d → ℤ), ∑' m : Nat × Nat, FD (q, m) := by
        have h2a : (∑' m : Nat × Nat, B m.1 m.2 * z₁ ^ m.1 * z₂ ^ m.2) =
            (1 / (∏ i : Fin d, R i i) ^ 2) *
              ∑' m : Nat × Nat, ∑' q : (Fin d → ℤ) × (Fin d → ℤ), FD (q, m) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m => ?_
          dsimp only [B, FD]
          have hsign : ((-1 : ℝ) ^ (m.1 + m.2) / (∏ i : Fin d, R i i) ^ 2) *
              (∑' q, TD q m.1 m.2) * z₁ ^ m.1 * z₂ ^ m.2 =
              (1 / (∏ i : Fin d, R i i) ^ 2) *
              ((∑' q, TD q m.1 m.2) * (-z₁) ^ m.1 * (-z₂) ^ m.2) := by
            rw [pow_add, neg_eq_neg_one_mul z₁, neg_eq_neg_one_mul z₂, mul_pow, mul_pow]; ring
          rw [hsign, ← tsum_mul_right, ← tsum_mul_right]
        have hswap : (∑' y : (Nat × Nat) × ((Fin d → ℤ) × (Fin d → ℤ)), FD (y.2, y.1)) = ∑' x, FD x :=
          tsum_prod_swap FD
        rw [h2a, ← hFD_swap.tsum_prod, hswap, hFD_sum.tsum_prod]
      rw [h1, h2]
      have h3 : (∑' q : (Fin d → ℤ) × (Fin d → ℤ), ∑' m : Nat × Nat, FD (q, m)) =
          (1 / ((1 + z₁) ^ ((d : ℝ) / 2) * (1 + z₂) ^ ((d : ℝ) / 2))) *
            ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
              Real.exp (-Real.pi / (am * cm - bm ^ 2) *
                (cm * dualSq R q.1 0 - 2 * bm * dualDot R q.1 q.2 + am * dualSq R q.2 0)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun q => ?_
        have hg1 := laguerre_genfun hα (huD_nn q) hnz₁_abs
        have hg2 := laguerre_genfun hα (hvD_nn q) hnz₂_abs
        have hrew : (∑' m : Nat × Nat, FD (q, m)) =
            (∑' m₁, laguerrePoly α m₁ (uD q) * (-z₁) ^ m₁) *
            (∑' m₂, laguerrePoly α m₂ (vD q) * (-z₂) ^ m₂) *
            Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0)) := by
          have hmul_eq : (∑' m : Nat × Nat, FD (q, m)) =
              (∑' m : Nat × Nat, (laguerrePoly α m.1 (uD q) * (-z₁) ^ m.1) *
                (laguerrePoly α m.2 (vD q) * (-z₂) ^ m.2)) *
              Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0)) := by
            rw [← tsum_mul_right]
            refine tsum_congr fun m => by dsimp only [FD, TD]; ring
          have h1s : Summable fun k => |laguerrePoly α k (uD q) * (-z₁) ^ k| :=
            hg1.2.2.congr fun k => (by rw [abs_mul, abs_pow] : |laguerrePoly α k (uD q) * (-z₁) ^ k| = _).symm
          have h2s : Summable fun k => |laguerrePoly α k (vD q) * (-z₂) ^ k| :=
            hg2.2.2.congr fun k => (by rw [abs_mul, abs_pow] : |laguerrePoly α k (vD q) * (-z₂) ^ k| = _).symm
          rw [hmul_eq, tsum_prod_mul_eq h1s h2s]
        rw [hrew, hg1.1.tsum_eq, hg2.1.tsum_eq, hα1, sub_neg_eq_add, sub_neg_eq_add]
        have hexp_eq :
            Real.exp (-uD q * -z₁ / (1 + z₁)) * Real.exp (-vD q * -z₂ / (1 + z₂)) *
              Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0)) =
            Real.exp (-Real.pi / (am * cm - bm ^ 2) *
              (cm * dualSq R q.1 0 - 2 * bm * dualDot R q.1 q.2 + am * dualSq R q.2 0)) := by
          rw [← Real.exp_add, ← Real.exp_add, hΔ_eq]
          exact congrArg Real.exp (rot_exp_dual_id hcs h1z₁.ne' h1z₂.ne' h1pz₁.ne' h1pz₂.ne')
        calc (1 / (1 + z₁) ^ ((d : ℝ) / 2) * Real.exp (-uD q * -z₁ / (1 + z₁))) *
              (1 / (1 + z₂) ^ ((d : ℝ) / 2) * Real.exp (-vD q * -z₂ / (1 + z₂))) *
              Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0))
            = (1 / ((1 + z₁) ^ ((d : ℝ) / 2) * (1 + z₂) ^ ((d : ℝ) / 2))) *
              (Real.exp (-uD q * -z₁ / (1 + z₁)) * Real.exp (-vD q * -z₂ / (1 + z₂)) *
               Real.exp (-Real.pi * (dualSq R q.1 0 + dualSq R q.2 0))) := by ring
          _ = _ := by rw [hexp_eq]
      rw [h3, ← mul_assoc, one_div_mul_one_div]
    rw [hLHS, hRHS, (coupled_gaussian_poisson_upperTriangular R hR_upper hR_pos ham_pos hΔ_pos).2.2,
        ← mul_assoc]
    congr 1
    rw [one_div_mul_one_div]
    congr 1
    rw [hΔ_eq]
    have ht12 : (t₁ * t₂) ^ ((d : ℝ) / 2) =
        ((1 + z₁) ^ ((d : ℝ) / 2) * (1 + z₂) ^ ((d : ℝ) / 2)) /
        ((1 - z₁) ^ ((d : ℝ) / 2) * (1 - z₂) ^ ((d : ℝ) / 2)) := by
      dsimp only [t₁, t₂]
      rw [Real.mul_rpow ht₁.le ht₂.le, Real.div_rpow h1pz₁.le h1z₁.le, Real.div_rpow h1pz₂.le h1z₂.le,
          div_mul_div_comm]
    rw [ht12]
    have hden1 : (1 - z₁) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1z₁ _).ne'
    have hden2 : (1 - z₂) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1z₂ _).ne'
    field_simp [hden1, hden2]
  -- Extract coefficient k₁ in z₁ (for any fixed z₂ ∈ (0, r]), then k₂ in z₂!
  have hstep_k1 : ∀ z₂ : ℝ, 0 < z₂ → z₂ ≤ r →
      (∑' m₂ : Nat, A k₁ m₂ * z₂ ^ m₂) = ∑' m₂ : Nat, B k₁ m₂ * z₂ ^ m₂ := by
    intro z₂ hz₂0 hz₂r
    have hA_m1 : Summable (fun m₁ : Nat => |∑' m₂ : Nat, A m₁ m₂ * z₂ ^ m₂| * r ^ m₁) := by
      have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hA_joint).2
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m₁ => ?_) houter
      have hrow : Summable (fun m₂ : Nat => A m₁ m₂ * z₂ ^ m₂) := by
        have hfac := hA_joint.prod_factor m₁
        have hdiv := hfac.mul_right ((r ^ m₁)⁻¹)
        refine Summable.of_norm_bounded hdiv fun m₂ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz₂0]
        have hrne : r ^ m₁ ≠ 0 := pow_ne_zero _ hr_pos.ne'
        have hrew : |A m₁ m₂| * r ^ m₁ * r ^ m₂ * (r ^ m₁)⁻¹ = |A m₁ m₂| * r ^ m₂ := by
          field_simp [hrne]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₂0.le hz₂r m₂) (abs_nonneg _)
      have htsum_le : |∑' m₂ : Nat, A m₁ m₂ * z₂ ^ m₂| ≤ ∑' m₂ : Nat, |A m₁ m₂| * r ^ m₂ := by
        have h1 := norm_tsum_le_tsum_norm hrow.norm
        simp only [Real.norm_eq_abs] at h1
        have hdom : Summable (fun m₂ : Nat => |A m₁ m₂| * r ^ m₂) := by
          have hfac := hA_joint.prod_factor m₁
          have hdiv := hfac.mul_right ((r ^ m₁)⁻¹)
          refine hdiv.congr fun m₂ => ?_
          have hrne : r ^ m₁ ≠ 0 := pow_ne_zero _ hr_pos.ne'
          field_simp [hrne]
        refine h1.trans (hrow.norm.tsum_le_tsum (fun m₂ => ?_) hdom)
        rw [abs_mul, abs_pow, abs_of_pos hz₂0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₂0.le hz₂r m₂) (abs_nonneg _)
      calc |∑' m₂ : Nat, A m₁ m₂ * z₂ ^ m₂| * r ^ m₁
          ≤ (∑' m₂ : Nat, |A m₁ m₂| * r ^ m₂) * r ^ m₁ :=
            mul_le_mul_of_nonneg_right htsum_le (by positivity)
        _ = ∑' m₂ : Nat, |A m₁ m₂| * r ^ m₁ * r ^ m₂ := by
            rw [← tsum_mul_right]; refine tsum_congr fun m₂ => by ring
    have hB_m1 : Summable (fun m₁ : Nat => |∑' m₂ : Nat, B m₁ m₂ * z₂ ^ m₂| * r ^ m₁) := by
      have houter := ((summable_prod_of_nonneg (fun _ => by positivity)).mp hB_joint).2
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m₁ => ?_) houter
      have hrow : Summable (fun m₂ : Nat => B m₁ m₂ * z₂ ^ m₂) := by
        have hfac := hB_joint.prod_factor m₁
        have hdiv := hfac.mul_right ((r ^ m₁)⁻¹)
        refine Summable.of_norm_bounded hdiv fun m₂ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz₂0]
        have hrne : r ^ m₁ ≠ 0 := pow_ne_zero _ hr_pos.ne'
        have hrew : |B m₁ m₂| * r ^ m₁ * r ^ m₂ * (r ^ m₁)⁻¹ = |B m₁ m₂| * r ^ m₂ := by
          field_simp [hrne]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₂0.le hz₂r m₂) (abs_nonneg _)
      have htsum_le : |∑' m₂ : Nat, B m₁ m₂ * z₂ ^ m₂| ≤ ∑' m₂ : Nat, |B m₁ m₂| * r ^ m₂ := by
        have h1 := norm_tsum_le_tsum_norm hrow.norm
        simp only [Real.norm_eq_abs] at h1
        have hdom : Summable (fun m₂ : Nat => |B m₁ m₂| * r ^ m₂) := by
          have hfac := hB_joint.prod_factor m₁
          have hdiv := hfac.mul_right ((r ^ m₁)⁻¹)
          refine hdiv.congr fun m₂ => ?_
          have hrne : r ^ m₁ ≠ 0 := pow_ne_zero _ hr_pos.ne'
          field_simp [hrne]
        refine h1.trans (hrow.norm.tsum_le_tsum (fun m₂ => ?_) hdom)
        rw [abs_mul, abs_pow, abs_of_pos hz₂0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₂0.le hz₂r m₂) (abs_nonneg _)
      calc |∑' m₂ : Nat, B m₁ m₂ * z₂ ^ m₂| * r ^ m₁
          ≤ (∑' m₂ : Nat, |B m₁ m₂| * r ^ m₂) * r ^ m₁ :=
            mul_le_mul_of_nonneg_right htsum_le (by positivity)
        _ = ∑' m₂ : Nat, |B m₁ m₂| * r ^ m₁ * r ^ m₂ := by
            rw [← tsum_mul_right]; refine tsum_congr fun m₂ => by ring
    exact power_series_coeff_eq hr_pos hA_m1 hB_m1 (fun z₁ hz₁0 hz₁r => hgen_eq z₁ z₂ hz₁0 hz₁r hz₂0 hz₂r) k₁
  have hA_m2 : Summable (fun m₂ : Nat => |A k₁ m₂| * r ^ m₂) := by
    have hfac := hA_joint.prod_factor k₁
    have hdiv := hfac.mul_right ((r ^ k₁)⁻¹)
    refine hdiv.congr fun m₂ => ?_
    have hrne : r ^ k₁ ≠ 0 := pow_ne_zero _ hr_pos.ne'
    field_simp [hrne]
  have hB_m2 : Summable (fun m₂ : Nat => |B k₁ m₂| * r ^ m₂) := by
    have hfac := hB_joint.prod_factor k₁
    have hdiv := hfac.mul_right ((r ^ k₁)⁻¹)
    refine hdiv.congr fun m₂ => ?_
    have hrne : r ^ k₁ ≠ 0 := pow_ne_zero _ hr_pos.ne'
    field_simp [hrne]
  exact ⟨hTP_sum k₁ k₂, hTD_sum k₁ k₂, power_series_coeff_eq hr_pos hA_m2 hB_m2 hstep_k1 k₂⟩

/-! ## Section 4: Three-Point Lattice-Packing Theorem (`arXiv:2206.15373`, Theorem 1.4) -/

/-- Specification of one rotated-Laguerre eigenfunction term:
`coeff * L_a^{(d/2-1)}(rotU c s u v d) * L_b^{(d/2-1)}(rotV c s u v d)` with `c² + s² = 1`. -/
structure RotLagTerm where
  a : Nat
  b : Nat
  c : ℝ
  s : ℝ
  hcs : c ^ 2 + s ^ 2 = 1
  coeff : ℝ

/-- Evaluate a finite linear combination of rotated-Laguerre terms (`dual = false` for `P`, `true` for `Q`). -/
noncomputable def evalRotLagTerms (d : Nat) (dual : Bool) (terms : List RotLagTerm)
    (u v d_dot : ℝ) : ℝ :=
  ∑ i : Fin terms.length,
    let τ := terms[i.val]
    (if dual then (-1 : ℝ) ^ (τ.a + τ.b) else 1) * τ.coeff *
      laguerrePoly ((d : ℝ) / 2 - 1) τ.a (rotU τ.c τ.s u v d_dot) *
      laguerrePoly ((d : ℝ) / 2 - 1) τ.b (rotV τ.c τ.s u v d_dot)

/-- **Cohn–de Laat–Salmon Three-Point Lattice-Packing Theorem (Theorem 1.4)**:
Any finite combination of rotated-Laguerre eigenfunctions with `P(0,0,0) > 0`, `Q(0,0,0) > 0`,
`P ≤ 0` on the axis (`v = 0` or `u = 0`, norm ≥ `u0`), diagonal (`x = ±y`, norm ≥ `u0`), and
strict lattice-triangle domain `S_lat(u0)`, and `Q ≥ 0` on all valid `(u, v, d_dot)` with
`d_dot² ≤ u v`, yields an upper bound on `λ₁(R)²`. -/
theorem threePoint_upperTriangular {d : Nat} (hd : 0 < d)
    (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (terms : List RotLagTerm) {u0 : ℝ} (hu0 : 0 < u0)
    (hP0 : 0 < evalRotLagTerms d false terms 0 0 0)
    (hQ0 : 0 < evalRotLagTerms d true terms 0 0 0)
    (hAxisL : ∀ u : ℝ, u0 ≤ u → evalRotLagTerms d false terms u 0 0 ≤ 0)
    (hAxisR : ∀ v : ℝ, u0 ≤ v → evalRotLagTerms d false terms 0 v 0 ≤ 0)
    (hDiagP : ∀ u : ℝ, u0 ≤ u → evalRotLagTerms d false terms u u u ≤ 0)
    (hDiagN : ∀ u : ℝ, u0 ≤ u → evalRotLagTerms d false terms u u (-u) ≤ 0)
    (hSlat : ∀ u v d_dot : ℝ,
      u0 ≤ u → u0 ≤ v → u0 ≤ u + v + 2 * d_dot → u0 ≤ u + v - 2 * d_dot →
      d_dot ^ 2 ≤ u * v → evalRotLagTerms d false terms u v d_dot ≤ 0)
    (hQ_ge : ∀ u v d_dot : ℝ, 0 ≤ u → 0 ≤ v → d_dot ^ 2 ≤ u * v →
      0 ≤ evalRotLagTerms d true terms u v d_dot) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      primalSq R v 0 ≤
        (u0 / (2 * Real.pi)) *
          (evalRotLagTerms d false terms 0 0 0 / evalRotLagTerms d true terms 0 0 0) ^ ((1 : ℝ) / (d : ℝ)) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  let P := evalRotLagTerms d false terms
  let Q := evalRotLagTerms d true terms
  let B : ℝ := (u0 / (2 * Real.pi)) * (P 0 0 0 / Q 0 0 0) ^ ((1 : ℝ) / (d : ℝ)) *
    (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ))
  by_contra hnone
  push Not at hnone
  -- Find shortest nonzero lattice vector v0
  let e0 : Fin d → ℤ := fun i => if i.val = 0 then 1 else 0
  have he0_ne : e0 ≠ 0 := by
    intro h; have := congrFun h ⟨0, hd⟩; simp [e0] at this
  let M0 : ℝ := primalSq R e0 0
  have hfin : {v : Fin d → ℤ | primalSq R v 0 ≤ M0}.Finite := by
    have hs := (primal_gaussian_summable_and_le d R hR_upper hR_pos one_pos 0).1
    have hlt := hs.tendsto_cofinite_zero
    have hpos : 0 < Real.exp (-Real.pi * M0) := Real.exp_pos _
    have hev := hlt.eventually (Metric.ball_mem_nhds 0 hpos)
    refine (Filter.mem_cofinite.mp hev).subset fun v hv => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_pos (Real.exp_pos _), not_lt] at hv ⊢
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  let S : Finset (Fin d → ℤ) := hfin.toFinset.erase 0
  have hS_ne : S.Nonempty :=
    ⟨e0, Finset.mem_erase.mpr ⟨he0_ne, hfin.mem_toFinset.mpr (le_rfl : primalSq R e0 0 ≤ M0)⟩⟩
  obtain ⟨v0, hv0S, hv0_min⟩ := S.exists_min_image (fun v => primalSq R v 0) hS_ne
  have hv0_ne : v0 ≠ 0 := (Finset.mem_erase.mp hv0S).1
  have hv0_all : ∀ v : Fin d → ℤ, v ≠ 0 → primalSq R v0 0 ≤ primalSq R v 0 := by
    intro v hv
    by_cases hle : primalSq R v 0 ≤ M0
    · exact hv0_min v (Finset.mem_erase.mpr ⟨hv, hfin.mem_toFinset.mpr hle⟩)
    · push Not at hle
      have hv0_le : primalSq R v0 0 ≤ M0 := hfin.mem_toFinset.mp (Finset.mem_erase.mp hv0S).2
      exact hv0_le.trans hle.le
  have hdet_pos : 0 < ∏ i : Fin d, R i i := Finset.prod_pos fun i _ => hR_pos i
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hdet2 : 0 < ∏ i : Fin d, R i i ^ 2 := Finset.prod_pos fun i _ => sq_pos_of_pos (hR_pos i)
    positivity
  have hv0_gt_B : B < primalSq R v0 0 := hnone v0 hv0_ne
  have hv0_pos : 0 < primalSq R v0 0 := hB_pos.trans hv0_gt_B
  -- Rescale R by s so 2π * λ₁(Rs)² = u0
  let s : ℝ := Real.sqrt (u0 / (2 * Real.pi * primalSq R v0 0))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hu0 (by positivity))
  have hs_sq : s ^ 2 = u0 / (2 * Real.pi * primalSq R v0 0) :=
    Real.sq_sqrt (div_nonneg hu0.le (by positivity))
  let Rs : Fin d → Fin d → ℝ := fun i j => s * R i j
  have hRs_upper : ∀ i j, j < i → Rs i j = 0 := fun i j hij => by simp [Rs, hR_upper i j hij]
  have hRs_pos : ∀ i, 0 < Rs i i := fun i => mul_pos hs_pos (hR_pos i)
  have hRs_primal : ∀ v, primalSq Rs v 0 = s ^ 2 * primalSq R v 0 := by
    intro v; unfold primalSq Rs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, add_zero, mul_assoc, ← Finset.mul_sum, mul_pow]
  have hRs_min : ∀ v : Fin d → ℤ, v ≠ 0 → u0 ≤ 2 * Real.pi * primalSq Rs v 0 := by
    intro v hv
    rw [hRs_primal, hs_sq]
    have hv_ge : primalSq R v0 0 ≤ primalSq R v 0 := hv0_all v hv
    have hcalc : 2 * Real.pi * (u0 / (2 * Real.pi * primalSq R v0 0) * primalSq R v0 0) = u0 := by
      field_simp [Real.pi_pos.ne', hv0_pos.ne']
    nlinarith [div_pos hu0 (by positivity : (0 : ℝ) < 2 * Real.pi * primalSq R v0 0), Real.pi_pos]
  -- Apply rotated-Laguerre Poisson summation to each term and sum
  have hpois := fun i : Fin terms.length =>
    rotated_laguerre_poisson_upperTriangular hd Rs hRs_upper hRs_pos
      terms[i.val].c terms[i.val].s terms[i.val].hcs terms[i.val].a terms[i.val].b
  let FP : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p =>
    P (2 * Real.pi * primalSq Rs p.1 0) (2 * Real.pi * primalSq Rs p.2 0)
      (2 * Real.pi * primalDot Rs p.1 p.2) *
    Real.exp (-Real.pi * (primalSq Rs p.1 0 + primalSq Rs p.2 0))
  let FD : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun q =>
    Q (2 * Real.pi * dualSq Rs q.1 0) (2 * Real.pi * dualSq Rs q.2 0)
      (2 * Real.pi * dualDot Rs q.1 q.2) *
    Real.exp (-Real.pi * (dualSq Rs q.1 0 + dualSq Rs q.2 0))
  have hFP_eq : ∀ p, FP p = ∑ i : Fin terms.length, terms[i.val].coeff *
      (laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].a
          (rotU terms[i.val].c terms[i.val].s (2 * Real.pi * primalSq Rs p.1 0)
            (2 * Real.pi * primalSq Rs p.2 0) (2 * Real.pi * primalDot Rs p.1 p.2)) *
       laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].b
          (rotV terms[i.val].c terms[i.val].s (2 * Real.pi * primalSq Rs p.1 0)
            (2 * Real.pi * primalSq Rs p.2 0) (2 * Real.pi * primalDot Rs p.1 p.2)) *
       Real.exp (-Real.pi * (primalSq Rs p.1 0 + primalSq Rs p.2 0))) := by
    intro p; dsimp only [FP, P, evalRotLagTerms]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hFD_eq : ∀ q, FD q = ∑ i : Fin terms.length,
      ((-1 : ℝ) ^ (terms[i.val].a + terms[i.val].b) * terms[i.val].coeff) *
      (laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].a
          (rotU terms[i.val].c terms[i.val].s (2 * Real.pi * dualSq Rs q.1 0)
            (2 * Real.pi * dualSq Rs q.2 0) (2 * Real.pi * dualDot Rs q.1 q.2)) *
       laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].b
          (rotV terms[i.val].c terms[i.val].s (2 * Real.pi * dualSq Rs q.1 0)
            (2 * Real.pi * dualSq Rs q.2 0) (2 * Real.pi * dualDot Rs q.1 q.2)) *
       Real.exp (-Real.pi * (dualSq Rs q.1 0 + dualSq Rs q.2 0))) := by
    intro q; dsimp only [FD, Q, evalRotLagTerms]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by simp only [↓reduceIte]; ring
  have hsumP : Summable FP := by
    have : FP = fun p => ∑ i : Fin terms.length, terms[i.val].coeff *
      (laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].a
          (rotU terms[i.val].c terms[i.val].s (2 * Real.pi * primalSq Rs p.1 0)
            (2 * Real.pi * primalSq Rs p.2 0) (2 * Real.pi * primalDot Rs p.1 p.2)) *
       laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].b
          (rotV terms[i.val].c terms[i.val].s (2 * Real.pi * primalSq Rs p.1 0)
            (2 * Real.pi * primalSq Rs p.2 0) (2 * Real.pi * primalDot Rs p.1 p.2)) *
       Real.exp (-Real.pi * (primalSq Rs p.1 0 + primalSq Rs p.2 0))) := funext hFP_eq
    rw [this]
    exact summable_sum fun i _ => (hpois i).1.mul_left _
  have hsumD : Summable FD := by
    have : FD = fun q => ∑ i : Fin terms.length,
      ((-1 : ℝ) ^ (terms[i.val].a + terms[i.val].b) * terms[i.val].coeff) *
      (laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].a
          (rotU terms[i.val].c terms[i.val].s (2 * Real.pi * dualSq Rs q.1 0)
            (2 * Real.pi * dualSq Rs q.2 0) (2 * Real.pi * dualDot Rs q.1 q.2)) *
       laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].b
          (rotV terms[i.val].c terms[i.val].s (2 * Real.pi * dualSq Rs q.1 0)
            (2 * Real.pi * dualSq Rs q.2 0) (2 * Real.pi * dualDot Rs q.1 q.2)) *
       Real.exp (-Real.pi * (dualSq Rs q.1 0 + dualSq Rs q.2 0))) := funext hFD_eq
    rw [this]
    exact summable_sum fun i _ => (hpois i).2.1.mul_left _
  have hPQ_eq : (∑' p, FP p) = (1 / (∏ i : Fin d, Rs i i) ^ 2) * (∑' q, FD q) := by
    have hL : (∑' p : (Fin d → ℤ) × (Fin d → ℤ), FP p) = ∑ i : Fin terms.length, terms[i.val].coeff *
        ∑' p : (Fin d → ℤ) × (Fin d → ℤ), (laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].a
            (rotU terms[i.val].c terms[i.val].s (2 * Real.pi * primalSq Rs p.1 0)
              (2 * Real.pi * primalSq Rs p.2 0) (2 * Real.pi * primalDot Rs p.1 p.2)) *
          laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].b
            (rotV terms[i.val].c terms[i.val].s (2 * Real.pi * primalSq Rs p.1 0)
              (2 * Real.pi * primalSq Rs p.2 0) (2 * Real.pi * primalDot Rs p.1 p.2)) *
          Real.exp (-Real.pi * (primalSq Rs p.1 0 + primalSq Rs p.2 0))) := by
      simp_rw [hFP_eq]
      rw [Summable.tsum_finsetSum (fun i _ => (hpois i).1.mul_left _)]
      refine Finset.sum_congr rfl fun i _ => tsum_mul_left
    have hR : (∑' q : (Fin d → ℤ) × (Fin d → ℤ), FD q) = ∑ i : Fin terms.length,
        ((-1 : ℝ) ^ (terms[i.val].a + terms[i.val].b) * terms[i.val].coeff) *
        ∑' q : (Fin d → ℤ) × (Fin d → ℤ), (laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].a
            (rotU terms[i.val].c terms[i.val].s (2 * Real.pi * dualSq Rs q.1 0)
              (2 * Real.pi * dualSq Rs q.2 0) (2 * Real.pi * dualDot Rs q.1 q.2)) *
          laguerrePoly ((d : ℝ) / 2 - 1) terms[i.val].b
            (rotV terms[i.val].c terms[i.val].s (2 * Real.pi * dualSq Rs q.1 0)
              (2 * Real.pi * dualSq Rs q.2 0) (2 * Real.pi * dualDot Rs q.1 q.2)) *
          Real.exp (-Real.pi * (dualSq Rs q.1 0 + dualSq Rs q.2 0))) := by
      simp_rw [hFD_eq]
      rw [Summable.tsum_finsetSum (fun i _ => (hpois i).2.1.mul_left _)]
      refine Finset.sum_congr rfl fun i _ => tsum_mul_left
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hpois i).2.2]; ring
  -- Bound primal sum ≤ P(0, 0, 0) via 5-case split on (p.1, p.2)
  have hLHS_le : (∑' p, FP p) ≤ P 0 0 0 := by
    have h0_eq : FP (0, 0) = P 0 0 0 := by
      dsimp only [FP]
      have hp0 : primalSq Rs 0 0 = 0 := by simp [primalSq]
      have hd0 : primalDot Rs 0 0 = 0 := by simp [primalDot, primalVec]
      simp [hp0, hd0]
    have hle_ind : ∀ p : (Fin d → ℤ) × (Fin d → ℤ), FP p ≤ if p = (0, 0) then P 0 0 0 else 0 := by
      intro ⟨v₁, v₂⟩
      by_cases h1 : v₁ = 0
      · subst h1
        by_cases h2 : v₂ = 0
        · subst h2; simpa using h0_eq.le
        · have hne : ((0 : Fin d → ℤ), v₂) ≠ (0, 0) := by intro h; exact h2 (Prod.mk.inj h).2
          rw [ite_eq_right (fun h => absurd h hne)]
          dsimp only [FP]
          have hp0 : primalSq Rs 0 0 = 0 := by simp [primalSq]
          have hd0 : primalDot Rs 0 v₂ = 0 := by simp [primalDot, primalVec]
          rw [hp0, hd0, mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (hAxisR _ (hRs_min v₂ h2)) (Real.exp_pos _).le
      · have hne : (v₁, v₂) ≠ (0, 0) := by intro h; exact h1 (Prod.mk.inj h).1
        rw [ite_eq_right (fun h => absurd h hne)]
        by_cases h2 : v₂ = 0
        · subst h2
          dsimp only [FP]
          have hp0 : primalSq Rs 0 0 = 0 := by simp [primalSq]
          have hd0 : primalDot Rs v₁ 0 = 0 := by simp [primalDot, primalVec]
          rw [hp0, hd0, mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (hAxisL _ (hRs_min v₁ h1)) (Real.exp_pos _).le
        · by_cases heq : v₁ = v₂
          · subst heq
            dsimp only [FP]
            rw [← primalSq_eq_primalDot Rs v₁]
            exact mul_nonpos_of_nonpos_of_nonneg (hDiagP _ (hRs_min v₁ h1)) (Real.exp_pos _).le
          · by_cases hneg : v₂ = -v₁
            · subst hneg
              dsimp only [FP]
              rw [primalSq_neg, primalDot_neg_right, ← primalSq_eq_primalDot Rs v₁, mul_neg]
              exact mul_nonpos_of_nonpos_of_nonneg (hDiagN _ (hRs_min v₁ h1)) (Real.exp_pos _).le
            · -- Case 5: v₁ ≠ 0, v₂ ≠ 0, v₁ + v₂ ≠ 0, v₁ - v₂ ≠ 0
              have hadd_ne : v₁ + v₂ ≠ 0 := by
                intro h
                exact hneg (eq_neg_of_add_eq_zero_right h)
              have hsub_ne : v₁ - v₂ ≠ 0 := by
                intro h
                exact heq (sub_eq_zero.mp h)
              dsimp only [FP]
              refine mul_nonpos_of_nonpos_of_nonneg (hSlat _ _ _ (hRs_min v₁ h1) (hRs_min v₂ h2) ?_ ?_ ?_)
                (Real.exp_pos _).le
              · have := hRs_min (v₁ + v₂) hadd_ne
                rw [primalSq_add_eq] at this; linarith
              · have := hRs_min (v₁ - v₂) hsub_ne
                rw [primalSq_sub_eq] at this; linarith
              · have := primalDot_sq_le Rs v₁ v₂
                nlinarith [sq_nonneg (2 * Real.pi)]
    have hsum_ind : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) => if p = (0, 0) then P 0 0 0 else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp => ite_eq_right (Finset.notMem_singleton.mp hp)
    calc (∑' p, FP p) ≤ ∑' p, if p = (0, 0) then P 0 0 0 else 0 := hsumP.tsum_le_tsum hle_ind hsum_ind
      _ = P 0 0 0 := by simp
  -- Bound dual sum ≥ Q(0, 0, 0)
  have hRHS_ge : (1 / (∏ i : Fin d, Rs i i) ^ 2) * Q 0 0 0 ≤
      (1 / (∏ i : Fin d, Rs i i) ^ 2) * (∑' q, FD q) := by
    have hdetRs : 0 < ∏ i : Fin d, Rs i i := Finset.prod_pos fun i _ => hRs_pos i
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hge_ind : ∀ q : (Fin d → ℤ) × (Fin d → ℤ),
        (if q = (0, 0) then Q 0 0 0 else 0) ≤ FD q := by
      intro ⟨w₁, w₂⟩
      split_ifs with hq
      · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        dsimp only [FD]; simp [dualSq_zero, dualDot_zero_left]
      · dsimp only [FD]
        refine mul_nonneg (hQ_ge _ _ _ (by positivity [dualSq_nonneg Rs w₁ 0])
          (by positivity [dualSq_nonneg Rs w₂ 0]) ?_) (Real.exp_pos _).le
        have := dualDot_sq_le Rs w₁ w₂
        nlinarith [sq_nonneg (2 * Real.pi)]
    have hsum_ind : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) => if q = (0, 0) then Q 0 0 0 else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun q hq => ite_eq_right (Finset.notMem_singleton.mp hq)
    calc Q 0 0 0 = ∑' q, if q = (0, 0) then Q 0 0 0 else 0 := by simp
      _ ≤ ∑' q, FD q := hsum_ind.tsum_le_tsum hge_ind hsumD
  -- Conclude contradiction
  have hdetRs_eq : (∏ i : Fin d, Rs i i) = s ^ d * ∏ i : Fin d, R i i := by
    simp [Rs, Finset.prod_mul_distrib]
  have hdetRs_pos : 0 < (∏ i : Fin d, Rs i i) ^ 2 := sq_pos_of_pos (Finset.prod_pos fun i _ => hRs_pos i)
  have hkey : Q 0 0 0 / P 0 0 0 ≤ (s ^ d * ∏ i : Fin d, R i i) ^ 2 := by
    have h1 : (1 / (∏ i : Fin d, Rs i i) ^ 2) * Q 0 0 0 ≤ P 0 0 0 := hRHS_ge.trans (hPQ_eq ▸ hLHS_le)
    rw [hdetRs_eq] at h1 hdetRs_pos
    rw [div_le_iff₀ hP0]
    rw [one_div_mul_eq_div, div_le_iff₀ hdetRs_pos] at h1
    linarith
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpow_le : (Q 0 0 0 / P 0 0 0) ^ ((1 : ℝ) / (d : ℝ)) ≤
      ((s ^ d * ∏ i : Fin d, R i i) ^ 2) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hkey (by positivity)
  have hrhs_simp : ((s ^ d * ∏ i : Fin d, R i i) ^ 2) ^ ((1 : ℝ) / (d : ℝ)) =
      s ^ 2 * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · rw [← pow_mul, ← Real.rpow_natCast s (d * 2), ← Real.rpow_mul hs_pos.le]
      have : ((d * 2 : Nat) : ℝ) * (1 / (d : ℝ)) = 2 := by push_cast; field_simp [hd_posR.ne']
      rw [this]; norm_cast
    · rw [Finset.prod_pow]
  rw [hrhs_simp, hs_sq] at hpow_le
  have hinv_eq : ((Q 0 0 0 / P 0 0 0) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ =
      (P 0 0 0 / Q 0 0 0) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hle_B : primalSq R v0 0 ≤ B := by
    dsimp only [B]
    have hq_pos : 0 < (Q 0 0 0 / P 0 0 0) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_pos_of_pos (div_pos hQ0 hP0) _
    have h1 : (Q 0 0 0 / P 0 0 0) ^ ((1 : ℝ) / (d : ℝ)) * primalSq R v0 0 ≤
        (u0 / (2 * Real.pi)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hpow_le hv0_pos.le
      have hrw : u0 / (2 * Real.pi * primalSq R v0 0) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) * primalSq R v0 0 =
          (u0 / (2 * Real.pi)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
        field_simp [Real.pi_pos.ne', hv0_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul, hinv_eq] at h2
    linarith
  linarith

#print axioms threePoint_upperTriangular

end HermiteSVP.Bkz.ThreePoint
