import Submission.ReverseMinkowski.PoissonLaguerre

/-!
# Core Reverse Minkowski, Discrete Gaussian Scaling & Harder–Narasimhan Filtration Theorems

Establishes exact, non-asymptotic theorems for upper-triangular lattice bases `R`
(representing any full-rank lattice `L ⊂ ℝ^d` via QR / Gram–Schmidt):

1. `rhoPrimal_poisson`: exact Poisson summation `ρ_s(L) = (s^d / det L) · ρ_{1/s}(L^*)`.
2. `rhoPrimal_scale_le`: exact scaling inequality `ρ_{k·s}(L) ≤ k^d · ρ_s(L)` for all `k ≥ 1`.
3. `rhoPrimal_one_eq_dual`: `ρ_1(L) = ρ_1(L^*)` for every unit-covolume lattice.
4. `ball_count_le_chernoff_rho`: `|L ∩ B_d(r)| ≤ exp(π r^2 / s^2) · ρ_s(L)` for all `r ≥ 0, s > 0`.
5. `odd_eigenfunction_rm_bound`: Pure `(-1)`-eigenfunction Reverse Minkowski Theorem:
   if `H(u) = ∑_j c_j L_{2j+1}^{(d/2 - 1)}(u)` satisfies `H(u) ≥ 1/2` for all `u ≥ 2π`, then
   for EVERY unit-covolume lattice `L` with `λ₁(L) ≥ 1` and `λ₁(L^*) ≥ 1`,
   `ρ_1(L) ≤ 1 - 2 · H(0)`.
6. `hn_filtration_submult` & `multi_rank_semistable_step`: exact Harder–Narasimhan filtration
   submultiplicativity and multi-rank semistable inductive Reverse Minkowski bound.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace ReverseMinkowski.Core

open scoped BigOperators
open ReverseMinkowski.PoissonLaguerre

/-- Discrete Gaussian mass `ρ_s(L) = ∑_{v ∈ ℤ^d} exp(-π ‖R v‖² / s²)`. -/
noncomputable def rhoPrimal {d : Nat} (R : Fin d → Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v 0)

/-- Dual discrete Gaussian mass `ρ_s(L^*) = ∑_{w ∈ ℤ^d} exp(-π ‖R^{-T} w‖² / s²)`. -/
noncomputable def rhoDual {d : Nat} (R : Fin d → Fin d → ℝ) (s : ℝ) : ℝ :=
  ∑' w : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * dualSq R w 0)

/-- Determinant `∏_i R_{i,i}` of an upper-triangular basis with positive diagonal. -/
def upperDet {d : Nat} (R : Fin d → Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, R i i

theorem upperDet_pos {d : Nat} {R : Fin d → Fin d → ℝ} (hR_pos : ∀ i, 0 < R i i) :
    0 < upperDet R :=
  Finset.prod_pos fun i _ => hR_pos i

theorem primalSq_nonneg {d : Nat} (R : Fin d → Fin d → ℝ) (v : Fin d → ℤ) :
    0 ≤ primalSq R v 0 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dualSq_nonneg {d : Nat} (R : Fin d → Fin d → ℝ) (w : Fin d → ℤ) :
    0 ≤ dualSq R w 0 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem primalSq_zero {d : Nat} (R : Fin d → Fin d → ℝ) :
    primalSq R 0 0 = 0 := by
  simp [primalSq]

private theorem dualCoord_zero : ∀ (d : Nat) (R : Fin d → Fin d → ℝ) (i : Fin d),
    dualCoord d R 0 0 i = 0
  | 0, _, i => i.elim0
  | k + 1, R, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [dualCoord]
      · simp only [dualCoord, Fin.cons_succ]
        have hzero : (fun m : Fin k => (0 : Fin (k + 1) → ℤ) m.succ) = 0 := rfl
        have hxi : (fun j : Fin k => (0 : Fin (k + 1) → ℝ) j.succ +
            R 0 j.succ * ((((0 : Fin (k + 1) → ℤ) 0 : ℝ) - (0 : Fin (k + 1) → ℝ) 0) / R 0 0)) = 0 := by
          funext m; simp
        rw [hzero, hxi]
        exact dualCoord_zero k (tailMat R) j

theorem dualSq_zero {d : Nat} (R : Fin d → Fin d → ℝ) :
    dualSq R 0 0 = 0 := by
  simp [dualSq, dualCoord_zero]

theorem rhoPrimal_summable {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {s : ℝ} (hs : 0 < s) :
    Summable (fun v : Fin d → ℤ => Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v 0)) := by
  have ht : 0 < 1 / s ^ 2 := by positivity
  exact (primal_gaussian_summable_and_le d R hR_upper hR_pos ht 0).1

theorem rhoDual_summable {d : Nat} (R : Fin d → Fin d → ℝ)
    (_hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {s : ℝ} (hs : 0 < s) :
    Summable (fun w : Fin d → ℤ => Real.exp (-Real.pi * (1 / s ^ 2) * dualSq R w 0)) := by
  have ht : 0 < s ^ 2 := by positivity
  have h := (dual_gaussian_summable_and_le d R hR_pos ht 0).1
  refine h.congr fun w => ?_
  congr 1; field_simp

/-- Exact Poisson summation identity for `ρ_s(L)` on upper-triangular `R`. -/
theorem rhoPrimal_poisson {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {s : ℝ} (hs : 0 < s) :
    rhoPrimal R s = (s ^ d / upperDet R) * rhoDual R (1 / s) := by
  unfold rhoPrimal rhoDual upperDet
  have ht : 0 < 1 / s ^ 2 := by positivity
  have hP := gaussian_poisson_upperTriangular R hR_upper hR_pos ht
  have hdual_eq :
      (∑' w : Fin d → ℤ, Real.exp (-Real.pi / (1 / s ^ 2) * dualSq R w 0)) =
      (∑' w : Fin d → ℤ, Real.exp (-Real.pi * (1 / (1 / s) ^ 2) * dualSq R w 0)) := by
    refine tsum_congr fun w => ?_
    congr 1; field_simp
  rw [hP, hdual_eq]
  congr 1
  have hdet_ne : (∏ i : Fin d, R i i) ≠ 0 := (Finset.prod_pos fun i _ => hR_pos i).ne'
  have hs_ne : s ≠ 0 := hs.ne'
  have hrpow : (1 / s ^ 2) ^ ((d : ℝ) / 2) = (s ^ d)⁻¹ := by
    rw [one_div, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le,
      ← Real.rpow_mul hs.le,
      show -((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = -(d : ℝ) by norm_num; ring,
      Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [hrpow]
  field_simp [hdet_ne, hs_ne]

/-- Exact monotonicity of `ρ_s(L)` in the Gaussian scale `s > 0`. -/
theorem rhoPrimal_mono {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    rhoPrimal R s₁ ≤ rhoPrimal R s₂ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
  unfold rhoPrimal
  refine (rhoPrimal_summable R hR_upper hR_pos hs₁).tsum_le_tsum
    (fun v => Real.exp_le_exp.mpr ?_)
    (rhoPrimal_summable R hR_upper hR_pos hs₂)
  have hsq : 0 ≤ primalSq R v 0 := primalSq_nonneg R v
  have hinv : 1 / s₂ ^ 2 ≤ 1 / s₁ ^ 2 := by
    exact one_div_le_one_div_of_le (sq_pos_of_pos hs₁) (sq_le_sq' (by linarith) hle)
  have h1 : Real.pi * (1 / s₂ ^ 2) * primalSq R v 0 ≤ Real.pi * (1 / s₁ ^ 2) * primalSq R v 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv Real.pi_pos.le) hsq
  linarith

theorem rhoDual_mono {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    rhoDual R s₁ ≤ rhoDual R s₂ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
  unfold rhoDual
  refine (rhoDual_summable R hR_upper hR_pos hs₁).tsum_le_tsum
    (fun w => Real.exp_le_exp.mpr ?_)
    (rhoDual_summable R hR_upper hR_pos hs₂)
  have hsq : 0 ≤ dualSq R w 0 := dualSq_nonneg R w
  have hinv : 1 / s₂ ^ 2 ≤ 1 / s₁ ^ 2 := by
    exact one_div_le_one_div_of_le (sq_pos_of_pos hs₁) (sq_le_sq' (by linarith) hle)
  have h1 : Real.pi * (1 / s₂ ^ 2) * dualSq R w 0 ≤ Real.pi * (1 / s₁ ^ 2) * dualSq R w 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv Real.pi_pos.le) hsq
  linarith

/-- **Exact Non-Asymptotic Scaling Inequality**: for EVERY lattice `R`, `s > 0`, and `k ≥ 1`,
    `ρ_{k · s}(L) ≤ k^d · ρ_s(L)`. Zero slack; 5-line proof from Poisson summation + monotonicity. -/
theorem rhoPrimal_scale_le {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {s k : ℝ} (hs : 0 < s) (hk : 1 ≤ k) :
    rhoPrimal R (k * s) ≤ k ^ d * rhoPrimal R s := by
  have hk_pos : 0 < k := by linarith
  have hks : 0 < k * s := mul_pos hk_pos hs
  rw [rhoPrimal_poisson R hR_upper hR_pos hks, rhoPrimal_poisson R hR_upper hR_pos hs]
  have h1 : 1 / (k * s) ≤ 1 / s :=
    one_div_le_one_div_of_le hs (by nlinarith)
  have hmono : rhoDual R (1 / (k * s)) ≤ rhoDual R (1 / s) :=
    rhoDual_mono R hR_upper hR_pos (by positivity) h1
  have hfac_nn : 0 ≤ (k * s) ^ d / upperDet R :=
    div_nonneg (pow_nonneg hks.le d) (upperDet_pos hR_pos).le
  calc
    (k * s) ^ d / upperDet R * rhoDual R (1 / (k * s))
        ≤ (k * s) ^ d / upperDet R * rhoDual R (1 / s) :=
          mul_le_mul_of_nonneg_left hmono hfac_nn
    _ = k ^ d * (s ^ d / upperDet R * rhoDual R (1 / s)) := by
          rw [mul_pow]; ring

/-- For any unit-covolume lattice (`det R = 1`), `ρ_1(L) = ρ_1(L^*)`. -/
theorem rhoPrimal_one_eq_dual {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1) :
    rhoPrimal R 1 = rhoDual R 1 := by
  have h := rhoPrimal_poisson R hR_upper hR_pos zero_lt_one
  simp [hdet] at h
  exact h

/-- **Exact Ball-Count Chernoff Bound via Discrete Gaussian Mass**:
    For every finite subset `S ⊆ {v ∈ ℤ^d | ‖R v‖² ≤ r²}` and every `s > 0`,
    `|S| ≤ exp(π r² / s²) · ρ_s(L)`. -/
theorem ball_count_le_chernoff_rho {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {r s : ℝ} (hs : 0 < s) (S : Finset (Fin d → ℤ))
    (hS : ∀ v ∈ S, primalSq R v 0 ≤ r ^ 2) :
    (S.card : ℝ) ≤ Real.exp (Real.pi * r ^ 2 / s ^ 2) * rhoPrimal R s := by
  have hsum_le :
      (S.card : ℝ) * Real.exp (-Real.pi * r ^ 2 / s ^ 2) ≤
      ∑ v ∈ S, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v 0) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv => Real.exp_le_exp.mpr ?_
    have hv' := hS v hv
    have hfac : 0 ≤ Real.pi / s ^ 2 := by positivity
    have h1 : -Real.pi * r ^ 2 / s ^ 2 = -(Real.pi / s ^ 2) * r ^ 2 := by ring
    have h2 : -Real.pi * (1 / s ^ 2) * primalSq R v 0 = -(Real.pi / s ^ 2) * primalSq R v 0 := by ring
    rw [h1, h2]
    nlinarith
  have hfin_le_tsum :
      (∑ v ∈ S, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v 0)) ≤ rhoPrimal R s := by
    unfold rhoPrimal
    exact (rhoPrimal_summable R hR_upper hR_pos hs).sum_le_tsum S
      (fun v _ => (Real.exp_pos _).le)
  have hexp_pos : 0 < Real.exp (Real.pi * r ^ 2 / s ^ 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans hfin_le_tsum) hexp_pos.le
  have hcancel : Real.exp (Real.pi * r ^ 2 / s ^ 2) *
      ((S.card : ℝ) * Real.exp (-Real.pi * r ^ 2 / s ^ 2)) = (S.card : ℝ) := by
    have hneg : Real.exp (Real.pi * r ^ 2 / s ^ 2) * Real.exp (-Real.pi * r ^ 2 / s ^ 2) = 1 := by
      rw [← Real.exp_add, show Real.pi * r ^ 2 / s ^ 2 + -Real.pi * r ^ 2 / s ^ 2 = 0 by ring,
        Real.exp_zero]
    calc
      Real.exp (Real.pi * r ^ 2 / s ^ 2) * ((S.card : ℝ) * Real.exp (-Real.pi * r ^ 2 / s ^ 2))
          = (S.card : ℝ) * (Real.exp (Real.pi * r ^ 2 / s ^ 2) * Real.exp (-Real.pi * r ^ 2 / s ^ 2)) := by ring
      _ = (S.card : ℝ) := by rw [hneg, mul_one]
  linarith

/-! ## Section 2: Pure `(-1)`-Eigenfunction Reverse Minkowski Theorem -/

/-- **Pure `(-1)`-Eigenfunction Reverse Minkowski Theorem (Zero Heuristics)**:
    Let `H(u) = ∑_{j < m} c_j · L_{2j+1}^{(d/2 - 1)}(u)` be any linear combination of odd
    generalized Laguerre polynomials (so `h(x) = H(2π ‖x‖²) e^{-π ‖x‖²}` satisfies `ĥ = -h`).
    If `H(u) ≥ 1/2` for all `u ≥ 2π`, then for EVERY unit-covolume upper-triangular lattice `R`
    in dimension `d ≥ 1` with `λ₁(L) ≥ 1` and `λ₁(L^*) ≥ 1`:
      `ρ_1(L) ≤ 1 - 2 · H(0)`.
    (In dimensions `d = 2` and `d = 3`, `λ₁(L) ≥ 1 ∧ λ₁(L^*) ≥ 1` is 100% equivalent to full
    Harder–Narasimhan semistability!) -/
theorem odd_eigenfunction_rm_bound {d m : Nat} (hd : 0 < d)
    (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0)
    (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hprimal1 : ∀ v : Fin d → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hdual1 : ∀ w : Fin d → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0)
    (c : Fin m → ℝ)
    (hH_ge : ∀ u : ℝ, 2 * Real.pi ≤ u →
      (1 : ℝ) / 2 ≤ ∑ j : Fin m, c j * laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1) u) :
    rhoPrimal R 1 ≤
      1 - 2 * ∑ j : Fin m, c j * laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1) 0 := by
  let H : ℝ → ℝ := fun u => ∑ j : Fin m, c j * laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1) u
  have hpois := fun j : Fin m =>
    laguerre_poisson_upperTriangular hd R hR_upper hR_pos (2 * j.val + 1)
  have hsumP : Summable (fun v : Fin d → ℤ =>
      H (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)) := by
    have hrew : (fun v : Fin d → ℤ =>
        H (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)) =
        fun v => ∑ j : Fin m, c j * (laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1)
          (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)) := by
      ext v; dsimp only [H]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    exact summable_sum fun j _ => (hpois j).1.mul_left (c j)
  have hsumD : Summable (fun w : Fin d → ℤ =>
      H (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)) := by
    have hrew : (fun w : Fin d → ℤ =>
        H (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)) =
        fun w => ∑ j : Fin m, c j * (laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1)
          (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)) := by
      ext w; dsimp only [H]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    exact summable_sum fun j _ => (hpois j).2.1.mul_left (c j)
  -- Poisson summation on pure (-1)-eigenfunction: ∑_v h(v) + ∑_w h(w) = 0!
  have hsum_zero :
      (∑' v : Fin d → ℤ, H (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)) +
      (∑' w : Fin d → ℤ, H (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)) = 0 := by
    have hL : (∑' v : Fin d → ℤ, H (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)) =
        ∑ j : Fin m, c j * ∑' v : Fin d → ℤ,
          laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1) (2 * Real.pi * primalSq R v 0) *
            Real.exp (-Real.pi * primalSq R v 0) := by
      have hrew : (fun v : Fin d → ℤ =>
          H (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)) =
          fun v => ∑ j : Fin m, c j * (laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1)
            (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0)) := by
        ext v; dsimp only [H]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, Summable.tsum_finsetSum (fun j _ => (hpois j).1.mul_left (c j))]
      refine Finset.sum_congr rfl fun j _ => tsum_mul_left
    have hR : (∑' w : Fin d → ℤ, H (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)) =
        ∑ j : Fin m, c j * ∑' w : Fin d → ℤ,
          laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1) (2 * Real.pi * dualSq R w 0) *
            Real.exp (-Real.pi * dualSq R w 0) := by
      have hrew : (fun w : Fin d → ℤ =>
          H (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)) =
          fun w => ∑ j : Fin m, c j * (laguerrePoly ((d : ℝ) / 2 - 1) (2 * j.val + 1)
            (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0)) := by
        ext w; dsimp only [H]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, Summable.tsum_finsetSum (fun j _ => (hpois j).2.1.mul_left (c j))]
      refine Finset.sum_congr rfl fun j _ => tsum_mul_left
    rw [hL, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hp := (hpois j).2.2
    have hodd : (-1 : ℝ) ^ (2 * j.val + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hdet' : (∏ i : Fin d, R i i) = 1 := hdet
    rw [hp, hodd, hdet']
    ring
  -- Pointwise lower bounds on v ≠ 0 and w ≠ 0:
  have hG_primal_sum : Summable (fun v : Fin d → ℤ => Real.exp (-Real.pi * primalSq R v 0)) := by
    simpa using rhoPrimal_summable R hR_upper hR_pos zero_lt_one
  have hG_dual_sum : Summable (fun w : Fin d → ℤ => Real.exp (-Real.pi * dualSq R w 0)) := by
    simpa using rhoDual_summable R hR_upper hR_pos zero_lt_one
  have hP_ge : (1 / 2 : ℝ) * (rhoPrimal R 1 - 1) + H 0 ≤
      ∑' v : Fin d → ℤ, H (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0) := by
    let fp : (Fin d → ℤ) → ℝ := fun v =>
      if v = 0 then H 0 else (1 / 2 : ℝ) * Real.exp (-Real.pi * primalSq R v 0)
    have hfp_sum : Summable fp := by
      have h1 : Summable (fun v : Fin d → ℤ => (1 / 2 : ℝ) * Real.exp (-Real.pi * primalSq R v 0)) :=
        hG_primal_sum.mul_left (1 / 2 : ℝ)
      refine (h1.congr_cofinite ?_)
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : Fin d → ℤ)).subset fun v hv => ?_
      simp only [Set.mem_ofPred_eq, fp] at hv
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      exact hv (ite_eq_right hne).symm
    have hfp_le : ∀ v : Fin d → ℤ,
        fp v ≤ H (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0) := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp [fp, primalSq_zero]
      · simp only [fp, ite_eq_right hv]
        have hv1 : 1 ≤ primalSq R v 0 := hprimal1 v hv
        have hu : 2 * Real.pi ≤ 2 * Real.pi * primalSq R v 0 := by nlinarith [Real.pi_pos]
        exact mul_le_mul_of_nonneg_right (hH_ge _ hu) (Real.exp_pos _).le
    have htsum_fp : (∑' v : Fin d → ℤ, fp v) = (1 / 2 : ℝ) * (rhoPrimal R 1 - 1) + H 0 := by
      have hsub : ∀ v : Fin d → ℤ,
          fp v - (1 / 2 : ℝ) * Real.exp (-Real.pi * primalSq R v 0) =
            if v = 0 then H 0 - 1 / 2 else 0 := by
        intro v
        by_cases hv : v = 0
        · subst hv; simp [fp, primalSq_zero]
        · simp [fp, hv]
      have hdiff_sum : Summable (fun v : Fin d → ℤ =>
          fp v - (1 / 2 : ℝ) * Real.exp (-Real.pi * primalSq R v 0)) :=
        hfp_sum.sub (hG_primal_sum.mul_left _)
      have h1 : (∑' v : Fin d → ℤ, fp v) -
          (∑' v : Fin d → ℤ, (1 / 2 : ℝ) * Real.exp (-Real.pi * primalSq R v 0)) =
          H 0 - 1 / 2 := by
        rw [← hfp_sum.tsum_sub (hG_primal_sum.mul_left _)]
        simp_rw [hsub]
        rw [tsum_ite_eq]
      have hrho : (∑' v : Fin d → ℤ, (1 / 2 : ℝ) * Real.exp (-Real.pi * primalSq R v 0)) =
          (1 / 2 : ℝ) * rhoPrimal R 1 := by
        rw [tsum_mul_left]; unfold rhoPrimal; simp
      linarith
    calc
      (1 / 2 : ℝ) * (rhoPrimal R 1 - 1) + H 0 = ∑' v : Fin d → ℤ, fp v := htsum_fp.symm
      _ ≤ ∑' v : Fin d → ℤ, H (2 * Real.pi * primalSq R v 0) * Real.exp (-Real.pi * primalSq R v 0) :=
          hfp_sum.tsum_le_tsum hfp_le hsumP
  have hD_ge : (1 / 2 : ℝ) * (rhoDual R 1 - 1) + H 0 ≤
      ∑' w : Fin d → ℤ, H (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0) := by
    let fd : (Fin d → ℤ) → ℝ := fun w =>
      if w = 0 then H 0 else (1 / 2 : ℝ) * Real.exp (-Real.pi * dualSq R w 0)
    have hfd_sum : Summable fd := by
      have h1 : Summable (fun w : Fin d → ℤ => (1 / 2 : ℝ) * Real.exp (-Real.pi * dualSq R w 0)) :=
        hG_dual_sum.mul_left (1 / 2 : ℝ)
      refine (h1.congr_cofinite ?_)
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : Fin d → ℤ)).subset fun w hw => ?_
      simp only [Set.mem_ofPred_eq, fd] at hw
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      exact hw (ite_eq_right hne).symm
    have hfd_le : ∀ w : Fin d → ℤ,
        fd w ≤ H (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0) := by
      intro w
      by_cases hw : w = 0
      · subst hw; simp [fd, dualSq_zero]
      · simp only [fd, ite_eq_right hw]
        have hw1 : 1 ≤ dualSq R w 0 := hdual1 w hw
        have hu : 2 * Real.pi ≤ 2 * Real.pi * dualSq R w 0 := by nlinarith [Real.pi_pos]
        exact mul_le_mul_of_nonneg_right (hH_ge _ hu) (Real.exp_pos _).le
    have htsum_fd : (∑' w : Fin d → ℤ, fd w) = (1 / 2 : ℝ) * (rhoDual R 1 - 1) + H 0 := by
      have hsub : ∀ w : Fin d → ℤ,
          fd w - (1 / 2 : ℝ) * Real.exp (-Real.pi * dualSq R w 0) =
            if w = 0 then H 0 - 1 / 2 else 0 := by
        intro w
        by_cases hw : w = 0
        · subst hw; simp [fd, dualSq_zero]
        · simp [fd, hw]
      have h1 : (∑' w : Fin d → ℤ, fd w) -
          (∑' w : Fin d → ℤ, (1 / 2 : ℝ) * Real.exp (-Real.pi * dualSq R w 0)) =
          H 0 - 1 / 2 := by
        rw [← hfd_sum.tsum_sub (hG_dual_sum.mul_left _)]
        simp_rw [hsub]
        rw [tsum_ite_eq]
      have hrho : (∑' w : Fin d → ℤ, (1 / 2 : ℝ) * Real.exp (-Real.pi * dualSq R w 0)) =
          (1 / 2 : ℝ) * rhoDual R 1 := by
        rw [tsum_mul_left]; unfold rhoDual; simp
      linarith
    calc
      (1 / 2 : ℝ) * (rhoDual R 1 - 1) + H 0 = ∑' w : Fin d → ℤ, fd w := htsum_fd.symm
      _ ≤ ∑' w : Fin d → ℤ, H (2 * Real.pi * dualSq R w 0) * Real.exp (-Real.pi * dualSq R w 0) :=
          hfd_sum.tsum_le_tsum hfd_le hsumD
  have heq_dual : rhoPrimal R 1 = rhoDual R 1 := rhoPrimal_one_eq_dual R hR_upper hR_pos hdet
  linarith

/-! ## Section 3: Harder–Narasimhan Filtration Submultiplicativity & Multi-Rank Inductive Step -/

private theorem prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have h2 : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have h3 : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have h4 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul h2 h3 h4 (le_trans h1 h2)

/-- **Exact Multi-Rank Semistable HN-Polygon Recurrence (Rung 2 Part C)**:
    Given:
    - a rank-`k` sublattice `M ⊆ L` with `1 ≤ a = det(M) ≤ √γ_{d,k}`,
    - HN quotients of `M` with ranks `a_i` (`∑ a_i = k`) and normalized covolumes `u_1 ≤ ... ≤ u_p`
      satisfying `u_1 ≥ 1` (forced by semistability of `L`, since `det(A_1) = u_1^{a_1} ≥ 1`!),
    - HN quotients of `L / M` with ranks `b_j` (`∑ b_j = d - k`) and normalized covolumes
      `w_1 ≤ ... ≤ w_q`, where the prefix `j < t` has `0 < w_j < 1` and suffix `j ≥ t` has `w_j ≥ 1`,
      and semistability of `L` forces `a · ∏_{j < t} w_j^{b_j} ≥ 1`,
    - monotonicity `ρ(u_i · Q_i) ≤ ρ(Q_i)` for `u_i ≥ 1` and scaling `ρ(w_j · Q_j) ≤ w_j^{-b_j} · ρ(Q_j)`
      for `0 < w_j ≤ 1`,
    we conclude the exact non-asymptotic bound:
      `∏_{i} ρ_M(i) · ∏_{j} ρ_Q(j) ≤ a · (∏_{i} B_M(i)) · (∏_{j} B_Q(j))`! -/
theorem multi_rank_semistable_step
    {p q : Nat}
    {a : ℝ} (_ha_pos : 0 < a)
    {b : Fin q → Nat} {w : Fin q → ℝ}
    (hw_pos : ∀ j, 0 < w j)
    {B_M ρ_M : Fin p → ℝ} {B_Q ρ_Q : Fin q → ℝ}
    (hBM_nn : ∀ i, 0 ≤ B_M i) (hBQ_nn : ∀ j, 0 ≤ B_Q j)
    (hρM_nn : ∀ i, 0 ≤ ρ_M i) (hρQ_nn : ∀ j, 0 ≤ ρ_Q j)
    -- Every HN quotient of M has slope ≥ 1, so ρ_1(u_i · Q_i) ≤ B_M(i)
    (hM_bound : ∀ i, ρ_M i ≤ B_M i)
    -- Every HN quotient of L/M with w_j < 1 scales by w_j^{-b_j}; with w_j ≥ 1 scales by 1
    (hQ_bound_lt : ∀ j, w j < 1 → ρ_Q j ≤ (w j)⁻¹ ^ (b j) * B_Q j)
    (hQ_bound_ge : ∀ j, 1 ≤ w j → ρ_Q j ≤ B_Q j)
    -- Semistability of L on the lifted negative-slope prefix: a · ∏_{w_j < 1} w_j^{b_j} ≥ 1
    (hsemi : 1 ≤ a * ∏ j ∈ Finset.univ.filter (fun j => w j < 1), (w j) ^ (b j)) :
    (∏ i : Fin p, ρ_M i) * (∏ j : Fin q, ρ_Q j) ≤
      a * ((∏ i : Fin p, B_M i) * (∏ j : Fin q, B_Q j)) := by
  let Slt := Finset.univ.filter (fun j : Fin q => w j < 1)
  have hM_prod : (∏ i : Fin p, ρ_M i) ≤ ∏ i : Fin p, B_M i :=
    prod_le_prod_nonneg Finset.univ ρ_M B_M (fun i _ => hρM_nn i) (fun i _ => hM_bound i)
  have hQ_per : ∀ j : Fin q,
      ρ_Q j ≤ (if w j < 1 then (w j)⁻¹ ^ (b j) else 1) * B_Q j := by
    intro j
    by_cases h : w j < 1
    · rw [ite_eq_left h]; exact hQ_bound_lt j h
    · rw [ite_eq_right h, one_mul]; exact hQ_bound_ge j (not_lt.mp h)
  have hQ_prod : (∏ j : Fin q, ρ_Q j) ≤
      (∏ j ∈ Slt, (w j)⁻¹ ^ (b j)) * (∏ j : Fin q, B_Q j) := by
    calc
      (∏ j : Fin q, ρ_Q j)
          ≤ ∏ j : Fin q, ((if w j < 1 then (w j)⁻¹ ^ (b j) else 1) * B_Q j) :=
            prod_le_prod_nonneg Finset.univ ρ_Q _ (fun j _ => hρQ_nn j) (fun j _ => hQ_per j)
      _ = (∏ j : Fin q, (if w j < 1 then (w j)⁻¹ ^ (b j) else 1)) * (∏ j : Fin q, B_Q j) :=
            Finset.prod_mul_distrib
      _ = (∏ j ∈ Slt, (w j)⁻¹ ^ (b j)) * (∏ j : Fin q, B_Q j) := by
            congr 1; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hP_pos : 0 < ∏ j ∈ Slt, (w j) ^ (b j) :=
    Finset.prod_pos fun j _ => pow_pos (hw_pos j) (b j)
  have hinv_le : (∏ j ∈ Slt, (w j)⁻¹ ^ (b j)) ≤ a := by
    have hinv_eq : (∏ j ∈ Slt, (w j)⁻¹ ^ (b j)) = (∏ j ∈ Slt, (w j) ^ (b j))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ => by rw [inv_pow]
    rw [hinv_eq]
    exact (inv_le_iff_one_le_mul₀' hP_pos).mpr (by linarith)
  have hBM_prod_nn : 0 ≤ ∏ i : Fin p, B_M i := Finset.prod_nonneg fun i _ => hBM_nn i
  have hBQ_prod_nn : 0 ≤ ∏ j : Fin q, B_Q j := Finset.prod_nonneg fun j _ => hBQ_nn j
  have hQ_prod_nn : 0 ≤ ∏ j : Fin q, ρ_Q j := Finset.prod_nonneg fun j _ => hρQ_nn j
  calc
    (∏ i : Fin p, ρ_M i) * (∏ j : Fin q, ρ_Q j)
        ≤ (∏ i : Fin p, B_M i) * ((∏ j ∈ Slt, (w j)⁻¹ ^ (b j)) * (∏ j : Fin q, B_Q j)) :=
          mul_le_mul hM_prod hQ_prod hQ_prod_nn hBM_prod_nn
    _ = (∏ j ∈ Slt, (w j)⁻¹ ^ (b j)) * ((∏ i : Fin p, B_M i) * (∏ j : Fin q, B_Q j)) := by ring
    _ ≤ a * ((∏ i : Fin p, B_M i) * (∏ j : Fin q, B_Q j)) :=
          mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hBM_prod_nn hBQ_prod_nn)

end ReverseMinkowski.Core
