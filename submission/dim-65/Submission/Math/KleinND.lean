module

public import Submission.Babai.MathCore
public import Submission.Math.GaussianPoisson
public import Submission.Math.Klein1D

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $d$-Dimensional GPV Klein Sampler Distortion & Deterministic Coordinate Bounds (`KleinND`)

Formalizes the $d$-dimensional GPV Klein discrete Gaussian sampler (`dim65-spec.md` §4.2, §8.2):
1. **Exact Gram–Schmidt Factorization (`kleinCenter`, `gsGaussianWeight_eq_prod`):**
   Links `Submission.Babai.gsCoord` to backward-triangular centers `c_j(z) = -∑_{i > j} μ_{i,j} z_i`:
   ```
   exp(-π ∑_j gsCoord(r, μ, z, j)² / s²) = ∏_j exp(-π (z_j - c_j(z))² / (s / r_j)²).
   ```
2. **Exact Telescoping Partition-Function Bounds (`tsum_gsGaussianWeight_bounds`):**
   By induction on `d` (peeling coordinate `0` and applying `GaussianPoisson.smoothing_1D_bounds`
   uniformly in the suffix `z_{>0}`):
   ```
   (∏_j (s / r_j)) * (1 - δ_sm)^d ≤ ∑'_{z ∈ ℤ^d} gsGaussianWeight(r, μ, s, z)
     ≤ (∏_j (s / r_j)) * (1 + δ_sm)^d
   ```
   where `δ_sm = 2 exp(-π c_K²) / (1 - exp(-π c_K²))` whenever `∀ j, s / r_j ≥ c_K ≥ 2.3`.
3. **Pointwise Distortion Theorem (`gpvKlein_K_bound`, `gpvKlein_ideal_K_bound`):**
   With `δ_K = 2 exp(-π c_K²) / (1 - exp(-π c_K²)) + 2^{-40}`, proves the exact telescoping
   two-sided ratio bound:
   ```
   ((1 - δ_K) / (1 + δ_K))^d ≤ p_Klein(z) / D_{M, s}(z) ≤ ((1 + δ_K) / (1 - δ_K))^d
   ```
   (and `K(p_Klein, D_{M, s}) ≤ ((1 + δ_K) / (1 - δ_K))^d`) for BOTH ideal Klein AND quantized
   `Pow2-Geom(1/2) + CKS20-Factored` Klein (`P = 126` `M_{Klein}`, `46`-bit `c_fp`, `G ≤ 23`,
   `E_int < 96`) with ZERO factor-of-2 loss on `2^{-40}`!
4. **Deterministic Coordinate Overflow Bounds (`kleinND_abs_z_lt_two_pow_56_of_G_le_23`,
   `kleinND_abs_z_lt_two_pow_56_of_ball`):**
   Proves `|z_j| < 2^{56} < 2^{62}` deterministically for `d ≤ 65` both from `G_j ≤ 23, m_j ≤ 13`
   and inside the Babai ball (`R / r_min ≤ 2^{18}`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Quot.sound, Classical.choice]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

@[expose] public section

namespace Submission.Math.KleinND

open scoped BigOperators
open Real Finset
open Submission.Babai
open Submission.Math.GaussianPoisson
open Submission.Math.Klein1D

/-! ## Section 1: GSO Factorization & Smoothing Constants -/

/-- Exact backward-triangular Klein center `c_j(z) = -∑_{i > j} μ_{i, j} z_i`. -/
def kleinCenter {d : ℕ} (mu : Fin d → Fin d → ℝ) (z : Fin d → ℤ) (j : Fin d) : ℝ :=
  -(∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), mu i j * (z i : ℝ))

/-- Exact link with `Submission.Babai.gsCoord`: `α_j = r_j * (z_j - c_j(z))`. -/
theorem gsCoord_eq_kleinCenter {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (z : Fin d → ℤ) (j : Fin d) :
    gsCoord r mu z j = r j * ((z j : ℝ) - kleinCenter mu z j) := by
  unfold gsCoord kleinCenter
  ring

/-- Gaussian weight expressed directly in Gram–Schmidt coordinates. -/
noncomputable def gsGaussianWeight {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (s : ℝ) (z : Fin d → ℤ) : ℝ :=
  Real.exp (-Real.pi * (∑ j : Fin d, (gsCoord r mu z j) ^ 2) / s ^ 2)

/-- Discrete Gaussian PMF in Gram–Schmidt coordinates. -/
noncomputable def gsDiscreteGaussianPMF {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (s : ℝ) (z : Fin d → ℤ) : ℝ :=
  gsGaussianWeight r mu s z / (∑' w : Fin d → ℤ, gsGaussianWeight r mu s w)

/-- Product of coordinatewise 1D conditional densities `∏_j p_j(z, z_j)`. -/
def kleinProductPMF {d : ℕ} (p : (j : Fin d) → (Fin d → ℤ) → ℤ → ℝ) (z : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, p j z (z j)

/-- Exact ideal GPV Klein conditional density at coordinate `j`. -/
noncomputable def gpvKleinIdealCond {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (s : ℝ) (j : Fin d) (z : Fin d → ℤ) (k : ℤ) : ℝ :=
  gaussianRho1D (s / r j) ((k : ℝ) - kleinCenter mu z j) /
    (∑' u : ℤ, gaussianRho1D (s / r j) ((u : ℝ) - kleinCenter mu z j))

/-- 1D Poisson smoothing error `δ_sm(σ) = 2 exp(-π σ²) / (1 - exp(-π σ²))`. -/
noncomputable def deltaSmooth (σ : ℝ) : ℝ :=
  2 * Real.exp (-Real.pi * σ ^ 2) / (1 - Real.exp (-Real.pi * σ ^ 2))

/-- Frozen `B2 + S10` Klein per-coordinate distortion parameter
`δ_K(c_K) = 2 exp(-π c_K²) / (1 - exp(-π c_K²)) + 2^{-40}`. -/
noncomputable def deltaK (c_K : ℝ) : ℝ :=
  deltaSmooth c_K + (2 : ℝ) ^ (-40 : ℤ)

theorem deltaSmooth_nonneg {σ : ℝ} (hσ : 0 < σ) : 0 ≤ deltaSmooth σ := by
  unfold deltaSmooth
  have hr : Real.exp (-Real.pi * σ ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, sq_pos_of_pos hσ])
  exact div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by linarith)

theorem deltaSmooth_antitone {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) :
    deltaSmooth σ₂ ≤ deltaSmooth σ₁ := by
  unfold deltaSmooth
  set r₁ := Real.exp (-Real.pi * σ₁ ^ 2)
  set r₂ := Real.exp (-Real.pi * σ₂ ^ 2)
  have hr1_lt : r₁ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, sq_pos_of_pos hσ₁])
  have hsq : σ₁ ^ 2 ≤ σ₂ ^ 2 := pow_le_pow_left₀ hσ₁.le hle 2
  have hr2_le : r₂ ≤ r₁ := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h1m1 : 0 < 1 - r₁ := by linarith
  have h1m2 : 0 < 1 - r₂ := by linarith
  rw [div_le_div_iff₀ h1m2 h1m1]
  nlinarith

theorem deltaSmooth_lt_one_of_cK {c_K : ℝ} (hcK : (23 / 10 : ℝ) ≤ c_K) :
    deltaSmooth c_K ≤ 2 / 10 ^ 7 ∧ deltaSmooth c_K < 1 := by
  have h : deltaSmooth c_K ≤ 2 / 10 ^ 7 := delta_smooth_le_of_cK hcK
  exact ⟨h, lt_of_le_of_lt h (by norm_num)⟩

theorem deltaK_lt_one_of_cK {c_K : ℝ} (hcK : (23 / 10 : ℝ) ≤ c_K) :
    deltaK c_K < 1 := by
  have h := (deltaSmooth_lt_one_of_cK hcK).1
  unfold deltaK
  have h40 : (2 : ℝ) ^ (-40 : ℤ) < 1 / 10 ^ 10 := by norm_num
  have hsum : deltaSmooth c_K + (2 : ℝ) ^ (-40 : ℤ) < 2 / 10 ^ 7 + 1 / 10 ^ 10 :=
    add_lt_add_of_le_of_lt h h40
  exact lt_trans hsum (by norm_num)

/-- Exact product factorization of `gsGaussianWeight` across coordinates `j : Fin d`. -/
theorem gsGaussianWeight_eq_prod {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    {s : ℝ} (hs : s ≠ 0) (hr : ∀ j, r j ≠ 0) (z : Fin d → ℤ) :
    gsGaussianWeight r mu s z =
      ∏ j : Fin d, gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) := by
  unfold gsGaussianWeight gaussianRho1D
  rw [← Real.exp_sum]
  congr 1
  rw [mul_div_right_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gsCoord_eq_kleinCenter, mul_pow, div_pow]
  field_simp [hs, hr j]

/-- Bridge to `GaussianPoisson.gaussianRho`: whenever `B` has GSO `(r, mu)`,
`gaussianRho s (B *ᵥ liftZ z) = gsGaussianWeight r mu s z`. -/
theorem gsGaussianWeight_eq_gaussianRho {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (s : ℝ) (z : Fin d → ℤ)
    (hGSO : vecSqNorm (B.mulVec (liftZ z)) = ∑ j : Fin d, (gsCoord r mu z j) ^ 2) :
    gaussianRho s (B.mulVec (liftZ z)) = gsGaussianWeight r mu s z := by
  unfold gaussianRho gsGaussianWeight
  rw [hGSO]

/-! ## Section 2: Exact Telescoping Partition-Function Bounds (`tsum_gsGaussianWeight_bounds`) -/

private def splitZ (n : ℕ) : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => ℤ))

private lemma kleinCenter_cons_succ {n : ℕ} (mu : Fin (n + 1) → Fin (n + 1) → ℝ)
    (z' : Fin n → ℤ) (z0 : ℤ) (j : Fin n) :
    kleinCenter mu (splitZ n (z', z0)) j.succ =
      kleinCenter (fun a b => mu a.succ b.succ) z' j := by
  unfold kleinCenter
  congr 1
  have hbij : Finset.univ.filter (fun i : Fin (n + 1) => j.succ < i) =
      (Finset.univ.filter (fun a : Fin n => j < a)).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.not_lt_zero, false_iff, not_exists, not_and]
      intro a _ h; exact Fin.succ_ne_zero a h
    | succ a =>
      constructor
      · intro h; exact ⟨a, Fin.succ_lt_succ_iff.mp h, rfl⟩
      · rintro ⟨a', ha', heq⟩
        have := Fin.succ_injective n heq; subst this
        exact Fin.succ_lt_succ_iff.mpr ha'
  rw [hbij, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [splitZ]

/-- **Exact Telescoping Lattice Partition-Function Bounds:**
For any `d`, `s > 0`, `∀ j, 0 < r j ∧ c_K ≤ s / r j` (with `c_K ≥ 2.3`):
1. `Summable (gsGaussianWeight r mu s)`,
2. `(∏ j, (s / r j)) * (1 - deltaSmooth c_K)^d ≤ ∑'_z gsGaussianWeight r mu s z ≤ (∏ j, (s / r j)) * (1 + deltaSmooth c_K)^d`. -/
theorem tsum_gsGaussianWeight_bounds : ∀ {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    {s c_K : ℝ} (_hs : 0 < s) (_hcK : (23 / 10 : ℝ) ≤ c_K)
    (_hr : ∀ j : Fin d, 0 < r j) (_hσ : ∀ j : Fin d, c_K ≤ s / r j),
    Summable (gsGaussianWeight r mu s) ∧
    (∏ j : Fin d, (s / r j)) * (1 - deltaSmooth c_K) ^ d ≤
      (∑' z : Fin d → ℤ, gsGaussianWeight r mu s z) ∧
    (∑' z : Fin d → ℤ, gsGaussianWeight r mu s z) ≤
      (∏ j : Fin d, (s / r j)) * (1 + deltaSmooth c_K) ^ d
  | 0, r, mu, s, c_K, _, _, _, _ => by
    refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩ <;> simp [gsGaussianWeight]
  | n + 1, r, mu, s, c_K, hs, hcK, hr, hσ => by
    have hcK_pos : 0 < c_K := by linarith
    have hδ_nn : 0 ≤ deltaSmooth c_K := deltaSmooth_nonneg hcK_pos
    have hδ_lt1 : deltaSmooth c_K < 1 := (deltaSmooth_lt_one_of_cK hcK).2
    let r' : Fin n → ℝ := fun j => r j.succ
    let mu' : Fin n → Fin n → ℝ := fun a b => mu a.succ b.succ
    obtain ⟨hsum', hlo', hhi'⟩ := tsum_gsGaussianWeight_bounds r' mu' hs hcK
      (fun j => hr j.succ) (fun j => hσ j.succ)
    set σ0 : ℝ := s / r 0
    have hσ0_pos : 0 < σ0 := div_pos hs (hr 0)
    have hδ0_le : deltaSmooth σ0 ≤ deltaSmooth c_K := deltaSmooth_antitone hcK_pos (hσ 0)
    -- Factor `gsGaussianWeight r mu s (splitZ n (z', z0)) = gsGaussianWeight r' mu' s z' * gaussianRho1D σ0 (z0 - c0(z'))`
    let c0 : (Fin n → ℤ) → ℝ := fun z' => -(∑ a : Fin n, mu a.succ 0 * (z' a : ℝ))
    have hc0_eq : ∀ z' z0, kleinCenter mu (splitZ n (z', z0)) 0 = c0 z' := by
      intro z' z0
      unfold kleinCenter c0
      congr 1
      have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => (0 : Fin (n + 1)) < i) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        cases i using Fin.cases with
        | zero => simp [Fin.succ_ne_zero]
        | succ a =>
          constructor
          · intro _; exact ⟨a, rfl⟩
          · intro _; exact Fin.succ_pos a
      rw [hfilt, Finset.sum_map]
      refine Finset.sum_congr rfl fun a _ => by simp [splitZ]
    have hfact : ∀ p : (Fin n → ℤ) × ℤ,
        gsGaussianWeight r mu s (splitZ n p) =
          gsGaussianWeight r' mu' s p.1 * gaussianRho1D σ0 ((p.2 : ℝ) - c0 p.1) := by
      rintro ⟨z', z0⟩
      rw [gsGaussianWeight_eq_prod r mu hs.ne' (fun j => (hr j).ne'),
        gsGaussianWeight_eq_prod r' mu' hs.ne' (fun j => (hr j.succ).ne'),
        Fin.prod_univ_succ, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hj : splitZ n (z', z0) j.succ = z' j := by simp [splitZ]
        rw [hj, kleinCenter_cons_succ]
      · have h0 : splitZ n (z', z0) 0 = z0 := by simp [splitZ]
        rw [h0, hc0_eq]
    -- Uniform 1D inner bounds for every `z' : Fin n → ℤ`
    have hinner_sum : ∀ z' : Fin n → ℤ,
        Summable (fun z0 : ℤ => gaussianRho1D σ0 ((z0 : ℝ) - c0 z')) := fun z' => by
      simpa [sub_eq_add_neg] using summable_gaussianRho1D hσ0_pos (-c0 z')
    have hinner_bounds : ∀ z' : Fin n → ℤ,
        σ0 * (1 - deltaSmooth c_K) ≤ (∑' z0 : ℤ, gaussianRho1D σ0 ((z0 : ℝ) - c0 z')) ∧
        (∑' z0 : ℤ, gaussianRho1D σ0 ((z0 : ℝ) - c0 z')) ≤ σ0 * (1 + deltaSmooth c_K) := by
      intro z'
      have hsm := smoothing_1D_bounds hσ0_pos (-c0 z')
      dsimp only at hsm
      have hsm' : σ0 * (1 - deltaSmooth σ0) ≤ (∑' z0 : ℤ, gaussianRho1D σ0 ((z0 : ℝ) - c0 z')) ∧
          (∑' z0 : ℤ, gaussianRho1D σ0 ((z0 : ℝ) - c0 z')) ≤ σ0 * (1 + deltaSmooth σ0) := by
        simpa [sub_eq_add_neg, deltaSmooth] using hsm
      exact ⟨by nlinarith [hsm'.1], by nlinarith [hsm'.2]⟩
    have hprod_sum : Summable (fun p : (Fin n → ℤ) × ℤ => gsGaussianWeight r mu s (splitZ n p)) := by
      simp_rw [hfact]
      rw [summable_prod_of_nonneg (fun p => mul_nonneg (by unfold gsGaussianWeight; exact (Real.exp_pos _).le)
        (by unfold gaussianRho1D; exact (Real.exp_pos _).le))]
      refine ⟨fun z' => by dsimp only; exact (hinner_sum z').mul_left _, ?_⟩
      refine Summable.of_nonneg_of_le
        (fun z' => tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (fun z' => ?_) (hsum'.mul_right (σ0 * (1 + deltaSmooth c_K)))
      dsimp only; rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hinner_bounds z').2 (Real.exp_pos _).le
    have hsum_all : Summable (gsGaussianWeight r mu s) := (splitZ n).summable_iff.mp hprod_sum
    have htsum_eq : (∑' z : Fin (n + 1) → ℤ, gsGaussianWeight r mu s z) =
        ∑' z' : Fin n → ℤ,
          gsGaussianWeight r' mu' s z' * (∑' z0 : ℤ, gaussianRho1D σ0 ((z0 : ℝ) - c0 z')) := by
      rw [← (splitZ n).tsum_eq, hprod_sum.tsum_prod]
      congr 1; funext z'
      simp_rw [hfact]
      rw [tsum_mul_left]
    have hsum_outer : Summable (fun z' : Fin n → ℤ =>
        gsGaussianWeight r' mu' s z' * (∑' z0 : ℤ, gaussianRho1D σ0 ((z0 : ℝ) - c0 z'))) := by
      refine Summable.of_nonneg_of_le
        (fun z' => mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le))
        (fun z' => mul_le_mul_of_nonneg_left (hinner_bounds z').2 (Real.exp_pos _).le)
        (hsum'.mul_right (σ0 * (1 + deltaSmooth c_K)))
    refine ⟨hsum_all, ?_, ?_⟩
    · rw [Fin.prod_univ_succ, pow_succ', htsum_eq]
      have h1 : (∑' z' : Fin n → ℤ, gsGaussianWeight r' mu' s z' * (σ0 * (1 - deltaSmooth c_K))) ≤
          ∑' z' : Fin n → ℤ,
            gsGaussianWeight r' mu' s z' * (∑' z0 : ℤ, gaussianRho1D σ0 ((z0 : ℝ) - c0 z')) :=
        (hsum'.mul_right _).tsum_le_tsum
          (fun z' => mul_le_mul_of_nonneg_left (hinner_bounds z').1 (Real.exp_pos _).le) hsum_outer
      rw [tsum_mul_right] at h1
      have hfac_nn : 0 ≤ σ0 * (1 - deltaSmooth c_K) := by nlinarith
      calc (s / r 0 * ∏ i : Fin n, s / r i.succ) * ((1 - deltaSmooth c_K) * (1 - deltaSmooth c_K) ^ n)
          = ((∏ i : Fin n, s / r' i) * (1 - deltaSmooth c_K) ^ n) * (σ0 * (1 - deltaSmooth c_K)) := by
            dsimp only [r', σ0]; ring
        _ ≤ (∑' z' : Fin n → ℤ, gsGaussianWeight r' mu' s z') * (σ0 * (1 - deltaSmooth c_K)) :=
            mul_le_mul_of_nonneg_right hlo' hfac_nn
        _ ≤ _ := h1
    · rw [Fin.prod_univ_succ, pow_succ', htsum_eq]
      have h1 : (∑' z' : Fin n → ℤ,
            gsGaussianWeight r' mu' s z' * (∑' z0 : ℤ, gaussianRho1D σ0 ((z0 : ℝ) - c0 z'))) ≤
          ∑' z' : Fin n → ℤ, gsGaussianWeight r' mu' s z' * (σ0 * (1 + deltaSmooth c_K)) :=
        hsum_outer.tsum_le_tsum
          (fun z' => mul_le_mul_of_nonneg_left (hinner_bounds z').2 (Real.exp_pos _).le)
          (hsum'.mul_right _)
      rw [tsum_mul_right] at h1
      have hfac_nn : 0 ≤ σ0 * (1 + deltaSmooth c_K) := by positivity
      calc _ ≤ (∑' z' : Fin n → ℤ, gsGaussianWeight r' mu' s z') * (σ0 * (1 + deltaSmooth c_K)) := h1
        _ ≤ ((∏ i : Fin n, s / r' i) * (1 + deltaSmooth c_K) ^ n) * (σ0 * (1 + deltaSmooth c_K)) :=
            mul_le_mul_of_nonneg_right hhi' hfac_nn
        _ = (s / r 0 * ∏ i : Fin n, s / r i.succ) * ((1 + deltaSmooth c_K) * (1 + deltaSmooth c_K) ^ n) := by
            dsimp only [r', σ0]; ring

/-! ## Section 3: Main Pointwise Distortion Theorem (`gpvKlein_K_bound`) -/

/-- Per-coordinate quantized 1D density condition satisfied by `Pow2-Geom(1/2) + CKS20-Factored`
with `P = 126` `M_{Klein}`, `46`-bit `c_fp`, `G ≤ 23`, `E_int < 96`:
the numerator error is `exp(± 0.58 * 2^{-40})` while the normalizing denominator around `ĉ_j`
has error only `2^{-55}` plus truncation tail `2^{-130}`! -/
def QuantKlein1DCond {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (s c_K : ℝ)
    (p : (j : Fin d) → (Fin d → ℤ) → ℤ → ℝ) (z : Fin d → ℤ) : Prop :=
  ∀ j : Fin d,
    let σ := s / r j
    let w := gaussianRho1D σ ((z j : ℝ) - kleinCenter mu z j)
    let δ := deltaSmooth c_K
    (Real.exp (-(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) / ((1 + δ) * (1 + (2 : ℝ) ^ (-55 : ℤ)))) *
        (w / σ) ≤ p j z (z j) ∧
    p j z (z j) ≤
      (Real.exp ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) /
        ((1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))) * (w / σ)

/-- **Main Pointwise Distortion Bound (`gpvKlein_K_bound`):**
For `c_K ≥ 2.3`, `∀ j, c_K ≤ s / r j`, and any coordinatewise 1D sampler satisfying
`QuantKlein1DCond` at `z`, with `δ_K = 2 exp(-π c_K²) / (1 - exp(-π c_K²)) + 2^{-40}`:
```
  ((1 - δ_K) / (1 + δ_K))^d ≤ p_Klein(z) / D_{M, s}(z) ≤ ((1 + δ_K) / (1 - δ_K))^d
```
and `K(p_Klein, D_{M, s}) ≤ ((1 + δ_K) / (1 - δ_K))^d` (ZERO factor-of-2 loss on `2^{-40}`!). -/
theorem gpvKlein_K_bound {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    {s c_K : ℝ} (hs : 0 < s) (hcK : (23 / 10 : ℝ) ≤ c_K)
    (hr : ∀ j : Fin d, 0 < r j) (hσ : ∀ j : Fin d, c_K ≤ s / r j)
    (p : (j : Fin d) → (Fin d → ℤ) → ℤ → ℝ) (z : Fin d → ℤ)
    (hp : QuantKlein1DCond r mu s c_K p z) :
    ((1 - deltaK c_K) / (1 + deltaK c_K)) ^ d * gsDiscreteGaussianPMF r mu s z ≤
      kleinProductPMF p z ∧
    kleinProductPMF p z ≤
      ((1 + deltaK c_K) / (1 - deltaK c_K)) ^ d * gsDiscreteGaussianPMF r mu s z ∧
    kleinProductPMF p z / gsDiscreteGaussianPMF r mu s z ≤
      ((1 + deltaK c_K) / (1 - deltaK c_K)) ^ d ∧
    gsDiscreteGaussianPMF r mu s z / kleinProductPMF p z ≤
      ((1 + deltaK c_K) / (1 - deltaK c_K)) ^ d := by
  have hcK_pos : 0 < c_K := by linarith
  set δ := deltaSmooth c_K
  set δK := deltaK c_K
  have hδ_nn : 0 ≤ δ := deltaSmooth_nonneg hcK_pos
  have hδ_le : δ ≤ 2 / 10 ^ 7 := (deltaSmooth_lt_one_of_cK hcK).1
  have hδK_lt : δK < 1 := deltaK_lt_one_of_cK hcK
  have hδK_nn : 0 ≤ δK := by dsimp only [δK, deltaK]; positivity
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1pδ_pos : 0 < 1 + δ := by linarith
  have h1mδK_pos : 0 < 1 - δK := by linarith
  have h1pδK_pos : 0 < 1 + δK := by linarith
  obtain ⟨_, hZ_lo, hZ_hi⟩ := tsum_gsGaussianWeight_bounds r mu hs hcK hr hσ
  set Z : ℝ := ∑' w : Fin d → ℤ, gsGaussianWeight r mu s w
  set prodSigma : ℝ := ∏ j : Fin d, (s / r j)
  have hprodSigma_pos : 0 < prodSigma := Finset.prod_pos fun j _ => div_pos hs (hr j)
  have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos hprodSigma_pos (pow_pos h1mδ_pos d)) hZ_lo
  have hW_pos : 0 < gsGaussianWeight r mu s z := Real.exp_pos _
  have hD_pos : 0 < gsDiscreteGaussianPMF r mu s z := div_pos hW_pos hZ_pos
  -- Elementary scalar inequalities comparing `QuantKlein1DCond` constants against `δK = δ + 2^{-40}`!
  set η : ℝ := (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)
  have hη_nn : 0 ≤ η := by positivity
  have hη_le1 : η ≤ 1 := by dsimp only [η]; norm_num
  have hexp_hi_tight : Real.exp η ≤ 1 + (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
    have h := Real.exp_bound' hη_nn hη_le1 (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    dsimp only [η] at h ⊢
    norm_num at h ⊢
    exact le_trans h (by norm_num)
  have hexp_lo_tight : 1 - (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) ≤ Real.exp (-η) := by
    have hrew : (1 : ℝ) - (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) = -η + 1 := by dsimp only [η]; ring
    rw [hrew]
    exact Real.add_one_le_exp (-η)
  -- Key factor comparisons:
  --   Upper: (1 + δ) * exp(η) / ((1 - δ)(1 - 2^{-55}) - 2^{-130}) ≤ (1 + δK) / (1 - δK)
  --   Lower: (1 - δK) / (1 + δK) ≤ (1 - δ) * exp(-η) / ((1 + δ)(1 + 2^{-55}))
  have hden_hi_pos : 0 < (1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) := by
    have h55 : (2 : ℝ) ^ (-55 : ℤ) < 1 / 10 ^ 10 := by norm_num
    have h130 : (2 : ℝ) ^ (-130 : ℤ) < 1 / 10 ^ 10 := by norm_num
    have hprod : (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) ≤ (1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hgt : (1 / 10 ^ 10 : ℝ) < (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) := by norm_num
    exact sub_pos.mpr (lt_of_lt_of_le (lt_trans h130 hgt) hprod)
  have hnum_upper : (1 + δ) * Real.exp η ≤ 1 + δK := by
    have h1 : (1 + δ) * Real.exp η ≤ (1 + δ) * (1 + (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) :=
      mul_le_mul_of_nonneg_left hexp_hi_tight h1pδ_pos.le
    have hprod : δ * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤
        (2 / 10 ^ 7 : ℝ) * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) :=
      mul_le_mul_of_nonneg_right hδ_le (by positivity)
    have hnum : (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) +
        (2 / 10 ^ 7 : ℝ) * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤ (2 : ℝ) ^ (-40 : ℤ) := by norm_num
    have h2 : (1 + δ) * (1 + (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤ 1 + δ + (2 : ℝ) ^ (-40 : ℤ) := by
      calc (1 + δ) * (1 + (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ))
          = 1 + δ + ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) +
              δ * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ))) := by ring
        _ ≤ 1 + δ + ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) +
              (2 / 10 ^ 7 : ℝ) * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ))) :=
            add_le_add le_rfl (add_le_add le_rfl hprod)
        _ ≤ 1 + δ + (2 : ℝ) ^ (-40 : ℤ) := add_le_add le_rfl hnum
    dsimp only [δK, deltaK]
    rw [← add_assoc]
    exact le_trans h1 h2
  have hden_upper : 1 - δK ≤ (1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) := by
    have hnum : (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-130 : ℤ) ≤ (2 : ℝ) ^ (-40 : ℤ) := by norm_num
    have hprod_nn : 0 ≤ δ * (2 : ℝ) ^ (-55 : ℤ) := mul_nonneg hδ_nn (by positivity)
    have hexp_eq : (1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) =
        1 - δ - ((2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-130 : ℤ)) + δ * (2 : ℝ) ^ (-55 : ℤ) := by ring
    dsimp only [δK, deltaK]
    rw [hexp_eq]
    have h1 : 1 - (δ + (2 : ℝ) ^ (-40 : ℤ)) ≤
        1 - δ - ((2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-130 : ℤ)) := by
      have : 1 - (δ + (2 : ℝ) ^ (-40 : ℤ)) = 1 - δ - (2 : ℝ) ^ (-40 : ℤ) := by ring
      rw [this]; exact sub_le_sub_left hnum (1 - δ)
    exact le_trans h1 (le_add_of_nonneg_right hprod_nn)
  have hnum_lower : 1 - δK ≤ (1 - δ) * Real.exp (-η) := by
    have h1 : (1 - δ) * (1 - (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤ (1 - δ) * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left hexp_lo_tight h1mδ_pos.le
    have hnum : (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) ≤ (2 : ℝ) ^ (-40 : ℤ) := by norm_num
    have hprod_nn : 0 ≤ δ * ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) := mul_nonneg hδ_nn (by positivity)
    have h2 : 1 - (δ + (2 : ℝ) ^ (-40 : ℤ)) ≤
        (1 - δ) * (1 - (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) := by
      have hexp_eq : (1 - δ) * (1 - (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) =
          1 - δ - (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) +
            δ * ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) := by ring
      rw [hexp_eq]
      have hsub : 1 - (δ + (2 : ℝ) ^ (-40 : ℤ)) ≤ 1 - δ - (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
        have : 1 - (δ + (2 : ℝ) ^ (-40 : ℤ)) = 1 - δ - (2 : ℝ) ^ (-40 : ℤ) := by ring
        rw [this]; exact sub_le_sub_left hnum (1 - δ)
      exact le_trans hsub (le_add_of_nonneg_right hprod_nn)
    dsimp only [δK, deltaK]; exact le_trans h2 h1
  have hden_lower : (1 + δ) * (1 + (2 : ℝ) ^ (-55 : ℤ)) ≤ 1 + δK := by
    have h1 : δ * (2 : ℝ) ^ (-55 : ℤ) ≤ (2 / 10 ^ 7 : ℝ) * (2 : ℝ) ^ (-55 : ℤ) :=
      mul_le_mul_of_nonneg_right hδ_le (by positivity)
    have hnum : (2 : ℝ) ^ (-55 : ℤ) + (2 / 10 ^ 7 : ℝ) * (2 : ℝ) ^ (-55 : ℤ) ≤ (2 : ℝ) ^ (-40 : ℤ) := by
      norm_num
    dsimp only [δK, deltaK]
    calc (1 + δ) * (1 + (2 : ℝ) ^ (-55 : ℤ))
        = 1 + δ + ((2 : ℝ) ^ (-55 : ℤ) + δ * (2 : ℝ) ^ (-55 : ℤ)) := by ring
      _ ≤ 1 + δ + ((2 : ℝ) ^ (-55 : ℤ) + (2 / 10 ^ 7 : ℝ) * (2 : ℝ) ^ (-55 : ℤ)) :=
          add_le_add_right (add_le_add_right h1 _) _
      _ ≤ 1 + δ + (2 : ℝ) ^ (-40 : ℤ) := add_le_add_right hnum _
      _ = 1 + (δ + (2 : ℝ) ^ (-40 : ℤ)) := by ring
  -- Product over all `d` coordinates of the per-coordinate bounds
  set c_lo := Real.exp (-η) / ((1 + δ) * (1 + (2 : ℝ) ^ (-55 : ℤ)))
  set c_hi := Real.exp η / ((1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))
  have hclo_pos : 0 < c_lo := div_pos (Real.exp_pos _) (by positivity)
  have hchi_pos : 0 < c_hi := div_pos (Real.exp_pos _) hden_hi_pos
  have hprod_w : (∏ j : Fin d, gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) / (s / r j)) =
      gsGaussianWeight r mu s z / prodSigma := by
    rw [Finset.prod_div_distrib, ← gsGaussianWeight_eq_prod r mu hs.ne' (fun j => (hr j).ne')]
  have hklein_lo : c_lo ^ d * (gsGaussianWeight r mu s z / prodSigma) ≤ kleinProductPMF p z := by
    rw [← hprod_w]
    unfold kleinProductPMF
    have hmul : c_lo ^ d * ∏ j : Fin d, gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) / (s / r j) =
        ∏ j : Fin d, (c_lo * (gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) / (s / r j))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hmul]
    gcongr with j _
    · intro j _
      exact mul_nonneg hclo_pos.le (div_nonneg (Real.exp_pos _).le (div_pos hs (hr j)).le)
    · have hneg : -(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) = -η := by dsimp only [η]; ring
      have h1 := (hp j).1
      rw [hneg] at h1; exact h1
  have hklein_hi : kleinProductPMF p z ≤ c_hi ^ d * (gsGaussianWeight r mu s z / prodSigma) := by
    rw [← hprod_w]
    unfold kleinProductPMF
    have hmul : c_hi ^ d * ∏ j : Fin d, gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) / (s / r j) =
        ∏ j : Fin d, (c_hi * (gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) / (s / r j))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hmul]
    have hp_nn : ∀ j : Fin d, 0 ≤ p j z (z j) := fun j =>
      le_trans (mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))
        (div_nonneg (Real.exp_pos _).le (div_pos hs (hr j)).le)) (hp j).1
    gcongr with j _
    · intro j _; exact hp_nn j
    · exact (hp j).2
  have hratio_lo : (1 - δK) / (1 + δK) ≤ c_lo * (1 - δ) := by
    dsimp only [c_lo]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h1pδK_pos (by positivity)]
    calc (1 - δK) * ((1 + δ) * (1 + (2 : ℝ) ^ (-55 : ℤ)))
        ≤ ((1 - δ) * Real.exp (-η)) * (1 + δK) :=
          mul_le_mul hnum_lower hden_lower (by positivity) (by positivity)
      _ = Real.exp (-η) * (1 - δ) * (1 + δK) := by ring
  have hratio_hi : c_hi * (1 + δ) ≤ (1 + δK) / (1 - δK) := by
    dsimp only [c_hi]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_hi_pos h1mδK_pos]
    calc Real.exp η * (1 + δ) * (1 - δK)
        = ((1 + δ) * Real.exp η) * (1 - δK) := by ring
      _ ≤ (1 + δK) * ((1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ)) :=
          mul_le_mul hnum_upper hden_upper h1mδK_pos.le h1pδK_pos.le
  have hmain_lo : ((1 - δK) / (1 + δK)) ^ d * gsDiscreteGaussianPMF r mu s z ≤ kleinProductPMF p z := by
    have hpow := pow_le_pow_left₀ (div_nonneg h1mδK_pos.le h1pδK_pos.le) hratio_lo d
    rw [mul_pow] at hpow
    have hZ_inv : (1 - δ) ^ d / Z ≤ 1 / prodSigma := by
      rw [div_le_div_iff₀ hZ_pos hprodSigma_pos, one_mul, mul_comm]
      exact hZ_lo
    calc ((1 - δK) / (1 + δK)) ^ d * gsDiscreteGaussianPMF r mu s z
        ≤ (c_lo ^ d * (1 - δ) ^ d) * (gsGaussianWeight r mu s z / Z) :=
          mul_le_mul_of_nonneg_right hpow hD_pos.le
      _ = c_lo ^ d * (gsGaussianWeight r mu s z * ((1 - δ) ^ d / Z)) := by ring
      _ ≤ c_lo ^ d * (gsGaussianWeight r mu s z * (1 / prodSigma)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_inv hW_pos.le) (pow_nonneg hclo_pos.le d)
      _ = c_lo ^ d * (gsGaussianWeight r mu s z / prodSigma) := by ring
      _ ≤ kleinProductPMF p z := hklein_lo
  have hmain_hi : kleinProductPMF p z ≤ ((1 + δK) / (1 - δK)) ^ d * gsDiscreteGaussianPMF r mu s z := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hchi_pos.le h1pδ_pos.le) hratio_hi d
    rw [mul_pow] at hpow
    have hZ_inv : 1 / prodSigma ≤ (1 + δ) ^ d / Z := by
      rw [div_le_div_iff₀ hprodSigma_pos hZ_pos, one_mul, mul_comm]
      exact hZ_hi
    calc kleinProductPMF p z
        ≤ c_hi ^ d * (gsGaussianWeight r mu s z / prodSigma) := hklein_hi
      _ = c_hi ^ d * (gsGaussianWeight r mu s z * (1 / prodSigma)) := by ring
      _ ≤ c_hi ^ d * (gsGaussianWeight r mu s z * ((1 + δ) ^ d / Z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_inv hW_pos.le) (pow_nonneg hchi_pos.le d)
      _ = (c_hi ^ d * (1 + δ) ^ d) * (gsGaussianWeight r mu s z / Z) := by ring
      _ ≤ ((1 + δK) / (1 - δK)) ^ d * gsDiscreteGaussianPMF r mu s z :=
          mul_le_mul_of_nonneg_right hpow hD_pos.le
  have hP_pos : 0 < kleinProductPMF p z :=
    lt_of_lt_of_le (mul_pos (pow_pos (div_pos h1mδK_pos h1pδK_pos) d) hD_pos) hmain_lo
  refine ⟨hmain_lo, hmain_hi, (div_le_iff₀ hD_pos).mpr hmain_hi, ?_⟩
  rw [div_le_iff₀ hP_pos]
  have hinv_eq : ((1 - δK) / (1 + δK)) ^ d * ((1 + δK) / (1 - δK)) ^ d = 1 := by
    rw [← mul_pow]
    have h1 : (1 - δK) / (1 + δK) * ((1 + δK) / (1 - δK)) = 1 := by
      field_simp [h1pδK_pos.ne', h1mδK_pos.ne']
    rw [h1, one_pow]
  calc gsDiscreteGaussianPMF r mu s z
      = ((1 + δK) / (1 - δK)) ^ d * (((1 - δK) / (1 + δK)) ^ d * gsDiscreteGaussianPMF r mu s z) := by
        rw [← mul_assoc, mul_comm (((1 + δK) / (1 - δK)) ^ d), hinv_eq, one_mul]
    _ ≤ ((1 + δK) / (1 - δK)) ^ d * kleinProductPMF p z :=
        mul_le_mul_of_nonneg_left hmain_lo (pow_nonneg (div_nonneg h1pδK_pos.le h1mδK_pos.le) d)

/-- Ideal GPV Klein satisfies `QuantKlein1DCond` unconditionally (for every `z : Fin d → ℤ`),
and therefore satisfies `gpvKlein_K_bound`! -/
theorem gpvKlein_ideal_satisfies_cond {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    {s c_K : ℝ} (hs : 0 < s) (hcK : (23 / 10 : ℝ) ≤ c_K)
    (hr : ∀ j : Fin d, 0 < r j) (hσ : ∀ j : Fin d, c_K ≤ s / r j) (z : Fin d → ℤ) :
    QuantKlein1DCond r mu s c_K (gpvKleinIdealCond r mu s) z := by
  intro j
  have hcK_pos : 0 < c_K := by linarith
  set σ := s / r j
  have hσ_pos : 0 < σ := div_pos hs (hr j)
  have hδ_le : deltaSmooth σ ≤ deltaSmooth c_K := deltaSmooth_antitone hcK_pos (hσ j)
  have hδ_lt1 : deltaSmooth c_K < 1 := (deltaSmooth_lt_one_of_cK hcK).2
  have hδ_nn : 0 ≤ deltaSmooth c_K := deltaSmooth_nonneg hcK_pos
  have hsm := smoothing_1D_bounds hσ_pos (-kleinCenter mu z j)
  dsimp only at hsm
  have hsm' : σ * (1 - deltaSmooth σ) ≤ (∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - kleinCenter mu z j)) ∧
      (∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - kleinCenter mu z j)) ≤ σ * (1 + deltaSmooth σ) := by
    simpa [sub_eq_add_neg, deltaSmooth] using hsm
  set M := ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - kleinCenter mu z j)
  have hM_lo : σ * (1 - deltaSmooth c_K) ≤ M := by nlinarith [hsm'.1]
  have hM_hi : M ≤ σ * (1 + deltaSmooth c_K) := by nlinarith [hsm'.2]
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos hσ_pos (by linarith)) hM_lo
  set w := gaussianRho1D σ ((z j : ℝ) - kleinCenter mu z j)
  have hw_pos : 0 < w := Real.exp_pos _
  set η : ℝ := (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)
  have hexp_le1 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp only [η]; norm_num)
  have hexp_ge1 : 1 ≤ Real.exp η := Real.one_le_exp (by dsimp only [η]; positivity)
  have hden_pos : 0 < (1 - deltaSmooth c_K) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) := by
    have hδ2 := (deltaSmooth_lt_one_of_cK hcK).1
    have h55 : (2 : ℝ) ^ (-55 : ℤ) < 1 / 10 ^ 10 := by norm_num
    have h130 : (2 : ℝ) ^ (-130 : ℤ) < 1 / 10 ^ 10 := by norm_num
    have hprod : (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) ≤
        (1 - deltaSmooth c_K) * (1 - (2 : ℝ) ^ (-55 : ℤ)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hgt : (1 / 10 ^ 10 : ℝ) < (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) := by norm_num
    exact sub_pos.mpr (lt_of_lt_of_le (lt_trans h130 hgt) hprod)
  have hneg : -(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) = -η := by dsimp only [η]; ring
  unfold gpvKleinIdealCond
  constructor
  · rw [hneg]
    have h1 : (1 / (1 + deltaSmooth c_K)) * (w / σ) ≤ w / M := by
      rw [one_div_mul_eq_div, div_div]
      exact div_le_div_of_nonneg_left hw_pos.le hM_pos hM_hi
    have h2 : Real.exp (-η) / ((1 + deltaSmooth c_K) * (1 + (2 : ℝ) ^ (-55 : ℤ))) ≤
        1 / (1 + deltaSmooth c_K) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-55 : ℤ) by positivity]
    exact le_trans (mul_le_mul_of_nonneg_right h2 (div_pos hw_pos hσ_pos).le) h1
  · have h1 : w / M ≤ (1 / (1 - deltaSmooth c_K)) * (w / σ) := by
      rw [one_div_mul_eq_div, div_div]
      exact div_le_div_of_nonneg_left hw_pos.le (mul_pos hσ_pos (by linarith)) hM_lo
    have h2 : 1 / (1 - deltaSmooth c_K) ≤
        Real.exp η / ((1 - deltaSmooth c_K) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ)) := by
      rw [div_le_div_iff₀ (by linarith) hden_pos]
      have hsub : (1 - deltaSmooth c_K) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) ≤
          1 - deltaSmooth c_K := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-55 : ℤ) by positivity,
          show (0 : ℝ) < (2 : ℝ) ^ (-130 : ℤ) by positivity]
      nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (div_pos hw_pos hσ_pos).le)

theorem gpvKlein_ideal_K_bound {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    {s c_K : ℝ} (hs : 0 < s) (hcK : (23 / 10 : ℝ) ≤ c_K)
    (hr : ∀ j : Fin d, 0 < r j) (hσ : ∀ j : Fin d, c_K ≤ s / r j) (z : Fin d → ℤ) :
    kleinProductPMF (gpvKleinIdealCond r mu s) z / gsDiscreteGaussianPMF r mu s z ≤
      ((1 + deltaK c_K) / (1 - deltaK c_K)) ^ d ∧
    gsDiscreteGaussianPMF r mu s z / kleinProductPMF (gpvKleinIdealCond r mu s) z ≤
      ((1 + deltaK c_K) / (1 - deltaK c_K)) ^ d := by
  have h := gpvKlein_K_bound r mu hs hcK hr hσ (gpvKleinIdealCond r mu s) z
    (gpvKlein_ideal_satisfies_cond r mu hs hcK hr hσ z)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Upper-only per-coordinate condition (holds UNCONDITIONALLY for EVERY `z : Fin d → ℤ`,
including truncated `G ≥ 24` or `E ≥ 96` coordinates where `p j z (z j) = 0`!). -/
def QuantKlein1DUpperCond {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (s c_K : ℝ)
    (p : (j : Fin d) → (Fin d → ℤ) → ℤ → ℝ) (z : Fin d → ℤ) : Prop :=
  ∀ j : Fin d,
    let σ := s / r j
    let w := gaussianRho1D σ ((z j : ℝ) - kleinCenter mu z j)
    let δ := deltaSmooth c_K
    0 ≤ p j z (z j) ∧
    p j z (z j) ≤
      (Real.exp ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) /
        ((1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))) * (w / σ)

/-- **Unconditional Upper Pointwise Distortion Bound (`gpvKlein_K_upper_bound`):**
Holds for EVERY `z : Fin d → ℤ` (even outside the truncation window `G ≤ 23, E < 96`!), giving
`p_Klein(z) ≤ ((1 + δ_K)/(1 - δ_K))^d * D_{M, s}(z)` globally on `ℤ^d` (sufficient for all
failure/tail probability transfers `Pr_{p_Klein}[Bad] ≤ K * Pr_{D_{M,s}}[Bad]`!). -/
theorem gpvKlein_K_upper_bound {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    {s c_K : ℝ} (hs : 0 < s) (hcK : (23 / 10 : ℝ) ≤ c_K)
    (hr : ∀ j : Fin d, 0 < r j) (hσ : ∀ j : Fin d, c_K ≤ s / r j)
    (p : (j : Fin d) → (Fin d → ℤ) → ℤ → ℝ) (z : Fin d → ℤ)
    (hp : QuantKlein1DUpperCond r mu s c_K p z) :
    kleinProductPMF p z ≤
      ((1 + deltaK c_K) / (1 - deltaK c_K)) ^ d * gsDiscreteGaussianPMF r mu s z ∧
    kleinProductPMF p z / gsDiscreteGaussianPMF r mu s z ≤
      ((1 + deltaK c_K) / (1 - deltaK c_K)) ^ d := by
  have hcK_pos : 0 < c_K := by linarith
  set δ := deltaSmooth c_K
  set δK := deltaK c_K
  have hδ_nn : 0 ≤ δ := deltaSmooth_nonneg hcK_pos
  have hδ_le : δ ≤ 2 / 10 ^ 7 := (deltaSmooth_lt_one_of_cK hcK).1
  have hδK_lt : δK < 1 := deltaK_lt_one_of_cK hcK
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1pδ_pos : 0 < 1 + δ := by linarith
  have h1mδK_pos : 0 < 1 - δK := by linarith
  have h1pδK_pos : 0 < 1 + δK := by linarith [show (0 : ℝ) ≤ δK by dsimp only [δK, deltaK]; positivity]
  obtain ⟨_, hZ_lo, hZ_hi⟩ := tsum_gsGaussianWeight_bounds r mu hs hcK hr hσ
  set Z : ℝ := ∑' w : Fin d → ℤ, gsGaussianWeight r mu s w
  set prodSigma : ℝ := ∏ j : Fin d, (s / r j)
  have hprodSigma_pos : 0 < prodSigma := Finset.prod_pos fun j _ => div_pos hs (hr j)
  have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos hprodSigma_pos (pow_pos h1mδ_pos d)) hZ_lo
  have hW_pos : 0 < gsGaussianWeight r mu s z := Real.exp_pos _
  have hD_pos : 0 < gsDiscreteGaussianPMF r mu s z := div_pos hW_pos hZ_pos
  set η : ℝ := (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)
  have hexp_hi_tight : Real.exp η ≤ 1 + (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
    have h := Real.exp_bound' (by positivity : 0 ≤ η) (by dsimp only [η]; norm_num : η ≤ 1)
      (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    dsimp only [η] at h ⊢
    norm_num at h ⊢
    exact le_trans h (by norm_num)
  have hden_hi_pos : 0 < (1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) := by
    have h55 : (2 : ℝ) ^ (-55 : ℤ) < 1 / 10 ^ 10 := by norm_num
    have h130 : (2 : ℝ) ^ (-130 : ℤ) < 1 / 10 ^ 10 := by norm_num
    have hprod : (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) ≤ (1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hgt : (1 / 10 ^ 10 : ℝ) < (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) := by norm_num
    exact sub_pos.mpr (lt_of_lt_of_le (lt_trans h130 hgt) hprod)
  have hnum_upper : (1 + δ) * Real.exp η ≤ 1 + δK := by
    have h1 : (1 + δ) * Real.exp η ≤ (1 + δ) * (1 + (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) :=
      mul_le_mul_of_nonneg_left hexp_hi_tight h1pδ_pos.le
    have hprod : δ * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤
        (2 / 10 ^ 7 : ℝ) * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) :=
      mul_le_mul_of_nonneg_right hδ_le (by positivity)
    have hnum : (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) +
        (2 / 10 ^ 7 : ℝ) * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤ (2 : ℝ) ^ (-40 : ℤ) := by norm_num
    have h2 : (1 + δ) * (1 + (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤ 1 + δ + (2 : ℝ) ^ (-40 : ℤ) := by
      calc (1 + δ) * (1 + (60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ))
          = 1 + δ + ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) +
              δ * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ))) := by ring
        _ ≤ 1 + δ + ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) +
              (2 / 10 ^ 7 : ℝ) * ((60 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ))) :=
            add_le_add le_rfl (add_le_add le_rfl hprod)
        _ ≤ 1 + δ + (2 : ℝ) ^ (-40 : ℤ) := add_le_add le_rfl hnum
    dsimp only [δK, deltaK]; rw [← add_assoc]; exact le_trans h1 h2
  have hden_upper : 1 - δK ≤ (1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) := by
    have hnum : (2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-130 : ℤ) ≤ (2 : ℝ) ^ (-40 : ℤ) := by norm_num
    have hprod_nn : 0 ≤ δ * (2 : ℝ) ^ (-55 : ℤ) := mul_nonneg hδ_nn (by positivity)
    have hexp_eq : (1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) =
        1 - δ - ((2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-130 : ℤ)) + δ * (2 : ℝ) ^ (-55 : ℤ) := by ring
    dsimp only [δK, deltaK]; rw [hexp_eq]
    have h1 : 1 - (δ + (2 : ℝ) ^ (-40 : ℤ)) ≤
        1 - δ - ((2 : ℝ) ^ (-55 : ℤ) + (2 : ℝ) ^ (-130 : ℤ)) := by
      have : 1 - (δ + (2 : ℝ) ^ (-40 : ℤ)) = 1 - δ - (2 : ℝ) ^ (-40 : ℤ) := by ring
      rw [this]; exact sub_le_sub_left hnum (1 - δ)
    exact le_trans h1 (le_add_of_nonneg_right hprod_nn)
  set c_hi := Real.exp η / ((1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))
  have hchi_pos : 0 < c_hi := div_pos (Real.exp_pos _) hden_hi_pos
  have hprod_w : (∏ j : Fin d, gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) / (s / r j)) =
      gsGaussianWeight r mu s z / prodSigma := by
    rw [Finset.prod_div_distrib, ← gsGaussianWeight_eq_prod r mu hs.ne' (fun j => (hr j).ne')]
  have hklein_hi : kleinProductPMF p z ≤ c_hi ^ d * (gsGaussianWeight r mu s z / prodSigma) := by
    rw [← hprod_w]; unfold kleinProductPMF
    have hmul : c_hi ^ d * ∏ j : Fin d, gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) / (s / r j) =
        ∏ j : Fin d, (c_hi * (gaussianRho1D (s / r j) ((z j : ℝ) - kleinCenter mu z j) / (s / r j))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hmul]
    gcongr with j _
    · intro j _; exact (hp j).1
    · exact (hp j).2
  have hratio_hi : c_hi * (1 + δ) ≤ (1 + δK) / (1 - δK) := by
    dsimp only [c_hi]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_hi_pos h1mδK_pos]
    calc Real.exp η * (1 + δ) * (1 - δK)
        = ((1 + δ) * Real.exp η) * (1 - δK) := by ring
      _ ≤ (1 + δK) * ((1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ)) :=
          mul_le_mul hnum_upper hden_upper h1mδK_pos.le h1pδK_pos.le
  have hmain_hi : kleinProductPMF p z ≤ ((1 + δK) / (1 - δK)) ^ d * gsDiscreteGaussianPMF r mu s z := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hchi_pos.le h1pδ_pos.le) hratio_hi d
    rw [mul_pow] at hpow
    have hZ_inv : 1 / prodSigma ≤ (1 + δ) ^ d / Z := by
      rw [div_le_div_iff₀ hprodSigma_pos hZ_pos, one_mul, mul_comm]
      exact hZ_hi
    calc kleinProductPMF p z
        ≤ c_hi ^ d * (gsGaussianWeight r mu s z / prodSigma) := hklein_hi
      _ = c_hi ^ d * (gsGaussianWeight r mu s z * (1 / prodSigma)) := by ring
      _ ≤ c_hi ^ d * (gsGaussianWeight r mu s z * ((1 + δ) ^ d / Z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_inv hW_pos.le) (pow_nonneg hchi_pos.le d)
      _ = (c_hi ^ d * (1 + δ) ^ d) * (gsGaussianWeight r mu s z / Z) := by ring
      _ ≤ ((1 + δK) / (1 - δK)) ^ d * gsDiscreteGaussianPMF r mu s z :=
          mul_le_mul_of_nonneg_right hpow hD_pos.le
  exact ⟨hmain_hi, (div_le_iff₀ hD_pos).mpr hmain_hi⟩

/-- **End-to-End Quantized `Pow2-Geom(1/2) + CKS20-Factored` GPV Klein Distortion Theorem:**
Connects `Klein1D.quantCondPMF` (`P = 126`, `46`-bit `c_fp`, `G ≤ 23`, `quantExp < 96`) directly
into `gpvKlein_K_upper_bound` (globally for ALL `z : Fin d → ℤ`) and `gpvKlein_K_bound`
(two-sided whenever every coordinate lies in the accepted window `G ≤ 23 ∧ quantExp < 96`)! -/
theorem gpvKlein_quant_K_bounds {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    {s c_K : ℝ} (hs : 0 < s) (hcK : (23 / 10 : ℝ) ≤ c_K)
    (hr : ∀ j : Fin d, 0 < r j) (hσ : ∀ j : Fin d, c_K ≤ s / r j)
    (m : Fin d → ℕ) (cMax_fp : Fin d → ℕ)
    (z_base : Fin d → (Fin d → ℤ) → ℤ) (c_fp : Fin d → (Fin d → ℤ) → ℕ)
    (hm : ∀ j : Fin d, m j ≤ 13)
    (hα_lo : ∀ j : Fin d, 1 / Real.sqrt 2 ≤ alphaOf (s / r j) (m j))
    (hα_hi : ∀ j : Fin d, alphaOf (s / r j) (m j) ≤ Real.sqrt 2)
    (hcMax_lo : ∀ j : Fin d, Nat.ceil (cMaxOf (alphaOf (s / r j) (m j)) * (2 : ℝ) ^ 64) ≤ cMax_fp j)
    (hcMax_hi : ∀ j : Fin d, cMax_fp j ≤ Nat.ceil (cMaxOf (alphaOf (s / r j) (m j)) * (2 : ℝ) ^ 64) + 3)
    (z : Fin d → ℤ)
    (hc : ∀ j : Fin d, c_fp j z < 2 ^ 46)
    (hcenter : ∀ j : Fin d,
      |((z_base j z : ℝ) + (c_fp j z : ℝ) / (2 : ℝ) ^ 46) - kleinCenter mu z j| ≤
        65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ)) :
    let pQuant : (j : Fin d) → (Fin d → ℤ) → ℤ → ℝ :=
      fun j w k => quantCondPMF (s / r j) (m j) (cMax_fp j) (c_fp j w) (z_base j w) k
    (kleinProductPMF pQuant z ≤
      ((1 + deltaK c_K) / (1 - deltaK c_K)) ^ d * gsDiscreteGaussianPMF r mu s z) ∧
    ((∀ j : Fin d,
        let x := (pow2GeomIndex (m j)).symm (z j - z_base j z)
        x.2.1 ≤ 23 ∧ quantExp (s / r j) (m j) (cMax_fp j) (c_fp j z) x.1 x.2.1 x.2.2 < 96) →
      ((1 - deltaK c_K) / (1 + deltaK c_K)) ^ d * gsDiscreteGaussianPMF r mu s z ≤
        kleinProductPMF pQuant z) := by
  intro pQuant
  have hcK_pos : 0 < c_K := by linarith
  have h1d : ∀ j : Fin d,
      let σ := s / r j
      let w := gaussianRho1D σ ((z j : ℝ) - kleinCenter mu z j)
      let δ := deltaSmooth c_K
      let x := (pow2GeomIndex (m j)).symm (z j - z_base j z)
      0 ≤ pQuant j z (z j) ∧
      pQuant j z (z j) ≤
        (Real.exp ((58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) /
          ((1 - δ) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ))) * (w / σ) ∧
      (x.2.1 ≤ 23 ∧ quantExp σ (m j) (cMax_fp j) (c_fp j z) x.1 x.2.1 x.2.2 < 96 →
        (Real.exp (-(58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) /
          ((1 + δ) * (1 + (2 : ℝ) ^ (-55 : ℤ)))) * (w / σ) ≤ pQuant j z (z j)) := by
    intro j
    have hσj : (23 / 10 : ℝ) ≤ s / r j := le_trans hcK (hσ j)
    have hσj_pos : 0 < s / r j := div_pos hs (hr j)
    have hδ_le : deltaSmooth (s / r j) ≤ deltaSmooth c_K := deltaSmooth_antitone hcK_pos (hσ j)
    have hδ_cK_le : deltaSmooth c_K ≤ 2 / 10 ^ 7 := (deltaSmooth_lt_one_of_cK hcK).1
    have hδj_nn : 0 ≤ deltaSmooth (s / r j) := deltaSmooth_nonneg hσj_pos
    have hden_cK_pos : 0 < (1 - deltaSmooth c_K) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) := by
      have h55 : (2 : ℝ) ^ (-55 : ℤ) < 1 / 10 ^ 10 := by norm_num
      have h130 : (2 : ℝ) ^ (-130 : ℤ) < 1 / 10 ^ 10 := by norm_num
      have hprod : (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) ≤
          (1 - deltaSmooth c_K) * (1 - (2 : ℝ) ^ (-55 : ℤ)) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      have hgt : (1 / 10 ^ 10 : ℝ) < (1 - 2 / 10 ^ 7 : ℝ) * (1 - 1 / 10 ^ 10) := by norm_num
      exact sub_pos.mpr (lt_of_lt_of_le (lt_trans h130 hgt) hprod)
    have hden_mono : (1 - deltaSmooth c_K) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) ≤
        (1 - deltaSmooth (s / r j)) * (1 - (2 : ℝ) ^ (-55 : ℤ)) - (2 : ℝ) ^ (-130 : ℤ) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) _
    have hden_plus_mono : (1 + deltaSmooth (s / r j)) * (1 + (2 : ℝ) ^ (-55 : ℤ)) ≤
        (1 + deltaSmooth c_K) * (1 + (2 : ℝ) ^ (-55 : ℤ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    obtain ⟨hnn, hhi, hlo⟩ := klein1D_quant_cond_bounds hσj (hm j) (hc j) (hα_lo j) (hα_hi j)
      (hcMax_lo j) (hcMax_hi j) (z_base j z) (kleinCenter mu z j) (hcenter j) (z j)
    refine ⟨hnn, ?_, ?_⟩
    · refine le_trans hhi (mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.exp_pos _).le hσj_pos.le))
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hden_cK_pos hden_mono
    · intro hgood
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.exp_pos _).le hσj_pos.le)) (hlo hgood)
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos (show 0 < 1 + deltaSmooth (s / r j) by linarith) (by positivity)) hden_plus_mono
  refine ⟨(gpvKlein_K_upper_bound r mu hs hcK hr hσ pQuant z (fun j => ⟨(h1d j).1, (h1d j).2.1⟩)).1, ?_⟩
  intro hgood_all
  exact (gpvKlein_K_bound r mu hs hcK hr hσ pQuant z (fun j => ⟨(h1d j).2.2 (hgood_all j), (h1d j).2.1⟩)).1

/-! ## Section 4: Deterministic `|z_j| < 2^{56} < 2^{62}` Bounds (`B2 + S10`) -/

/-- Factored rational power bound `(1502 / 1000)^64 ≤ 2.1 * 10^{11}` via 6 squarings
(zero giant exponents passed to `linarith`!). -/
private lemma pow64_1502_bound : (1502 / 1000 : ℝ) ^ 64 ≤ 21 / 10 * 10 ^ 11 := by
  have h2 : (1502 / 1000 : ℝ) ^ 2 ≤ 22561 / 10000 := by norm_num
  have h4 : (1502 / 1000 : ℝ) ^ 4 ≤ 509 / 100 := by
    calc (1502 / 1000 : ℝ) ^ 4 = ((1502 / 1000 : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (22561 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ 509 / 100 := by norm_num
  have h8 : (1502 / 1000 : ℝ) ^ 8 ≤ 2591 / 100 := by
    calc (1502 / 1000 : ℝ) ^ 8 = ((1502 / 1000 : ℝ) ^ 4) ^ 2 := by ring
      _ ≤ (509 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ ≤ 2591 / 100 := by norm_num
  have h16 : (1502 / 1000 : ℝ) ^ 16 ≤ 672 := by
    calc (1502 / 1000 : ℝ) ^ 16 = ((1502 / 1000 : ℝ) ^ 8) ^ 2 := by ring
      _ ≤ (2591 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
      _ ≤ 672 := by norm_num
  have h32 : (1502 / 1000 : ℝ) ^ 32 ≤ 452000 := by
    calc (1502 / 1000 : ℝ) ^ 32 = ((1502 / 1000 : ℝ) ^ 16) ^ 2 := by ring
      _ ≤ (672 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h16 2
      _ ≤ 452000 := by norm_num
  calc (1502 / 1000 : ℝ) ^ 64 = ((1502 / 1000 : ℝ) ^ 32) ^ 2 := by ring
    _ ≤ (452000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h32 2
    _ ≤ 21 / 10 * 10 ^ 11 := by norm_num

/-- **General Triangular-Inverse Coordinate Bound:**
If `∀ j, |(z j : ℝ)| ≤ B + λ * ∑_{i > j} |(z i : ℝ)|` with `B ≥ 0` and `λ > 0`,
then `∀ j, |(z j : ℝ)| ≤ B * (1 + λ)^(d - 1 - j.val)`. -/
theorem triangular_coord_bound {d : ℕ} (z : Fin d → ℤ) {B lam : ℝ}
    (hB : 0 ≤ B) (hlam : 0 < lam)
    (hrec : ∀ j : Fin d,
      |(z j : ℝ)| ≤ B + lam * ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |(z i : ℝ)|) :
    ∀ j : Fin d, |(z j : ℝ)| ≤ B * (1 + lam) ^ (d - 1 - j.val) := by
  have hind : ∀ (m : ℕ) (j : Fin d), d - 1 - j.val ≤ m →
      |(z j : ℝ)| ≤ B * (1 + lam) ^ (d - 1 - j.val) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have htop : d - 1 - j.val = 0 := by omega
      have hempty : Finset.univ.filter (fun i : Fin d => j < i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        show ¬ (j.val < i.val)
        have := j.isLt; have := i.isLt; omega
      have h1 := hrec j
      rw [hempty, Finset.sum_empty, mul_zero, add_zero] at h1
      rw [htop, pow_zero, mul_one]; exact h1
    | succ m ih =>
      intro j hj
      set k := d - 1 - j.val
      have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |(z i : ℝ)| ≤
          ∑ t ∈ Finset.range k, B * (1 + lam) ^ t := by
        -- Map each `i > j` injectively to `t = d - 1 - i.val ∈ range k`!
        let f : Fin d → ℕ := fun i => d - 1 - i.val
        let S := Finset.univ.filter (fun i : Fin d => j < i)
        have hpt : ∀ i ∈ S, |(z i : ℝ)| ≤ B * (1 + lam) ^ (f i) := by
          intro i hi
          have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
          have := i.isLt
          exact ih i (by omega)
        have hinj : Set.InjOn f S := by
          intro a ha b hb hab
          dsimp only [f] at hab
          have := a.isLt; have := b.isLt
          exact Fin.ext (by omega)
        have hsub : S.image f ⊆ Finset.range k := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
          have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
          have := i.isLt
          exact Finset.mem_range.mpr (by dsimp only [f, k]; omega)
        calc ∑ i ∈ S, |(z i : ℝ)|
            ≤ ∑ i ∈ S, B * (1 + lam) ^ (f i) := Finset.sum_le_sum hpt
          _ = ∑ t ∈ S.image f, B * (1 + lam) ^ t :=
              (Finset.sum_image (f := fun t => B * (1 + lam) ^ t) hinj).symm
          _ ≤ ∑ t ∈ Finset.range k, B * (1 + lam) ^ t :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hgeom : lam * ∑ t ∈ Finset.range k, (1 + lam) ^ t = (1 + lam) ^ k - 1 := by
        clear hsum_le hj ih hrec
        induction k with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, mul_add, ihr, pow_succ]
          ring
      calc |(z j : ℝ)|
          ≤ B + lam * ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |(z i : ℝ)| := hrec j
        _ ≤ B + lam * ∑ t ∈ Finset.range k, B * (1 + lam) ^ t :=
            add_le_add_right (mul_le_mul_of_nonneg_left hsum_le hlam.le) B
        _ = B + B * (lam * ∑ t ∈ Finset.range k, (1 + lam) ^ t) := by
            rw [← Finset.mul_sum]; ring
        _ = B * (1 + lam) ^ k := by rw [hgeom]; ring
  intro j
  exact hind d j (by omega)

/-- **Deterministic `|z_j| < 2^{56} < 2^{62}` Bound for `G ≤ 23, m_j ≤ 13` (`B2 + S10`):**
For `d ≤ 65`, size-reduced `|μ_{i,j}| ≤ 501/1000` (matching fixed-point `P = 384` LLL),
`P = 126` `|M_{i,j}/2^{126} - μ_{i,j}| ≤ 2^{-127}`, and every coordinate drawn with
`|z_j - z_base| ≤ 3 * 2^{16}` (`G ≤ 23, m_j ≤ 13`), `|z_j| < 2^{56} < 2^{62}` holds
DETERMINISTICALLY on 100% of tapes! -/
theorem kleinND_abs_z_lt_two_pow_56_of_G_le_23 {d : ℕ} (hd : d ≤ 65)
    (M : Fin d → Fin d → ℤ) (mu : Fin d → Fin d → ℝ) (z : Fin d → ℤ)
    (hmu : ∀ i j : Fin d, j < i → |mu i j| ≤ 501 / 1000)
    (hM : ∀ i j : Fin d, j < i → |((M i j : ℝ) / (2 : ℝ) ^ 126) - mu i j| ≤ (2 : ℝ) ^ (-127 : ℤ))
    (hdraw : ∀ j : Fin d,
      let acc : ℤ := -(∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), M i j * z i)
      let z_base : ℤ := acc / (2 : ℤ) ^ 126
      |(z j : ℝ) - (z_base : ℝ)| ≤ 3 * (2 : ℝ) ^ 16) :
    ∀ j : Fin d, |(z j : ℝ)| < (2 : ℝ) ^ 56 ∧ |(z j : ℝ)| < (2 : ℝ) ^ 62 := by
  have hrec : ∀ j : Fin d,
      |(z j : ℝ)| ≤ (3 * (2 : ℝ) ^ 16 + 1) +
        (502 / 1000 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |(z i : ℝ)| := by
    intro j
    set S := Finset.univ.filter (fun i : Fin d => j < i)
    set acc : ℤ := -(∑ i ∈ S, M i j * z i)
    set z_base : ℤ := acc / (2 : ℤ) ^ 126
    have hfl := int_floor_ediv_bounds acc 126
    have hzbase_err : |(z_base : ℝ) - (acc : ℝ) / (2 : ℝ) ^ 126| ≤ 1 := by
      dsimp only [z_base]
      rw [abs_le]; constructor <;> linarith
    have hM_bound : ∀ i ∈ S, |(M i j : ℝ) / (2 : ℝ) ^ 126| ≤ 502 / 1000 := by
      intro i hi
      have hji : j < i := (Finset.mem_filter.mp hi).2
      have h1 := hM i j hji
      have h2 := hmu i j hji
      have htri : |(M i j : ℝ) / (2 : ℝ) ^ 126| ≤
          |((M i j : ℝ) / (2 : ℝ) ^ 126) - mu i j| + |mu i j| := by
        have hsub : ((M i j : ℝ) / (2 : ℝ) ^ 126 - mu i j) + mu i j = (M i j : ℝ) / (2 : ℝ) ^ 126 := by
          ring
        conv_lhs => rw [← hsub]
        exact abs_add_le (((M i j : ℝ) / (2 : ℝ) ^ 126) - mu i j) (mu i j)
      have h127 : (2 : ℝ) ^ (-127 : ℤ) ≤ 1 / 1000 := by norm_num
      exact le_trans htri (le_trans (add_le_add (le_trans h1 h127) h2) (by norm_num))
    have hacc_le : |(acc : ℝ) / (2 : ℝ) ^ 126| ≤
        (502 / 1000 : ℝ) * ∑ i ∈ S, |(z i : ℝ)| := by
      have hrew : (acc : ℝ) / (2 : ℝ) ^ 126 =
          -(∑ i ∈ S, ((M i j : ℝ) / (2 : ℝ) ^ 126) * (z i : ℝ)) := by
        have hcast : (acc : ℝ) = -(∑ i ∈ S, (M i j : ℝ) * (z i : ℝ)) := by
          dsimp only [acc]; push_cast; rfl
        rw [hcast, neg_div, Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, abs_neg, Finset.mul_sum]
      calc |∑ i ∈ S, ((M i j : ℝ) / (2 : ℝ) ^ 126) * (z i : ℝ)|
          ≤ ∑ i ∈ S, |((M i j : ℝ) / (2 : ℝ) ^ 126) * (z i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ S, |(M i j : ℝ) / (2 : ℝ) ^ 126| * |(z i : ℝ)| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i ∈ S, (502 / 1000 : ℝ) * |(z i : ℝ)| :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hM_bound i hi) (abs_nonneg _)
    have hsplit : (z j : ℝ) = ((z j : ℝ) - (z_base : ℝ)) +
        ((z_base : ℝ) - (acc : ℝ) / (2 : ℝ) ^ 126) + (acc : ℝ) / (2 : ℝ) ^ 126 := by ring
    have htri1 := abs_add_le (((z j : ℝ) - (z_base : ℝ)) + ((z_base : ℝ) - (acc : ℝ) / (2 : ℝ) ^ 126))
      ((acc : ℝ) / (2 : ℝ) ^ 126)
    have htri2 := abs_add_le ((z j : ℝ) - (z_base : ℝ)) ((z_base : ℝ) - (acc : ℝ) / (2 : ℝ) ^ 126)
    have hdj : |(z j : ℝ) - (z_base : ℝ)| ≤ 3 * (2 : ℝ) ^ 16 := hdraw j
    rw [hsplit]
    linarith
  have htri := triangular_coord_bound z (by norm_num) (by norm_num) hrec
  intro j
  have hexp_le : d - 1 - j.val ≤ 64 := by omega
  have hpow_mono : (1 + (502 / 1000 : ℝ)) ^ (d - 1 - j.val) ≤ (1502 / 1000 : ℝ) ^ 64 := by
    have hbase : (1 : ℝ) + 502 / 1000 = 1502 / 1000 := by norm_num
    rw [hbase]
    exact pow_le_pow_right₀ (by norm_num) hexp_le
  have h56 : |(z j : ℝ)| < (2 : ℝ) ^ 56 := by
    calc |(z j : ℝ)|
        ≤ (3 * (2 : ℝ) ^ 16 + 1) * (1 + (502 / 1000 : ℝ)) ^ (d - 1 - j.val) := htri j
      _ ≤ (3 * (2 : ℝ) ^ 16 + 1) * (1502 / 1000 : ℝ) ^ 64 :=
          mul_le_mul_of_nonneg_left hpow_mono (by positivity)
      _ ≤ (3 * (2 : ℝ) ^ 16 + 1) * (21 / 10 * 10 ^ 11) :=
          mul_le_mul_of_nonneg_left pow64_1502_bound (by positivity)
      _ < (2 : ℝ) ^ 56 := by norm_num
  exact ⟨h56, lt_trans h56 (by norm_num)⟩

/-- **Deterministic Babai-Ball Coordinate Bound (`|z_j| < 2^{56} < 2^{62}`):**
For `d ≤ 65`, size-reduced `|μ_{i,j}| ≤ 501/1000`, and any `z` in the Euclidean ball
`gsNorm r mu z ≤ R` with `R / r_min ≤ 2^{18}` (actual `ρ_H ≤ 2^{17.90}`!):
`|z_j| < 2^{56} < 2^{62}`. -/
theorem kleinND_abs_z_lt_two_pow_56_of_ball {d : ℕ} (hd : d ≤ 65)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (z : Fin d → ℤ)
    {R r_min : ℝ} (hr_min : 0 < r_min) (hr : ∀ j : Fin d, r_min ≤ r j)
    (hmu : ∀ i j : Fin d, j < i → |mu i j| ≤ 501 / 1000)
    (hball : gsNorm r mu z ≤ R) (hrho : R / r_min ≤ (2 : ℝ) ^ 18) :
    ∀ j : Fin d, |(z j : ℝ)| < (2 : ℝ) ^ 56 ∧ |(z j : ℝ)| < (2 : ℝ) ^ 62 := by
  have hR_nn : 0 ≤ R := le_trans (gsNorm_nonneg r mu z) hball
  have hrec : ∀ j : Fin d,
      |(z j : ℝ)| ≤ (R / r_min) +
        (501 / 1000 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |(z i : ℝ)| := by
    intro j
    have hrj_pos : 0 < r j := lt_of_lt_of_le hr_min (hr j)
    have hcoord := abs_gsCoord_le_gsNorm r mu z j
    have hdiv : |(z j : ℝ) - kleinCenter mu z j| ≤ R / r_min := by
      have h1 : r j * |(z j : ℝ) - kleinCenter mu z j| ≤ R := by
        rw [← abs_of_pos hrj_pos, ← abs_mul, ← gsCoord_eq_kleinCenter]
        exact le_trans hcoord hball
      calc |(z j : ℝ) - kleinCenter mu z j|
          ≤ R / r j := (le_div_iff₀' hrj_pos).mpr h1
        _ ≤ R / r_min := div_le_div_of_nonneg_left hR_nn hr_min (hr j)
    have hcenter : |kleinCenter mu z j| ≤
        (501 / 1000 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |(z i : ℝ)| := by
      unfold kleinCenter
      rw [abs_neg, Finset.mul_sum]
      calc |∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), mu i j * (z i : ℝ)|
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |mu i j * (z i : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |mu i j| * |(z i : ℝ)| :=
            Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), (501 / 1000 : ℝ) * |(z i : ℝ)| :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_right (hmu i j (Finset.mem_filter.mp hi).2) (abs_nonneg _)
    have htri := abs_add_le ((z j : ℝ) - kleinCenter mu z j) (kleinCenter mu z j)
    have hrew : ((z j : ℝ) - kleinCenter mu z j) + kleinCenter mu z j = (z j : ℝ) := by ring
    rw [hrew] at htri
    linarith
  have htri := triangular_coord_bound z (div_nonneg hR_nn hr_min.le) (by norm_num) hrec
  intro j
  have hexp_le : d - 1 - j.val ≤ 64 := by omega
  have hpow_le : (1 + (501 / 1000 : ℝ)) ^ (d - 1 - j.val) ≤ (1502 / 1000 : ℝ) ^ 64 := by
    calc (1 + (501 / 1000 : ℝ)) ^ (d - 1 - j.val)
        ≤ (1502 / 1000 : ℝ) ^ (d - 1 - j.val) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (1502 / 1000 : ℝ) ^ 64 := pow_le_pow_right₀ (by norm_num) hexp_le
  have h56 : |(z j : ℝ)| < (2 : ℝ) ^ 56 := by
    calc |(z j : ℝ)|
        ≤ (R / r_min) * (1 + (501 / 1000 : ℝ)) ^ (d - 1 - j.val) := htri j
      _ ≤ (2 : ℝ) ^ 18 * (1502 / 1000 : ℝ) ^ 64 :=
          mul_le_mul hrho hpow_le (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ 18 * (21 / 10 * 10 ^ 11) :=
          mul_le_mul_of_nonneg_left pow64_1502_bound (by positivity)
      _ < (2 : ℝ) ^ 56 := by norm_num
  exact ⟨h56, lt_trans h56 (by norm_num)⟩

end Submission.Math.KleinND
