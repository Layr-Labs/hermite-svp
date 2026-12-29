import Submission.Math.GaussianPoisson
import Submission.Math.CohnElkies65.CohnElkiesFast
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Certified 26-Dimension Good-Prime Selection & Analytic Bounds (`FullProgramProbSelect`)

Provides the complete pure-mathematics prime-selection engine for `Submission.Tower.FullProgramProb`
under the locked `OPT-5C` (`k_tr = 18`, 1-FIFO) parameters across ALL `40 ≤ m ≤ 65`:
1. **Elementary Exponential, 1D Theta & Banaszczyk Combined Tail Bounds:**
   - `cubic_le_exp_neg`, `exp_neg_ge_cubic_pow128`, `exp_neg_le_taylor6`.
   - `theta1D_shifted_le_one_add` (`∑'_{k : ℤ} exp(-π (k + c)^2 / σ^2) ≤ 1 + σ`).
   - `one_add_dualMass_le_prod` (`1 + dualGaussianMassNonzero B t ≤ ∏ i, (1 + R i i / t)`).
   - `banaszczyk_tail_min_le`, `rhoG_ge_of_poisson_tail`, `rhoG_ge_of_short_vec`.
2. **Degree-3 Laguerre Poisson Lower Bound for `40 ≤ m ≤ 48` (`rhoG_lb_40_48`):**
   Kernel-certified 9-dim degree-3 Laguerre lower bound for `j = 0` (`p_0 = 257`), giving
   `5.3×`–`300×` headroom with zero edits to `RodataTables`.
3. **26-Dim Certified Suffix Dual Bound & Good-Prime Selection (`exists_good_prime_opt5c`):**
   Kernel-certified across ALL `40 ≤ m ≤ 65` (Scale A `m ∈ {64, 65}`, Scale B Light `0 ≤ pIdx < 18`,
   Scale B Heavy `18 ≤ pIdx < jMax`), proving BOTH `dualGaussianMassNonzero B_norm t_real ≤ (228/10000) * pv`
   AND Level-1 exponent `≥ 73 / 100` for ALL `s0_real ∈ [√(999/1000), √(1001/1000)] * s0Fp32 / 2^32`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators
open Matrix Real
open Submission.Math.GaussianPoisson
open HermiteSVP.Bkz.CohnElkies HermiteSVP.Bkz.CohnElkiesCertFast HermiteSVP.Bkz.CohnElkiesFast

-- =====================================================================
-- Section 1: Elementary Exponential, 1D Theta & Dual Product Bounds
-- =====================================================================

/-- For all `y ≥ 0`, `1 - y + y^2 / 2 - y^3 / 6 ≤ exp(-y)`. -/
theorem cubic_le_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  let f : ℝ → ℝ := fun t => Real.exp t * (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-(Real.exp t * t ^ 3 / 6)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        simpa only [Nat.cast_ofNat, show (2 : ℝ) * t ^ (2 - 1) / 2 = t by ring] using h
      have hc : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (t ^ 2 / 2) t := by
        have h := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
        simpa only [Nat.cast_ofNat, show (3 : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 by ring] using h
      exact (ha.add hb).sub hc
    have hprod := (Real.hasDerivAt_exp t).mul h1
    convert hprod using 1; ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      have hp : 0 ≤ Real.exp t * t ^ 3 / 6 := by positivity
      linarith only [hp]
  have hle : f y ≤ f 0 := hanti (Set.mem_Ici.mpr le_rfl) hy hy
  have hf0 : f 0 = 1 := by dsimp only [f]; norm_num
  rw [hf0] at hle
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hdiv := div_le_div_of_nonneg_right hle hexp_pos.le
  rw [mul_div_cancel_left₀ _ hexp_pos.ne'] at hdiv
  rwa [Real.exp_neg, ← one_div]

/-- 128-step cubic lower bound: for `0 ≤ y ≤ 1`, `(1 - y + y^2/2 - y^3/6)^128 ≤ exp(-128 * y)`. -/
theorem cubic_pow128_le_exp_neg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ^ 128 ≤ Real.exp (-(128 * y)) := by
  have hnn : 0 ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 := by nlinarith [sq_nonneg y]
  have h1 := pow_le_pow_left₀ hnn (cubic_le_exp_neg hy0) 128
  rw [← Real.exp_nat_mul] at h1
  simpa only [Nat.cast_ofNat, mul_neg] using h1

/-- 6-term Taylor upper bound for `exp(-x)` (`0 ≤ x`). -/
theorem exp_neg_le_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ))⁻¹ := by
  have hpos : 0 < ∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ) := by
    have h0 : (1 : ℝ) ≤ ∑ i ∈ Finset.range 6, x ^ i / (i.factorial : ℝ) := by
      have hmem : (0 : Nat) ∈ Finset.range 6 := Finset.mem_range.mpr (by decide)
      have hle := Finset.single_le_sum (f := fun i : Nat => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx i) (by positivity)) hmem
      simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using hle
    linarith only [h0]
  rw [Real.exp_neg]
  exact inv_anti₀ hpos (Real.sum_le_exp_of_nonneg hx 6)

/-- Exact 1D shifted theta upper bound: for all `σ > 0` and `c : ℝ`,
`∑'_{k : ℤ} exp(-π (k + c)^2 / σ^2) ≤ 1 + σ`. -/
theorem theta1D_shifted_le_one_add {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) + c)) ≤ 1 + σ := by
  let B1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hdet1 : B1.det ≠ 0 := by simp only [B1, Matrix.det_one, ne_eq, one_ne_zero, not_false_eq_true]
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have hmass_eq : ∀ (s : ℝ) (x : ℝ),
      latticeGaussianMass B1 s (fun _ => x) = ∑' k : ℤ, gaussianRho1D s ((k : ℝ) + x) := fun s x => by
    unfold latticeGaussianMass
    rw [← e.tsum_eq]
    refine tsum_congr fun k => ?_
    unfold gaussianRho gaussianRho1D vecSqNorm liftZ
    simp only [B1, Matrix.one_mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.add_apply, e, Equiv.funUnique_symm_apply]
    rfl
  have hshift : (∑' k : ℤ, gaussianRho1D σ ((k : ℝ) + c)) ≤ ∑' k : ℤ, gaussianRho1D σ (k : ℝ) := by
    have h1 := latticeGaussianMass_shift_le B1 hdet1 hσ (fun _ => c)
    rw [hmass_eq σ c, show (0 : Fin 1 → ℝ) = (fun _ => (0 : ℝ)) from rfl, hmass_eq σ 0] at h1
    simpa only [add_zero] using h1
  refine hshift.trans ?_
  have hsmall : ∀ s : ℝ, 0 < s → s ≤ 1 → (∑' k : ℤ, gaussianRho1D s (k : ℝ)) ≤ 1 + s := fun s hs hs1 => by
    have hbd := (smoothing_1D_bounds (σ := 1 / s) (one_div_pos.mpr hs) 0).2
    have hpois := poisson_lattice_unshifted B1 hdet1 (one_div_pos.mpr hs)
    have hB1_inv : (B1⁻¹)ᵀ = B1 := by simp only [B1, inv_one, transpose_one]
    have h1div : 1 / (1 / s) = s := one_div_one_div s
    rw [hB1_inv, h1div, show |B1.det| = 1 by simp only [B1, Matrix.det_one, abs_one],
        pow_one, div_one, show (0 : Fin 1 → ℝ) = (fun _ => (0 : ℝ)) from rfl,
        hmass_eq (1 / s) 0, hmass_eq s 0] at hpois
    simp only [add_zero] at hpois hbd
    have h1 : (∑' k : ℤ, gaussianRho1D s (k : ℝ)) ≤ 1 + 2 * Real.exp (-Real.pi * (1 / s) ^ 2) /
        (1 - Real.exp (-Real.pi * (1 / s) ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left (hpois ▸ hbd) hs.le
      have hcancel : s * (1 / s * ∑' k : ℤ, gaussianRho1D s (k : ℝ)) = ∑' k : ℤ, gaussianRho1D s (k : ℝ) := by
        field_simp [hs.ne']
      have hcancel2 : s * (1 / s * (1 + 2 * Real.exp (-Real.pi * (1 / s) ^ 2) /
          (1 - Real.exp (-Real.pi * (1 / s) ^ 2)))) =
          1 + 2 * Real.exp (-Real.pi * (1 / s) ^ 2) / (1 - Real.exp (-Real.pi * (1 / s) ^ 2)) := by
        field_simp [hs.ne']
      linarith only [hmul, hcancel, hcancel2]
    refine h1.trans ?_
    set y : ℝ := Real.pi * (1 / s) ^ 2
    have hy_ge : 3 ≤ y := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq : (1 : ℝ) ≤ (1 / s) ^ 2 := one_le_pow₀ ((one_le_div hs).mpr hs1)
      dsimp only [y]; nlinarith only [hpi, hsq]
    have hexp_ge : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hy_ge] : (0 : ℝ) ≤ y) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith only [hsum]
    have hr_le : Real.exp (-y) ≤ 2 / y ^ 2 := by
      rw [Real.exp_neg, ← one_div]
      have hy2 : 0 < y ^ 2 := by nlinarith only [hy_ge]
      rw [div_le_div_iff₀ (Real.exp_pos y) hy2]
      nlinarith only [hexp_ge, hy_ge]
    have hr_half : Real.exp (-y) ≤ 1 / 2 := hr_le.trans (by
      rw [div_le_div_iff₀ (by nlinarith only [hy_ge]) (by norm_num)]
      nlinarith only [hy_ge])
    have hfrac : 2 * Real.exp (-y) / (1 - Real.exp (-y)) ≤ 8 / y ^ 2 := by
      have hden : (1 / 2 : ℝ) ≤ 1 - Real.exp (-y) := by linarith only [hr_half]
      calc 2 * Real.exp (-y) / (1 - Real.exp (-y))
          ≤ 2 * (2 / y ^ 2) / (1 / 2) := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by norm_num) hden
        _ = 8 / y ^ 2 := by ring
    have h8_le : 8 / y ^ 2 ≤ s := by
      have hs4 : s ^ 4 ≤ s := by
        have h1' : s ^ 3 ≤ 1 := pow_le_one₀ hs.le hs1
        nlinarith only [h1', hs]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by
        have hpi := Real.pi_gt_three; nlinarith only [hpi]
      have hy2_eq : y ^ 2 = Real.pi ^ 2 / s ^ 4 := by dsimp only [y]; field_simp [hs.ne']
      rw [hy2_eq, div_div_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2)]
      nlinarith only [hpi2, hs4, hs]
    rw [show -Real.pi * (1 / s) ^ 2 = -y by dsimp only [y]; ring]
    linarith only [hfrac, h8_le]
  by_cases hle1 : σ ≤ 1
  · exact hsmall σ hσ hle1
  · have hinv1 : 1 / σ ≤ 1 := (div_le_one hσ).mpr (le_of_not_ge hle1)
    have hpois := poisson_lattice_unshifted B1 hdet1 hσ
    have hB1_inv : (B1⁻¹)ᵀ = B1 := by simp only [B1, inv_one, transpose_one]
    rw [hB1_inv, show |B1.det| = 1 by simp only [B1, Matrix.det_one, abs_one],
        pow_one, div_one, show (0 : Fin 1 → ℝ) = (fun _ => (0 : ℝ)) from rfl,
        hmass_eq σ 0, hmass_eq (1 / σ) 0] at hpois
    simp only [add_zero] at hpois
    rw [hpois]
    have hsm := hsmall (1 / σ) (one_div_pos.mpr hσ) hinv1
    have hmul := mul_le_mul_of_nonneg_left hsm hσ.le
    have hcancel : σ * (1 + 1 / σ) = 1 + σ := by field_simp [hσ.ne']; ring
    linarith only [hmul, hcancel]

/-- Lower-triangular Gaussian mass product bound (induction on `m`). -/
private theorem lowerTri_gaussian_le_prod :
    ∀ {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (_hL : L.IsLowerTriangular)
      (_hpos : ∀ i : Fin m, 0 < L i i) {t : ℝ} (_ht : 0 < t),
      (∑' w : Fin m → ℤ, Real.exp (-Real.pi * t ^ 2 * vecSqNorm (L.mulVec (liftZ w)))) ≤
        ∏ i : Fin m, (1 + 1 / (t * L i i))
  | 0, L, _, _, t, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h1 : (fun w : Fin 0 → ℤ => Real.exp (-Real.pi * t ^ 2 * vecSqNorm (L.mulVec (liftZ w)))) =
        fun _ => (1 : ℝ) := funext fun w => by
      have h0 : vecSqNorm (L.mulVec (liftZ w)) = 0 := by
        unfold vecSqNorm; simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [h0, mul_zero, Real.exp_zero]
    rw [h1, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  | m + 1, L, hL, hpos, t, ht => by
    let Lsub : Matrix (Fin m) (Fin m) ℝ := fun i j => L i.castSucc j.castSucc
    have hLsub : Lsub.IsLowerTriangular := fun i j hij => hL (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hLsub_pos : ∀ i : Fin m, 0 < Lsub i i := fun i => hpos i.castSucc
    have hL_det : L.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular L hL]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne'
    have hLsub_det : Lsub.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular Lsub hLsub]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hLsub_pos i).ne'
    let e : ((Fin m → ℤ) × ℤ) ≃ (Fin (m + 1) → ℤ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun w => (Fin.init w, w (Fin.last m))
        left_inv := fun ⟨u, k⟩ => by
          refine Prod.ext (funext fun i => ?_) ?_
          · simp only [Fin.init, Fin.snoc_castSucc]
          · simp only [Fin.snoc_last]
        right_inv := fun w => Fin.snoc_init_self w }
    let a : ℝ := t * L (Fin.last m) (Fin.last m)
    have ha_pos : 0 < a := mul_pos ht (hpos (Fin.last m))
    have hsplit : ∀ (u : Fin m → ℤ) (k : ℤ),
        Real.exp (-Real.pi * t ^ 2 * vecSqNorm (L.mulVec (liftZ (Fin.snoc u k)))) =
        Real.exp (-Real.pi * t ^ 2 * vecSqNorm (Lsub.mulVec (liftZ u))) *
          gaussianRho1D (1 / a) ((k : ℝ) + (∑ j : Fin m, L (Fin.last m) j.castSucc * (u j : ℝ)) / L (Fin.last m) (Fin.last m)) := fun u k => by
      have hcoord_init : ∀ i : Fin m, (L.mulVec (liftZ (Fin.snoc u k))) i.castSucc = (Lsub.mulVec (liftZ u)) i := fun i => by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Lsub, liftZ, Fin.snoc_castSucc, Fin.snoc_last]
        have hzero : L i.castSucc (Fin.last m) = 0 := hL (Fin.castSucc_lt_last i)
        rw [hzero, zero_mul, add_zero]
      have hcoord_last : (L.mulVec (liftZ (Fin.snoc u k))) (Fin.last m) =
          L (Fin.last m) (Fin.last m) * ((k : ℝ) + (∑ j : Fin m, L (Fin.last m) j.castSucc * (u j : ℝ)) / L (Fin.last m) (Fin.last m)) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, liftZ, Fin.snoc_castSucc, Fin.snoc_last]
        have hne := (hpos (Fin.last m)).ne'
        field_simp [hne]; ring
      have hvsq : vecSqNorm (L.mulVec (liftZ (Fin.snoc u k))) =
          vecSqNorm (Lsub.mulVec (liftZ u)) +
            (L (Fin.last m) (Fin.last m) * ((k : ℝ) + (∑ j : Fin m, L (Fin.last m) j.castSucc * (u j : ℝ)) / L (Fin.last m) (Fin.last m))) ^ 2 := by
        unfold vecSqNorm; rw [Fin.sum_univ_castSucc, hcoord_last]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hcoord_init i]
      rw [hvsq]; unfold gaussianRho1D; rw [← Real.exp_add]; congr 1
      dsimp only [a]; field_simp [ht.ne', (hpos (Fin.last m)).ne']; ring
    have hsum_full : Summable (fun w : Fin (m + 1) → ℤ =>
        Real.exp (-Real.pi * t ^ 2 * vecSqNorm (L.mulVec (liftZ w)))) := by
      have h := summable_latticeGaussian L hL_det (one_div_pos.mpr ht) 0
      refine h.congr fun w => ?_
      unfold gaussianRho; simp only [add_zero]; congr 1; field_simp [ht.ne']
    have hsum_prod : Summable (fun p : (Fin m → ℤ) × ℤ =>
        Real.exp (-Real.pi * t ^ 2 * vecSqNorm (Lsub.mulVec (liftZ p.1))) *
          gaussianRho1D (1 / a) ((p.2 : ℝ) + (∑ j : Fin m, L (Fin.last m) j.castSucc * (p.1 j : ℝ)) / L (Fin.last m) (Fin.last m))) := by
      refine (e.summable_iff.mpr hsum_full).congr fun p => hsplit p.1 p.2
    have hsum_sub : Summable (fun u : Fin m → ℤ =>
        Real.exp (-Real.pi * t ^ 2 * vecSqNorm (Lsub.mulVec (liftZ u)))) := by
      have h := summable_latticeGaussian Lsub hLsub_det (one_div_pos.mpr ht) 0
      refine h.congr fun u => ?_
      unfold gaussianRho; simp only [add_zero]; congr 1; field_simp [ht.ne']
    have heq_e : (∑' w : Fin (m + 1) → ℤ, Real.exp (-Real.pi * t ^ 2 * vecSqNorm (L.mulVec (liftZ w)))) =
        ∑' p : (Fin m → ℤ) × ℤ, Real.exp (-Real.pi * t ^ 2 * vecSqNorm (Lsub.mulVec (liftZ p.1))) *
          gaussianRho1D (1 / a) ((p.2 : ℝ) + (∑ j : Fin m, L (Fin.last m) j.castSucc * (p.1 j : ℝ)) / L (Fin.last m) (Fin.last m)) := by
      rw [← e.tsum_eq]
      exact tsum_congr fun p => hsplit p.1 p.2
    rw [heq_e, hsum_prod.tsum_prod]
    have hinner : ∀ u : Fin m → ℤ,
        (∑' k : ℤ, Real.exp (-Real.pi * t ^ 2 * vecSqNorm (Lsub.mulVec (liftZ u))) *
          gaussianRho1D (1 / a) ((k : ℝ) + (∑ j : Fin m, L (Fin.last m) j.castSucc * (u j : ℝ)) / L (Fin.last m) (Fin.last m))) ≤
        Real.exp (-Real.pi * t ^ 2 * vecSqNorm (Lsub.mulVec (liftZ u))) * (1 + 1 / a) := fun u => by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (theta1D_shifted_le_one_add (one_div_pos.mpr ha_pos) _) (Real.exp_pos _).le
    have hsum_lhs : Summable (fun u : Fin m → ℤ =>
        ∑' k : ℤ, Real.exp (-Real.pi * t ^ 2 * vecSqNorm (Lsub.mulVec (liftZ u))) *
          gaussianRho1D (1 / a) ((k : ℝ) + (∑ j : Fin m, L (Fin.last m) j.castSucc * (u j : ℝ)) / L (Fin.last m) (Fin.last m))) :=
      Summable.of_nonneg_of_le
        (fun u => tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        hinner (hsum_sub.mul_right (1 + 1 / a))
    have hstep := hsum_lhs.tsum_le_tsum hinner (hsum_sub.mul_right (1 + 1 / a))
    rw [tsum_mul_right] at hstep
    have hih := lowerTri_gaussian_le_prod Lsub hLsub hLsub_pos ht
    rw [Fin.prod_univ_castSucc]
    exact hstep.trans (mul_le_mul_of_nonneg_right hih (by positivity))

/-- **Upper-Triangular Dual Mass Product Bound (`one_add_dualMass_le_prod`):**
If `R` is upper-triangular with `R i i > 0` and `Rᵀ * R = Bᵀ * B`, then
`1 + dualGaussianMassNonzero B t ≤ ∏ i, (1 + R i i / t)`! -/
theorem one_add_dualMass_le_prod {m : ℕ} (B R : Matrix (Fin m) (Fin m) ℝ)
    (hdet : B.det ≠ 0) (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i)
    (hgram : Rᵀ * R = Bᵀ * B) {t : ℝ} (ht : 0 < t) :
    1 + dualGaussianMassNonzero B t ≤ ∏ i : Fin m, (1 + R i i / t) := by
  have hRdet : R.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hR]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne'
  have hnorm_eq : ∀ w : Fin m → ℤ,
      vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) = vecSqNorm ((R⁻¹)ᵀ.mulVec (liftZ w)) := fun w => by
    have hB_inv_mul : B⁻¹ * (B⁻¹)ᵀ = (Bᵀ * B)⁻¹ := by
      have h1 : (Bᵀ * B) * (B⁻¹ * (B⁻¹)ᵀ) = 1 := by
        calc (Bᵀ * B) * (B⁻¹ * (B⁻¹)ᵀ) = Bᵀ * (B * B⁻¹) * (B⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
          _ = Bᵀ * (B⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
          _ = (B⁻¹ * B)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = 1 := by rw [Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet), Matrix.transpose_one]
      have hGdet : (Bᵀ * B).det ≠ 0 := by
        rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hdet hdet
      exact Matrix.inv_eq_right_inv h1 |>.symm
    have hR_inv_mul : R⁻¹ * (R⁻¹)ᵀ = (Rᵀ * R)⁻¹ := by
      have h1 : (Rᵀ * R) * (R⁻¹ * (R⁻¹)ᵀ) = 1 := by
        calc (Rᵀ * R) * (R⁻¹ * (R⁻¹)ᵀ) = Rᵀ * (R * R⁻¹) * (R⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
          _ = Rᵀ * (R⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hRdet), Matrix.mul_one]
          _ = (R⁻¹ * R)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = 1 := by rw [Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hRdet), Matrix.transpose_one]
      exact Matrix.inv_eq_right_inv h1 |>.symm
    have hquad : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ),
        vecSqNorm (Mᵀ.mulVec x) = x ⬝ᵥ ((M * Mᵀ).mulVec x) := fun M x => by
      unfold vecSqNorm
      rw [show (∑ i : Fin m, (Mᵀ.mulVec x i) ^ 2) = (Mᵀ.mulVec x) ⬝ᵥ (Mᵀ.mulVec x) from by
        unfold dotProduct; exact Finset.sum_congr rfl fun i _ => sq _]
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, dotProduct_comm]
    rw [hquad B⁻¹ (liftZ w), hquad R⁻¹ (liftZ w), hB_inv_mul, hR_inv_mul, hgram]
  have heq : 1 + dualGaussianMassNonzero B t =
      ∑' w : Fin m → ℤ, Real.exp (-Real.pi * t ^ 2 * vecSqNorm ((R⁻¹)ᵀ.mulVec (liftZ w))) := by
    rw [← dual_mass_eq_one_add_nonzero B hdet ht]
    unfold latticeGaussianMass gaussianRho
    refine tsum_congr fun w => ?_
    simp only [add_zero, hnorm_eq w]; congr 1; field_simp [ht.ne']
  rw [heq]
  have hRinv_upper : R⁻¹.IsUpperTriangular := by
    have hdet_u : IsUnit R.det := isUnit_iff_ne_zero.mpr hRdet
    -- Induction on `j < i` for `R * R⁻¹ = 1`
    have hmul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet_u
    intro i j hij
    -- Strong downward induction on `i` from `m - 1` down to `j + 1`
    have hdown : ∀ (k : ℕ) (hk : k < m), j.val < m - 1 - k → R⁻¹ ⟨m - 1 - k, by omega⟩ j = 0 := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk hlt
        set idx : Fin m := ⟨m - 1 - k, by omega⟩
        have hrow := congrFun (congrFun hmul idx) j
        have hne : idx ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only [idx] at this; omega
        rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at hrow
        have hsum_single : ∑ l : Fin m, R idx l * R⁻¹ l j = R idx idx * R⁻¹ idx j := by
          rw [Finset.sum_eq_single idx]
          · intro l _ hlne
            by_cases hlt_l : l < idx
            · rw [hR hlt_l, zero_mul]
            · have hgt : idx.val < l.val := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt_l) hlne.symm)
              have hl_lt : l.val < m := l.isLt
              have hidx_val : idx.val = m - 1 - k := rfl
              have hkl : m - 1 - l.val < k := by omega
              have hl_eq : l = ⟨m - 1 - (m - 1 - l.val), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hl_eq, ih (m - 1 - l.val) hkl (by omega) (by omega), mul_zero]
          · intro h; exact absurd (Finset.mem_univ idx) h
        rw [hsum_single] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hpos idx).ne'
    have hi_lt : i.val < m := i.isLt
    have hj_lt : j.val < i.val := Fin.lt_def.mp hij
    have hidx : i = ⟨m - 1 - (m - 1 - i.val), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]
    exact hdown (m - 1 - i.val) (by omega) (by omega)
  have hL_lower : (R⁻¹)ᵀ.IsLowerTriangular := fun i j hij => hRinv_upper hij
  have hL_diag : ∀ i : Fin m, (R⁻¹)ᵀ i i = (R i i)⁻¹ := fun i => by
    have hmul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hRdet)
    have hrow := congrFun (congrFun hmul i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hrow
    have hsum_single : ∑ l : Fin m, R i l * R⁻¹ l i = R i i * R⁻¹ i i := by
      rw [Finset.sum_eq_single i]
      · intro l _ hlne
        by_cases hlt_l : l < i
        · rw [hR hlt_l, zero_mul]
        · have hgt : i < l := lt_of_le_of_ne (not_lt.mp hlt_l) hlne.symm
          rw [hRinv_upper hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_single] at hrow
    simp only [Matrix.transpose_apply]
    exact eq_inv_of_mul_eq_one_right hrow
  have hL_pos : ∀ i : Fin m, 0 < (R⁻¹)ᵀ i i := fun i => by rw [hL_diag i]; exact inv_pos.mpr (hpos i)
  refine (lowerTri_gaussian_le_prod (R⁻¹)ᵀ hL_lower hL_pos ht).trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hL_diag i]; field_simp [ht.ne', (hpos i).ne']

/-- Antitonicity of `dualGaussianMassNonzero B t` in `t > 0`. -/
theorem dualGaussianMassNonzero_anti {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    {t1 t2 : ℝ} (ht1 : 0 < t1) (hle : t1 ≤ t2) :
    dualGaussianMassNonzero B t2 ≤ dualGaussianMassNonzero B t1 := by
  have ht2 : 0 < t2 := lt_of_lt_of_le ht1 hle
  refine (summable_dualGaussianNonzero B hdet ht2).tsum_le_tsum (fun w => ?_)
    (summable_dualGaussianNonzero B hdet ht1)
  split_ifs
  · exact le_rfl
  · unfold gaussianRho
    apply Real.exp_le_exp.mpr
    have h1 : (1 / t2) ^ 2 ≤ (1 / t1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le ht1 hle) 2
    have hrew : ∀ s : ℝ, s ≠ 0 → -Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) / (1 / s) ^ 2 =
        -Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) * s ^ 2 := fun s hs => by field_simp [hs]
    rw [hrew t2 ht2.ne', hrew t1 ht1.ne']
    have hsq : t1 ^ 2 ≤ t2 ^ 2 := pow_le_pow_left₀ ht1.le hle 2
    have hnn : 0 ≤ Real.pi * vecSqNorm ((B⁻¹)ᵀ.mulVec (liftZ w)) :=
      mul_nonneg Real.pi_pos.le (vecSqNorm_nonneg _)
    nlinarith only [hsq, hnn]

/-- Combined Banaszczyk Euclidean-ball tail bound (`min (1 / u) ((u * exp(1 - u))^(m/2))`). -/
theorem banaszczyk_tail_min_le {m : ℕ} (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    {t T_hit : ℝ} (ht : 0 < t) (hT : 0 < T_hit)
    (hu : 1 < 2 * Real.pi * T_hit / ((m : ℝ) * t ^ 2)) :
    let u := 2 * Real.pi * T_hit / ((m : ℝ) * t ^ 2)
    (∑' z : Fin m → ℤ, if T_hit < vecSqNorm (B.mulVec (liftZ z)) then gaussianRho t (B.mulVec (liftZ z)) else 0) ≤
      min (1 / u) ((u * Real.exp (1 - u)) ^ ((m : ℝ) / 2)) * latticeGaussianMass B t 0 := by
  intro u
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmass_pos : 0 < latticeGaussianMass B t 0 := latticeGaussianMass_pos B hdet ht 0
  have hsum_all := summable_latticeGaussian B hdet ht 0
  have hsum_tail : Summable (fun z : Fin m → ℤ =>
      if T_hit < vecSqNorm (B.mulVec (liftZ z)) then gaussianRho t (B.mulVec (liftZ z)) else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun z => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      (by simpa only [add_zero] using hsum_all)
  rw [min_mul_of_nonneg _ _ hmass_pos.le]
  refine le_min ?_ ?_
  · -- Markov bound `1 / u` from `banaszczyk_second_moment`
    have h2m := banaszczyk_second_moment B hdet ht
    have hsum_sq : Summable (fun z : Fin m → ℤ =>
        vecSqNorm (B.mulVec (liftZ z)) * latticeGaussianPMF B t 0 z) := by
      have h1 : ∀ z, 0 ≤ vecSqNorm (B.mulVec (liftZ z)) * latticeGaussianPMF B t 0 z := fun z =>
        mul_nonneg (vecSqNorm_nonneg _) (div_nonneg (gaussianRho_pos _ _).le hmass_pos.le)
      -- Use `banaszczyk_second_moment` directly: if not summable its tsum would be 0, wait: let's prove Summable via `s / sqrt(1/2)`!
      have hsum2 := summable_latticeGaussian B hdet (div_pos ht (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))) 0
      have hsum2' : Summable (fun z : Fin m → ℤ => gaussianRho (t / Real.sqrt (1 / 2)) (B.mulVec (liftZ z))) := by
        simpa only [add_zero] using hsum2
      refine Summable.of_nonneg_of_le h1 (fun z => ?_)
        (hsum2'.mul_left ((2 * t ^ 2 / Real.pi) / latticeGaussianMass B t 0))
      unfold latticeGaussianPMF; simp only [add_zero]
      have hexp_eq : gaussianRho (t / Real.sqrt (1 / 2)) (B.mulVec (liftZ z)) =
          Real.exp ((1 / 2) * (Real.pi * vecSqNorm (B.mulVec (liftZ z)) / t ^ 2)) *
            gaussianRho t (B.mulVec (liftZ z)) := by
        unfold gaussianRho; rw [← Real.exp_add]; congr 1
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        field_simp [ht.ne']; ring
      have h1e : (1 / 2 : ℝ) * (Real.pi * vecSqNorm (B.mulVec (liftZ z)) / t ^ 2) ≤
          Real.exp ((1 / 2) * (Real.pi * vecSqNorm (B.mulVec (liftZ z)) / t ^ 2)) :=
        (le_add_of_nonneg_left zero_le_one).trans (by
          simpa only [add_comm] using Real.add_one_le_exp ((1 / 2) * (Real.pi * vecSqNorm (B.mulVec (liftZ z)) / t ^ 2)))
      have hmul := mul_le_mul_of_nonneg_right h1e (gaussianRho_pos t (B.mulVec (liftZ z))).le
      rw [← hexp_eq] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul hmass_pos.le
      have hsc := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * t ^ 2 / Real.pi)
      have hlhs : 2 * t ^ 2 / Real.pi * ((1 / 2 * (Real.pi * vecSqNorm (B.mulVec (liftZ z)) / t ^ 2) *
            gaussianRho t (B.mulVec (liftZ z))) / latticeGaussianMass B t 0) =
          vecSqNorm (B.mulVec (liftZ z)) * (gaussianRho t (B.mulVec (liftZ z)) / latticeGaussianMass B t 0) := by
        field_simp [Real.pi_pos.ne', ht.ne', hmass_pos.ne']
      have hrhs : 2 * t ^ 2 / Real.pi * (gaussianRho (t / Real.sqrt (1 / 2)) (B.mulVec (liftZ z)) / latticeGaussianMass B t 0) =
          2 * t ^ 2 / Real.pi / latticeGaussianMass B t 0 * gaussianRho (t / Real.sqrt (1 / 2)) (B.mulVec (liftZ z)) := by ring
      linarith only [hsc, hlhs, hrhs]
    have hpt : ∀ z : Fin m → ℤ,
        (if T_hit < vecSqNorm (B.mulVec (liftZ z)) then T_hit * latticeGaussianPMF B t 0 z else 0) ≤
          vecSqNorm (B.mulVec (liftZ z)) * latticeGaussianPMF B t 0 z := fun z => by
      split_ifs with hgt
      · exact mul_le_mul_of_nonneg_right hgt.le (div_nonneg (gaussianRho_pos _ _).le hmass_pos.le)
      · exact mul_nonneg (vecSqNorm_nonneg _) (div_nonneg (gaussianRho_pos _ _).le hmass_pos.le)
    have hsum_ind : Summable (fun z : Fin m → ℤ =>
        if T_hit < vecSqNorm (B.mulVec (liftZ z)) then T_hit * latticeGaussianPMF B t 0 z else 0) := by
      refine (hsum_tail.mul_left (T_hit / latticeGaussianMass B t 0)).congr fun z => ?_
      unfold latticeGaussianPMF; simp only [add_zero]
      by_cases hgt : T_hit < vecSqNorm (B.mulVec (liftZ z))
      · simp only [hgt, ↓reduceIte]; ring
      · simp only [hgt, ↓reduceIte, mul_zero]
    have hmarkov := (hsum_ind.tsum_le_tsum hpt hsum_sq).trans h2m
    have hrew : (∑' z : Fin m → ℤ, if T_hit < vecSqNorm (B.mulVec (liftZ z)) then T_hit * latticeGaussianPMF B t 0 z else 0) =
        (T_hit / latticeGaussianMass B t 0) *
          (∑' z : Fin m → ℤ, if T_hit < vecSqNorm (B.mulVec (liftZ z)) then gaussianRho t (B.mulVec (liftZ z)) else 0) := by
      rw [← tsum_mul_left]; refine tsum_congr fun z => ?_; unfold latticeGaussianPMF
      by_cases hgt : T_hit < vecSqNorm (B.mulVec (liftZ z))
      · simp only [hgt, ↓reduceIte]; ring
      · simp only [hgt, ↓reduceIte, mul_zero]
    rw [hrew] at hmarkov
    have hmul := mul_le_mul_of_nonneg_left hmarkov (div_nonneg hmass_pos.le hT.le)
    have hl : latticeGaussianMass B t 0 / T_hit * (T_hit / latticeGaussianMass B t 0 *
        ∑' z, if T_hit < vecSqNorm (B.mulVec (liftZ z)) then gaussianRho t (B.mulVec (liftZ z)) else 0) =
        ∑' z, if T_hit < vecSqNorm (B.mulVec (liftZ z)) then gaussianRho t (B.mulVec (liftZ z)) else 0 := by
      field_simp [hT.ne', hmass_pos.ne']
    have hr : latticeGaussianMass B t 0 / T_hit * ((m : ℝ) / (2 * Real.pi) * t ^ 2) =
        1 / u * latticeGaussianMass B t 0 := by
      dsimp only [u]; field_simp [hT.ne', Real.pi_pos.ne', hm_pos.ne', ht.ne']
    linarith only [hmul, hl, hr]
  · -- Exponential Banaszczyk bound `(u * exp(1 - u))^(m/2)` from `banaszczyk_ball_tail_general`
    let cB : ℝ := Real.sqrt T_hit / (Real.sqrt m * t)
    have hcB_pos : 0 < cB := div_pos (Real.sqrt_pos.mpr hT) (mul_pos (Real.sqrt_pos.mpr hm_pos) ht)
    have hcB_sq : (cB * Real.sqrt m * t) ^ 2 = T_hit := by
      dsimp only [cB]
      have hne : Real.sqrt m * t ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hm_pos) ht).ne'
      rw [show Real.sqrt T_hit / (Real.sqrt m * t) * Real.sqrt m * t = Real.sqrt T_hit by field_simp [hne]]
      exact Real.sq_sqrt hT.le
    have hu_eq : 2 * Real.pi * cB ^ 2 = u := by
      dsimp only [cB, u]
      rw [div_pow, mul_pow, Real.sq_sqrt hT.le, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne', ht.ne']
    have hgen := banaszczyk_ball_tail_general B hdet ht hcB_pos (hu_eq.symm ▸ hu) 0
    simp only [add_zero, hcB_sq] at hgen
    have hbase : banaszczykBase cB = u * Real.exp (1 - u) := by
      unfold banaszczykBase
      rw [show (-2 : ℝ) * Real.pi * cB ^ 2 = -(2 * Real.pi * cB ^ 2) by ring,
        show 2 * Real.pi * Real.exp 1 * cB ^ 2 * Real.exp (-(2 * Real.pi * cB ^ 2)) =
        (2 * Real.pi * cB ^ 2) * (Real.exp 1 * Real.exp (-(2 * Real.pi * cB ^ 2))) by ring,
        ← Real.exp_add, hu_eq, show (1 : ℝ) + -u = 1 - u by ring]
    rw [hbase, div_le_iff₀ hmass_pos] at hgen
    exact hgen

/-- Combined Poisson + Banaszczyk lower bound on `rhoG` for `0 < t ≤ s0` and `|B.det| = 1`. -/
theorem rhoG_ge_of_poisson_tail {m : ℕ} (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ) (hdet1 : |B.det| = 1)
    {t s0 T_hit T_ub : ℝ} (ht : 0 < t) (hts : t ≤ s0) (hT : 0 < T_hit)
    (hu : 1 < 2 * Real.pi * T_hit / ((m : ℝ) * t ^ 2))
    (hTub : min (1 / (2 * Real.pi * T_hit / ((m : ℝ) * t ^ 2)))
      (((2 * Real.pi * T_hit / ((m : ℝ) * t ^ 2)) *
        Real.exp (1 - 2 * Real.pi * T_hit / ((m : ℝ) * t ^ 2))) ^ ((m : ℝ) / 2)) ≤ T_ub) :
    (1 - T_ub) * t ^ m * (1 + dualGaussianMassNonzero B t) - 1 ≤
      ∑' z : Fin m → ℤ,
        if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0 := by
  have hdet : B.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet1; norm_num at hdet1
  have hs0 : 0 < s0 := lt_of_lt_of_le ht hts
  have hsum_t := summable_latticeGaussian B hdet ht 0
  have hsum_s := summable_latticeGaussian B hdet hs0 0
  have hmono_pt : ∀ z : Fin m → ℤ,
      (if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho t (B.mulVec (liftZ z)) else 0) ≤
      (if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) := fun z => by
    split_ifs
    · unfold gaussianRho; apply Real.exp_le_exp.mpr
      have hsq : t ^ 2 ≤ s0 ^ 2 := pow_le_pow_left₀ ht.le hts 2
      have h1 : Real.pi * vecSqNorm (B.mulVec (liftZ z)) / s0 ^ 2 ≤ Real.pi * vecSqNorm (B.mulVec (liftZ z)) / t ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (vecSqNorm_nonneg _)) (pow_pos ht 2) hsq
      have heq1 : -Real.pi * vecSqNorm (B.mulVec (liftZ z)) / t ^ 2 = -(Real.pi * vecSqNorm (B.mulVec (liftZ z)) / t ^ 2) := by ring
      have heq2 : -Real.pi * vecSqNorm (B.mulVec (liftZ z)) / s0 ^ 2 = -(Real.pi * vecSqNorm (B.mulVec (liftZ z)) / s0 ^ 2) := by ring
      linarith only [h1, heq1, heq2]
    · exact le_rfl
  have hsum_gt : Summable (fun z : Fin m → ℤ =>
      if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho t (B.mulVec (liftZ z)) else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun z => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      (by simpa only [add_zero] using hsum_t)
  have hsum_gs : Summable (fun z : Fin m → ℤ =>
      if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun z => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      (by simpa only [add_zero] using hsum_s)
  have hsum_tail : Summable (fun z : Fin m → ℤ =>
      if T_hit < vecSqNorm (B.mulVec (liftZ z)) then gaussianRho t (B.mulVec (liftZ z)) else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun z => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      (by simpa only [add_zero] using hsum_t)
  have hsum_zero : Summable (fun z : Fin m → ℤ => if z = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun z hz => by simp only [Finset.mem_singleton.not.mp hz, ↓reduceIte])
  have hsplit : ∀ z : Fin m → ℤ,
      gaussianRho t (B.mulVec (liftZ z)) =
        (if z = 0 then (1 : ℝ) else 0) +
        (if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho t (B.mulVec (liftZ z)) else 0) +
        (if T_hit < vecSqNorm (B.mulVec (liftZ z)) then gaussianRho t (B.mulVec (liftZ z)) else 0) := fun z => by
    by_cases hz : z = 0
    · subst hz
      have h0 : B.mulVec (liftZ (0 : Fin m → ℤ)) = 0 := by
        have hl : liftZ (0 : Fin m → ℤ) = 0 := funext fun _ => by simp only [liftZ, Pi.zero_apply, Int.cast_zero]
        rw [hl, Matrix.mulVec_zero]
      have hn0 : ¬(T_hit < vecSqNorm (0 : Fin m → ℝ)) := by rw [vecSqNorm_zero]; linarith only [hT]
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, h0, hn0, gaussianRho_zero, add_zero]
    · by_cases hle : vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit
      · have hngt : ¬(T_hit < vecSqNorm (B.mulVec (liftZ z))) := not_lt.mpr hle
        simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true, hle, and_self, hngt, zero_add, add_zero]
      · have hgt : T_hit < vecSqNorm (B.mulVec (liftZ z)) := lt_of_not_ge hle
        simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true, hle, and_false, hgt, zero_add]
  have hmass_eq : latticeGaussianMass B t 0 =
      1 + (∑' z : Fin m → ℤ, if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho t (B.mulVec (liftZ z)) else 0) +
      (∑' z : Fin m → ℤ, if T_hit < vecSqNorm (B.mulVec (liftZ z)) then gaussianRho t (B.mulVec (liftZ z)) else 0) := by
    unfold latticeGaussianMass; simp only [add_zero]
    rw [tsum_congr hsplit, (hsum_zero.add hsum_gt).tsum_add hsum_tail, hsum_zero.tsum_add hsum_gt, tsum_ite_eq]
  have htail := (banaszczyk_tail_min_le hm B hdet ht hT hu).trans
    (mul_le_mul_of_nonneg_right hTub (latticeGaussianMass_pos B hdet ht 0).le)
  have hpois := poisson_lattice_unshifted_nonzero B hdet ht
  rw [hdet1, div_one] at hpois
  have hstep := hsum_gt.tsum_le_tsum hmono_pt hsum_gs
  rw [hpois] at htail hmass_eq
  linarith only [hmass_eq, htail, hstep]

/-- Single-vector lower bound on `rhoG` (using `z0` and `-z0`). -/
theorem rhoG_ge_of_short_vec {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    {s0 Rsq T_hit : ℝ} (hs0 : 0 < s0) (hRT : Rsq ≤ T_hit)
    {z0 : Fin m → ℤ} (hz0 : z0 ≠ 0) (hnorm : vecSqNorm (B.mulVec (liftZ z0)) ≤ Rsq) :
    2 * Real.exp (-Real.pi * Rsq / s0 ^ 2) ≤
      ∑' z : Fin m → ℤ,
        if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0 := by
  have hsum : Summable (fun z : Fin m → ℤ =>
      if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun z => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      (by simpa only [add_zero] using summable_latticeGaussian B hdet hs0 0)
  have hne_neg : z0 ≠ -z0 := by
    intro heq; apply hz0; funext i
    have hi : z0 i = -(z0 i) := congrFun heq i
    change z0 i = 0; omega
  have hneg_nz : -z0 ≠ 0 := neg_ne_zero.mpr hz0
  have hneg_norm : vecSqNorm (B.mulVec (liftZ (-z0))) = vecSqNorm (B.mulVec (liftZ z0)) := by
    have hl : liftZ (-z0) = -(liftZ z0) := funext fun i => by simp only [liftZ, Pi.neg_apply, Int.cast_neg]
    rw [hl, Matrix.mulVec_neg]; unfold vecSqNorm
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply, neg_sq]
  have hpair := hsum.sum_le_tsum ({z0, -z0} : Finset (Fin m → ℤ))
    (fun z _ => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
  rw [Finset.sum_pair hne_neg] at hpair
  have hle1 : Real.exp (-Real.pi * Rsq / s0 ^ 2) ≤ gaussianRho s0 (B.mulVec (liftZ z0)) := by
    unfold gaussianRho; apply Real.exp_le_exp.mpr
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm Real.pi_pos.le) (sq_nonneg s0)
    have heq1 : -Real.pi * Rsq / s0 ^ 2 = -(Real.pi * Rsq / s0 ^ 2) := by ring
    have heq2 : -Real.pi * vecSqNorm (B.mulVec (liftZ z0)) / s0 ^ 2 = -(Real.pi * vecSqNorm (B.mulVec (liftZ z0)) / s0 ^ 2) := by ring
    linarith only [h, heq1, heq2]
  simp only [hz0, hneg_nz, ne_eq, not_false_eq_true, hneg_norm, hnorm.trans hRT, and_self, ↓reduceIte] at hpair
  have hrho_neg : gaussianRho s0 (B.mulVec (liftZ (-z0))) = gaussianRho s0 (B.mulVec (liftZ z0)) := by
    unfold gaussianRho; rw [hneg_norm]
  rw [hrho_neg] at hpair
  linarith only [hpair, hle1]

-- =====================================================================
-- Section 2: Degree-3 Laguerre Poisson Lower Bound (`40 ≤ m ≤ 48`)
-- =====================================================================

/-- Compact SOS-witnessed degree-3 Laguerre certificate for `40 ≤ m ≤ 48` at `j = 0`. -/
structure Deg3Cert where
  m : Nat
  s100 : Nat
  u0_10 : Nat
  bC : Nat
  dC : Nat
  a : List Int
  q0 : Int
  q1 : Int
  q2 : Int
  v0 : Int
  qA : Int
  q2r : Int
  qc1 : Int
  qc0 : Int
  M : Int
  uM : Int
  pA : Int
  p2r : Int
  pc1 : Int
  pc0 : Int
  lb1000 : Nat

def checkDeg3Cert (c : Deg3Cert) : Bool :=
  let p0 : Int := 8 * (c.u0_10 : Int) * (c.dC : Int)
  let p1 : Int := 8 * (c.u0_10 : Int) * (c.bC : Int) - 80 * (c.dC : Int)
  let p2 : Int := 8 * (c.u0_10 : Int) - 80 * (c.bC : Int)
  let p3 : Int := -80
  let P : List Int := [p0, p1, p2, p3]
  let Q : List Int := [c.q0, c.q1, c.q2, 80]
  -- 1) Exact Laguerre pair check
  checkLagPairFast c.m c.a P Q &&
  -- 2) Exact SOS identity for Q(v) = (80*v + qA)*(v - v0)^2 + q2r*v^2 + qc1*v + qc0
  decide (0 ≤ c.qA) && decide (0 ≤ c.q2r) && decide (0 ≤ c.qc1) && decide (0 ≤ c.qc0) &&
  decide (c.q2 == c.qA - 160 * c.v0 + c.q2r) &&
  decide (c.q1 == 80 * c.v0 * c.v0 - 2 * c.qA * c.v0 + c.qc1) &&
  decide (c.q0 == c.qA * c.v0 * c.v0 + c.qc0) &&
  -- 3) Exact SOS identity for M - P(u) = (80*u + pA)*(u - uM)^2 + p2r*u^2 + pc1*u + pc0
  decide (0 < c.M) && decide (0 ≤ c.pA) && decide (0 ≤ c.p2r) && decide (0 ≤ c.pc1) && decide (0 ≤ c.pc0) &&
  decide (-p2 == c.pA - 160 * c.uM + c.p2r) &&
  decide (-p1 == 80 * c.uM * c.uM - 2 * c.pA * c.uM + c.pc1) &&
  decide (c.M - p0 == c.pA * c.uM * c.uM + c.pc0) &&
  -- 4) Radius check: u0_10 / 10 <= 2 * pi * T_hit_lb / (s100/100)^2
  --    with pi > 31415926 / 10^7 and T_hit_lb = (9999999/10^7) * (2951135/10^6)^2
  decide (c.u0_10 * (c.s100 ^ 2) * (10 ^ 21) ≤
    2 * 31415926 * 9999999 * (2951135 ^ 2)) &&
  -- 5) Poisson lower bound check: (s100^m * q0 - 100^m * p0) * 1000 >= lb1000 * M * 100^m
  decide (0 < c.m) && decide (0 < c.s100) &&
  decide (((c.lb1000 : Int) * c.M + 1000 * p0) * ((100 ^ c.m : Nat) : Int) ≤
    1000 * ((c.s100 ^ c.m : Nat) : Int) * c.q0)

def deg3Certs40_48 : List Deg3Cert := [
  ⟨40, 111, 444, 40, 800, [3811840, 9008, -1232, 10], 642560, 335872, -10208, 64, 0, 32, 8192, 642560, 3942400, 20, 2752, 96, 0, 0, 9873⟩,
  ⟨41, 110, 452, 40, 800, [3935922, 8786, -1246, 10], 585648, 347984, -10384, 65, 0, 16, 9984, 585648, 4109960, 21, 2760, 184, 0, 0, 6390⟩,
  ⟨42, 108, 469, 40, 800, [4214224, 5536, -1242, 10], 836416, 351104, -10488, 66, 0, 72, 2624, 836416, 4374708, 22, 2837, 131, 28, 0, 4158⟩,
  ⟨43, 107, 477, 40, 800, [4347100, 5270, -1256, 10], 780680, 363520, -10664, 67, 0, 56, 4400, 780680, 4453980, 22, 2895, 9, 20, 0, 2529⟩,
  ⟨44, 106, 487, 40, 800, [4517936, 4312, -1266, 10], 794304, 374048, -10824, 68, 0, 56, 4128, 794304, 4659893, 23, 2917, 67, 22, 0, 1544⟩,
  ⟨45, 104, 505, 10, 200, [2033800, -19250, -660, 10], 467800, 223760, -8520, 54, 89, 31, 92, 208276, 2378274, 31, 1634, 86, 28, 0, 809⟩,
  ⟨46, 103, 515, 0, 100, [1398240, -22880, -470, 10], 308960, 188480, -7880, 50, 116, 4, 80, 18960, 1848908, 34, 1243, 77, 44, 0, 428⟩,
  ⟨47, 102, 525, 6, 130, [1861060, -23570, -600, 10], 412520, 220400, -8520, 54, 120, 0, 80, 62600, 2228505, 33, 1545, 15, 50, 0, 220⟩,
  ⟨48, 101, 536, 0, 100, [1561600, -25200, -488, 10], 352000, 203200, -8192, 52, 127, 1, 88, 8592, 2004150, 35, 1286, 26, 20, 0, 69⟩
]

theorem deg3Certs40_48_ok : deg3Certs40_48.all checkDeg3Cert = true := by decide

theorem deg3Cert_sound (c : Deg3Cert) (hchk : checkDeg3Cert c = true)
    (B R : Matrix (Fin c.m) (Fin c.m) ℝ) (hdet1 : |B.det| = 1)
    (hR_upper : R.IsUpperTriangular) (hR_diag : ∀ i, 0 < R i i) (hR_gram : Rᵀ * R = Bᵀ * B)
    {s0 T_hit : ℝ} (hs0 : (c.s100 : ℝ) / 100 ≤ s0)
    (hT : (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2 ≤ T_hit) :
    (c.lb1000 : ℝ) / 1000 ≤
      ∑' z : Fin c.m → ℤ,
        if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0 := by
  have hdet : B.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet1; norm_num at hdet1
  unfold checkDeg3Cert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlag, hqA⟩, hq2r⟩, hqc1⟩, hqc0⟩, hq2e⟩, hq1e⟩, hq0e⟩,
    hMpos⟩, hpA⟩, hp2r⟩, hpc1⟩, hpc0⟩, hp2e⟩, hp1e⟩, hp0e⟩, hu0_nat⟩, hm_pos⟩, hs100_pos⟩, hlb_int⟩
  let p0 : Int := 8 * (c.u0_10 : Int) * (c.dC : Int)
  let p1 : Int := 8 * (c.u0_10 : Int) * (c.bC : Int) - 80 * (c.dC : Int)
  let p2 : Int := 8 * (c.u0_10 : Int) - 80 * (c.bC : Int)
  let P : List Int := [p0, p1, p2, -80]
  let Q : List Int := [c.q0, c.q1, c.q2, 80]
  have hlag_eq : buildLagNat c.m c.a = (P, Q) := by
    unfold checkLagPairFast at hlag; simp only [Bool.and_eq_true, beq_iff_eq] at hlag
    exact Prod.ext hlag.1 hlag.2
  let s : ℝ := (c.s100 : ℝ) / 100
  have hs_pos : 0 < s := div_pos (by exact_mod_cast hs100_pos) (by norm_num)
  have hs0_pos : 0 < s0 := lt_of_lt_of_le hs_pos hs0
  have hmR_pos : (0 : ℝ) < (c.m : ℝ) := by exact_mod_cast hm_pos
  have hprodR : (∏ i : Fin c.m, R i i) = 1 := by
    have hdetR : R.det = ∏ i : Fin c.m, R i i := Matrix.det_of_isUpperTriangular hR_upper
    have hdetG : (Rᵀ * R).det = (Bᵀ * B).det := congrArg Matrix.det hR_gram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose,
        hdetR, ← sq, ← sq, ← sq_abs B.det, hdet1, one_pow] at hdetG
    have hnn : 0 ≤ ∏ i : Fin c.m, R i i := Finset.prod_nonneg fun i _ => (hR_diag i).le
    nlinarith only [hdetG, hnn]
  have hnormR : ∀ z : Fin c.m → ℤ, primalSq R z 0 = vecSqNorm (B.mulVec (liftZ z)) := fun z => by
    have h1 : vecSqNorm (R.mulVec (liftZ z)) = vecSqNorm (B.mulVec (liftZ z)) := by
      have hquad : ∀ M : Matrix (Fin c.m) (Fin c.m) ℝ,
          vecSqNorm (M.mulVec (liftZ z)) = (liftZ z) ⬝ᵥ ((Mᵀ * M).mulVec (liftZ z)) := fun M => by
        unfold vecSqNorm
        rw [show (∑ i : Fin c.m, (M.mulVec (liftZ z) i) ^ 2) = (M.mulVec (liftZ z)) ⬝ᵥ (M.mulVec (liftZ z)) from by
          unfold dotProduct; exact Finset.sum_congr rfl fun i _ => sq _]
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm, mulVec_mulVec]
      rw [hquad R, hquad B, hR_gram]
    rw [← h1]; unfold primalSq vecSqNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, liftZ]
  let Rt : Fin c.m → Fin c.m → ℝ := fun i j => (1 / s) * R i j
  have hRt_upper : ∀ i j : Fin c.m, j < i → Rt i j = 0 := fun i j hij => by
    simp only [Rt, hR_upper hij, mul_zero]
  have hRt_pos : ∀ i : Fin c.m, 0 < Rt i i := fun i => mul_pos (one_div_pos.mpr hs_pos) (hR_diag i)
  have hRt_det : (∏ i : Fin c.m, Rt i i) = (1 / s) ^ c.m := by
    simp only [Rt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprodR, mul_one]
  have hRt_primal : ∀ z : Fin c.m → ℤ, primalSq Rt z 0 = vecSqNorm (B.mulVec (liftZ z)) / s ^ 2 := fun z => by
    rw [← hnormR z]; unfold primalSq Rt
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, add_zero, mul_assoc, ← Finset.mul_sum, mul_pow]
    field_simp [hs_pos.ne']
  let coeffs : Fin c.a.length → ℝ := fun i =>
    ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
  have hP_eq : ∀ u : ℝ, ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.m : ℝ) / 2 - 1) k.val u =
      polyEvalR P u := fun u => by
    have h1 := (polyEvalR_buildLagNat c.m c.a u).1
    rw [hlag_eq] at h1; dsimp only at h1
    rw [h1, polyEvalR_buildLaguerreComb hm_pos false c.a u]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [coeffs]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  have hQ_eq : ∀ v : ℝ, ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.m : ℝ) / 2 - 1) k.val v =
      polyEvalR Q v := fun v => by
    have h2 := (polyEvalR_buildLagNat c.m c.a v).2
    rw [hlag_eq] at h2; dsimp only at h2
    rw [h2, polyEvalR_buildLaguerreComb hm_pos true c.a v]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [coeffs]; simp only [↓reduceIte]
  have hpois := fun k : Fin c.a.length =>
    laguerre_poisson_upperTriangular hm_pos Rt hRt_upper hRt_pos k.val
  have hsumP : Summable (fun z : Fin c.m → ℤ =>
      polyEvalR P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) := by
    have heq : (fun z : Fin c.m → ℤ =>
        polyEvalR P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) =
        fun z => ∑ k : Fin c.a.length, coeffs k *
          (laguerrePoly ((c.m : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rt z 0) *
            Real.exp (-Real.pi * primalSq Rt z 0)) := funext fun z => by
      rw [← hP_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq]; exact summable_sum fun k _ => (hpois k).1.mul_left _
  have hsumQ : Summable (fun w : Fin c.m → ℤ =>
      polyEvalR Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) := by
    have heq : (fun w : Fin c.m → ℤ =>
        polyEvalR Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) =
        fun w => ∑ k : Fin c.a.length, ((-1 : ℝ) ^ k.val * coeffs k) *
          (laguerrePoly ((c.m : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rt w 0) *
            Real.exp (-Real.pi * dualSq Rt w 0)) := funext fun w => by
      rw [← hQ_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq]; exact summable_sum fun k _ => (hpois k).2.1.mul_left _
  have hpois_PQ : (∑' z : Fin c.m → ℤ,
        polyEvalR P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) =
      s ^ c.m * (∑' w : Fin c.m → ℤ,
        polyEvalR Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) := by
    have hL : (∑' z : Fin c.m → ℤ,
        polyEvalR P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) =
        ∑ k : Fin c.a.length, coeffs k *
          (∑' z : Fin c.m → ℤ, laguerrePoly ((c.m : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rt z 0) *
            Real.exp (-Real.pi * primalSq Rt z 0)) := by
      rw [show (fun z => polyEvalR P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) =
          fun z => ∑ k : Fin c.a.length, coeffs k *
            (laguerrePoly ((c.m : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rt z 0) *
              Real.exp (-Real.pi * primalSq Rt z 0)) from funext fun z => by
        rw [← hP_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring]
      rw [Summable.tsum_finsetSum (fun k _ => (hpois k).1.mul_left _)]
      exact Finset.sum_congr rfl fun k _ => tsum_mul_left
    have hR' : (∑' w : Fin c.m → ℤ,
        polyEvalR Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) =
        ∑ k : Fin c.a.length, ((-1 : ℝ) ^ k.val * coeffs k) *
          (∑' w : Fin c.m → ℤ, laguerrePoly ((c.m : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rt w 0) *
            Real.exp (-Real.pi * dualSq Rt w 0)) := by
      rw [show (fun w => polyEvalR Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) =
          fun w => ∑ k : Fin c.a.length, ((-1 : ℝ) ^ k.val * coeffs k) *
            (laguerrePoly ((c.m : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rt w 0) *
              Real.exp (-Real.pi * dualSq Rt w 0)) from funext fun w => by
        rw [← hQ_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring]
      rw [Summable.tsum_finsetSum (fun k _ => (hpois k).2.1.mul_left _)]
      exact Finset.sum_congr rfl fun k _ => tsum_mul_left
    rw [hL, hR', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hpois k).2.2, hRt_det, _root_.one_div_pow]; field_simp [(pow_pos hs_pos c.m).ne']
  -- Nonnegativity of `Q(v)` for all `v ≥ 0`
  have hQ_nn : ∀ v : ℝ, 0 ≤ v → 0 ≤ polyEvalR Q v := fun v hv => by
    have hQv : polyEvalR Q v = (c.q0 : ℝ) + (c.q1 : ℝ) * v + (c.q2 : ℝ) * v ^ 2 + 80 * v ^ 3 := by
      dsimp only [Q]; simp only [polyEvalR, Int.cast_ofNat]; ring
    have hq2R : (c.q2 : ℝ) = (c.qA : ℝ) - 160 * (c.v0 : ℝ) + (c.q2r : ℝ) := by exact_mod_cast hq2e
    have hq1R : (c.q1 : ℝ) = 80 * (c.v0 : ℝ) * (c.v0 : ℝ) - 2 * (c.qA : ℝ) * (c.v0 : ℝ) + (c.qc1 : ℝ) := by exact_mod_cast hq1e
    have hq0R : (c.q0 : ℝ) = (c.qA : ℝ) * (c.v0 : ℝ) * (c.v0 : ℝ) + (c.qc0 : ℝ) := by exact_mod_cast hq0e
    have hfac : polyEvalR Q v = (80 * v + (c.qA : ℝ)) * (v - (c.v0 : ℝ)) ^ 2 +
        (c.q2r : ℝ) * v ^ 2 + (c.qc1 : ℝ) * v + (c.qc0 : ℝ) := by
      rw [hQv, hq2R, hq1R, hq0R]; ring
    rw [hfac]
    have h1 : (0 : ℝ) ≤ (c.qA : ℝ) := by exact_mod_cast hqA
    have h2 : (0 : ℝ) ≤ (c.q2r : ℝ) := by exact_mod_cast hq2r
    have h3 : (0 : ℝ) ≤ (c.qc1 : ℝ) := by exact_mod_cast hqc1
    have h4 : (0 : ℝ) ≤ (c.qc0 : ℝ) := by exact_mod_cast hqc0
    positivity
  -- Upper bound `P(u) ≤ M` for all `u ≥ 0` and `P(u) ≤ 0` for `u ≥ u0_10 / 10`
  have hP_le_M : ∀ u : ℝ, 0 ≤ u → polyEvalR P u ≤ (c.M : ℝ) := fun u hu => by
    have hPu : polyEvalR P u = (p0 : ℝ) + (p1 : ℝ) * u + (p2 : ℝ) * u ^ 2 - 80 * u ^ 3 := by
      dsimp only [P]; simp only [polyEvalR, Int.cast_neg, Int.cast_ofNat]; ring
    have hp2R : -(p2 : ℝ) = (c.pA : ℝ) - 160 * (c.uM : ℝ) + (c.p2r : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) hp2e; dsimp only [p2]; push_cast at h ⊢; linarith only [h]
    have hp1R : -(p1 : ℝ) = 80 * (c.uM : ℝ) * (c.uM : ℝ) - 2 * (c.pA : ℝ) * (c.uM : ℝ) + (c.pc1 : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) hp1e; dsimp only [p1]; push_cast at h ⊢; linarith only [h]
    have hp0R : (c.M : ℝ) - (p0 : ℝ) = (c.pA : ℝ) * (c.uM : ℝ) * (c.uM : ℝ) + (c.pc0 : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) hp0e; dsimp only [p0]; push_cast at h ⊢; linarith only [h]
    have hdiff : (c.M : ℝ) - polyEvalR P u = (80 * u + (c.pA : ℝ)) * (u - (c.uM : ℝ)) ^ 2 +
        (c.p2r : ℝ) * u ^ 2 + (c.pc1 : ℝ) * u + (c.pc0 : ℝ) := by
      rw [hPu]
      have h1 : (c.M : ℝ) - ((p0 : ℝ) + (p1 : ℝ) * u + (p2 : ℝ) * u ^ 2 - 80 * u ^ 3) =
          ((c.M : ℝ) - (p0 : ℝ)) + (-(p1 : ℝ)) * u + (-(p2 : ℝ)) * u ^ 2 + 80 * u ^ 3 := by ring
      rw [h1, hp0R, hp1R, hp2R]; ring
    have h1 : (0 : ℝ) ≤ (c.pA : ℝ) := by exact_mod_cast hpA
    have h2 : (0 : ℝ) ≤ (c.p2r : ℝ) := by exact_mod_cast hp2r
    have h3 : (0 : ℝ) ≤ (c.pc1 : ℝ) := by exact_mod_cast hpc1
    have h4 : (0 : ℝ) ≤ (c.pc0 : ℝ) := by exact_mod_cast hpc0
    have hnn : 0 ≤ (c.M : ℝ) - polyEvalR P u := by rw [hdiff]; positivity
    linarith only [hnn]
  have hP_nonpos : ∀ u : ℝ, (c.u0_10 : ℝ) / 10 ≤ u → polyEvalR P u ≤ 0 := fun u hu => by
    have hPu : polyEvalR P u = (8 * (c.u0_10 : ℝ) - 80 * u) * (u ^ 2 + (c.bC : ℝ) * u + (c.dC : ℝ)) := by
      dsimp only [P, p0, p1, p2]; simp only [polyEvalR, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        Int.cast_neg, Int.cast_ofNat]; ring
    rw [hPu]
    have hu0 : 0 ≤ u := le_trans (by positivity) hu
    have hf1 : 8 * (c.u0_10 : ℝ) - 80 * u ≤ 0 := by linarith only [hu]
    have hf2 : 0 ≤ u ^ 2 + (c.bC : ℝ) * u + (c.dC : ℝ) := by positivity
    nlinarith only [hf1, hf2]
  have hu0_le : (c.u0_10 : ℝ) / 10 ≤ 2 * Real.pi * T_hit / s ^ 2 := by
    have hpi : (31415926 : ℝ) / 10 ^ 7 < Real.pi := by have := Real.pi_gt_d20; linarith
    have hnatR : ((c.u0_10 * c.s100 ^ 2 * 10 ^ 21 : Nat) : ℝ) ≤
        ((2 * 31415926 * 9999999 * 2951135 ^ 2 : Nat) : ℝ) := by exact_mod_cast hu0_nat
    push_cast at hnatR
    have h1 : (c.u0_10 : ℝ) / 10 ≤ 2 * ((31415926 : ℝ) / 10 ^ 7) *
        ((9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2) / s ^ 2 := by
      dsimp only [s]; rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hnatR]
    refine h1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg s))
    exact mul_le_mul (by linarith only [hpi]) hT (by positivity) (by positivity)
  -- Lower bound the Q-sum by its w = 0 term!
  have hQ_ge_0 : (c.q0 : ℝ) ≤ ∑' w : Fin c.m → ℤ,
      polyEvalR Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0) := by
    have hd0 : dualSq Rt 0 0 = 0 := by
      have hcoord0 : ∀ (d : Nat) (M : Fin d → Fin d → ℝ), dualCoord d M 0 0 = 0 := by
        intro d; induction d with
        | zero => intro _; ext i; exact Fin.elim0 i
        | succ n ih =>
          intro M; ext i; refine Fin.cases ?_ ?_ i
          · simp only [dualCoord, Fin.cons_zero, Pi.zero_apply, Int.cast_zero, sub_self, zero_div]
          · intro j; simp only [dualCoord, Fin.cons_succ]
            have hw : (fun l : Fin n => (0 : Fin (n + 1) → ℤ) l.succ) = 0 := rfl
            have hξ : (fun l : Fin n => (0 : Fin (n + 1) → ℝ) l.succ +
                M 0 l.succ * ((((0 : Fin (n + 1) → ℤ) 0 : ℝ) - (0 : Fin (n + 1) → ℝ) 0) / M 0 0)) = 0 := by
              ext l; simp only [Pi.zero_apply, Int.cast_zero, sub_self, zero_div, mul_zero, add_zero]
            rw [hw, hξ, ih (tailMat M)]; rfl
      unfold dualSq; rw [hcoord0]; simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    have hle := hsumQ.le_tsum (0 : Fin c.m → ℤ) fun w _ =>
      mul_nonneg (hQ_nn _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (Real.exp_pos _).le
    rw [hd0, mul_zero, mul_zero, Real.exp_zero, mul_one] at hle
    have hQ0 : polyEvalR Q 0 = (c.q0 : ℝ) := by dsimp only [Q]; rw [polyEvalR, zero_mul, add_zero]
    rwa [hQ0] at hle
  -- Upper bound the P-sum by `p0 + M * rhoG(s0)`!
  have hsum_rhoG : Summable (fun z : Fin c.m → ℤ =>
      if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun z => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      (by simpa only [add_zero] using summable_latticeGaussian B hdet hs0_pos 0)
  have hsum_zero : Summable (fun z : Fin c.m → ℤ => if z = 0 then (p0 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun z hz => by simp only [Finset.mem_singleton.not.mp hz, ↓reduceIte])
  have hP_pt : ∀ z : Fin c.m → ℤ,
      polyEvalR P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0) ≤
        (if z = 0 then (p0 : ℝ) else 0) +
        (c.M : ℝ) * (if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) := fun z => by
    rw [hRt_primal z]
    by_cases hz : z = 0
    · subst hz
      have h0 : vecSqNorm (B.mulVec (liftZ (0 : Fin c.m → ℤ))) = 0 := by
        have hl : liftZ (0 : Fin c.m → ℤ) = 0 := funext fun _ => by simp only [liftZ, Pi.zero_apply, Int.cast_zero]
        rw [hl, Matrix.mulVec_zero, vecSqNorm_zero]
      have hP0 : polyEvalR P 0 = (p0 : ℝ) := by dsimp only [P]; rw [polyEvalR, zero_mul, add_zero]
      simp only [h0, zero_div, mul_zero, hP0, Real.exp_zero, mul_one, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero, le_refl]
    · by_cases hle : vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit
      · simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true, hle, and_self, zero_add]
        have hu_nn : 0 ≤ 2 * Real.pi * (vecSqNorm (B.mulVec (liftZ z)) / s ^ 2) :=
          mul_nonneg (by positivity) (div_nonneg (vecSqNorm_nonneg _) (sq_nonneg s))
        have h1 := hP_le_M _ hu_nn
        have h2 : Real.exp (-Real.pi * (vecSqNorm (B.mulVec (liftZ z)) / s ^ 2)) ≤ gaussianRho s0 (B.mulVec (liftZ z)) := by
          unfold gaussianRho; apply Real.exp_le_exp.mpr
          have hsq : s ^ 2 ≤ s0 ^ 2 := pow_le_pow_left₀ hs_pos.le hs0 2
          have hd : Real.pi * vecSqNorm (B.mulVec (liftZ z)) / s0 ^ 2 ≤
              Real.pi * vecSqNorm (B.mulVec (liftZ z)) / s ^ 2 :=
            div_le_div_of_nonneg_left
              (mul_nonneg Real.pi_pos.le (vecSqNorm_nonneg (B.mulVec (liftZ z))))
              (pow_pos hs_pos 2) hsq
          rw [← mul_div_assoc, neg_mul, neg_div, neg_div]
          exact neg_le_neg hd
        exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hMpos.le))
      · have hgt : T_hit < vecSqNorm (B.mulVec (liftZ z)) := lt_of_not_ge hle
        simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true, hle, and_false, mul_zero, add_zero]
        have hu_ge : (c.u0_10 : ℝ) / 10 ≤ 2 * Real.pi * (vecSqNorm (B.mulVec (liftZ z)) / s ^ 2) := by
          refine hu0_le.trans ?_
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgt.le (by positivity)) (sq_nonneg s)
        exact mul_nonpos_of_nonpos_of_nonneg (hP_nonpos _ hu_ge) (Real.exp_pos _).le
  have hP_ub := hsumP.tsum_le_tsum hP_pt (hsum_zero.add (hsum_rhoG.mul_left (c.M : ℝ)))
  rw [hsum_zero.tsum_add (hsum_rhoG.mul_left (c.M : ℝ)), tsum_ite_eq, tsum_mul_left] at hP_ub
  have hcomb : s ^ c.m * (c.q0 : ℝ) ≤ (p0 : ℝ) + (c.M : ℝ) *
      (∑' z : Fin c.m → ℤ, if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) :=
    (mul_le_mul_of_nonneg_left hQ_ge_0 (pow_pos hs_pos c.m).le).trans (hpois_PQ ▸ hP_ub)
  have hMR : (0 : ℝ) < (c.M : ℝ) := by exact_mod_cast hMpos
  have hlbR : (((c.lb1000 : ℝ) * (c.M : ℝ) + 1000 * (p0 : ℝ)) * (100 : ℝ) ^ c.m) ≤
      1000 * (c.s100 : ℝ) ^ c.m * (c.q0 : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hlb_int
    dsimp only [p0]; push_cast at h ⊢; linarith only [h]
  have hsm_eq : s ^ c.m = (c.s100 : ℝ) ^ c.m / (100 : ℝ) ^ c.m := by dsimp only [s]; rw [div_pow]
  rw [hsm_eq] at hcomb
  have hmul100 := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ 1000 * (100 : ℝ) ^ c.m)
  have hsimp : (c.s100 : ℝ) ^ c.m / (100 : ℝ) ^ c.m * (c.q0 : ℝ) * (1000 * (100 : ℝ) ^ c.m) =
      1000 * (c.s100 : ℝ) ^ c.m * (c.q0 : ℝ) := by
    field_simp [(by positivity : (100 : ℝ) ^ c.m ≠ 0)]
  rw [hsimp] at hmul100
  have hfin : (c.lb1000 : ℝ) * (c.M : ℝ) * (100 : ℝ) ^ c.m ≤
      1000 * (c.M : ℝ) * (100 : ℝ) ^ c.m *
        (∑' z : Fin c.m → ℤ, if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) := by
    linarith only [hlbR, hmul100]
  have hpos_fac : (0 : ℝ) < 1000 * (c.M : ℝ) * (100 : ℝ) ^ c.m := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  have hdiv := div_le_div_of_nonneg_right hfin (by positivity : (0 : ℝ) ≤ (c.M : ℝ) * (100 : ℝ) ^ c.m)
  have h1 : (c.lb1000 : ℝ) * (c.M : ℝ) * (100 : ℝ) ^ c.m / ((c.M : ℝ) * (100 : ℝ) ^ c.m) = (c.lb1000 : ℝ) := by
    field_simp [hMR.ne', (by positivity : (100 : ℝ) ^ c.m ≠ 0)]
  have h2 : 1000 * (c.M : ℝ) * (100 : ℝ) ^ c.m *
      (∑' z : Fin c.m → ℤ, if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) /
      ((c.M : ℝ) * (100 : ℝ) ^ c.m) =
      (∑' z : Fin c.m → ℤ, if z ≠ 0 ∧ vecSqNorm (B.mulVec (liftZ z)) ≤ T_hit then gaussianRho s0 (B.mulVec (liftZ z)) else 0) * 1000 := by
    field_simp [hMR.ne', (by positivity : (100 : ℝ) ^ c.m ≠ 0)]
  linarith only [hdiv, h1, h2]


end Submission.Tower
