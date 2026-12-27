import Submission.EuclidBridge
import Submission.EnumBounds

/-!
# Coefficient & Bit-Width Preservation Bounds for Primal/Dual Euclid Insertion

Pure-math leaf module (zero `sorry`/`axiom`) proving:
1. `dual_coeff_bound`: for `99/100`-LLL reduced `[a, c)` and `dualSqNormQ B a c y ≤ (gsSqQ B (c-1))⁻¹`,
   `(y j)^2 ≤ (50/37)^(c-1-j) + (1/4) * ∑_{t ∈ [a, j)} (50/37)^(c-1-t)`,
   with concrete integer corollaries `dual_coeff_le_3` (`c - a = 10`) and `dual_coeff_le_9` (`c - a ≤ 16`).
2. `primal_coeff_bound`: for `99/100`-LLL reduced `[a, c)` (`c - a ≤ 16`) and
   `primalBlockTail B c x a ≤ gsSqQ B a`,
   `∑_{t ∈ [a, c)} |x t| ≤ 9821` and `∀ j ∈ [a, c), |x j| ≤ 3275`.
3. `primal_svp_lovasz_next`: if `‖b'*‖² ≤ (μ - q)² * ‖b'*‖² + ‖w_perp‖²` with `|μ - q| ≤ 1/2`,
   then `‖w_perp‖² ≥ (3/4) * ‖b'*‖²`.
4. `bD_le_pow_of_gsSq_le`, `primal_euclid_gsSq_bound`, and `dual_euclid_gsSq_bound`:
   exact Gram-Schmidt and Bareiss-minor upper bounds under primal/dual Euclid insertion.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.EuclidBounds

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm

section Helpers

private theorem prod_le_prod_q {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hps : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ih' : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hfga ih' hps (hfa.trans hfga)

private theorem dual_geom_le_pow (m r : ℕ) (hr : r ≤ m) :
    ((50 : ℚ) / 37) ^ (m - r) +
      (1 / 4 : ℚ) * ∑ t ∈ Finset.range r, ((50 : ℚ) / 37) ^ (m - t) ≤
      ((50 : ℚ) / 37) ^ m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hm : m - r = (m - (r + 1)) + 1 := by omega
    have hstep : ((50 : ℚ) / 37) ^ (m - (r + 1)) + (1 / 4 : ℚ) * ((50 : ℚ) / 37) ^ (m - r) ≤
        ((50 : ℚ) / 37) ^ (m - r) := by
      rw [hm, pow_succ]
      have hnn : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ (m - (r + 1)) := by positivity
      linarith
    linarith [ih (by omega)]

private theorem abs_int_le_of_sq_lt {z : ℤ} {n : ℕ} (h : (z : ℚ) ^ 2 < ((n + 1 : ℕ) : ℚ) ^ 2) :
    |z| ≤ (n : ℤ) := by
  have hQ : |(z : ℚ)| < ((n + 1 : ℕ) : ℚ) := by
    have hnn : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by positivity
    nlinarith [sq_abs (z : ℚ)]
  have hZ : |z| < (n + 1 : ℤ) := by exact_mod_cast hQ
  omega

/-- Single-step constant upper bound on `√(50 / 37)`: `1162477 / 1000000`. -/
private noncomputable def rAlpha : ℝ := 1162477 / 1000000

private theorem rAlpha_pos : 0 < rAlpha := by norm_num [rAlpha]

private theorem sqrt_50_37_le_rAlpha : √((50 : ℝ) / 37) ≤ rAlpha := by
  rw [Real.sqrt_le_iff]
  refine ⟨rAlpha_pos.le, ?_⟩
  norm_num [rAlpha]

private theorem sqrt_50_37_pow_le (u : ℕ) :
    √(((50 : ℝ) / 37) ^ u) ≤ rAlpha ^ u := by
  rw [Real.sqrt_le_iff]
  refine ⟨pow_nonneg rAlpha_pos.le u, ?_⟩
  rw [← pow_mul, mul_comm u 2, pow_mul]
  have h1 : (50 : ℝ) / 37 ≤ rAlpha ^ 2 := by norm_num [rAlpha]
  exact pow_le_pow_left₀ (by norm_num) h1 u

end Helpers

/-! ## 1. Dual Coefficient Bounds (`|y j| ≤ 3` for `d = 10`, `|y j| ≤ 9` for `d ≤ 16`) -/

/-- Exact dual coefficient bound on a `99/100`-LLL reduced window `[a, c)`.
If `dualSqNormQ B a c y ≤ (gsSqQ B (c - 1))⁻¹`, then for every `j ∈ [a, c)`:
`(y j)^2 ≤ (50/37)^(c - 1 - j) + (1/4) * ∑_{t ∈ [a, j)} (50/37)^(c - 1 - t)`. -/
theorem dual_coeff_bound {k a c j : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (haj : a ≤ j) (hjc : j < c) (hc : c ≤ k)
    (hred : ∀ r b, a + 1 ≤ r → r < c → a ≤ b → b < r →
      2 * |minorB (gramMat B) b r b| ≤ bD (gramMat B) (b + 1))
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : ℤ) * bD (gramMat B) r ^ 2 - (100 : ℤ) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : ℤ) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    (y : ℕ → ℤ)
    (hnorm : dualSqNormQ B a c y ≤ (gsSqQ B (c - 1) (by omega))⁻¹) :
    ((y j : ℚ)) ^ 2 ≤
      ((50 : ℚ) / 37) ^ (c - 1 - j) +
        (1 / 4 : ℚ) * ∑ t ∈ Finset.Ico a j, ((50 : ℚ) / 37) ^ (c - 1 - t) := by
  have hjk : j < k := by omega
  have hred_step : ∀ r, a + 1 ≤ r → r < c →
      2 * |minorB (gramMat B) (r - 1) r (r - 1)| ≤ bD (gramMat B) r := by
    intro r hr1 hr2
    have h := hred r (r - 1) hr1 hr2 (by omega) (by omega)
    rwa [show r - 1 + 1 = r by omega] at h
  -- Express `y j = ∑_{t ∈ [a, j+1)} w_t * uN t j`
  have hy_eq : (y j : ℝ) =
      ∑ t ∈ Finset.Ico a (j + 1),
        (Real.sqrt (gsSqN B t : ℝ) * (uN B t j : ℝ)) *
        ((dualW B a y t : ℝ) / Real.sqrt (gsSqN B t : ℝ)) := by
    have hQ := y_eq_sum_w B hjk haj y
    have hR : (y j : ℝ) = ∑ t ∈ Finset.Ico a (j + 1), (dualW B a y t : ℝ) * (uN B t j : ℝ) := by
      exact_mod_cast hQ
    rw [hR]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htk : t < k := by have := (Finset.mem_Ico.mp ht).2; omega
    have hpos : (0 : ℝ) < (gsSqN B t : ℝ) := by exact_mod_cast gsSqN_pos B hdet htk
    have hne : Real.sqrt (gsSqN B t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  -- Cauchy–Schwarz over `ℝ`
  have hCS : ((y j : ℝ)) ^ 2 ≤
      (∑ t ∈ Finset.Ico a (j + 1), (gsSqN B t : ℝ) * (uN B t j : ℝ) ^ 2) *
      (∑ t ∈ Finset.Ico a (j + 1), (dualW B a y t : ℝ) ^ 2 / (gsSqN B t : ℝ)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico a (j + 1))
      (fun t => Real.sqrt (gsSqN B t : ℝ) * (uN B t j : ℝ))
      (fun t => (dualW B a y t : ℝ) / Real.sqrt (gsSqN B t : ℝ))
    rw [← hy_eq] at h
    have e1 : ∀ t ∈ Finset.Ico a (j + 1),
        (Real.sqrt (gsSqN B t : ℝ) * (uN B t j : ℝ)) ^ 2 =
          (gsSqN B t : ℝ) * (uN B t j : ℝ) ^ 2 := by
      intro t ht
      have htk : t < k := by have := (Finset.mem_Ico.mp ht).2; omega
      have hpos : (0 : ℝ) ≤ (gsSqN B t : ℝ) := by exact_mod_cast (gsSqN_pos B hdet htk).le
      rw [mul_pow, Real.sq_sqrt hpos]
    have e2 : ∀ t ∈ Finset.Ico a (j + 1),
        ((dualW B a y t : ℝ) / Real.sqrt (gsSqN B t : ℝ)) ^ 2 =
          (dualW B a y t : ℝ) ^ 2 / (gsSqN B t : ℝ) := by
      intro t ht
      have htk : t < k := by have := (Finset.mem_Ico.mp ht).2; omega
      have hpos : (0 : ℝ) ≤ (gsSqN B t : ℝ) := by exact_mod_cast (gsSqN_pos B hdet htk).le
      rw [div_pow, Real.sq_sqrt hpos]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at h
    exact h
  -- Cast back to `ℚ`
  have hCS_Q : ((y j : ℚ)) ^ 2 ≤
      (∑ t ∈ Finset.Ico a (j + 1), gsSqN B t * uN B t j ^ 2) *
      (∑ t ∈ Finset.Ico a (j + 1), dualW B a y t ^ 2 / gsSqN B t) := by
    exact_mod_cast hCS
  -- Bound the second factor by `dualSqNormQ B a c y ≤ (gsSqQ B (c - 1))⁻¹`
  have hfac2 : ∑ t ∈ Finset.Ico a (j + 1), dualW B a y t ^ 2 / gsSqN B t ≤
      (gsSqQ B (c - 1) (by omega))⁻¹ := by
    have hsub : ∑ t ∈ Finset.Ico a (j + 1), dualW B a y t ^ 2 / gsSqN B t ≤
        ∑ t ∈ Finset.Ico a c, dualW B a y t ^ 2 / gsSqN B t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        simp only [Finset.mem_Ico] at ht ⊢
        omega
      · intro t ht _
        have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hc
        exact div_nonneg (sq_nonneg _) (gsSqN_pos B hdet htk).le
    rw [← dualSqNormQ_eq_sum_w B hdet hc y] at hsub
    exact hsub.trans hnorm
  -- Bound each term of the first factor using `|μ_{j, t}| ≤ 1/2` and `gsSqQ_ratio_99`
  have hgc_pos : 0 < gsSqQ B (c - 1) (by omega) := (bStar_props B hdet (c - 1) (by omega)).2.1
  have hratio : ∀ t, a ≤ t → t ≤ j →
      gsSqN B t * (gsSqQ B (c - 1) (by omega))⁻¹ ≤ ((50 : ℚ) / 37) ^ (c - 1 - t) := by
    intro t hat htj
    have htk : t < k := by omega
    rw [gsSqN, dif_pos htk, ← div_eq_mul_inv, div_le_iff₀ hgc_pos]
    exact gsSqQ_ratio_99_window B hdet (by omega : t ≤ c - 1) (by omega : c - 1 < k)
      (fun r hr1 hr2 => hred_step r (by omega) (by omega))
      (fun r hr1 hr2 => hlov r (by omega) (by omega))
  have hmu_sq : ∀ t, a ≤ t → t < j → uN B t j ^ 2 ≤ 1 / 4 := by
    intro t hat htj
    have htk : t < k := by omega
    have hbd_pos : (0 : ℚ) < bD (gramMat B) (t + 1) := by
      exact_mod_cast bD_gram_pos B hdet (by omega)
    have hbd_p2 : 0 < (bD (gramMat B) (t + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
    have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet htk hjk htj.le
    have hred_t : (2 : ℚ) * |(minorB (gramMat B) t j t : ℚ)| ≤ (bD (gramMat B) (t + 1) : ℚ) := by
      exact_mod_cast hred j t (by omega) hjc hat htj
    have hsq := pow_le_pow_left₀ (by positivity) hred_t 2
    rw [mul_pow, sq_abs, hm_eq, mul_pow] at hsq
    have hu_eq : uN B t j = gsMuQ B j t hjk htk := by
      simp [uN, htj, muN, hjk, htk]
    rw [hu_eq]
    nlinarith
  have hfac1_nn : 0 ≤ ∑ t ∈ Finset.Ico a (j + 1), gsSqN B t * uN B t j ^ 2 :=
    Finset.sum_nonneg fun t ht => by
      have htk : t < k := by have := (Finset.mem_Ico.mp ht).2; omega
      exact mul_nonneg (gsSqN_pos B hdet htk).le (sq_nonneg _)
  calc ((y j : ℚ)) ^ 2
      ≤ (∑ t ∈ Finset.Ico a (j + 1), gsSqN B t * uN B t j ^ 2) *
          (gsSqQ B (c - 1) (by omega))⁻¹ :=
        hCS_Q.trans (mul_le_mul_of_nonneg_left hfac2 hfac1_nn)
    _ = ∑ t ∈ Finset.Ico a (j + 1),
          (gsSqN B t * (gsSqQ B (c - 1) (by omega))⁻¹) * uN B t j ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = (gsSqN B j * (gsSqQ B (c - 1) (by omega))⁻¹) * uN B j j ^ 2 +
          ∑ t ∈ Finset.Ico a j,
            (gsSqN B t * (gsSqQ B (c - 1) (by omega))⁻¹) * uN B t j ^ 2 := by
        rw [Finset.sum_Ico_succ_top haj, add_comm]
    _ ≤ ((50 : ℚ) / 37) ^ (c - 1 - j) +
          (1 / 4 : ℚ) * ∑ t ∈ Finset.Ico a j, ((50 : ℚ) / 37) ^ (c - 1 - t) := by
        have hdiag : uN B j j = 1 := by simp [uN]
        rw [hdiag, one_pow, mul_one]
        refine add_le_add (hratio j haj le_rfl) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        have hta := (Finset.mem_Ico.mp ht).1
        have htj := (Finset.mem_Ico.mp ht).2
        have h1 := hratio t hta htj.le
        have h2 := hmu_sq t hta htj
        have hnn : 0 ≤ gsSqN B t * (gsSqQ B (c - 1) (by omega))⁻¹ :=
          mul_nonneg (gsSqN_pos B hdet (by omega)).le (inv_nonneg.mpr hgc_pos.le)
        calc (gsSqN B t * (gsSqQ B (c - 1) (by omega))⁻¹) * uN B t j ^ 2
            ≤ ((50 : ℚ) / 37) ^ (c - 1 - t) * (1 / 4 : ℚ) :=
              mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          _ = (1 / 4 : ℚ) * ((50 : ℚ) / 37) ^ (c - 1 - t) := mul_comm _ _

/-- Concrete corollary: on a `99/100`-LLL reduced window of size `c - a = 10`, `|y j| ≤ 3`. -/
theorem dual_coeff_le_3 {k a c j : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (haj : a ≤ j) (hjc : j < c) (hc : c ≤ k)
    (hwin : c - a ≤ 10)
    (hred : ∀ r b, a + 1 ≤ r → r < c → a ≤ b → b < r →
      2 * |minorB (gramMat B) b r b| ≤ bD (gramMat B) (b + 1))
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : ℤ) * bD (gramMat B) r ^ 2 - (100 : ℤ) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : ℤ) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    (y : ℕ → ℤ)
    (hnorm : dualSqNormQ B a c y ≤ (gsSqQ B (c - 1) (by omega))⁻¹) :
    |y j| ≤ 3 := by
  have hb := dual_coeff_bound B hdet haj hjc hc hred hlov y hnorm
  have hsum_le :
      ((50 : ℚ) / 37) ^ (c - 1 - j) +
        (1 / 4 : ℚ) * ∑ t ∈ Finset.Ico a j, ((50 : ℚ) / 37) ^ (c - 1 - t) ≤
      ((50 : ℚ) / 37) ^ (c - 1 - a) := by
    rw [Finset.sum_Ico_eq_sum_range _ a j]
    have hcongr : ∑ t ∈ Finset.range (j - a), ((50 : ℚ) / 37) ^ (c - 1 - (a + t)) =
        ∑ t ∈ Finset.range (j - a), ((50 : ℚ) / 37) ^ ((c - 1 - a) - t) :=
      Finset.sum_congr rfl fun t _ => by congr 1; omega
    rw [hcongr, show c - 1 - j = (c - 1 - a) - (j - a) by omega]
    exact dual_geom_le_pow (c - 1 - a) (j - a) (by omega)
  have hlt : ((y j : ℚ)) ^ 2 < ((4 : ℕ) : ℚ) ^ 2 := by
    have h1 : ((50 : ℚ) / 37) ^ (c - 1 - a) ≤ ((50 : ℚ) / 37) ^ 9 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((50 : ℚ) / 37) ^ 9 < ((4 : ℕ) : ℚ) ^ 2 := by norm_num
    exact (hb.trans hsum_le).trans_lt (h1.trans_lt h2)
  exact abs_int_le_of_sq_lt hlt

/-- Concrete corollary: on a `99/100`-LLL reduced window of size `c - a ≤ 16`, `|y j| ≤ 9`. -/
theorem dual_coeff_le_9 {k a c j : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (haj : a ≤ j) (hjc : j < c) (hc : c ≤ k)
    (hwin : c - a ≤ 16)
    (hred : ∀ r b, a + 1 ≤ r → r < c → a ≤ b → b < r →
      2 * |minorB (gramMat B) b r b| ≤ bD (gramMat B) (b + 1))
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : ℤ) * bD (gramMat B) r ^ 2 - (100 : ℤ) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : ℤ) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    (y : ℕ → ℤ)
    (hnorm : dualSqNormQ B a c y ≤ (gsSqQ B (c - 1) (by omega))⁻¹) :
    |y j| ≤ 9 := by
  have hb := dual_coeff_bound B hdet haj hjc hc hred hlov y hnorm
  have hsum_le :
      ((50 : ℚ) / 37) ^ (c - 1 - j) +
        (1 / 4 : ℚ) * ∑ t ∈ Finset.Ico a j, ((50 : ℚ) / 37) ^ (c - 1 - t) ≤
      ((50 : ℚ) / 37) ^ (c - 1 - a) := by
    rw [Finset.sum_Ico_eq_sum_range _ a j]
    have hcongr : ∑ t ∈ Finset.range (j - a), ((50 : ℚ) / 37) ^ (c - 1 - (a + t)) =
        ∑ t ∈ Finset.range (j - a), ((50 : ℚ) / 37) ^ ((c - 1 - a) - t) :=
      Finset.sum_congr rfl fun t _ => by congr 1; omega
    rw [hcongr, show c - 1 - j = (c - 1 - a) - (j - a) by omega]
    exact dual_geom_le_pow (c - 1 - a) (j - a) (by omega)
  have hlt : ((y j : ℚ)) ^ 2 < ((10 : ℕ) : ℚ) ^ 2 := by
    have h1 : ((50 : ℚ) / 37) ^ (c - 1 - a) ≤ ((50 : ℚ) / 37) ^ 15 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((50 : ℚ) / 37) ^ 15 < ((10 : ℕ) : ℚ) ^ 2 := by norm_num
    exact (hb.trans hsum_le).trans_lt (h1.trans_lt h2)
  exact abs_int_le_of_sq_lt hlt

/-! ## 2. Primal Coefficient Bounds (`|x j| ≤ 3275`, `∑ |x t| ≤ 9821` for `d ≤ 16`) -/

/-- Geometric sum bound for primal coefficients on a window of size `c - a ≤ 16`. -/
theorem primal_coeff_sum_bound {k a c : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (hac : a < c) (hc : c ≤ k) (hwin : c - a ≤ 16)
    (hred : ∀ r b, a + 1 ≤ r → r < c → a ≤ b → b < r →
      2 * |minorB (gramMat B) b r b| ≤ bD (gramMat B) (b + 1))
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : ℤ) * bD (gramMat B) r ^ 2 - (100 : ℤ) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : ℤ) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    (x : ℕ → ℤ)
    (hnorm : primalBlockTail B c x a ≤ gsSqQ B a (by omega)) :
    (∀ j, a ≤ j → j < c →
      ((|x j| : ℤ) : ℝ) ≤
        rAlpha ^ (j - a) + (1 / 2 : ℝ) * ∑ u ∈ Finset.Ico (j + 1) c, ((|x u| : ℤ) : ℝ)) ∧
    (∀ j, a ≤ j → j ≤ c →
      ∑ t ∈ Finset.Ico j c, ((|x t| : ℤ) : ℝ) ≤
        ∑ u ∈ Finset.Ico j c, ((3 / 2 : ℝ) ^ (u - j) * rAlpha ^ (u - a))) := by
  have hred_step : ∀ r, a + 1 ≤ r → r < c →
      2 * |minorB (gramMat B) (r - 1) r (r - 1)| ≤ bD (gramMat B) r := by
    intro r hr1 hr2
    have h := hred r (r - 1) hr1 hr2 (by omega) (by omega)
    rwa [show r - 1 + 1 = r by omega] at h
  have hstep : ∀ j, a ≤ j → j < c →
      ((|x j| : ℤ) : ℝ) ≤
        rAlpha ^ (j - a) + (1 / 2 : ℝ) * ∑ u ∈ Finset.Ico (j + 1) c, ((|x u| : ℤ) : ℝ) := by
    intro j haj hjc
    have hjk : j < k := by omega
    -- Isolate the `j`-th term from `primalBlockTail B c x a`
    let wj : ℚ := (x j : ℚ) + ∑ u ∈ Finset.Ico (j + 1) c,
      if hu : u < k then (x u : ℚ) * gsMuQ B u j hu hjk else 0
    have hterm_le : gsSqQ B j hjk * wj ^ 2 ≤ gsSqQ B a (by omega) := by
      have hsingle : gsSqQ B j hjk * wj ^ 2 ≤ primalBlockTail B c x a := by
        unfold primalBlockTail
        have hmem : j ∈ Finset.Ico a c := Finset.mem_Ico.mpr ⟨haj, hjc⟩
        have hnn : ∀ s ∈ Finset.Ico a c, 0 ≤
            (if hs : s < k then
              gsSqQ B s hs *
                ((x s : ℚ) + ∑ u ∈ Finset.Ico (s + 1) c,
                  if hu : u < k then (x u : ℚ) * gsMuQ B u s hu hs else 0) ^ 2
            else 0) := by
          intro s _
          split_ifs with hs
          · exact mul_nonneg (bStar_props B hdet s hs).2.1.le (sq_nonneg _)
          · exact le_rfl
        have hs := Finset.single_le_sum hnn hmem
        simpa only [dif_pos hjk] using hs
      exact hsingle.trans hnorm
    have hchain : gsSqQ B a (by omega) ≤ ((50 : ℚ) / 37) ^ (j - a) * gsSqQ B j hjk :=
      gsSqQ_ratio_99_window B hdet haj hjk
        (fun r hr1 hr2 => hred_step r (by omega) (by omega))
        (fun r hr1 hr2 => hlov r (by omega) (by omega))
    have hgj_pos : 0 < gsSqQ B j hjk := (bStar_props B hdet j hjk).2.1
    have hwj_sq : wj ^ 2 ≤ ((50 : ℚ) / 37) ^ (j - a) := by
      have h1 : gsSqQ B j hjk * wj ^ 2 ≤ ((50 : ℚ) / 37) ^ (j - a) * gsSqQ B j hjk :=
        hterm_le.trans hchain
      nlinarith
    have hwj_abs : |(wj : ℝ)| ≤ rAlpha ^ (j - a) := by
      have hR : (wj : ℝ) ^ 2 ≤ ((50 : ℝ) / 37) ^ (j - a) := by
        have := Rat.cast_le (K := ℝ).mpr hwj_sq
        push_cast at this
        exact this
      calc |(wj : ℝ)| = Real.sqrt ((wj : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (((50 : ℝ) / 37) ^ (j - a)) := Real.sqrt_le_sqrt hR
        _ ≤ rAlpha ^ (j - a) := sqrt_50_37_pow_le (j - a)
    -- `|μ_{u, j}| ≤ 1/2` for `u ∈ (j, c)`
    have hmu_le : ∀ u, j < u → ∀ (huc : u < c), |gsMuQ B u j (by omega) hjk| ≤ 1 / 2 := by
      intro u hju huc
      have hbd_pos : (0 : ℚ) < bD (gramMat B) (j + 1) := by
        exact_mod_cast bD_gram_pos B hdet (by omega)
      have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet hjk (by omega : u < k) hju.le
      have hred_u : (2 : ℚ) * |(minorB (gramMat B) j u j : ℚ)| ≤ (bD (gramMat B) (j + 1) : ℚ) := by
        exact_mod_cast hred u j (by omega) huc haj hju
      rw [hm_eq, abs_mul, abs_of_pos hbd_pos] at hred_u
      nlinarith
    -- Triangle inequality: `|x j| ≤ |wj| + (1/2) * ∑_{u ∈ (j, c)} |x u|`
    have hx_decomp : (x j : ℝ) = (wj : ℝ) -
        ∑ u ∈ Finset.Ico (j + 1) c,
          if hu : u < k then (x u : ℝ) * (gsMuQ B u j hu hjk : ℝ) else 0 := by
      dsimp only [wj]
      push_cast
      have hcongr : ∑ u ∈ Finset.Ico (j + 1) c,
            (((if hu : u < k then (x u : ℚ) * gsMuQ B u j hu hjk else 0) : ℚ) : ℝ) =
          ∑ u ∈ Finset.Ico (j + 1) c,
            (if hu : u < k then (x u : ℝ) * (gsMuQ B u j hu hjk : ℝ) else 0) :=
        Finset.sum_congr rfl fun u _ => by split_ifs <;> push_cast <;> rfl
      rw [hcongr]
      ring
    have htail_abs :
        |∑ u ∈ Finset.Ico (j + 1) c,
          if hu : u < k then (x u : ℝ) * (gsMuQ B u j hu hjk : ℝ) else 0| ≤
        (1 / 2 : ℝ) * ∑ u ∈ Finset.Ico (j + 1) c, ((|x u| : ℤ) : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu1 := (Finset.mem_Ico.mp hu).1
      have hu2 := (Finset.mem_Ico.mp hu).2
      have huk : u < k := by omega
      rw [dif_pos huk, abs_mul]
      have hm : |(gsMuQ B u j huk hjk : ℝ)| ≤ 1 / 2 := by
        have := Rat.cast_le (K := ℝ).mpr (hmu_le u (by omega) hu2)
        push_cast at this
        exact this
      have hx_eq : |(x u : ℝ)| = ((|x u| : ℤ) : ℝ) := by push_cast; rfl
      rw [hx_eq]
      calc ((|x u| : ℤ) : ℝ) * |(gsMuQ B u j huk hjk : ℝ)|
          ≤ ((|x u| : ℤ) : ℝ) * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hm (by exact_mod_cast abs_nonneg (x u))
        _ = (1 / 2 : ℝ) * ((|x u| : ℤ) : ℝ) := mul_comm _ _
    have hx_abs : ((|x j| : ℤ) : ℝ) = |(x j : ℝ)| := by push_cast; rfl
    rw [hx_abs, hx_decomp]
    calc |(wj : ℝ) - ∑ u ∈ Finset.Ico (j + 1) c,
            if hu : u < k then (x u : ℝ) * (gsMuQ B u j hu hjk : ℝ) else 0|
        ≤ |(wj : ℝ)| + |∑ u ∈ Finset.Ico (j + 1) c,
            if hu : u < k then (x u : ℝ) * (gsMuQ B u j hu hjk : ℝ) else 0| :=
          abs_sub _ _
      _ ≤ rAlpha ^ (j - a) + (1 / 2 : ℝ) * ∑ u ∈ Finset.Ico (j + 1) c, ((|x u| : ℤ) : ℝ) :=
          add_le_add hwj_abs htail_abs
  refine ⟨hstep, ?_⟩
  -- Backward induction on `c - j`: `∑_{t ∈ [j, c)} |x t| ≤ ∑_{u ∈ [j, c)} (3/2)^(u-j) * rAlpha^(u-a)`
  have htail_ind : ∀ d j : ℕ, d = c - j → a ≤ j → j ≤ c →
      ∑ t ∈ Finset.Ico j c, ((|x t| : ℤ) : ℝ) ≤
        ∑ u ∈ Finset.Ico j c, (3 / 2 : ℝ) ^ (u - j) * rAlpha ^ (u - a) := by
    intro d
    induction d with
    | zero =>
      intro j hd _ hjc
      have hj : j = c := by omega
      subst hj
      simp
    | succ d ih =>
      intro j hd haj hjc
      have hlt : j < c := by omega
      have hnext := ih (j + 1) (by omega) (by omega) (by omega)
      have hxj := hstep j haj hlt
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      calc ((|x j| : ℤ) : ℝ) + ∑ t ∈ Finset.Ico (j + 1) c, ((|x t| : ℤ) : ℝ)
          ≤ rAlpha ^ (j - a) + (3 / 2 : ℝ) * ∑ t ∈ Finset.Ico (j + 1) c, ((|x t| : ℤ) : ℝ) := by
            linarith
        _ ≤ rAlpha ^ (j - a) +
              (3 / 2 : ℝ) * ∑ u ∈ Finset.Ico (j + 1) c,
                (3 / 2 : ℝ) ^ (u - (j + 1)) * rAlpha ^ (u - a) := by
            linarith
        _ = (3 / 2 : ℝ) ^ (j - j) * rAlpha ^ (j - a) +
              ∑ u ∈ Finset.Ico (j + 1) c, (3 / 2 : ℝ) ^ (u - j) * rAlpha ^ (u - a) := by
            rw [Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun u hu => ?_
            have huj : j + 1 ≤ u := (Finset.mem_Ico.mp hu).1
            rw [show u - j = (u - (j + 1)) + 1 by omega, pow_succ]
            ring
        _ = ∑ u ∈ Finset.Ico j c, (3 / 2 : ℝ) ^ (u - j) * rAlpha ^ (u - a) :=
            (Finset.sum_eq_sum_Ico_succ_bot hlt _).symm
  exact fun j haj hjc => htail_ind (c - j) j rfl haj hjc

/-- Concrete corollary: `∑_{t ∈ [a, c)} |x t| ≤ 9821` and `∀ j ∈ [a, c), |x j| ≤ 3275`. -/
theorem primal_coeff_le_3275_and_sum_le_9821 {k a c : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (hac : a < c) (hc : c ≤ k) (hwin : c - a ≤ 16)
    (hred : ∀ r b, a + 1 ≤ r → r < c → a ≤ b → b < r →
      2 * |minorB (gramMat B) b r b| ≤ bD (gramMat B) (b + 1))
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : ℤ) * bD (gramMat B) r ^ 2 - (100 : ℤ) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : ℤ) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    (x : ℕ → ℤ)
    (hnorm : primalBlockTail B c x a ≤ gsSqQ B a (by omega)) :
    (∀ j, a ≤ j → j < c → |x j| ≤ 3275) ∧
    (∑ t ∈ Finset.Ico a c, |x t| ≤ 9821) := by
  obtain ⟨hstep, htail_all⟩ := primal_coeff_sum_bound B hdet hac hc hwin hred hlov x hnorm
  have hsum := htail_all a le_rfl hac.le
  have hgeom_sum : ∑ u ∈ Finset.Ico a c, ((3 / 2 : ℝ) ^ (u - a) * rAlpha ^ (u - a)) ≤ 9821 := by
    rw [Finset.sum_Ico_eq_sum_range _ a c]
    have hcongr : ∑ u ∈ Finset.range (c - a),
        (3 / 2 : ℝ) ^ (a + u - a) * rAlpha ^ (a + u - a) =
        ∑ u ∈ Finset.range (c - a), ((3 / 2 : ℝ) * rAlpha) ^ u :=
      Finset.sum_congr rfl fun u _ => by
        rw [Nat.add_sub_cancel_left, mul_pow]
    rw [hcongr]
    have hle : ∑ u ∈ Finset.range (c - a), ((3 / 2 : ℝ) * rAlpha) ^ u ≤
        ∑ u ∈ Finset.range 16, ((3 / 2 : ℝ) * rAlpha) ^ u := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono hwin
      · intro u _ _; exact pow_nonneg (mul_nonneg (by norm_num) rAlpha_pos.le) u
    have hnum : ∑ u ∈ Finset.range 16, ((3 / 2 : ℝ) * rAlpha) ^ u ≤ 9821 := by
      norm_num [rAlpha, Finset.sum_range_succ]
    exact hle.trans hnum
  have hsum_R : ((∑ t ∈ Finset.Ico a c, |x t| : ℤ) : ℝ) ≤ (9821 : ℝ) := by
    have h := hsum.trans hgeom_sum
    simpa only [Int.cast_sum] using h
  refine ⟨?_, by exact_mod_cast hsum_R⟩
  intro j haj hjc
  have htail_scale : ∀ (j : ℕ), a ≤ j → j ≤ c →
      (3 / 2 : ℝ) ^ (j - a) * ∑ t ∈ Finset.Ico j c, ((|x t| : ℤ) : ℝ) ≤ 9821 := by
    intro j haj' hjc'
    have h1 := htail_all j haj' hjc'
    have hm : (3 / 2 : ℝ) ^ (j - a) *
        ∑ u ∈ Finset.Ico j c, (3 / 2 : ℝ) ^ (u - j) * rAlpha ^ (u - a) =
        ∑ u ∈ Finset.Ico j c, (3 / 2 : ℝ) ^ (u - a) * rAlpha ^ (u - a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huj : j ≤ u := (Finset.mem_Ico.mp hu).1
      rw [← mul_assoc, ← pow_add, show j - a + (u - j) = u - a by omega]
    have hsub : ∑ u ∈ Finset.Ico j c, (3 / 2 : ℝ) ^ (u - a) * rAlpha ^ (u - a) ≤
        ∑ u ∈ Finset.Ico a c, (3 / 2 : ℝ) ^ (u - a) * rAlpha ^ (u - a) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
      · intro u _ _; exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg rAlpha_pos.le _)
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (j - a))
    rw [hm] at hmul
    exact hmul.trans (hsub.trans hgeom_sum)
  have hxj_R : ((|x j| : ℤ) : ℝ) ≤ 3275 := by
    have hbd := hstep j haj hjc
    have hsplit : ∑ t ∈ Finset.Ico j c, ((|x t| : ℤ) : ℝ) =
        ((|x j| : ℤ) : ℝ) + ∑ t ∈ Finset.Ico (j + 1) c, ((|x t| : ℤ) : ℝ) :=
      Finset.sum_eq_sum_Ico_succ_bot hjc _
    have hSj := htail_scale j haj hjc.le
    by_cases h0 : j = a
    · subst h0
      simp only [Nat.sub_self, pow_zero, one_mul] at hbd hSj
      linarith
    · by_cases h1 : j = a + 1
      · have hsub1 : j - a = 1 := by omega
        rw [hsub1, pow_one] at hbd hSj
        have hr1 : rAlpha ≤ 2 := by norm_num [rAlpha]
        linarith
      · have hge2 : 2 ≤ j - a := by omega
        have hpow_ge : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ (j - a) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hge2
          norm_num at this
          exact this
        have hnn : 0 ≤ ∑ t ∈ Finset.Ico j c, ((|x t| : ℤ) : ℝ) :=
          Finset.sum_nonneg fun t _ => by exact_mod_cast abs_nonneg (x t)
        have hr_le : rAlpha ^ (j - a) ≤ (10 : ℝ) := by
          have hpow : rAlpha ^ (j - a) ≤ rAlpha ^ 15 :=
            pow_le_pow_right₀ (by norm_num [rAlpha] : (1 : ℝ) ≤ rAlpha) (by omega)
          have h15 : rAlpha ^ 15 ≤ (10 : ℝ) := by norm_num [rAlpha]
          exact hpow.trans h15
        nlinarith
  exact_mod_cast hxj_R

/-! ## 3. Primal SVP Next-Level Lovász Bound -/

/-- If `b'_a` minimizes `‖π_a(v)‖²` over nonzero lattice vectors in `L_{[a, c)}`, then for any
`w ∈ L_{[a, c)}` not parallel to `b'_a` mod `span(b_0..b_{a-1})`, writing
`‖π_a(w - q * b'_a)‖² = (μ - q)^2 * ‖b'_a*‖² + ‖π_{a+1}(w)‖²` with `|μ - q| ≤ 1/2` gives
`‖π_{a+1}(w)‖² ≥ (3/4) * ‖b'_a*‖²`. -/
theorem primal_svp_lovasz_next {ba_sq w_perp_sq μ : ℚ} {q : ℤ}
    (hq : |μ - (q : ℚ)| ≤ 1 / 2)
    (hmin : ba_sq ≤ (μ - (q : ℚ)) ^ 2 * ba_sq + w_perp_sq)
    (hba_nn : 0 ≤ ba_sq) :
    (3 / 4 : ℚ) * ba_sq ≤ w_perp_sq := by
  have hsq : (μ - (q : ℚ)) ^ 2 ≤ 1 / 4 := by
    have h1 := sq_abs (μ - (q : ℚ))
    nlinarith [abs_nonneg (μ - (q : ℚ))]
  nlinarith

/-! ## 4. Gram-Schmidt & Bareiss Determinant Bounds for Euclid Insertion -/

/-- From `∀ j < k, gsSqQ B j ≤ M` (`0 ≤ M`), every leading principal minor satisfies
`bD (gramMat B) t ≤ M^t`. -/
theorem bD_le_pow_of_gsSq_le {k t : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (ht : t ≤ k) {M : ℚ} (hM : 0 ≤ M)
    (hgs : ∀ j (hj : j < k), gsSqQ B j hj ≤ M) :
    (bD (gramMat B) t : ℚ) ≤ M ^ t := by
  rw [bD_eq_prod_gsSqQ B hdet ht]
  calc ∏ l : Fin t, gsSqQ B l.val (by omega)
      ≤ ∏ _l : Fin t, M := by
        refine prod_le_prod_q Finset.univ _ _ ?_ fun l _ => hgs l.val (by omega)
        intro l _
        exact (bStar_props B hdet l.val (by omega)).2.1.le
    _ = M ^ t := by simp

/-- Primal Euclid insertion bound on `gsSqQ` and `bD`: if every `gsSqQ B' t ≤ M`, then
`bD (gramMat B') t ≤ M^t`. -/
theorem primal_euclid_gsSq_bound {k t : ℕ} (B' : Fin k → Fin k → ℤ)
    (hdet' : (Matrix.of B').det ≠ 0) (ht : t ≤ k) {M : ℚ} (hM : 0 ≤ M)
    (hgs : ∀ j (hj : j < k), gsSqQ B' j hj ≤ M) :
    (bD (gramMat B') t : ℚ) ≤ M ^ t :=
  bD_le_pow_of_gsSq_le B' hdet' ht hM hgs

/-- Dual Euclid insertion bound on a `99/100`-LLL reduced window `[a, c)` (`2 ≤ c - a`):
scaling the max GS norm by `(50/37)^(c - a - 2)` preserves the `bD` upper bound. -/
theorem dual_euclid_gsSq_bound {k a c t : ℕ} (B' : Fin k → Fin k → ℤ)
    (hdet' : (Matrix.of B').det ≠ 0) (_hac : 2 ≤ c - a) (ht : t ≤ k) {M : ℚ} (hM : 0 ≤ M)
    (hgs : ∀ j (hj : j < k), gsSqQ B' j hj ≤ ((50 : ℚ) / 37) ^ (c - a - 2) * M) :
    (bD (gramMat B') t : ℚ) ≤ (((50 : ℚ) / 37) ^ (c - a - 2) * M) ^ t :=
  bD_le_pow_of_gsSq_le B' hdet' ht (mul_nonneg (by positivity) hM) hgs

end HermiteSVP.EuclidBounds
