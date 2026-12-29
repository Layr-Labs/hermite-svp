import Submission.Tower.Klein1DTickProof
import Submission.Math.KleinND
import Submission.Math.TowerDistortion
import Submission.Math.Level1AS18
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Combiner Steps, Adaptive Martingales & Finite-Fuel 1D Primitives (`TowerMartingales`)

Provides the self-contained probabilistic combiner, non-stationary adaptive supermartingale,
`pmfExp`/`topLintegral`, and 1D finite-fuel Klein primitives shared by `KleinNDFullPMF` and
`TowerTrialProb`:
1. **Two-Distribution Combiner & Two-Stream FIFO Steps (`fixedCoset_K_step_two`,
   `twoStreamFifo_K_step_two`).**
2. **Adaptive Non-Stationary FIFO Supermartingales (`adaptive_fifo_warmup_step`,
   `adaptive_fifo_sd_step`).**
3. **Exact Adversarial Level-1 Recurrence & Universal All-`q ∈ [0, 1]` Bound (`binAS18Adv`,
   `binAS18Adv_eq_binAS18Rec`, `binAS18_le_exp`, `binAS18Adv_le_exp`, `one_sub_sum_le_prod_one_sub`).**
4. **`pmfExp` / `topLintegral` Calculus & 1D Finite-Fuel Klein Bounds (`klein1DBernE_expect_le`,
   `klein1DVN_expect_le`, `actualExpAcc_mul_bounds`, `kleinND_abs_z_lt_two_pow_56_of_negM`,
   `klein1DModel_none_q_lt5`).**

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal
open MeasureTheory OracleComp SampleableType
open Submission.Klein Submission.Math.ChebyshevCap Submission.Math.Klein1D
open Submission.Math.KleinND Submission.Math.GaussianPoisson Submission.Math.TowerDistortion
open Submission.Math.Level1AS18

-- =====================================================================
-- Section 1: Two-Distribution Combiner & Two-Stream FIFO Steps
-- =====================================================================

/-- Two-distribution generalization of `TowerDistortion.fixedCoset_K_step` (`4 ≤ l ≤ L_f`). -/
theorem fixedCoset_K_step_two {d : Nat} {M_prev C_c : Type*}
    (embM : M_prev → (Fin d → ℝ)) (embC : C_c → (Fin d → ℝ))
    (pairPartner : M_prev → C_c → C_c)
    (hpair : ∀ z w, embC w + embC (pairPartner z w) = (2 : ℝ) • embM z)
    {s Z_c Z_prev V_fc ε_fc K_m : ℝ} {p1 p2 : C_c → ℝ}
    (hs : 0 < s) (hZc : 0 < Z_c) (hZprev : 0 < Z_prev) (hV : 0 < V_fc)
    (hε0 : 0 ≤ ε_fc) (hε1 : ε_fc < 1)
    (hK1 : DensityRatioBound p1 (fun w => gaussianRho (Real.sqrt 2 * s) (embC w) / Z_c) K_m)
    (hK2 : DensityRatioBound p2 (fun w => gaussianRho (Real.sqrt 2 * s) (embC w) / Z_c) K_m)
    (hsmooth : ∀ z : M_prev,
      V_fc * (1 - ε_fc) ≤ (∑' w : C_c, gaussianRho s (embC w - embM z)) ∧
      (∑' w : C_c, gaussianRho s (embC w - embM z)) ≤ V_fc * (1 + ε_fc))
    (hsum_p : ∀ z : M_prev, Summable (fun w : C_c => p1 w * p2 (pairPartner z w)))
    (hsum_q : ∀ z : M_prev, Summable (fun w : C_c => gaussianRho s (embC w - embM z))) :
    DensityRatioBound
      (fun z : M_prev => ∑' w : C_c, p1 w * p2 (pairPartner z w))
      (fun z : M_prev => gaussianRho s (embM z) / Z_prev)
      (K_m ^ 2 * ((1 + ε_fc) / (1 - ε_fc))) := by
  obtain ⟨a1, b1, ha1, hab1, hKb1, hpt1⟩ := hK1
  obtain ⟨a2, b2, ha2, hab2, hKb2, hpt2⟩ := hK2
  have h1m : 0 < 1 - ε_fc := by linarith only [hε1]
  have h1p : 0 < 1 + ε_fc := by linarith only [hε0]
  have hKm_pos : 0 < K_m := by
    have h1 : a1 ≤ K_m * a1 := hab1.trans hKb1
    nlinarith only [ha1, h1]
  let A_c : ℝ := (V_fc * Z_prev) / Z_c ^ 2
  have hAc_pos : 0 < A_c := by positivity
  refine ⟨a1 * a2 * A_c * (1 - ε_fc), b1 * b2 * A_c * (1 + ε_fc), by positivity, ?_, ?_, ?_⟩
  · have hprod : a1 * a2 ≤ b1 * b2 := mul_le_mul hab1 hab2 ha2.le (ha1.le.trans hab1)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hAc_pos.le) h1m.le).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hε0]) (mul_nonneg (mul_nonneg (ha1.le.trans hab1) (ha2.le.trans hab2)) hAc_pos.le))
  · have hb : b1 * b2 ≤ K_m ^ 2 * (a1 * a2) := by
      have h := mul_le_mul hKb1 hKb2 (ha2.le.trans hab2) (mul_nonneg hKm_pos.le ha1.le)
      linarith only [h]
    calc b1 * b2 * A_c * (1 + ε_fc)
        ≤ (K_m ^ 2 * (a1 * a2)) * A_c * (1 + ε_fc) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hAc_pos.le) h1p.le
      _ = (K_m ^ 2 * ((1 + ε_fc) / (1 - ε_fc))) * (a1 * a2 * A_c * (1 - ε_fc)) := by field_simp [h1m.ne']
  · intro z
    let q_c := fun w : C_c => gaussianRho (Real.sqrt 2 * s) (embC w) / Z_c
    have hq_nn : ∀ w, 0 ≤ q_c w := fun w => div_nonneg (gaussianRho_pos _ _).le hZc.le
    have hp1_nn : ∀ w, 0 ≤ p1 w := fun w => (mul_nonneg ha1.le (hq_nn w)).trans (hpt1 w).1
    have hp2_nn : ∀ w, 0 ≤ p2 w := fun w => (mul_nonneg ha2.le (hq_nn w)).trans (hpt2 w).1
    have hpar_term : ∀ w : C_c, q_c w * q_c (pairPartner z w) =
        (gaussianRho s (embM z) / Z_c ^ 2) * gaussianRho s (embC w - embM z) := fun w => by
      dsimp only [q_c]; have hpar := gaussianRho_parallelogram hs (embC w) (embC (pairPartner z w)) (embM z) (hpair z w)
      rw [div_mul_div_comm, ← sq, hpar]; ring
    have hsum_qq : Summable (fun w : C_c => q_c w * q_c (pairPartner z w)) := by
      simp_rw [hpar_term]; exact (hsum_q z).mul_left _
    have hideal : (∑' w : C_c, q_c w * q_c (pairPartner z w)) =
        (gaussianRho s (embM z) / Z_c ^ 2) * (∑' w : C_c, gaussianRho s (embC w - embM z)) := by
      simp_rw [hpar_term]; exact tsum_mul_left
    have hlo_p : (a1 * a2) * (∑' w : C_c, q_c w * q_c (pairPartner z w)) ≤ ∑' w : C_c, p1 w * p2 (pairPartner z w) := by
      rw [← tsum_mul_left]
      exact (hsum_qq.mul_left _).tsum_le_tsum (fun w => by
        have h := mul_le_mul (hpt1 w).1 (hpt2 (pairPartner z w)).1 (mul_nonneg ha2.le (hq_nn _)) (hp1_nn w); linarith only [h]) (hsum_p z)
    have hhi_p : (∑' w : C_c, p1 w * p2 (pairPartner z w)) ≤ (b1 * b2) * (∑' w : C_c, q_c w * q_c (pairPartner z w)) := by
      rw [← tsum_mul_left]
      exact (hsum_p z).tsum_le_tsum (fun w => by
        have h := mul_le_mul (hpt1 w).2 (hpt2 (pairPartner z w)).2 (hp2_nn _) (mul_nonneg (ha1.le.trans hab1) (hq_nn w)); linarith only [h]) (hsum_qq.mul_left _)
    have hfac_nn : 0 ≤ gaussianRho s (embM z) / Z_c ^ 2 := div_nonneg (gaussianRho_pos _ _).le (sq_nonneg _)
    constructor
    · calc a1 * a2 * A_c * (1 - ε_fc) * (gaussianRho s (embM z) / Z_prev)
          = (a1 * a2) * ((gaussianRho s (embM z) / Z_c ^ 2) * (V_fc * (1 - ε_fc))) := by dsimp only [A_c]; field_simp [hZprev.ne', hZc.ne']
        _ ≤ (a1 * a2) * ((gaussianRho s (embM z) / Z_c ^ 2) * (∑' w : C_c, gaussianRho s (embC w - embM z))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsmooth z).1 hfac_nn) (by positivity)
        _ = (a1 * a2) * (∑' w : C_c, q_c w * q_c (pairPartner z w)) := by rw [hideal]
        _ ≤ _ := hlo_p
    · calc _ ≤ (b1 * b2) * (∑' w : C_c, q_c w * q_c (pairPartner z w)) := hhi_p
        _ = (b1 * b2) * ((gaussianRho s (embM z) / Z_c ^ 2) * (∑' w : C_c, gaussianRho s (embC w - embM z))) := by rw [hideal]
        _ ≤ (b1 * b2) * ((gaussianRho s (embM z) / Z_c ^ 2) * (V_fc * (1 + ε_fc))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsmooth z).2 hfac_nn) (mul_nonneg (ha1.le.trans hab1) (ha2.le.trans hab2))
        _ = b1 * b2 * A_c * (1 + ε_fc) * (gaussianRho s (embM z) / Z_prev) := by dsimp only [A_c]; field_simp [hZprev.ne', hZc.ne']

/-- Two-distribution Two-Stream FIFO step (`l ∈ {2, 3}`): proves BOTH the exact ideal-FIFO sandwich
`(c_lo / K_s) * q_fifo(z) ≤ p_out(z) ≤ (c_hi * K_s) * q_fifo(z)` (for tight non-stationary ratios!)
AND `DensityRatioBound p_out q_prev (K_d * K_s^2 * ((1+en)/(1-en)) * ((1+ed)/(1-ed)))`! -/
theorem twoStreamFifo_K_step_two {d : Nat} {ι M_prev U : Type*} [Fintype ι]
    (embM : M_prev → (Fin d → ℝ)) (embC : ι → U → (Fin d → ℝ))
    (pairPartner : ι → M_prev → U → U)
    (hpair : ∀ c z u, embC c u + embC c (pairPartner c z u) = (2 : ℝ) • embM z)
    {s Z_m Z_prev V_den V_num ε_den ε_num K_d K_s : ℝ}
    {p_dem p_sup : ι → U → ℝ}
    (hs : 0 < s) (hZm : 0 < Z_m) (hZprev : 0 < Z_prev) (hVden : 0 < V_den) (hVnum : 0 < V_num)
    (hεd0 : 0 ≤ ε_den) (hεd1 : ε_den < 1) (hεn0 : 0 ≤ ε_num) (hεn1 : ε_num < 1)
    (hK_d : DensityRatioBound (fun x : ι × U => p_dem x.1 x.2)
      (fun x : ι × U => gaussianRho (Real.sqrt 2 * s) (embC x.1 x.2) / Z_m) K_d)
    (hK_s : ∀ c : ι,
      let R_c := ∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)
      ∀ u : U, (1 / K_s) * (gaussianRho (Real.sqrt 2 * s) (embC c u) / R_c) ≤ p_sup c u ∧
        p_sup c u ≤ K_s * (gaussianRho (Real.sqrt 2 * s) (embC c u) / R_c))
    (hKs_ge1 : 1 ≤ K_s)
    (hsum_pair : ∀ c z, Summable (fun u : U => p_dem c u * p_sup c (pairPartner c z u)))
    (hsum_num : ∀ c z, Summable (fun u : U => gaussianRho s (embC c u - embM z)))
    (hsmooth_den : ∀ c : ι,
      V_den * (1 - ε_den) ≤ (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) ∧
      (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) ≤ V_den * (1 + ε_den))
    (hsmooth_num : ∀ z : M_prev,
      V_num * (1 - ε_num) ≤ (∑ c : ι, ∑' u : U, gaussianRho s (embC c u - embM z)) ∧
      (∑ c : ι, ∑' u : U, gaussianRho s (embC c u - embM z)) ≤ V_num * (1 + ε_num)) :
    let p_out := fun z : M_prev => ∑ c : ι, ∑' u : U, p_dem c u * p_sup c (pairPartner c z u)
    let q_fifo := fun z : M_prev => (gaussianRho s (embM z) / Z_m) *
      ∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) / (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u))
    (∀ z, ((1 - ε_num) / (1 + ε_den)) * ((V_num * Z_prev) / (V_den * Z_m)) * (gaussianRho s (embM z) / Z_prev) ≤ q_fifo z ∧
          q_fifo z ≤ ((1 + ε_num) / (1 - ε_den)) * ((V_num * Z_prev) / (V_den * Z_m)) * (gaussianRho s (embM z) / Z_prev)) ∧
    DensityRatioBound p_out (fun z : M_prev => gaussianRho s (embM z) / Z_prev)
      (K_d * K_s ^ 2 * ((1 + ε_num) / (1 - ε_num)) * ((1 + ε_den) / (1 - ε_den))) ∧
    (∀ {c_lo c_hi : ℝ}, 0 ≤ c_lo →
      (∀ c u, c_lo * (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) ≤ p_dem c u ∧
              p_dem c u ≤ c_hi * (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m)) →
      ∀ z, (c_lo / K_s) * q_fifo z ≤ p_out z ∧ p_out z ≤ (c_hi * K_s) * q_fifo z) := by
  intro p_out q_fifo
  have h1md : 0 < 1 - ε_den := by linarith only [hεd1]
  have h1pd : 0 < 1 + ε_den := by linarith only [hεd0]
  have h1mn : 0 < 1 - ε_num := by linarith only [hεn1]
  have h1pn : 0 < 1 + ε_num := by linarith only [hεn0]
  have hKs_pos : 0 < K_s := lt_of_lt_of_le zero_lt_one hKs_ge1
  have hRc_pos : ∀ c : ι, 0 < ∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u) := fun c =>
    lt_of_lt_of_le (mul_pos hVden h1md) (hsmooth_den c).1
  have hqf_eq : ∀ z, q_fifo z = ∑ c : ι, ∑' u : U,
      (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) *
      (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v))) := fun z => by
    dsimp only [q_fifo]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    have hpar : ∀ u : U, (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) *
        (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v))) =
        ((gaussianRho s (embM z) / Z_m) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v))) *
          gaussianRho s (embC c u - embM z) := fun u => by
      have hp := gaussianRho_parallelogram hs (embC c u) (embC c (pairPartner c z u)) (embM z) (hpair c z u)
      rw [div_mul_div_comm, hp]; ring
    simp_rw [hpar, tsum_mul_left]; ring
  have hqf_sand : ∀ z, ((1 - ε_num) / (1 + ε_den)) * ((V_num * Z_prev) / (V_den * Z_m)) * (gaussianRho s (embM z) / Z_prev) ≤ q_fifo z ∧
      q_fifo z ≤ ((1 + ε_num) / (1 - ε_den)) * ((V_num * Z_prev) / (V_den * Z_m)) * (gaussianRho s (embM z) / Z_prev) := fun z => by
    have hlo : (V_num * (1 - ε_num)) / (V_den * (1 + ε_den)) ≤
        ∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) / (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u)) :=
      (div_le_div_of_nonneg_right (hsmooth_num z).1 (by positivity)).trans (by
        rw [Finset.sum_div]; exact Finset.sum_le_sum fun c _ =>
          div_le_div_of_nonneg_left (tsum_nonneg fun _ => (gaussianRho_pos _ _).le) (hRc_pos c) (hsmooth_den c).2)
    have hhi : (∑ c : ι, (∑' u : U, gaussianRho s (embC c u - embM z)) / (∑' u : U, gaussianRho (Real.sqrt 2 * s) (embC c u))) ≤
        (V_num * (1 + ε_num)) / (V_den * (1 - ε_den)) :=
      (Finset.sum_le_sum fun c _ =>
        div_le_div_of_nonneg_left (tsum_nonneg fun _ => (gaussianRho_pos _ _).le) (mul_pos hVden h1md) (hsmooth_den c).1).trans (by
        rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (hsmooth_num z).2 (by positivity))
    have hrho_nn : 0 ≤ gaussianRho s (embM z) / Z_m := div_nonneg (gaussianRho_pos _ _).le hZm.le
    dsimp only [q_fifo]; constructor
    · calc _ = (gaussianRho s (embM z) / Z_m) * ((V_num * (1 - ε_num)) / (V_den * (1 + ε_den))) := by
            field_simp [hZprev.ne', hZm.ne', hVden.ne', h1pd.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo hrho_nn
    · calc _ ≤ (gaussianRho s (embM z) / Z_m) * ((V_num * (1 + ε_num)) / (V_den * (1 - ε_den))) :=
            mul_le_mul_of_nonneg_left hhi hrho_nn
        _ = _ := by field_simp [hZprev.ne', hZm.ne', hVden.ne', h1md.ne']
  have hsand : ∀ {c_lo c_hi : ℝ}, 0 ≤ c_lo →
      (∀ c u, c_lo * (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) ≤ p_dem c u ∧
              p_dem c u ≤ c_hi * (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m)) →
      ∀ z, (c_lo / K_s) * q_fifo z ≤ p_out z ∧ p_out z ≤ (c_hi * K_s) * q_fifo z := fun {c_lo c_hi} hclo hbd z => by
    have hsum_q : ∀ c : ι, Summable (fun u : U =>
        (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) *
        (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v)))) := fun c => by
      have hpar : ∀ u : U, (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) *
          (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v))) =
          ((gaussianRho s (embM z) / Z_m) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v))) *
            gaussianRho s (embC c u - embM z) := fun u => by
        have hp := gaussianRho_parallelogram hs (embC c u) (embC c (pairPartner c z u)) (embM z) (hpair c z u)
        rw [div_mul_div_comm, hp]; ring
      simp_rw [hpar]; exact (hsum_num c z).mul_left _
    rw [hqf_eq z, Finset.mul_sum, Finset.mul_sum]; dsimp only [p_out]
    constructor
    · refine Finset.sum_le_sum fun c _ => ?_
      rw [← tsum_mul_left]
      exact ((hsum_q c).mul_left _).tsum_le_tsum (fun u => by
        have hq1 : 0 ≤ gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m := div_nonneg (gaussianRho_pos _ _).le hZm.le
        have hq2 : 0 ≤ gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v)) :=
          div_nonneg (gaussianRho_pos _ _).le (hRc_pos c).le
        have h := mul_le_mul (hbd c u).1 (hK_s c (pairPartner c z u)).1 (mul_nonneg (by positivity) hq2) (le_trans (mul_nonneg hclo hq1) (hbd c u).1)
        have hrew : c_lo / K_s * ((gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) *
            (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v)))) =
            (c_lo * (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m)) *
            ((1 / K_s) * (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v)))) := by ring
        rw [hrew]; exact h) (hsum_pair c z)
    · refine Finset.sum_le_sum fun c _ => ?_
      rw [← tsum_mul_left]
      exact (hsum_pair c z).tsum_le_tsum (fun u => by
        have hq1pos : 0 < gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m := div_pos (gaussianRho_pos _ _) hZm
        have hchi_nn : 0 ≤ c_hi := hclo.trans (le_of_mul_le_mul_right ((hbd c u).1.trans (hbd c u).2) hq1pos)
        have hq2 : 0 ≤ gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v)) :=
          div_nonneg (gaussianRho_pos _ _).le (hRc_pos c).le
        have h := mul_le_mul (hbd c u).2 (hK_s c (pairPartner c z u)).2
          ((mul_nonneg (by positivity) hq2).trans (hK_s c (pairPartner c z u)).1) (mul_nonneg hchi_nn hq1pos.le)
        have hrew : c_hi * K_s * ((gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m) *
            (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v)))) =
            (c_hi * (gaussianRho (Real.sqrt 2 * s) (embC c u) / Z_m)) *
            (K_s * (gaussianRho (Real.sqrt 2 * s) (embC c (pairPartner c z u)) / (∑' v : U, gaussianRho (Real.sqrt 2 * s) (embC c v)))) := by ring
        rw [hrew]; exact h) ((hsum_q c).mul_left _)
  refine ⟨hqf_sand, ?_, hsand⟩
  obtain ⟨ad, bd, had, habd, hKbd, hptd⟩ := hK_d
  have hbd_nn : 0 ≤ bd := had.le.trans habd
  let B_c : ℝ := (V_num * Z_prev) / (V_den * Z_m)
  have hBc_pos : 0 < B_c := by positivity
  refine ⟨(ad / K_s) * ((1 - ε_num) / (1 + ε_den)) * B_c, (bd * K_s) * ((1 + ε_num) / (1 - ε_den)) * B_c,
    by positivity, ?_, ?_, fun z => ?_⟩
  · have h1 : ad / K_s ≤ bd * K_s :=
      (div_le_self had.le hKs_ge1).trans (habd.trans (le_mul_of_one_le_right hbd_nn hKs_ge1))
    have h2 : (1 - ε_num) / (1 + ε_den) ≤ (1 + ε_num) / (1 - ε_den) := by
      rw [div_le_div_iff₀ h1pd h1md]; nlinarith only [hεn0, hεd0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (mul_nonneg hbd_nn hKs_pos.le)) hBc_pos.le
  · calc (bd * K_s) * ((1 + ε_num) / (1 - ε_den)) * B_c
        ≤ ((K_d * ad) * K_s) * ((1 + ε_num) / (1 - ε_den)) * B_c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKbd hKs_pos.le) (by positivity)) hBc_pos.le
      _ = (K_d * K_s ^ 2 * ((1 + ε_num) / (1 - ε_num)) * ((1 + ε_den) / (1 - ε_den))) *
            ((ad / K_s) * ((1 - ε_num) / (1 + ε_den)) * B_c) := by field_simp [hKs_pos.ne', h1mn.ne', h1md.ne', h1pd.ne']
  · have h := hsand had.le (fun c u => hptd (c, u)) z
    constructor
    · calc (ad / K_s) * ((1 - ε_num) / (1 + ε_den)) * B_c * (gaussianRho s (embM z) / Z_prev)
          = (ad / K_s) * (((1 - ε_num) / (1 + ε_den)) * B_c * (gaussianRho s (embM z) / Z_prev)) := by ring
        _ ≤ (ad / K_s) * q_fifo z := mul_le_mul_of_nonneg_left (hqf_sand z).1 (div_nonneg had.le hKs_pos.le)
        _ ≤ p_out z := h.1
    · calc p_out z ≤ (bd * K_s) * q_fifo z := h.2
        _ ≤ (bd * K_s) * (((1 + ε_num) / (1 - ε_den)) * B_c * (gaussianRho s (embM z) / Z_prev)) :=
            mul_le_mul_of_nonneg_left (hqf_sand z).2 (mul_nonneg hbd_nn hKs_pos.le)
        _ = (bd * K_s) * ((1 + ε_num) / (1 - ε_den)) * B_c * (gaussianRho s (embM z) / Z_prev) := by ring

-- =====================================================================
-- Section 2: Adaptive Non-Stationary FIFO Supermartingales
-- =====================================================================

/-- 1-step adaptive FIFO warmup contraction for `λ ∈ (0, 1]` and `0 ≤ p_min ≤ p_s`. -/
theorem adaptive_fifo_warmup_step {C : ℕ} {lam p_s p_min : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hpm0 : 0 ≤ p_min) (hp : p_min ≤ p_s) (q : ℕ) :
    (1 - p_s) * lam ^ (min C q) + p_s * lam ^ (min C (q + 1)) ≤
      (1 - (1 - lam) * p_min) * lam ^ (min C q) + (1 - lam) * p_s * lam ^ C := by
  by_cases hqC : q < C
  · have hm1 : min C q = q := Nat.min_eq_right (by omega)
    have hm2 : min C (q + 1) = q + 1 := Nat.min_eq_right (by omega)
    rw [hm1, hm2, pow_succ]
    have h1 : (1 - p_s) * lam ^ q + p_s * (lam ^ q * lam) = (1 - (1 - lam) * p_s) * lam ^ q := by ring
    have h2 : (1 - (1 - lam) * p_s) * lam ^ q ≤ (1 - (1 - lam) * p_min) * lam ^ q :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hlam1, hp]) (pow_nonneg hlam0.le q)
    have h3 : 0 ≤ (1 - lam) * p_s * lam ^ C :=
      mul_nonneg (mul_nonneg (by linarith only [hlam1]) (hpm0.trans hp)) (pow_nonneg hlam0.le C)
    linarith only [h1, h2, h3]
  · have hm1 : min C q = C := Nat.min_eq_left (by omega)
    have hm2 : min C (q + 1) = C := Nat.min_eq_left (by omega)
    rw [hm1, hm2]
    have h1 : (1 - p_s) * lam ^ C + p_s * lam ^ C = lam ^ C := by ring
    have h2 : (1 - (1 - lam) * p_min) * lam ^ C + (1 - lam) * p_s * lam ^ C =
        lam ^ C + (1 - lam) * (p_s - p_min) * lam ^ C := by ring
    have h3 : 0 ≤ (1 - lam) * (p_s - p_min) * lam ^ C :=
      mul_nonneg (mul_nonneg (by linarith only [hlam1]) (by linarith only [hp])) (pow_nonneg hlam0.le C)
    linarith only [h1, h2, h3]

/-- Exact 1-step adaptive Supply-Supply-Demand FIFO supermartingale (`λ = R / 2`, ZERO factor-of-2 boundary loss). -/
theorem adaptive_fifo_sd_step {C : ℕ} (_hC : 1 ≤ C) {R p1 p2 pd p_min : ℝ}
    (hR1 : 1 ≤ R) (hR2 : R < 2) (hpm0 : 0 ≤ p_min)
    (hp1 : p_min ≤ p1) (hp1_1 : p1 ≤ 1) (hp2 : p_min ≤ p2) (hp2_1 : p2 ≤ 1)
    (hpd0 : 0 ≤ pd) (hpd : pd ≤ R * p_min) (_hpd1 : pd ≤ 1) (q : ℕ) (hqC : q ≤ C) :
    let lam := R / 2
    let stepD : ℕ → ℝ := fun r =>
      if r = 0 then (1 - pd) * 1 + pd * 1
      else (1 - pd) * lam ^ r + pd * lam ^ (r - 1)
    let stepS2 : ℕ → ℝ := fun r => (1 - p2) * stepD r + p2 * stepD (min C (r + 1))
    (1 - p1) * stepS2 q + p1 * stepS2 (min C (q + 1)) ≤ lam ^ q + (1 / lam - 1) * pd * lam ^ C := by
  intro lam stepD stepS2
  have hlam0 : 0 < lam := by dsimp only [lam]; linarith only [hR1]
  have hlam1 : lam < 1 := by dsimp only [lam]; linarith only [hR2]
  have hinv_ge1 : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1.le
  have hinv_eq : (1 / lam - 1) * R = 2 * (1 - lam) := by dsimp only [lam]; field_simp [(by linarith only [hR1] : R ≠ 0)]
  have hD_le : ∀ r : ℕ, stepD r ≤ (1 + (1 / lam - 1) * pd) * lam ^ r := fun r => by
    dsimp only [stepD]; cases r with
    | zero => simp only [↓reduceIte, pow_zero, mul_one]; nlinarith only [hinv_ge1, hpd0]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
      exact le_of_eq (by field_simp [hlam0.ne']; ring)
  have hS_step : ∀ (p : ℝ) (r : ℕ), p_min ≤ p → p ≤ 1 → r ≤ C →
      (1 - p) * lam ^ r + p * lam ^ (min C (r + 1)) ≤
        (1 - (1 - lam) * p_min) * lam ^ r + (if r = C then (1 - lam) * p_min * lam ^ C else 0) := fun p r hp hp1' hrC => by
    by_cases hrc : r = C
    · rw [hrc, Nat.min_eq_left (by omega : C ≤ C + 1)]; simp only [↓reduceIte]; exact le_of_eq (by ring)
    · have hlt : r + 1 ≤ C := by omega
      rw [Nat.min_eq_right hlt, pow_succ]; simp only [hrc, ↓reduceIte, add_zero]
      have h1 : (1 - p) * lam ^ r + p * (lam ^ r * lam) = (1 - (1 - lam) * p) * lam ^ r := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hlam1, hp]) (pow_nonneg hlam0.le r)
  set D_fac : ℝ := 1 + (1 / lam - 1) * pd
  have hDfac_pos : 0 < D_fac := by dsimp only [D_fac]; nlinarith only [hinv_ge1, hpd0]
  have hS2_le : ∀ r : ℕ, r ≤ C →
      stepS2 r ≤ D_fac * ((1 - (1 - lam) * p_min) * lam ^ r + (if r = C then (1 - lam) * p_min * lam ^ C else 0)) := fun r hrC => by
    dsimp only [stepS2]
    have h1 := add_le_add
      (mul_le_mul_of_nonneg_left (hD_le r) (sub_nonneg.mpr hp2_1))
      (mul_le_mul_of_nonneg_left (hD_le (min C (r + 1))) (hpm0.trans hp2))
    rw [show (1 - p2) * (D_fac * lam ^ r) + p2 * (D_fac * lam ^ min C (r + 1)) =
        D_fac * ((1 - p2) * lam ^ r + p2 * lam ^ min C (r + 1)) by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hS_step p2 r hp2 hp2_1 hrC) hDfac_pos.le)
  by_cases hqeqC : q = C
  · rw [hqeqC, Nat.min_eq_left (by omega : C ≤ C + 1)]
    have h1 : (1 - p1) * stepS2 C + p1 * stepS2 C = stepS2 C := by ring
    rw [h1]; dsimp only [stepS2]; rw [Nat.min_eq_left (by omega : C ≤ C + 1)]
    have h2 : (1 - p2) * stepD C + p2 * stepD C = stepD C := by ring
    rw [h2]; exact (hD_le C).trans_eq (by ring)
  · set x : ℝ := (1 - lam) * p_min
    have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hlam1.le) hpm0
    have hx1 : x ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hlam1.le) (hp1.trans hp1_1)).trans (show 1 - lam ≤ 1 by linarith only [hlam0])
    have hD_le_2x : D_fac ≤ 1 + 2 * x := by
      dsimp only [D_fac, x]
      have h1 : (1 / lam - 1) * pd ≤ (1 / lam - 1) * (R * p_min) := mul_le_mul_of_nonneg_left hpd (by linarith only [hinv_ge1])
      rw [← mul_assoc, hinv_eq] at h1; linarith only [h1]
    have hpoly : (1 - x) ^ 2 * (1 + 2 * x) ≤ 1 := by
      have hid : 1 - (1 - x) ^ 2 * (1 + 2 * x) = x ^ 2 * (3 - 2 * x) := by ring
      have hnn : 0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith only [hx1])
      linarith only [hid, hnn]
    by_cases hqC1 : q + 1 = C
    · have hS2_C : stepS2 C ≤ D_fac * lam ^ C := by
        dsimp only [stepS2]; rw [Nat.min_eq_left (by omega : C ≤ C + 1)]
        rw [show (1 - p2) * stepD C + p2 * stepD C = stepD C by ring]; exact hD_le C
      have hS2_q : stepS2 q ≤ D_fac * ((1 - x) * lam ^ q) := by
        have h := hS2_le q hqC; simp only [hqeqC, ↓reduceIte, add_zero] at h; exact h
      rw [Nat.min_eq_right (by omega : q + 1 ≤ C), hqC1]
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hS2_q (sub_nonneg.mpr hp1_1))
        (mul_le_mul_of_nonneg_left hS2_C (hpm0.trans hp1))
      have hlamC : lam ^ C = lam * lam ^ q := by rw [← hqC1, pow_succ']
      have hstep : (1 - p1) * (D_fac * ((1 - x) * lam ^ q)) + p1 * (D_fac * lam ^ C) ≤
          D_fac * ((1 - x) ^ 2 * lam ^ q + x * lam ^ C) := by
        rw [show (1 - p1) * (D_fac * ((1 - x) * lam ^ q)) + p1 * (D_fac * lam ^ C) =
            D_fac * ((1 - p1) * (1 - x) * lam ^ q + p1 * (lam * lam ^ q)) by rw [hlamC]; ring]
        refine mul_le_mul_of_nonneg_left ?_ hDfac_pos.le
        rw [hlamC]
        have hpm1 : p_min ≤ 1 := hp1.trans hp1_1
        have hcoeff : (1 - p1) * (1 - x) + p1 * lam ≤ (1 - p_min) * (1 - x) + p_min * lam := by
          have h1' : ((1 - p_min) * (1 - x) + p_min * lam) - ((1 - p1) * (1 - x) + p1 * lam) =
              (p1 - p_min) * (1 - lam) * (1 - p_min) := by dsimp only [x]; ring
          have hnn : 0 ≤ (p1 - p_min) * (1 - lam) * (1 - p_min) :=
            mul_nonneg (mul_nonneg (by linarith only [hp1]) (by linarith only [hlam1])) (by linarith only [hpm1])
          linarith only [h1', hnn]
        have hrew : (1 - p_min) * (1 - x) + p_min * lam ≤ (1 - x) ^ 2 + x * lam := by
          have hd : ((1 - x) ^ 2 + x * lam) - ((1 - p_min) * (1 - x) + p_min * lam) = x * lam * (1 - p_min) := by
            dsimp only [x]; ring
          have hnn : 0 ≤ x * lam * (1 - p_min) := mul_nonneg (mul_nonneg hx0 hlam0.le) (sub_nonneg.mpr hpm1)
          linarith only [hd, hnn]
        have hmul := mul_le_mul_of_nonneg_right (hcoeff.trans hrew) (pow_nonneg hlam0.le q)
        linarith only [hmul]
      set y : ℝ := (1 / lam - 1) * pd
      have hy0 : 0 ≤ y := mul_nonneg (by linarith only [hinv_ge1]) hpd0
      have hy2x : y ≤ 2 * x := by
        dsimp only [y, x]
        have h1' : (1 / lam - 1) * pd ≤ (1 / lam - 1) * (R * p_min) := mul_le_mul_of_nonneg_left hpd (by linarith only [hinv_ge1])
        rw [← mul_assoc, hinv_eq] at h1'; linarith only [h1']
      have hx_le : x ≤ 1 - lam := mul_le_of_le_one_right (sub_nonneg.mpr hlam1.le) (hp1.trans hp1_1)
      have hkey : (1 + y) * ((1 - x) ^ 2 + x * lam) ≤ 1 + y * lam := by
        have hpos1 : 0 ≤ x * (2 - lam - x) := mul_nonneg hx0 (by linarith only [hlam1, hx_le])
        have hpos2 : 0 ≤ x * (lam + x * (3 - 2 * lam - 2 * x)) :=
          mul_nonneg hx0 (add_nonneg hlam0.le (mul_nonneg hx0 (by linarith only [hx_le])))
        by_cases hmid : 0 ≤ 1 - lam - x * (2 - lam - x)
        · have hle := mul_le_mul_of_nonneg_right hy2x hmid
          nlinarith only [hle, hpos2]
        · have hle := mul_nonneg hy0 (show 0 ≤ -(1 - lam - x * (2 - lam - x)) by linarith only [hmid])
          nlinarith only [hle, hpos1]
      have hmul := mul_le_mul_of_nonneg_right hkey (pow_nonneg hlam0.le q)
      refine (h1.trans hstep).trans ?_
      rw [hlamC]; dsimp only [D_fac, y] at hmul ⊢; linarith only [hmul]
    · have hS2_q : stepS2 q ≤ D_fac * ((1 - x) * lam ^ q) := by
        have h := hS2_le q hqC; simp only [hqeqC, ↓reduceIte, add_zero] at h; exact h
      have hS2_q1 : stepS2 (q + 1) ≤ D_fac * ((1 - x) * lam ^ (q + 1)) := by
        have h := hS2_le (q + 1) (by omega); simp only [hqC1, ↓reduceIte, add_zero] at h; exact h
      rw [Nat.min_eq_right (by omega : q + 1 ≤ C)]
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hS2_q (sub_nonneg.mpr hp1_1))
        (mul_le_mul_of_nonneg_left hS2_q1 (hpm0.trans hp1))
      have h2 : (1 - p1) * (D_fac * ((1 - x) * lam ^ q)) + p1 * (D_fac * ((1 - x) * lam ^ (q + 1))) =
          D_fac * (1 - x) * ((1 - p1) * lam ^ q + p1 * lam ^ (min C (q + 1))) := by
        rw [Nat.min_eq_right (by omega : q + 1 ≤ C)]; ring
      rw [h2] at h1
      have h3 := hS_step p1 q hp1 hp1_1 hqC
      simp only [hqeqC, ↓reduceIte, add_zero] at h3
      have h4 : D_fac * (1 - x) * ((1 - x) * lam ^ q) ≤ lam ^ q := by
        rw [show D_fac * (1 - x) * ((1 - x) * lam ^ q) = ((1 - x) ^ 2 * D_fac) * lam ^ q by ring]
        exact mul_le_of_le_one_left (pow_nonneg hlam0.le q)
          ((mul_le_mul_of_nonneg_left hD_le_2x (sq_nonneg _)).trans hpoly)
      have hbd_nn : 0 ≤ (1 / lam - 1) * pd * lam ^ C :=
        mul_nonneg (mul_nonneg (by linarith only [hinv_ge1]) hpd0) (pow_nonneg hlam0.le C)
      exact (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hDfac_pos.le (sub_nonneg.mpr hx1)))).trans
        (h4.trans (le_add_of_nonneg_right hbd_nn))

-- =====================================================================
-- Section 3: Exact Adversarial Level-1 Recurrence & Universal All-`q` Bound
-- =====================================================================

/-- Exact 2-state discrete Level-1 recurrence (`binAS18Rec n p q occ = E_{Bin(n, p)}[(1 - q)^{⌊(K + occ)/2⌋}]`). -/
def binAS18Rec : ℕ → ℝ → ℝ → Bool → ℝ
  | 0, _, _, _ => 1
  | n + 1, p, q, false => (1 - p) * binAS18Rec n p q false + p * binAS18Rec n p q true
  | n + 1, p, q, true => (1 - p) * binAS18Rec n p q true + p * (1 - q) * binAS18Rec n p q false

/-- Exact adversarial 2-state Level-1 recurrence for non-stationary `p_t ∈ [p_min, p_max]` and `p_t * q_t ≥ r_lo`. -/
def binAS18Adv : ℕ → ℝ → ℝ → ℝ → Bool → ℝ
  | 0, _, _, _, _ => 1
  | n + 1, pMin, pMax, rLo, false =>
      (1 - pMin) * binAS18Adv n pMin pMax rLo false + pMin * binAS18Adv n pMin pMax rLo true
  | n + 1, pMin, pMax, rLo, true =>
      (1 - pMax) * binAS18Adv n pMin pMax rLo true + (pMax - rLo) * binAS18Adv n pMin pMax rLo false

theorem binAS18Adv_bounds {pMin pMax rLo : ℝ}
    (hpMin0 : 0 ≤ pMin) (hpMinMax : pMin ≤ pMax) (hpMaxHalf : pMax ≤ 1 / 2)
    (hr0 : 0 ≤ rLo) (hrMin : rLo ≤ pMin) :
    ∀ n : ℕ, 0 ≤ binAS18Adv n pMin pMax rLo true ∧
      binAS18Adv n pMin pMax rLo true ≤ binAS18Adv n pMin pMax rLo false ∧
      binAS18Adv n pMin pMax rLo false ≤ 1 := by
  intro n; induction n with
  | zero => exact ⟨zero_le_one, le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨h10, h12, h21⟩ := ih
    unfold binAS18Adv
    have h0_nn : 0 ≤ binAS18Adv n pMin pMax rLo false := h10.trans h12
    have h1_nn : 0 ≤ (1 - pMax) * binAS18Adv n pMin pMax rLo true + (pMax - rLo) * binAS18Adv n pMin pMax rLo false :=
      add_nonneg (mul_nonneg (by linarith only [hpMaxHalf]) h10) (mul_nonneg (by linarith only [hrMin, hpMinMax]) h0_nn)
    have hdiff : ((1 - pMin) * binAS18Adv n pMin pMax rLo false + pMin * binAS18Adv n pMin pMax rLo true) -
        ((1 - pMax) * binAS18Adv n pMin pMax rLo true + (pMax - rLo) * binAS18Adv n pMin pMax rLo false) =
        (1 - pMin - pMax) * (binAS18Adv n pMin pMax rLo false - binAS18Adv n pMin pMax rLo true) +
        rLo * binAS18Adv n pMin pMax rLo false := by ring
    have hdiff_nn : 0 ≤ (1 - pMin - pMax) * (binAS18Adv n pMin pMax rLo false - binAS18Adv n pMin pMax rLo true) +
        rLo * binAS18Adv n pMin pMax rLo false :=
      add_nonneg (mul_nonneg (by linarith only [hpMinMax, hpMaxHalf]) (by linarith only [h12])) (mul_nonneg hr0 h0_nn)
    have h0_le1 : (1 - pMin) * binAS18Adv n pMin pMax rLo false + pMin * binAS18Adv n pMin pMax rLo true ≤ 1 := by
      have hpMin1 : pMin ≤ 1 := by linarith only [hpMinMax, hpMaxHalf]
      nlinarith only [hpMin0, hpMin1, h12, h21]
    exact ⟨h1_nn, by linarith only [hdiff, hdiff_nn], h0_le1⟩

/-- **Exact Closed-Form Reduction (`binAS18Adv = binAS18Rec`):**
For EVERY `n : ℕ` (`pMin + pMax > 0`), `binAS18Adv n pMin pMax rLo false = binAS18Rec n p̃ q̃ false`
with `p̃ = (pMin + pMax) / 2` and `q̃ = 4 * pMin * rLo / (pMin + pMax)^2`! -/
theorem binAS18Adv_eq_binAS18Rec {pMin pMax rLo : ℝ} (hS : 0 < pMin + pMax) :
    let pTilde := (pMin + pMax) / 2
    let qTilde := 4 * pMin * rLo / (pMin + pMax) ^ 2
    ∀ n : ℕ, binAS18Adv n pMin pMax rLo false = binAS18Rec n pTilde qTilde false := by
  intro pTilde qTilde
  have hS_eq : 2 * pTilde = pMin + pMax := by dsimp only [pTilde]; ring
  have hP_eq : pTilde ^ 2 * qTilde = pMin * rLo := by
    dsimp only [pTilde, qTilde]; field_simp [hS.ne']; ring
  have hrec_adv : ∀ n : ℕ, binAS18Adv (n + 2) pMin pMax rLo false =
      (2 - (pMin + pMax)) * binAS18Adv (n + 1) pMin pMax rLo false -
      (1 - (pMin + pMax) + pMin * rLo) * binAS18Adv n pMin pMax rLo false := fun n => by
    simp only [binAS18Adv]; ring
  have hrec_std : ∀ n : ℕ, binAS18Rec (n + 2) pTilde qTilde false =
      (2 - (pMin + pMax)) * binAS18Rec (n + 1) pTilde qTilde false -
      (1 - (pMin + pMax) + pMin * rLo) * binAS18Rec n pTilde qTilde false := fun n => by
    simp only [binAS18Rec]
    rw [← hS_eq, ← hP_eq]; ring
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [binAS18Adv, binAS18Rec]; ring
    | k + 2 =>
      rw [hrec_adv k, hrec_std k, ih (k + 1) (by omega), ih k (by omega)]

/-- Universal all-`q ∈ [0, 1]` exponential upper bound for `binAS18Rec` (ZERO calculus!). -/
theorem binAS18_le_exp {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let μ := ((n - 1 : ℕ) : ℝ) * p
    binAS18Rec n p q false ≤ Real.exp (-q * (μ ^ 2 / (2 * (μ + 2)))) := by
  intro μ
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hp0
  have hbd : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      0 ≤ binAS18Rec m p r false ∧ binAS18Rec m p r false ≤ 1 ∧
      0 ≤ binAS18Rec m p r true ∧ binAS18Rec m p r true ≤ 1 := by
    intro m r hr0 hr1; induction m with
    | zero => exact ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
    | succ m ihm =>
      obtain ⟨a0, a1, b0, b1⟩ := ihm; unfold binAS18Rec
      have h2 : p * (1 - r) * binAS18Rec m p r false ≤ p := by
        have h2a : (1 - r) * binAS18Rec m p r false ≤ 1 := by nlinarith only [hr0, hr1, a0, a1]
        have h2b := mul_le_mul_of_nonneg_left h2a hp0
        linarith only [h2b]
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) a0) (mul_nonneg hp0 b0),
              by nlinarith only [hp0, hp1, a1, b1],
              add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) b0) (mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hr1)) a0),
              by nlinarith only [hp0, hp1, b1, h2]⟩
  have hanti : ∀ m : ℕ, ∀ r1 r2 : ℝ, 0 ≤ r1 → r1 ≤ r2 → r2 ≤ 1 →
      binAS18Rec m p r2 false ≤ binAS18Rec m p r1 false ∧
      binAS18Rec m p r2 true ≤ binAS18Rec m p r1 true := by
    intro m r1 r2 hr10 hr12 hr21; induction m with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ m ihm =>
      unfold binAS18Rec
      have hprod : (1 - r2) * binAS18Rec m p r2 false ≤ (1 - r1) * binAS18Rec m p r1 false :=
        mul_le_mul (by linarith only [hr12]) ihm.1 (hbd m r2 (hr10.trans hr12) hr21).1 (by linarith only [hr12, hr21])
      have hmul := mul_le_mul_of_nonneg_left hprod hp0
      exact ⟨add_le_add (mul_le_mul_of_nonneg_left ihm.1 (sub_nonneg.mpr hp1)) (mul_le_mul_of_nonneg_left ihm.2 hp0),
             add_le_add (mul_le_mul_of_nonneg_left ihm.2 (sub_nonneg.mpr hp1)) (by linarith only [hmul])⟩
  have hbr1_raw : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      binAS18Rec m p r false ≤ (1 - r) + r * ((1 - p) ^ m + (m : ℝ) * p * (1 - p) ^ (m - 1)) ∧
      binAS18Rec m p r true ≤ (1 - r) + r * (1 - p) ^ m := by
    intro m r hr0 hr1; induction m with
    | zero => simp only [binAS18Rec, pow_zero, Nat.cast_zero, zero_mul, add_zero]; exact ⟨by linarith only [], by linarith only []⟩
    | succ m ihm =>
      unfold binAS18Rec
      have h0_le1 := (hbd m r hr0 hr1).2.1
      constructor
      · have h1 := add_le_add (mul_le_mul_of_nonneg_left ihm.1 (sub_nonneg.mpr hp1)) (mul_le_mul_of_nonneg_left ihm.2 hp0)
        cases m with
        | zero =>
          simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, Nat.sub_self, Nat.zero_add, pow_one, Nat.cast_one, one_mul] at h1 ⊢
          linarith only [h1]
        | succ k =>
          have hpow : (1 - p) * ((1 - p) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * p * (1 - p) ^ k) + p * (1 - p) ^ (k + 1) =
              (1 - p) ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * p * (1 - p) ^ (k + 1) := by
            rw [pow_succ', pow_succ']; push_cast; ring
          simp only [Nat.add_sub_cancel] at h1 ⊢
          have hrew : (1 - p) * ((1 - r) + r * ((1 - p) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * p * (1 - p) ^ k)) +
              p * ((1 - r) + r * (1 - p) ^ (k + 1)) =
              (1 - r) + r * ((1 - p) * ((1 - p) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * p * (1 - p) ^ k) + p * (1 - p) ^ (k + 1)) := by ring
          rw [hrew, hpow] at h1; exact h1
      · have h1 := add_le_add (mul_le_mul_of_nonneg_left ihm.2 (sub_nonneg.mpr hp1))
          (mul_le_mul_of_nonneg_left h0_le1 (mul_nonneg hp0 (sub_nonneg.mpr hr1)))
        have hrew : (1 - p) * ((1 - r) + r * (1 - p) ^ m) + p * (1 - r) * 1 = (1 - r) + r * (1 - p) ^ (m + 1) := by
          rw [pow_succ']; ring
        rw [hrew] at h1; exact h1
  have hbr1_exp : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      binAS18Rec n p r false ≤ 1 - r * (1 - (1 + μ) * Real.exp (-μ)) := fun r hr0 hr1 => by
    have h := (hbr1_raw n r hr0 hr1).1
    have hfac : (1 - p) ^ n + (n : ℝ) * p * (1 - p) ^ (n - 1) = (1 + μ) * (1 - p) ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hpow : (1 - p) ^ n = (1 - p) ^ (n - 1) * (1 - p) := by conv_lhs => rw [hn1, pow_succ]
      have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hn, Nat.cast_one]; ring
      rw [hpow, hcast]; dsimp only [μ]; ring
    have hexp : (1 - p) ^ (n - 1) ≤ Real.exp (-μ) := by
      have h1 : 1 - p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1 (n - 1)
      rwa [← Real.exp_nat_mul, show ((n - 1 : ℕ) : ℝ) * (-p) = -μ by dsimp only [μ]; ring] at h2
    have h2 : (1 + μ) * (1 - p) ^ (n - 1) ≤ (1 + μ) * Real.exp (-μ) := mul_le_mul_of_nonneg_left hexp (by linarith only [hμ0])
    rw [hfac] at h; nlinarith only [h, h2, hr0]
  have heig : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      let α := r / 2 + r ^ 2 / 8
      binAS18Rec n p r false ≤ (1 / (1 - α)) * Real.exp (-μ * α) := fun r hr0 hr1 => by
    intro α
    have hα0 : 0 ≤ α := by dsimp only [α]; positivity
    have hα_le : α ≤ 5 / 8 := by dsimp only [α]; nlinarith only [hr0, hr1]
    have h1mα : 0 < 1 - α := by linarith only [hα_le]
    have hsq : 1 - r ≤ (1 - α) ^ 2 := by
      have hd : (1 - α) ^ 2 - (1 - r) = r ^ 3 / 8 + r ^ 4 / 64 := by dsimp only [α]; ring
      have hnn : 0 ≤ r ^ 3 / 8 + r ^ 4 / 64 := by positivity
      linarith only [hd, hnn]
    have hind : ∀ m : ℕ, binAS18Rec m p r false ≤ (1 / (1 - α)) * (1 - p * α) ^ m ∧
        binAS18Rec m p r true ≤ (1 - p * α) ^ m := by
      intro m; induction m with
      | zero =>
        simp only [binAS18Rec, pow_zero, mul_one]
        exact ⟨(one_le_div h1mα).mpr (by linarith only [hα0]), le_rfl⟩
      | succ m ihm =>
        unfold binAS18Rec
        have hpα_nn : 0 ≤ (1 - p * α) ^ m := pow_nonneg (by nlinarith only [hp0, hp1, hα0, hα_le]) m
        constructor
        · have h1 := add_le_add (mul_le_mul_of_nonneg_left ihm.1 (sub_nonneg.mpr hp1)) (mul_le_mul_of_nonneg_left ihm.2 hp0)
          refine h1.trans_eq ?_; rw [pow_succ]; field_simp [h1mα.ne']; ring
        · have h1 := add_le_add (mul_le_mul_of_nonneg_left ihm.2 (sub_nonneg.mpr hp1))
            (mul_le_mul_of_nonneg_left ihm.1 (mul_nonneg hp0 (sub_nonneg.mpr hr1)))
          have h2 : (1 - r) * (1 / (1 - α)) ≤ 1 - α := by
            rw [mul_one_div, div_le_iff₀ h1mα, ← sq]; exact hsq
          have h3 : (1 - p) * (1 - p * α) ^ m + p * (1 - r) * ((1 / (1 - α)) * (1 - p * α) ^ m) ≤
              ((1 - p) + p * (1 - α)) * (1 - p * α) ^ m := by
            have h3a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hp0) hpα_nn
            linarith only [h3a]
          refine (h1.trans h3).trans_eq ?_; rw [pow_succ]; ring
    have hexp : (1 - p * α) ^ n ≤ Real.exp (-μ * α) := by
      have hpα0 : 0 ≤ 1 - p * α := by nlinarith only [hp0, hp1, hα0, hα_le]
      have hpα1 : 1 - p * α ≤ 1 := by nlinarith only [hp0, hα0]
      have h1 : (1 - p * α) ^ n ≤ (1 - p * α) ^ (n - 1) := pow_le_pow_of_le_one hpα0 hpα1 (by omega)
      have h2 : 1 - p * α ≤ Real.exp (-(p * α)) := by linarith only [Real.add_one_le_exp (-(p * α))]
      have h3 := pow_le_pow_left₀ hpα0 h2 (n - 1)
      rw [← Real.exp_nat_mul, show ((n - 1 : ℕ) : ℝ) * (-(p * α)) = -μ * α by dsimp only [μ]; ring] at h3
      exact h1.trans h3
    exact (hind n).1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hconv : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let r := (1 - t) * (1 / 2 : ℝ) + t * 1
      binAS18Rec m p r false ≤ (1 - t) * binAS18Rec m p (1 / 2) false + t * binAS18Rec m p 1 false ∧
      binAS18Rec m p r true ≤ (1 - t) * binAS18Rec m p (1 / 2) true + t * binAS18Rec m p 1 true := by
    intro m t ht0 ht1 r
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith only [ht0, ht1]
    have hr1 : r ≤ 1 := by dsimp only [r]; linarith only [ht0, ht1]
    induction m with
    | zero => simp only [binAS18Rec]; exact ⟨by linarith only [], by linarith only []⟩
    | succ m ihm =>
      unfold binAS18Rec; constructor
      · have h1 := add_le_add (mul_le_mul_of_nonneg_left ihm.1 (sub_nonneg.mpr hp1)) (mul_le_mul_of_nonneg_left ihm.2 hp0)
        linarith only [h1]
      · have h1 := mul_le_mul_of_nonneg_left ihm.2 (sub_nonneg.mpr hp1)
        have hanti0 := (hanti m (1 / 2) 1 (by norm_num) (by norm_num) le_rfl).1
        have hprod : (1 - r) * binAS18Rec m p r false ≤
            (1 - t) * ((1 - (1 / 2 : ℝ)) * binAS18Rec m p (1 / 2) false) + t * ((1 - (1 : ℝ)) * binAS18Rec m p 1 false) := by
          have h1mr : 1 - r = (1 - t) * (1 - (1 / 2 : ℝ)) + t * (1 - (1 : ℝ)) := by dsimp only [r]; ring
          have hstep := mul_le_mul_of_nonneg_left ihm.1 (sub_nonneg.mpr hr1)
          rw [h1mr] at hstep ⊢
          have hident : ((1 - t) * (1 - (1 / 2 : ℝ)) + t * (1 - (1 : ℝ))) *
              ((1 - t) * binAS18Rec m p (1 / 2) false + t * binAS18Rec m p 1 false) =
              (1 - t) * ((1 - (1 / 2 : ℝ)) * binAS18Rec m p (1 / 2) false) + t * ((1 - (1 : ℝ)) * binAS18Rec m p 1 false) -
              t * (1 - t) * ((1 / 2 : ℝ) * (binAS18Rec m p (1 / 2) false - binAS18Rec m p 1 false)) := by ring
          have hnn : 0 ≤ t * (1 - t) * ((1 / 2 : ℝ) * (binAS18Rec m p (1 / 2) false - binAS18Rec m p 1 false)) :=
            mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (mul_nonneg (by norm_num) (by linarith only [hanti0]))
          linarith only [hstep, hident, hnn]
        have h2 := mul_le_mul_of_nonneg_left hprod hp0
        have hrew : p * ((1 - t) * ((1 - (1 / 2 : ℝ)) * binAS18Rec m p (1 / 2) false) + t * ((1 - (1 : ℝ)) * binAS18Rec m p 1 false)) =
            (1 - t) * (p * (1 - (1 / 2 : ℝ)) * binAS18Rec m p (1 / 2) false) + t * (p * (1 - (1 : ℝ)) * binAS18Rec m p 1 false) := by ring
        have hrew1 : (1 - p) * ((1 - t) * binAS18Rec m p (1 / 2) true + t * binAS18Rec m p 1 true) =
            (1 - t) * ((1 - p) * binAS18Rec m p (1 / 2) true) + t * ((1 - p) * binAS18Rec m p 1 true) := by ring
        rw [hrew] at h2; rw [hrew1] at h1; linarith only [h1, h2]
  by_cases hμ25 : μ ≤ 5 / 2
  · have htay : 1 + μ + μ ^ 2 / 2 + μ ^ 3 / 6 + μ ^ 4 / 24 + μ ^ 5 / 120 ≤ Real.exp μ := by
      have h := Real.sum_le_exp_of_nonneg hμ0 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial] at h
      norm_num at h; linarith only [h]
    have hpoly : 2 * (1 + μ) * (μ + 2) ≤ (4 + 2 * μ - μ ^ 2) * (1 + μ + μ ^ 2 / 2 + μ ^ 3 / 6 + μ ^ 4 / 24 + μ ^ 5 / 120) := by
      have hid : 120 * ((4 + 2 * μ - μ ^ 2) * (1 + μ + μ ^ 2 / 2 + μ ^ 3 / 6 + μ ^ 4 / 24 + μ ^ 5 / 120) - 2 * (1 + μ) * (μ + 2)) =
          μ ^ 2 * ((5 / 2 - μ) * (μ ^ 4 + (11 / 2) * μ ^ 3 + (79 / 4) * μ ^ 2 + (395 / 8) * μ + 695 / 16) + 365 / 32) := by ring
      have hnn : 0 ≤ μ ^ 2 * ((5 / 2 - μ) * (μ ^ 4 + (11 / 2) * μ ^ 3 + (79 / 4) * μ ^ 2 + (395 / 8) * μ + 695 / 16) + 365 / 32) :=
        mul_nonneg (sq_nonneg μ) (add_nonneg (mul_nonneg (by linarith only [hμ25]) (by positivity)) (by norm_num))
      linarith only [hid, hnn]
    have h4pos : 0 ≤ 4 + 2 * μ - μ ^ 2 := by nlinarith only [hμ0, hμ25]
    have hprod := hpoly.trans (mul_le_mul_of_nonneg_left htay h4pos)
    have hden : 0 < 2 * (μ + 2) := by linarith only [hμ0]
    have hrate : μ ^ 2 / (2 * (μ + 2)) ≤ 1 - (1 + μ) * Real.exp (-μ) := by
      have h1 : (1 + μ) * Real.exp (-μ) ≤ (4 + 2 * μ - μ ^ 2) / (2 * (μ + 2)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos μ) hden]
        have hrew : (1 + μ) * (2 * (μ + 2)) = 2 * (1 + μ) * (μ + 2) := by ring
        rw [hrew]; exact hprod
      have h2 : 1 - μ ^ 2 / (2 * (μ + 2)) = (4 + 2 * μ - μ ^ 2) / (2 * (μ + 2)) := by field_simp [hden.ne']; ring
      linarith only [h1, h2]
    have hstep1 : 1 - q * (1 - (1 + μ) * Real.exp (-μ)) ≤ Real.exp (-q * (1 - (1 + μ) * Real.exp (-μ))) := by
      have h := Real.add_one_le_exp (-q * (1 - (1 + μ) * Real.exp (-μ)))
      linarith only [h]
    exact ((hbr1_exp q hq0 hq1).trans hstep1).trans (Real.exp_le_exp.mpr (by nlinarith only [hrate, hq0]))
  · have hμ_gt : 5 / 2 ≤ μ := le_of_not_ge hμ25
    have hpiece2a : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → binAS18Rec n p r false ≤ Real.exp (-r * (μ ^ 2 / (2 * (μ + 2)))) := fun r hr0 hr5 => by
      set α := r / 2 + r ^ 2 / 8; set y := r / 2 + 3 * r ^ 2 / 8
      have hα_le : α ≤ 9 / 32 := by dsimp only [α]; nlinarith only [hr0, hr5]
      have hy0 : 0 ≤ y := by dsimp only [y]; positivity
      have htay : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
        have h := Real.sum_le_exp_of_nonneg hy0 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial] at h
        norm_num at h; linarith only [h]
      have h1inv : 1 / (1 - α) ≤ Real.exp y := by
        rw [div_le_iff₀ (by linarith only [hα_le]), mul_comm]
        have hpoly : 1 ≤ (1 - α) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
          have hid : 24576 * ((1 - α) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) - 1) =
              r ^ 2 * (3072 - 2560 * r - 1216 * r ^ 2 - 1216 * r ^ 3 - 576 * r ^ 4 - 216 * r ^ 5 - 27 * r ^ 6) := by
            dsimp only [α, y]; ring
          have hr2 : r ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hr0 hr5 2).trans (by norm_num)
          have hr3 : r ^ 3 ≤ 1 / 8 := (pow_le_pow_left₀ hr0 hr5 3).trans (by norm_num)
          have hr4 : r ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ hr0 hr5 4).trans (by norm_num)
          have hr5' : r ^ 5 ≤ 1 / 32 := (pow_le_pow_left₀ hr0 hr5 5).trans (by norm_num)
          have hr6 : r ^ 6 ≤ 1 / 64 := (pow_le_pow_left₀ hr0 hr5 6).trans (by norm_num)
          have hnn : 0 ≤ r ^ 2 * (3072 - 2560 * r - 1216 * r ^ 2 - 1216 * r ^ 3 - 576 * r ^ 4 - 216 * r ^ 5 - 27 * r ^ 6) :=
            mul_nonneg (sq_nonneg r) (by linarith only [hr5, hr2, hr3, hr4, hr5', hr6])
          linarith only [hid, hnn]
        exact hpoly.trans (mul_le_mul_of_nonneg_left htay (by linarith only [hα_le]))
      have hexp_le : y - μ * α ≤ -r * (μ ^ 2 / (2 * (μ + 2))) := by
        have hden : 0 < 2 * (μ + 2) := by linarith only [hμ_gt]
        rw [show -r * (μ ^ 2 / (2 * (μ + 2))) = -(r * μ ^ 2) / (2 * (μ + 2)) by ring, le_div_iff₀ hden]
        have hid : 8 * (-(r * μ ^ 2) - (y - μ * α) * (2 * (μ + 2))) =
            r * ((1 - 2 * r) * (8 * (μ - 2)) + 2 * r * ((μ - 5 / 2) ^ 2 + 12 * (μ - 5 / 2) + 7 / 4)) := by
          dsimp only [α, y]; ring
        have hnn : 0 ≤ r * ((1 - 2 * r) * (8 * (μ - 2)) + 2 * r * ((μ - 5 / 2) ^ 2 + 12 * (μ - 5 / 2) + 7 / 4)) :=
          mul_nonneg hr0 (add_nonneg
            (mul_nonneg (by linarith only [hr5]) (by linarith only [hμ_gt]))
            (mul_nonneg (by linarith only [hr0]) (add_nonneg (add_nonneg (sq_nonneg _) (by linarith only [hμ_gt])) (by norm_num))))
        linarith only [hid, hnn]
      exact (heig r hr0 (hr5.trans (by norm_num))).trans
        ((mul_le_mul_of_nonneg_right h1inv (Real.exp_pos _).le).trans
          (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [α] at hexp_le; linarith only [hexp_le])))
    by_cases hq5 : q ≤ 1 / 2
    · exact hpiece2a q hq0 hq5
    · by_cases hμ4 : 4 ≤ μ
      · set α := q / 2 + q ^ 2 / 8; set y := q / 2 + q ^ 2 / 2
        have hα_le : α ≤ 5 / 8 := by dsimp only [α]; nlinarith only [hq0, hq1]
        have hy0 : 0 ≤ y := by dsimp only [y]; positivity
        have htay : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
          have h := Real.sum_le_exp_of_nonneg hy0 5
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial] at h
          norm_num at h; linarith only [h]
        have h1inv : 1 / (1 - α) ≤ Real.exp y := by
          rw [div_le_iff₀ (by linarith only [hα_le]), mul_comm]
          have hpoly : 1 ≤ (1 - α) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) := by
            have hid : 3072 * ((1 - α) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) - 1) =
                q ^ 2 * (768 - 320 * q - 72 * q ^ 2 - 172 * q ^ 3 - 73 * q ^ 4 - 52 * q ^ 5 - 22 * q ^ 6 - 8 * q ^ 7 - q ^ 8) := by
              dsimp only [α, y]; ring
            have h2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
            have h3 : q ^ 3 ≤ 1 := pow_le_one₀ hq0 hq1
            have h4 : q ^ 4 ≤ 1 := pow_le_one₀ hq0 hq1
            have h5 : q ^ 5 ≤ 1 := pow_le_one₀ hq0 hq1
            have h6 : q ^ 6 ≤ 1 := pow_le_one₀ hq0 hq1
            have h7 : q ^ 7 ≤ 1 := pow_le_one₀ hq0 hq1
            have h8 : q ^ 8 ≤ 1 := pow_le_one₀ hq0 hq1
            have hnn : 0 ≤ q ^ 2 * (768 - 320 * q - 72 * q ^ 2 - 172 * q ^ 3 - 73 * q ^ 4 - 52 * q ^ 5 - 22 * q ^ 6 - 8 * q ^ 7 - q ^ 8) :=
              mul_nonneg (sq_nonneg q) (by linarith only [hq1, h2, h3, h4, h5, h6, h7, h8])
            linarith only [hid, hnn]
          exact hpoly.trans (mul_le_mul_of_nonneg_left htay (by linarith only [hα_le]))
        have hexp_le : y - μ * α ≤ -q * (μ ^ 2 / (2 * (μ + 2))) := by
          have hden : 0 < 2 * (μ + 2) := by linarith only [hμ4]
          rw [show -q * (μ ^ 2 / (2 * (μ + 2))) = -(q * μ ^ 2) / (2 * (μ + 2)) by ring, le_div_iff₀ hden]
          have hid : -(q * μ ^ 2) - (y - μ * α) * (2 * (μ + 2)) =
              q * ((μ - 2) + (q / 4) * (μ ^ 2 - 2 * μ - 8)) := by dsimp only [α, y]; ring
          have hq : 0 ≤ μ ^ 2 - 2 * μ - 8 := by nlinarith only [hμ4]
          have hnn : 0 ≤ q * ((μ - 2) + (q / 4) * (μ ^ 2 - 2 * μ - 8)) :=
            mul_nonneg hq0 (add_nonneg (by linarith only [hμ4]) (mul_nonneg (by positivity) hq))
          linarith only [hid, hnn]
        exact (heig q hq0 hq1).trans
          ((mul_le_mul_of_nonneg_right h1inv (Real.exp_pos _).le).trans
            (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [α] at hexp_le; linarith only [hexp_le])))
      · have hμ4' : μ ≤ 4 := le_of_not_ge hμ4
        set F : ℝ := μ ^ 2 / (2 * (μ + 2))
        set t : ℝ := 2 * q - 1
        have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [le_of_not_ge hq5]
        have ht1 : t ≤ 1 := by dsimp only [t]; linarith only [hq1]
        have hq_eq : q = (1 - t) * (1 / 2 : ℝ) + t * 1 := by dsimp only [t]; ring
        have hcv := (hconv n t ht0 ht1).1
        rw [← hq_eq] at hcv
        have hv_half : binAS18Rec n p (1 / 2) false ≤ Real.exp (-(1 / 2 : ℝ) * F) := hpiece2a (1 / 2) (by norm_num) le_rfl
        have hv_one : binAS18Rec n p 1 false ≤ (1 + μ) * Real.exp (-μ) := by
          have h := hbr1_exp 1 zero_le_one le_rfl; linarith only [h]
        have hF_le : F / 2 ≤ μ / 6 := by
          dsimp only [F]; rw [div_div, div_le_div_iff₀ (by linarith only [hμ_gt]) (by norm_num)]; nlinarith only [hμ_gt, hμ4']
        have h1mF : (1 + μ) * Real.exp (F / 2 - μ) ≤ 1 - F / 2 := by
          set x : ℝ := 5 * μ / 6
          have hx0 : 0 ≤ x := by dsimp only [x]; linarith only [hμ_gt]
          have htay : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
            have h := Real.sum_le_exp_of_nonneg hx0 5
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial] at h
            norm_num at h; linarith only [h]
          have hpoly : 1 + μ ≤ (1 - μ / 6) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) := by
            set u : ℝ := μ - 5 / 2
            have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [hμ_gt]
            have hu1 : u ≤ 3 / 2 := by dsimp only [u]; linarith only [hμ4']
            have hid : 5971968 * ((1 - μ / 6) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) - (1 + μ)) =
                5383735 + 6143894 * u + 747160 * u ^ 2 - 779600 * u ^ 3 - 226000 * u ^ 4 - 20000 * u ^ 5 := by
              dsimp only [x, u]; ring
            have hu3 : u ^ 3 ≤ 27 / 8 := (pow_le_pow_left₀ hu0 hu1 3).trans (by norm_num)
            have hu4 : u ^ 4 ≤ 81 / 16 := (pow_le_pow_left₀ hu0 hu1 4).trans (by norm_num)
            have hu5 : u ^ 5 ≤ 243 / 32 := (pow_le_pow_left₀ hu0 hu1 5).trans (by norm_num)
            have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
            linarith only [hid, hu0, hu2, hu3, hu4, hu5]
          have hexp_ge : Real.exp x ≤ Real.exp (μ - F / 2) := Real.exp_le_exp.mpr (by dsimp only [x]; linarith only [hF_le])
          have hprod : 1 + μ ≤ (1 - F / 2) * Real.exp (μ - F / 2) :=
            hpoly.trans ((mul_le_mul_of_nonneg_left (htay.trans hexp_ge) (by linarith only [hμ4'])).trans
              (mul_le_mul_of_nonneg_right (by linarith only [hF_le]) (Real.exp_pos _).le))
          have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (F / 2 - μ)).le
          rwa [mul_assoc, ← Real.exp_add, show μ - F / 2 + (F / 2 - μ) = 0 by ring, Real.exp_zero, mul_one] at hmul
        have hstep : (1 - t) * Real.exp (-(1 / 2 : ℝ) * F) + t * ((1 + μ) * Real.exp (-μ)) ≤
            Real.exp (-(1 / 2 : ℝ) * F) * (1 - t * (F / 2)) := by
          have hex : Real.exp (-(1 / 2 : ℝ) * F) * Real.exp (F / 2 - μ) = Real.exp (-μ) := by
            rw [← Real.exp_add]; congr 1; ring
          have hrew : (1 - t) * Real.exp (-(1 / 2 : ℝ) * F) + t * ((1 + μ) * Real.exp (-μ)) =
              Real.exp (-(1 / 2 : ℝ) * F) * ((1 - t) + t * ((1 + μ) * Real.exp (F / 2 - μ))) := by
            rw [← hex]; ring
          rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          nlinarith only [ht0, h1mF]
        have hexp_t : 1 - t * (F / 2) ≤ Real.exp (-t * (F / 2)) := by linarith only [Real.add_one_le_exp (-t * (F / 2))]
        exact (hcv.trans (add_le_add (mul_le_mul_of_nonneg_left hv_half (sub_nonneg.mpr ht1)) (mul_le_mul_of_nonneg_left hv_one ht0))).trans
          (hstep.trans ((mul_le_mul_of_nonneg_left hexp_t (Real.exp_pos _).le).trans
            (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [t]; ring_nf; exact le_rfl))))

/-- Combined universal adversarial Level-1 exponential bound (`binAS18Adv_eq_binAS18Rec` + `binAS18_le_exp`). -/
theorem binAS18Adv_le_exp {n : ℕ} (hn : 1 ≤ n) {pMin pMax rLo : ℝ}
    (hpMin : 0 < pMin) (hpMinMax : pMin ≤ pMax) (hpMax1 : pMax ≤ 1)
    (hr0 : 0 ≤ rLo) (hrMin : rLo ≤ pMin) :
    binAS18Adv n pMin pMax rLo false ≤
      Real.exp (-(rLo * pMin * ((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 1 : ℕ) : ℝ) * (pMin + pMax) + 4))) := by
  have hS : 0 < pMin + pMax := by linarith only [hpMin, hpMinMax]
  rw [binAS18Adv_eq_binAS18Rec hS]
  set pT := (pMin + pMax) / 2
  set qT := 4 * pMin * rLo / (pMin + pMax) ^ 2
  have hpT0 : 0 ≤ pT := by dsimp only [pT]; linarith only [hS]
  have hpT1 : pT ≤ 1 := by dsimp only [pT]; linarith only [hpMinMax, hpMax1]
  have hqT0 : 0 ≤ qT := by dsimp only [qT]; positivity
  have hqT1 : qT ≤ 1 := by
    dsimp only [qT]; rw [div_le_one (sq_pos_of_pos hS)]
    have h1 : 4 * pMin * rLo ≤ 4 * pMin * pMax := mul_le_mul_of_nonneg_left (hrMin.trans hpMinMax) (by positivity)
    have h2 : (pMin + pMax) ^ 2 - 4 * pMin * pMax = (pMax - pMin) ^ 2 := by ring
    nlinarith only [h1, h2, sq_nonneg (pMax - pMin)]
  refine (binAS18_le_exp hn hpT0 hpT1 hqT0 hqT1).trans (le_of_eq (congrArg Real.exp ?_))
  dsimp only [pT, qT]; field_simp [hS.ne', (by positivity : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * (pMin + pMax) + 4).ne']; ring

/-- Elementary Weierstrass product inequality: for `∀ c ∈ S, 0 ≤ x c ∧ x c ≤ 1`,
`1 - ∑ c ∈ S, x c ≤ ∏ c ∈ S, (1 - x c)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ c ∈ S, 0 ≤ x c) (hx1 : ∀ c ∈ S, x c ≤ 1) :
    1 - ∑ c ∈ S, x c ≤ ∏ c ∈ S, (1 - x c) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sub_zero, Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
    have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun c hc => hx0 c (Finset.mem_insert_of_mem hc)) (fun c hc => hx1 c (Finset.mem_insert_of_mem hc))
    have hsum_nn : 0 ≤ ∑ c ∈ s, x c := Finset.sum_nonneg fun c hc => hx0 c (Finset.mem_insert_of_mem hc)
    have hmul := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)
    nlinarith only [hmul, ha0, hsum_nn]

theorem binAS18Adv_pos {pMin pMax rLo : ℝ}
    (hpMin0 : 0 ≤ pMin) (hpMinMax : pMin ≤ pMax) (hpMaxHalf : pMax ≤ 1 / 2)
    (hrMin : rLo ≤ pMin) :
    ∀ n : ℕ, 0 < binAS18Adv n pMin pMax rLo true ∧ 0 < binAS18Adv n pMin pMax rLo false := by
  intro n; induction n with
  | zero => exact ⟨zero_lt_one, zero_lt_one⟩
  | succ n ih =>
    unfold binAS18Adv
    have h1 : 0 < (1 - pMax) * binAS18Adv n pMin pMax rLo true := mul_pos (by linarith only [hpMaxHalf]) ih.1
    have h2 : 0 ≤ (pMax - rLo) * binAS18Adv n pMin pMax rLo false := mul_nonneg (by linarith only [hrMin, hpMinMax]) ih.2.le
    have h3 : 0 < (1 - pMin) * binAS18Adv n pMin pMax rLo false := mul_pos (by linarith only [hpMinMax, hpMaxHalf]) ih.2
    have h4 : 0 ≤ pMin * binAS18Adv n pMin pMax rLo true := mul_nonneg hpMin0 ih.1.le
    exact ⟨by linarith only [h1, h2], by linarith only [h3, h4]⟩

theorem binAS18Adv_succ_le {pMin pMax rLo : ℝ}
    (hpMin0 : 0 ≤ pMin) (hpMinMax : pMin ≤ pMax) (hpMaxHalf : pMax ≤ 1 / 2)
    (hr0 : 0 ≤ rLo) (hrMin : rLo ≤ pMin) :
    ∀ n : ℕ, binAS18Adv (n + 1) pMin pMax rLo false ≤ binAS18Adv n pMin pMax rLo false ∧
      binAS18Adv (n + 1) pMin pMax rLo true ≤ binAS18Adv n pMin pMax rLo true := by
  intro n; induction n with
  | zero => simp only [binAS18Adv, mul_one]; constructor <;> linarith only [hr0]
  | succ n ih =>
    unfold binAS18Adv
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left ih.1 (by linarith only [hpMinMax, hpMaxHalf])) (mul_le_mul_of_nonneg_left ih.2 hpMin0),
           add_le_add (mul_le_mul_of_nonneg_left ih.2 (by linarith only [hpMaxHalf])) (mul_le_mul_of_nonneg_left ih.1 (by linarith only [hrMin, hpMinMax]))⟩

/-- Exact 1-step multi-coset adversarial product supermartingale for Level 1 (ZERO Poissonization!). -/
theorem lvl1_prod_adv_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pMin pMax rLo pAct rAct : ι → ℝ) (occ : ι → Bool) (n : ℕ)
    (hpMin0 : ∀ c, 0 ≤ pMin c) (hpLo : ∀ c, pMin c ≤ pAct c)
    (hpHi : ∀ c, pAct c ≤ pMax c) (hpHalf : ∀ c, pMax c ≤ 1 / 2)
    (hr0 : ∀ c, 0 ≤ rLo c) (hrLo : ∀ c, rLo c ≤ rAct c) (hrMin : ∀ c, rLo c ≤ pMin c)
    (hsum1 : ∑ c : ι, pAct c = 1) :
    ∑ c : ι,
      (if occ c = false then
        pAct c * ∏ c' : ι, binAS18Adv n (pMin c') (pMax c') (rLo c') (if c' = c then true else occ c')
      else
        (pAct c - rAct c) * ∏ c' : ι, binAS18Adv n (pMin c') (pMax c') (rLo c') (if c' = c then false else occ c')) ≤
      ∏ c : ι, binAS18Adv (n + 1) (pMin c) (pMax c) (rLo c) (occ c) := by
  let v : ι → Bool → ℝ := fun c b => binAS18Adv n (pMin c) (pMax c) (rLo c) b
  let v1 : ι → Bool → ℝ := fun c b => binAS18Adv (n + 1) (pMin c) (pMax c) (rLo c) b
  have hv_pos : ∀ c b, 0 < v c b := fun c b => by
    have h := binAS18Adv_pos (hpMin0 c) ((hpLo c).trans (hpHi c)) (hpHalf c) (hrMin c) n
    cases b <;> [exact h.2; exact h.1]
  have hv1_pos : ∀ c b, 0 < v1 c b := fun c b => by
    have h := binAS18Adv_pos (hpMin0 c) ((hpLo c).trans (hpHi c)) (hpHalf c) (hrMin c) (n + 1)
    cases b <;> [exact h.2; exact h.1]
  have hv_le : ∀ c, v c true ≤ v c false := fun c =>
    (binAS18Adv_bounds (hpMin0 c) ((hpLo c).trans (hpHi c)) (hpHalf c) (hr0 c) (hrMin c) n).2.1
  have hv1_le : ∀ c b, v1 c b ≤ v c b := fun c b => by
    have h := binAS18Adv_succ_le (hpMin0 c) ((hpLo c).trans (hpHi c)) (hpHalf c) (hr0 c) (hrMin c) n
    cases b <;> [exact h.1; exact h.2]
  set V : ℝ := ∏ c : ι, v c (occ c)
  have hV_pos : 0 < V := Finset.prod_pos fun c _ => hv_pos c (occ c)
  have hprod_upd : ∀ c b, (∏ c' : ι, v c' (if c' = c then b else occ c')) = V * (v c b / v c (occ c)) := fun c b => by
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset ι) (fun c' => v c' (if c' = c then b else occ c')) (Finset.mem_univ c)
    have h2 := Finset.mul_prod_erase (Finset.univ : Finset ι) (fun c' => v c' (occ c')) (Finset.mem_univ c)
    have heq : (∏ c' ∈ Finset.univ.erase c, v c' (if c' = c then b else occ c')) = ∏ c' ∈ Finset.univ.erase c, v c' (occ c') :=
      Finset.prod_congr rfl fun c' hc' => by simp only [(Finset.mem_erase.mp hc').1, ↓reduceIte]
    simp only [↓reduceIte] at h1
    dsimp only [V]; rw [← h1, heq, ← h2]
    field_simp [(hv_pos c (occ c)).ne']
  let x : ι → ℝ := fun c => 1 - v1 c (occ c) / v c (occ c)
  have hx0 : ∀ c ∈ (Finset.univ : Finset ι), 0 ≤ x c := fun c _ => by
    dsimp only [x]; rw [sub_nonneg, div_le_one (hv_pos c (occ c))]; exact hv1_le c (occ c)
  have hx1 : ∀ c ∈ (Finset.univ : Finset ι), x c ≤ 1 := fun c _ => by
    dsimp only [x]; have := div_pos (hv1_pos c (occ c)) (hv_pos c (occ c)); linarith only [this]
  have hterm : ∀ c : ι,
      (if occ c = false then pAct c * (v c true / v c false) else (pAct c - rAct c) * (v c false / v c true)) ≤
      pAct c - x c := fun c => by
    cases hoc : occ c with
    | false =>
      simp only [↓reduceIte]
      have hx_eq : x c = pMin c * (1 - v c true / v c false) := by
        have hne : binAS18Adv n (pMin c) (pMax c) (rLo c) false ≠ 0 := (hv_pos c false).ne'
        dsimp only [x, v1, v]; rw [hoc]; simp only [binAS18Adv]; field_simp [hne]; ring
      rw [hx_eq]
      have h1m : 0 ≤ 1 - v c true / v c false := by rw [sub_nonneg, div_le_one (hv_pos c false)]; exact hv_le c
      have hmul := mul_le_mul_of_nonneg_right (hpLo c) h1m
      linarith only [hmul]
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hx_eq : x c = rLo c * (v c false / v c true) - pMax c * (v c false / v c true - 1) := by
        have hne : binAS18Adv n (pMin c) (pMax c) (rLo c) true ≠ 0 := (hv_pos c true).ne'
        dsimp only [x, v1, v]; rw [hoc]; simp only [binAS18Adv]; field_simp [hne]; ring
      rw [hx_eq]
      have hratio_ge1 : 0 ≤ v c false / v c true - 1 := by
        rw [sub_nonneg, one_le_div (hv_pos c true)]; exact hv_le c
      have h1 := mul_le_mul_of_nonneg_right (hpHi c) hratio_ge1
      have h2 := mul_le_mul_of_nonneg_right (hrLo c) (div_pos (hv_pos c false) (hv_pos c true)).le
      linarith only [h1, h2]
  have hlhs_eq : (∑ c : ι,
      if occ c = false then
        pAct c * ∏ c' : ι, v c' (if c' = c then true else occ c')
      else
        (pAct c - rAct c) * ∏ c' : ι, v c' (if c' = c then false else occ c')) =
      V * ∑ c : ι, (if occ c = false then pAct c * (v c true / v c false) else (pAct c - rAct c) * (v c false / v c true)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    cases hoc : occ c with
    | false => simp only [↓reduceIte]; rw [hprod_upd c true, hoc]; ring
    | true => simp only [Bool.true_eq_false, ↓reduceIte]; rw [hprod_upd c false, hoc]; ring
  change (∑ c : ι, if occ c = false then pAct c * ∏ c' : ι, v c' (if c' = c then true else occ c')
      else (pAct c - rAct c) * ∏ c' : ι, v c' (if c' = c then false else occ c')) ≤ ∏ c : ι, v1 c (occ c)
  rw [hlhs_eq]
  have hsum_le : (∑ c : ι, if occ c = false then pAct c * (v c true / v c false) else (pAct c - rAct c) * (v c false / v c true)) ≤
      1 - ∑ c : ι, x c := by
    calc _ ≤ ∑ c : ι, (pAct c - x c) := Finset.sum_le_sum fun c _ => hterm c
      _ = (∑ c : ι, pAct c) - ∑ c : ι, x c := Finset.sum_sub_distrib _ _
      _ = 1 - ∑ c : ι, x c := by rw [hsum1]
  have hweier := one_sub_sum_le_prod_one_sub Finset.univ x hx0 hx1
  have hprod_eq : ∏ c : ι, (1 - x c) = (∏ c : ι, v1 c (occ c)) / V := by
    have h1 : ∀ c : ι, 1 - x c = v1 c (occ c) / v c (occ c) := fun c => by dsimp only [x]; ring
    simp_rw [h1]; rw [Finset.prod_div_distrib]
  calc V * ∑ c : ι, (if occ c = false then pAct c * (v c true / v c false) else (pAct c - rAct c) * (v c false / v c true))
      ≤ V * (1 - ∑ c : ι, x c) := mul_le_mul_of_nonneg_left hsum_le hV_pos.le
    _ ≤ V * ∏ c : ι, (1 - x c) := mul_le_mul_of_nonneg_left hweier hV_pos.le
    _ = V * ((∏ c : ι, v1 c (occ c)) / V) := by rw [hprod_eq]
    _ = ∏ c : ι, v1 c (occ c) := mul_div_cancel₀ _ hV_pos.ne'

-- =====================================================================
-- Section 4: `pmfExp` / `topLintegral` Calculus & 1D Finite-Fuel Primitives
-- =====================================================================

/-- Nonnegative real expectation under a Mathlib `PMF`. -/
noncomputable def pmfExp {α : Type} (p : PMF α) (f : α → ℝ) : ℝ≥0∞ :=
  ∑' a : α, p a * ENNReal.ofReal (f a)

theorem pmfExp_pure {α : Type} (a : α) (f : α → ℝ) :
    pmfExp (PMF.pure a) f = ENNReal.ofReal (f a) := by
  unfold pmfExp
  rw [tsum_eq_single a (fun b hba => by rw [PMF.pure_apply_of_ne a b hba, zero_mul]),
      PMF.pure_apply_self, one_mul]

theorem pmfExp_bind {α β : Type} (p : PMF α) (k : α → PMF β) (f : β → ℝ) :
    pmfExp (p.bind k) f = ∑' a : α, p a * pmfExp (k a) f := by
  unfold pmfExp
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring

theorem pmfExp_mono {α : Type} (p : PMF α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    pmfExp p f ≤ pmfExp p g :=
  tsum_le_tsum fun a => by gcongr; exact h a

theorem pmfExp_mono_support {α : Type} (p : PMF α) {f g : α → ℝ} (h : ∀ a, p a ≠ 0 → f a ≤ g a) :
    pmfExp p f ≤ pmfExp p g :=
  tsum_le_tsum fun a => by
    by_cases hp : p a = 0
    · rw [hp, zero_mul, zero_mul]
    · gcongr; exact h a hp

theorem pmfExp_const {α : Type} (p : PMF α) (c : ℝ) :
    pmfExp p (fun _ => c) = ENNReal.ofReal c := by
  unfold pmfExp; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem pmfExp_add_le {α : Type} (p : PMF α) (f g : α → ℝ) :
    pmfExp p (fun a => f a + g a) ≤ pmfExp p f + pmfExp p g := by
  unfold pmfExp; rw [← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_add]; gcongr; exact ENNReal.ofReal_add_le

theorem pmfExp_map {α β : Type} (p : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExp (p.map g) f = pmfExp p (fun a => f (g a)) := by
  change pmfExp (p.bind (PMF.pure ∘ g)) f = _
  rw [pmfExp_bind]
  exact tsum_congr fun a => by dsimp only [Function.comp_def]; rw [pmfExp_pure]

theorem topLintegral_const {α : Type} (c : ProbComp α) (a : ℝ) :
    topLintegral c (fun _ => a) = ENNReal.ofReal a := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  change (∫⁻ _x : α, ENNReal.ofReal a ∂𝒟[c]) = _
  rw [lintegral_const, MeasureTheory.measure_univ, mul_one]

theorem topLintegral_add_le {α : Type} (c : ProbComp α) (f g : α → ℝ) :
    topLintegral c (fun x => f x + g x) ≤ topLintegral c f + topLintegral c g := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  change (∫⁻ x : α, ENNReal.ofReal (f x + g x) ∂𝒟[c]) ≤ _
  calc (∫⁻ x : α, ENNReal.ofReal (f x + g x) ∂𝒟[c])
      ≤ ∫⁻ x : α, (ENNReal.ofReal (f x) + ENNReal.ofReal (g x)) ∂𝒟[c] :=
        lintegral_mono fun _ => ENNReal.ofReal_add_le
    _ = topLintegral c f + topLintegral c g := lintegral_add_left Measurable.of_discrete _

theorem prEvent_eq_topLintegral {α : Type} (c : ProbComp α) (P : α → Prop) [DecidablePred P] :
    Pr{let x ← c}[P x] = topLintegral c (fun x => if P x then (1 : ℝ) else 0) := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
  refine lintegral_congr fun x => ?_
  by_cases h : P x <;> simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply,
    ENNReal.ofReal_one, ENNReal.ofReal_zero]

theorem hasSum_ennreal_ofReal {α : Type*} {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : HasSum f 1) :
    HasSum (fun a => ENNReal.ofReal (f a)) 1 := by
  have hts : (∑' a, ENNReal.ofReal (f a)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf1.summable, hf1.tsum_eq, ENNReal.ofReal_one]
  exact hts ▸ CompleteLattice.summable.hasSum

private theorem isTailFn_const {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : IsTailFn (fun _ : ℕ => c) :=
  ⟨fun _ => hc0, fun _ => hc1, fun _ _ _ => le_rfl⟩

/-- Exact finite-fuel expectation upper bound for `klein1DBernE` (corollary of `klein1DBernE_dom`). -/
theorem klein1DBernE_expect_le (e q : ℕ) {cT cF : ℝ}
    (hT0 : 0 ≤ cT) (hT1 : cT ≤ 1) (hF0 : 0 ≤ cF) (hF1 : cF ≤ 1) :
    topLintegral (klein1DBernE e q) (fun r => match r.1 with | none => 0 | some true => cT | some false => cF) ≤
      ENNReal.ofReal (rEProb ^ e * cT + (1 - rEProb ^ e) * cF) := by
  have hdom := klein1DBernE_dom (isTailFn_const hT0 hT1) (isTailFn_const hF0 hF1) e q (q + e)
  refine (topLintegral_mono_support _ _ _ fun r hr => ?_).trans (hdom.trans (ENNReal.ofReal_le_ofReal ?_))
  · have hle := klein1DBernE_q_le e q r hr
    unfold optBoolTickVal; simp only [show ¬(q + e < q - r.2) by omega, ↓reduceIte]; exact le_rfl
  · have hsum : ∑ k ∈ Finset.range e, rEProb ^ k * (1 - rEProb) * (if q + e < k + 1 then (1 : ℝ) else cF) =
        (1 - rEProb ^ e) * cF := by
      have hc : ∑ k ∈ Finset.range e, rEProb ^ k * (1 - rEProb) * (if q + e < k + 1 then (1 : ℝ) else cF) =
          (∑ k ∈ Finset.Ico 0 e, (rEProb ^ k - rEProb ^ (k + 1))) * cF := by
        rw [Finset.sum_mul, show Finset.Ico 0 e = Finset.range e by ext x; simp only [Finset.mem_Ico, Finset.mem_range]; omega]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hke := Finset.mem_range.mp hk
        simp only [show ¬(q + e < k + 1) by omega, ↓reduceIte, pow_succ]; ring
      rw [hc, telescoping_Ico_sum (fun k => rEProb ^ k) (Nat.zero_le e), pow_zero]
    rw [hsum]; simp only [show ¬(q + e < e) by omega, ↓reduceIte, le_refl]

private theorem discDist_tail_tendsto_zero (d : DiscDist) :
    Filter.Tendsto (fun B => d.tail B) Filter.atTop (nhds 0) := by
  have hhas : HasSum d.pmf 1 := d.summable.hasSum.trans (by rw [d.sum_eq_one])
  have hsum : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, d.pmf k) Filter.atTop (nhds 1) := hhas.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun B => 1 - ∑ k ∈ Finset.range (B + 1), d.pmf k) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsum.comp (Filter.tendsto_add_atTop_nat 1))
    rwa [sub_self] at h1
  refine hsub.congr fun B => ?_
  have h1 : (∑' k : ℕ, d.pmf k) = (∑ k ∈ Finset.range (B + 1), d.pmf k) + d.tail B := by
    unfold DiscDist.tail
    have hsplit : ∀ k : ℕ, d.pmf k = (if k < B + 1 then d.pmf k else 0) + (if B < k then d.pmf k else 0) := fun k => by
      by_cases h : k < B + 1
      · simp only [h, show ¬(B < k) by omega, ↓reduceIte, add_zero]
      · simp only [h, show B < k by omega, ↓reduceIte, zero_add]
    have hs1 : Summable (fun k : ℕ => if k < B + 1 then d.pmf k else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (B + 1)) fun k hk => by simp only [Finset.mem_range.not.mp hk, ↓reduceIte]
    have hs2 : Summable (fun k : ℕ => if B < k then d.pmf k else 0) :=
      d.summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact d.nonneg k; exact le_rfl])
        (fun k => by split_ifs <;> [exact le_rfl; exact d.nonneg k])
    rw [tsum_congr hsplit, hs1.tsum_add hs2]
    refine congrArg (· + _) ?_
    rw [tsum_eq_sum (s := Finset.range (B + 1)) fun k hk => by simp only [Finset.mem_range.not.mp hk, ↓reduceIte]]
    exact Finset.sum_congr rfl fun k hk => by simp only [Finset.mem_range.mp hk, ↓reduceIte]
  rw [d.sum_eq_one] at h1; linarith only [h1]

private theorem convTail_const (d : DiscDist) (c : ℝ) (B : ℕ) :
    convTail d (fun _ => c) B = c + (1 - c) * d.tail B := by
  unfold convTail DiscDist.tail
  have hsplit : ∀ n : ℕ, (if B < n then (1 : ℝ) else c) * d.pmf n =
      c * d.pmf n + (1 - c) * (if B < n then d.pmf n else 0) := fun n => by split_ifs <;> ring
  have hs1 : Summable (fun n : ℕ => c * d.pmf n) := d.summable.mul_left c
  have hs2 : Summable (fun n : ℕ => (1 - c) * (if B < n then d.pmf n else 0)) :=
    (d.summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact d.nonneg k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact d.nonneg k])).mul_left (1 - c)
  rw [tsum_congr hsplit, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, d.sum_eq_one, mul_one]

/-- Exact finite-fuel expectation upper bound for `klein1DVN` (corollary of `klein1DVN_one_dom`). -/
theorem klein1DVN_expect_le {p_frac : ℕ} (hp : p_frac < 2 ^ 64) (q : ℕ) {cT cF : ℝ}
    (hT0 : 0 ≤ cT) (hT1 : cT ≤ 1) (hF0 : 0 ≤ cF) (hF1 : cF ≤ 1) :
    topLintegral (klein1DVN p_frac 1 q) (fun r => match r.1 with | none => 0 | some true => cT | some false => cF) ≤
      ENNReal.ofReal (vnAccProb ((p_frac : ℝ) / (2 : ℝ) ^ 64) * cT +
        (1 - vnAccProb ((p_frac : ℝ) / (2 : ℝ) ^ 64)) * cF) := by
  set u : ℝ := (p_frac : ℝ) / (2 : ℝ) ^ 64
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one (by positivity)]; exact_mod_cast hp.le
  obtain ⟨hvn3, _, hvn1, _⟩ := vnAccProb_bounds hu0 hu1
  have hvn0 : 0 ≤ vnAccProb u := by linarith only [hvn3]
  set d1 := DiscDist.conv (DiscDist.dirac 2) (compoundDist vnOddExtraDom divStepTickDist)
  set d2 := DiscDist.conv (DiscDist.dirac 2) (compoundDist vnEvenExtraDom divStepTickDist)
  set L : ℝ≥0∞ := topLintegral (klein1DVN p_frac 1 q) (fun r => match r.1 with | none => 0 | some true => cT | some false => cF)
  set R : ℝ := vnAccProb u * cT + (1 - vnAccProb u) * cF
  have hB_le : ∀ B : ℕ, q ≤ B → L ≤ ENNReal.ofReal (R + d1.tail B + d2.tail B) := fun B hqB => by
    have hdom := klein1DVN_one_dom hp (isTailFn_const hT0 hT1) (isTailFn_const hF0 hF1) q B
    refine (topLintegral_mono_support _ _ _ fun r hr => ?_).trans (hdom.trans (ENNReal.ofReal_le_ofReal ?_))
    · have hle := klein1DVN_q_le p_frac q 1 r hr
      unfold optBoolTickVal; simp only [show ¬(B < q - r.2) by omega, ↓reduceIte]; exact le_rfl
    · rw [convTail_const d1 cT B, convTail_const d2 cF B]
      have h1 : vnAccProb u * (1 - cT) * d1.tail B ≤ d1.tail B :=
        mul_le_of_le_one_left (d1.tail_nonneg B) ((mul_le_of_le_one_right hvn0 (by linarith only [hT0])).trans hvn1)
      have h2 : (1 - vnAccProb u) * (1 - cF) * d2.tail B ≤ d2.tail B :=
        mul_le_of_le_one_left (d2.tail_nonneg B) ((mul_le_of_le_one_right (by linarith only [hvn1]) (by linarith only [hF0])).trans (by linarith only [hvn0]))
      have hid : vnAccProb u * (cT + (1 - cT) * d1.tail B) + (1 - vnAccProb u) * (cF + (1 - cF) * d2.tail B) =
          R + vnAccProb u * (1 - cT) * d1.tail B + (1 - vnAccProb u) * (1 - cF) * d2.tail B := by dsimp only [R]; ring
      change vnAccProb u * (cT + (1 - cT) * d1.tail B) + (1 - vnAccProb u) * (cF + (1 - cF) * d2.tail B) ≤ R + d1.tail B + d2.tail B
      linarith only [hid, h1, h2]
  have hL_le1 : L ≤ 1 := topLintegral_le_one _ fun r => by cases r.1 with | none => exact zero_le_one | some b => cases b <;> assumption
  have hL_ne : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hL_le1
  have hR_nn : 0 ≤ R := add_nonneg (mul_nonneg hvn0 hT0) (mul_nonneg (by linarith only [hvn1]) hF0)
  rw [← ENNReal.ofReal_toReal hL_ne]
  apply ENNReal.ofReal_le_ofReal
  have htend : Filter.Tendsto (fun B => R + d1.tail B + d2.tail B) Filter.atTop (nhds R) := by
    have h := ((tendsto_const_nhds (x := R)).add (discDist_tail_tendsto_zero d1)).add (discDist_tail_tendsto_zero d2)
    simpa only [add_zero] using h
  refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨q, fun B hqB => ?_⟩)
  have hle := hB_le B hqB
  rw [← ENNReal.ofReal_toReal hL_ne] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hR_nn (d1.tail_nonneg B)) (d2.tail_nonneg B))).mp hle

/-- Exact finite-precision acceptance factor `rEProb ^ ⌊max 0 E⌋ * vnAccProb (max 0 E - ⌊max 0 E⌋)`. -/
noncomputable def actualExpAcc (E : ℝ) : ℝ :=
  rEProb ^ (Nat.floor (max 0 E)) * vnAccProb (max 0 E - (Nat.floor (max 0 E) : ℝ))

theorem actualExpAcc_bounds (E : ℝ) : 0 ≤ actualExpAcc E ∧ actualExpAcc E ≤ 1 := by
  unfold actualExpAcc
  set E0 := max 0 E
  have hE0 : 0 ≤ E0 := le_max_left 0 E
  have hu0 : 0 ≤ E0 - (Nat.floor E0 : ℝ) := sub_nonneg.mpr (Nat.floor_le hE0)
  have hu1 : E0 - (Nat.floor E0 : ℝ) ≤ 1 := le_of_lt (by have := Nat.lt_floor_add_one E0; linarith only [this])
  obtain ⟨_, _, hre0, _, hre37⟩ := rEProb_bounds
  have hre1 : rEProb ≤ 1 := hre37.trans (by norm_num)
  obtain ⟨hvn3, _, hvn1, _⟩ := vnAccProb_bounds hu0 hu1
  exact ⟨mul_nonneg (pow_nonneg hre0 _) (by linarith only [hvn3]),
         (mul_le_of_le_one_right (pow_nonneg hre0 _) hvn1).trans (pow_le_one₀ hre0 hre1)⟩

/-- Exact multiplicative accuracy of `actualExpAcc E` vs `Real.exp (-E)` for ALL `0 ≤ E < 96`. -/
theorem actualExpAcc_mul_bounds {E : ℝ} (hE0 : 0 ≤ E) (hE96 : E < 96) :
    (1 - (2 : ℝ) ^ (-118 : ℤ)) * Real.exp (-E) ≤ actualExpAcc E ∧
    actualExpAcc E ≤ (1 + (2 : ℝ) ^ (-288 : ℤ)) * Real.exp (-E) := by
  set e : ℕ := Nat.floor E
  set u : ℝ := E - (e : ℝ)
  have he95 : e ≤ 95 := Nat.lt_succ_iff.mp ((Nat.floor_lt hE0).mpr hE96)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le hE0)
  have hu1 : u ≤ 1 := le_of_lt (by have := Nat.lt_floor_add_one E; dsimp only [u, e]; linarith only [this])
  obtain ⟨hre_gt, hre_le, hre0, _, _⟩ := rEProb_bounds
  obtain ⟨hvn3, _, _, hvn_abs⟩ := vnAccProb_bounds hu0 hu1
  have hvn0 : 0 ≤ vnAccProb u := by linarith only [hvn3]
  have he1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he1_ge_third : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have hlt3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]; linarith only [hlt3]
  have heu_ge_third : (1 / 3 : ℝ) ≤ Real.exp (-u) :=
    he1_ge_third.trans (Real.exp_le_exp.mpr (by linarith only [hu1]))
  have h290_le : (2 : ℝ) ^ (-290 : ℤ) ≤ (2 : ℝ) ^ (-288 : ℤ) * (1 / 3 : ℝ) := by
    rw [show (-290 : ℤ) = -288 + (-2) by decide, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hfac_e_lo : (1 - (2 : ℝ) ^ (-119 : ℤ)) * (Real.exp (-1)) ^ e ≤ rEProb ^ e := by
    set ρ : ℝ := rEProb / Real.exp (-1)
    have hρ_lo : 1 - 3 * (2 : ℝ) ^ (-128 : ℤ) ≤ ρ := by
      dsimp only [ρ]; rw [le_div_iff₀ he1_pos]
      have h1 : (2 : ℝ) ^ (-128 : ℤ) ≤ 3 * (2 : ℝ) ^ (-128 : ℤ) * Real.exp (-1) :=
        calc (2 : ℝ) ^ (-128 : ℤ) = 3 * (2 : ℝ) ^ (-128 : ℤ) * (1 / 3 : ℝ) := by ring
          _ ≤ 3 * (2 : ℝ) ^ (-128 : ℤ) * Real.exp (-1) := mul_le_mul_of_nonneg_left he1_ge_third (by positivity)
      have hmul : (1 - 3 * (2 : ℝ) ^ (-128 : ℤ)) * Real.exp (-1) = Real.exp (-1) - 3 * (2 : ℝ) ^ (-128 : ℤ) * Real.exp (-1) := by ring
      linarith only [hre_gt, h1, hmul]
    have hbern : ∀ n : ℕ, 1 - (n : ℝ) * (3 * (2 : ℝ) ^ (-128 : ℤ)) ≤ (1 - 3 * (2 : ℝ) ^ (-128 : ℤ)) ^ n := by
      intro n; induction n with
      | zero => simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, le_refl]
      | succ n ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1m : 0 ≤ 1 - 3 * (2 : ℝ) ^ (-128 : ℤ) := by norm_num
        have hmul := mul_le_mul_of_nonneg_right ih h1m
        have hquad : 0 ≤ (n : ℝ) * (3 * (2 : ℝ) ^ (-128 : ℤ)) ^ 2 := by positivity
        linarith only [hmul, hquad]
    have hpow_lo : (1 - (2 : ℝ) ^ (-119 : ℤ)) ≤ ρ ^ e := by
      have heR : (e : ℝ) ≤ 95 := by exact_mod_cast he95
      have h95 : (e : ℝ) * (3 * (2 : ℝ) ^ (-128 : ℤ)) ≤ (2 : ℝ) ^ (-119 : ℤ) :=
        (mul_le_mul_of_nonneg_right heR (by positivity)).trans (by norm_num)
      have hpow_mono := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 3 * (2 : ℝ) ^ (-128 : ℤ)) hρ_lo e
      linarith only [h95, hbern e, hpow_mono]
    have hmul := mul_le_mul_of_nonneg_right hpow_lo (pow_nonneg he1_pos.le e)
    rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero e he1_pos.ne')] at hmul
  have hfac_u_lo : (1 - (2 : ℝ) ^ (-288 : ℤ)) * Real.exp (-u) ≤ vnAccProb u := by
    have h1 := (abs_le.mp hvn_abs).2
    have h2 : (2 : ℝ) ^ (-290 : ℤ) ≤ (2 : ℝ) ^ (-288 : ℤ) * Real.exp (-u) :=
      h290_le.trans (mul_le_mul_of_nonneg_left heu_ge_third (by positivity))
    linarith only [h1, h2]
  have hfac_u_hi : vnAccProb u ≤ (1 + (2 : ℝ) ^ (-288 : ℤ)) * Real.exp (-u) := by
    have h1 := (abs_le.mp hvn_abs).1
    have h2 : (2 : ℝ) ^ (-290 : ℤ) ≤ (2 : ℝ) ^ (-288 : ℤ) * Real.exp (-u) :=
      h290_le.trans (mul_le_mul_of_nonneg_left heu_ge_third (by positivity))
    linarith only [h1, h2]
  have hexp_eq : Real.exp (-E) = (Real.exp (-1)) ^ e * Real.exp (-u) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp only [u]; ring
  rw [hexp_eq]; unfold actualExpAcc; rw [max_eq_right hE0]
  change (1 - (2 : ℝ) ^ (-118 : ℤ)) * (Real.exp (-1) ^ e * Real.exp (-u)) ≤ rEProb ^ e * vnAccProb u ∧
      rEProb ^ e * vnAccProb u ≤ (1 + (2 : ℝ) ^ (-288 : ℤ)) * (Real.exp (-1) ^ e * Real.exp (-u))
  constructor
  · have h288_le1 : (2 : ℝ) ^ (-288 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by decide)
    have hprod := mul_le_mul hfac_e_lo hfac_u_lo
      (mul_nonneg (by linarith only [h288_le1]) (Real.exp_pos _).le) (pow_nonneg hre0 e)
    have hcoeff : (1 - (2 : ℝ) ^ (-118 : ℤ)) ≤ (1 - (2 : ℝ) ^ (-119 : ℤ)) * (1 - (2 : ℝ) ^ (-288 : ℤ)) := by
      have h1 : (2 : ℝ) ^ (-288 : ℤ) ≤ (2 : ℝ) ^ (-119 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
      have h2 : (2 : ℝ) ^ (-119 : ℤ) + (2 : ℝ) ^ (-119 : ℤ) = (2 : ℝ) ^ (-118 : ℤ) := by
        rw [show (-118 : ℤ) = -119 + 1 by decide, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have h3 : 0 ≤ (2 : ℝ) ^ (-119 : ℤ) * (2 : ℝ) ^ (-288 : ℤ) := by positivity
      linarith only [h1, h2, h3]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (pow_nonneg he1_pos.le e) (Real.exp_pos (-u)).le)
    linarith only [hprod, hmul]
  · have hpow_hi : rEProb ^ e ≤ (Real.exp (-1)) ^ e := pow_le_pow_left₀ hre0 hre_le e
    have hprod := mul_le_mul hpow_hi hfac_u_hi hvn0 (pow_nonneg he1_pos.le e)
    linarith only [hprod]

theorem ediv_pow2_bounds (a : ℤ) (k : ℕ) :
    (a : ℝ) / (2 : ℝ) ^ k - 1 < ((a / (2 ^ k : ℤ) : ℤ) : ℝ) ∧
    ((a / (2 ^ k : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ k := by
  have hpos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle : (a / (2 ^ k : ℤ)) * (2 ^ k : ℤ) ≤ a := Int.ediv_mul_le a hpos.ne'
  have hlt : a < (a / (2 ^ k : ℤ) + 1) * (2 ^ k : ℤ) := by
    have hm := Int.mul_ediv_add_emod a (2 ^ k : ℤ)
    have hr := Int.emod_lt_of_pos a hpos
    linarith only [hm, hr]
  have hleR : ((a / (2 ^ k : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ k ≤ (a : ℝ) := by exact_mod_cast hle
  have hltR : (a : ℝ) < (((a / (2 ^ k : ℤ) : ℤ) : ℝ) + 1) * (2 : ℝ) ^ k := by exact_mod_cast hlt
  exact ⟨by have := (div_lt_iff₀ h2pos).mpr hltR; linarith only [this],
         (le_div_iff₀ h2pos).mpr hleR⟩

/-- Exact deterministic `|z_j| < 2^56` bound for negated `M_klein` (`Step1ExportMath.mKlein_center_error_le`). -/
theorem kleinND_abs_z_lt_two_pow_56_of_negM {d : ℕ} (hd : d ≤ 65)
    (M : ℕ → ℕ → ℤ) (mu : Fin d → Fin d → ℝ) (z : Fin d → ℤ)
    (hmu : ∀ i j : Fin d, j < i → |mu i j| ≤ 501 / 1000)
    (hM : ∀ i j : Fin d, j < i →
      |((M i.val j.val : ℝ) / (2 : ℝ) ^ 126) - (-mu i j)| ≤ (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ))
    (hdraw : ∀ j : Fin d,
      let acc : ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), M i.val j.val * z i
      let z_base : ℤ := acc / (2 : ℤ) ^ 126
      |(z j : ℝ) - (z_base : ℝ)| ≤ 3 * (2 : ℝ) ^ 16) :
    ∀ j : Fin d, |(z j : ℝ)| < (2 : ℝ) ^ 56 := by
  have hrec : ∀ j : Fin d,
      |(z j : ℝ)| ≤ (3 * (2 : ℝ) ^ 16 + 1) +
        (5011 / 10000 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), |(z i : ℝ)| := by
    intro j
    set S := Finset.univ.filter (fun i : Fin d => j < i)
    set acc : ℤ := ∑ i ∈ S, M i.val j.val * z i
    set z_base : ℤ := acc / (2 : ℤ) ^ 126
    have hfl := ediv_pow2_bounds acc 126
    have hzbase_err : |(z_base : ℝ) - (acc : ℝ) / (2 : ℝ) ^ 126| ≤ 1 := by
      dsimp only [z_base]; rw [abs_le]; constructor <;> linarith only [hfl.1, hfl.2]
    have hM_bound : ∀ i ∈ S, |(M i.val j.val : ℝ) / (2 : ℝ) ^ 126| ≤ 5011 / 10000 := fun i hi => by
      have hji : j < i := (Finset.mem_filter.mp hi).2
      have htri := abs_add_le ((M i.val j.val : ℝ) / (2 : ℝ) ^ 126 - (-mu i j)) (-mu i j)
      rw [sub_add_cancel, abs_neg] at htri
      have htol : (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ) ≤ 1 / 10000 := by
        have h1 : (2 : ℝ) ^ (-127 : ℤ) ≤ (2 : ℝ) ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
        have h2 : (2 : ℝ) ^ (-187 : ℤ) ≤ (2 : ℝ) ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
        have h3 : (2 : ℝ) ^ (-20 : ℤ) + (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 10000 := by norm_num
        linarith only [h1, h2, h3]
      linarith only [htri, hM i j hji, hmu i j hji, htol]
    have hacc_le : |(acc : ℝ) / (2 : ℝ) ^ 126| ≤ (5011 / 10000 : ℝ) * ∑ i ∈ S, |(z i : ℝ)| := by
      have hrew : (acc : ℝ) / (2 : ℝ) ^ 126 = ∑ i ∈ S, ((M i.val j.val : ℝ) / (2 : ℝ) ^ 126) * (z i : ℝ) := by
        have hcast : (acc : ℝ) = ∑ i ∈ S, (M i.val j.val : ℝ) * (z i : ℝ) := by dsimp only [acc]; push_cast; rfl
        rw [hcast, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM_bound i hi) (abs_nonneg _))
    have htri1 := abs_add_le (((z j : ℝ) - (z_base : ℝ)) + ((z_base : ℝ) - (acc : ℝ) / (2 : ℝ) ^ 126)) ((acc : ℝ) / (2 : ℝ) ^ 126)
    have htri2 := abs_add_le ((z j : ℝ) - (z_base : ℝ)) ((z_base : ℝ) - (acc : ℝ) / (2 : ℝ) ^ 126)
    have hsplit : ((z j : ℝ) - (z_base : ℝ)) + ((z_base : ℝ) - (acc : ℝ) / (2 : ℝ) ^ 126) + (acc : ℝ) / (2 : ℝ) ^ 126 = (z j : ℝ) := by ring
    rw [hsplit] at htri1
    have hd : |(z j : ℝ) - (z_base : ℝ)| ≤ 3 * (2 : ℝ) ^ 16 := hdraw j
    linarith only [htri1, htri2, hd, hzbase_err, hacc_le]
  have htri := triangular_coord_bound z (by norm_num) (by norm_num) hrec
  intro j
  have hpow : (1 + (5011 / 10000 : ℝ)) ^ (d - 1 - j.val) ≤ (15011 / 10000 : ℝ) ^ 64 := by
    rw [show (1 : ℝ) + 5011 / 10000 = 15011 / 10000 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h64 : (15011 / 10000 : ℝ) ^ 64 ≤ 2 * 10 ^ 11 := by
    have h2 : (15011 / 10000 : ℝ) ^ 2 ≤ 22534 / 10000 := by norm_num
    have h4 : (15011 / 10000 : ℝ) ^ 4 ≤ 5078 / 1000 := by
      rw [show (15011 / 10000 : ℝ) ^ 4 = ((15011 / 10000 : ℝ) ^ 2) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by norm_num)
    have h8 : (15011 / 10000 : ℝ) ^ 8 ≤ 2579 / 100 := by
      rw [show (15011 / 10000 : ℝ) ^ 8 = ((15011 / 10000 : ℝ) ^ 4) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) h4 2).trans (by norm_num)
    have h16 : (15011 / 10000 : ℝ) ^ 16 ≤ 666 := by
      rw [show (15011 / 10000 : ℝ) ^ 16 = ((15011 / 10000 : ℝ) ^ 8) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) h8 2).trans (by norm_num)
    have h32 : (15011 / 10000 : ℝ) ^ 32 ≤ 444000 := by
      rw [show (15011 / 10000 : ℝ) ^ 32 = ((15011 / 10000 : ℝ) ^ 16) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) h16 2).trans (by norm_num)
    rw [show (15011 / 10000 : ℝ) ^ 64 = ((15011 / 10000 : ℝ) ^ 32) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h32 2).trans (by norm_num)
  calc |(z j : ℝ)|
      ≤ (3 * (2 : ℝ) ^ 16 + 1) * (1 + (5011 / 10000 : ℝ)) ^ (d - 1 - j.val) := htri j
    _ ≤ (3 * (2 : ℝ) ^ 16 + 1) * (15011 / 10000 : ℝ) ^ 64 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (3 * (2 : ℝ) ^ 16 + 1) * (2 * 10 ^ 11) := mul_le_mul_of_nonneg_left h64 (by positivity)
    _ < (2 : ℝ) ^ 56 := by norm_num

private theorem klein1DBernE_none_q_lt5 (e q : ℕ) (r : Option Bool × ℕ)
    (hr : r ∈ support (klein1DBernE e q)) (hnone : r.1 = none) : r.2 < 5 := by
  induction e generalizing q with
  | zero => simp only [klein1DBernE, support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone
  | succ e ih =>
    unfold klein1DBernE at hr
    by_cases hq : q < 1
    · simp only [hq, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
    · simp only [hq, ↓reduceIte, support_bind, Set.mem_iUnion] at hr
      rcases hr with ⟨_, _, _, _, hr⟩
      split_ifs at hr
      · exact ih (q - 1) hr
      · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone

private theorem klein1DBernK_none_q_lt5 (k : ℕ) :
    ∀ q r, r ∈ support (klein1DBernK k q) → r.1 = none → r.2 < 5 := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro r hr hnone; unfold klein1DBernK at hr
    by_cases hq : q < 2
    · simp only [hq, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
    · simp only [hq, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
      rcases hr with ⟨_, _, hr⟩
      split_ifs at hr
      · exact ih (q - 2) (by omega) r hr hnone
      · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone
      · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone

private theorem klein1DVN_none_q_lt5 (p_frac : ℕ) :
    ∀ q k r, r ∈ support (klein1DVN p_frac k q) → r.1 = none → r.2 < 5 := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro k r hr hnone; unfold klein1DVN at hr
    by_cases hq : q < 1
    · simp only [hq, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
    · simp only [hq, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
      rcases hr with ⟨u1, _, hr⟩
      split_ifs at hr
      · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone
      · exact ih (q - 1) (by omega) 2 r hr hnone
      · simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨_, _, hr⟩
        split_ifs at hr
        · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone
        · exact ih (q - 1) (by omega) 3 r hr hnone
      · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone
      · simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨res, hres, hr⟩
        cases h1 : res.1 with
        | none => rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
                  exact klein1DBernK_none_q_lt5 k (q - 1) res hres h1
        | some b => rw [h1] at hr; cases b with
          | false => simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone
          | true => exact ih (min res.2 (q - 1)) (by omega) (k + 1) r hr hnone

/-- When `|z_base| + 3 * 2^16 < 2^56`, `klein1DModel` NEVER fails `[-2^56, 2^56)`,
so `r.1 = none → r.2 < 5` AND every accepted `some z` satisfies `|z - z_base| ≤ 3 * 2^16`! -/
theorem klein1DModel_none_q_lt5 {p : KleinCoordParam} (c_fp : ℕ) {z_base : ℤ}
    (hzb : |(z_base : ℝ)| + 3 * (2 : ℝ) ^ 16 < (2 : ℝ) ^ 56) :
    ∀ q r, r ∈ support (klein1DModel p c_fp z_base q) →
      (r.1 = none → r.2 < 5) ∧ (∀ z, r.1 = some z → |(z : ℝ) - (z_base : ℝ)| ≤ 3 * (2 : ℝ) ^ 16) := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro r hr; unfold klein1DModel at hr
    by_cases hq : q < 5
    · simp only [hq, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨fun _ => hq, fun _ h => by cases h⟩
    · simp only [hq, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
      rcases hr with ⟨w0, _, hr⟩
      by_cases hw0 : w0.toNat % 2 ^ 24 = 0
      · simp only [hw0, ↓reduceIte] at hr; exact ih (q - 5) (by omega) r hr
      · simp only [hw0, ↓reduceIte, support_bind, Set.mem_iUnion] at hr
        rcases hr with ⟨w2, _, hr⟩
        set prop := kleinProposalEval p c_fp z_base w0 w2
        by_cases he : 96 ≤ prop.eInt
        · simp only [he, ↓reduceIte] at hr; exact ih (q - 5) (by omega) r hr
        · simp only [he, ↓reduceIte, support_bind, Set.mem_iUnion] at hr
          rcases hr with ⟨re, hre, hr⟩
          cases hre1 : re.1 with
          | none =>
            rw [hre1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
            exact ⟨fun _ => klein1DBernE_none_q_lt5 prop.eInt (q - 5) re hre hre1, fun _ h => by cases h⟩
          | some be =>
            rw [hre1] at hr; cases be with
            | false => exact ih (min re.2 (q - 5)) (by omega) r hr
            | true =>
              simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨rvn, hrvn, hr⟩
              cases hrvn1 : rvn.1 with
              | none =>
                rw [hrvn1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
                exact ⟨fun _ => klein1DVN_none_q_lt5 prop.pFrac (min re.2 (q - 5)) 1 rvn hrvn hrvn1, fun _ h => by cases h⟩
              | some bvn =>
                rw [hrvn1] at hr; cases bvn with
                | false => exact ih (min rvn.2 (q - 5)) (by omega) r hr
                | true =>
                  have hG23 : prop.G ≤ 23 := by have := ctzNat_lt hw0; dsimp only [prop, kleinProposalEval, ctz24]; omega
                  have hdiff : |(prop.zCand : ℝ) - (z_base : ℝ)| ≤ 3 * (2 : ℝ) ^ 16 := by
                    have hr_lt : (w2.toNat / 2) % 2 ^ p.m_j < 2 ^ p.m_j := Nat.mod_lt _ (by positivity)
                    have hm13 : p.m_j ≤ 13 := p.hm_j
                    have hy_le : prop.y + 1 ≤ 24 * 2 ^ 13 := by
                      have hpow : 2 ^ p.m_j ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hm13
                      have h1 : prop.G * 2 ^ p.m_j ≤ 23 * 2 ^ p.m_j := Nat.mul_le_mul_right _ hG23
                      dsimp only [prop, kleinProposalEval] at h1 ⊢; omega
                    have h3216 : (24 * 2 ^ 13 : ℝ) = 3 * (2 : ℝ) ^ 16 := by norm_num
                    have hcand : prop.zCand = if !prop.sBit then z_base - (prop.y : ℤ) else z_base + (prop.y : ℤ) + 1 := rfl
                    rw [hcand]; split_ifs
                    · rw [show ((z_base - (prop.y : ℤ) : ℤ) : ℝ) - (z_base : ℝ) = -(prop.y : ℝ) by push_cast; ring,
                          abs_neg, abs_of_nonneg (Nat.cast_nonneg _), ← h3216]
                      exact_mod_cast (show prop.y ≤ 24 * 2 ^ 13 by omega)
                    · rw [show ((z_base + (prop.y : ℤ) + 1 : ℤ) : ℝ) - (z_base : ℝ) = ((prop.y + 1 : ℕ) : ℝ) by push_cast; ring,
                          abs_of_nonneg (Nat.cast_nonneg _), ← h3216]
                      exact_mod_cast hy_le
                  have hinrg : -(2 ^ 56 : ℤ) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 := by
                    have htri := abs_add_le ((prop.zCand : ℝ) - (z_base : ℝ)) (z_base : ℝ)
                    rw [sub_add_cancel] at htri
                    have habs : |(prop.zCand : ℝ)| < (2 : ℝ) ^ 56 := by linarith only [htri, hdiff, hzb]
                    have ⟨hlo, hhi⟩ := abs_lt.mp habs
                    exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩
                  simp only [hinrg.1, hinrg.2, and_self, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr
                  rw [hr]
                  refine ⟨(fun h => by cases h), (fun z hz => ?_)⟩
                  cases hz; exact hdiff

end Submission.Tower
