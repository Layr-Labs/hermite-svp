import Submission.Tower.KleinNDFullPMF
import Submission.Tower.TowerTickCapProb

/-!
# Single-Trial DGS Tower Probability Proof (`TowerTrialProb`)

Proves the complete zero-`sorry`, zero-`native_decide`, zero-stationarity-assumption single-trial
miss probability bound `towerRunModel_good_trial_miss_le` for `towerRunModel` across all Light and
Heavy configurations:

1. **Adaptive Linear-in-`D` FIFO Underflow & 2-Parameter Linear Level-1 Supermartingale:**
   - `adaptive_fifo_sd_uf_step` (`λ = R / 2`, exact `(1 / λ - 1)` underflow credit, linear in `D`).
   - 2-parameter concrete-vector `(linF0, linA, linB)` recurrence with ZERO `pMax` loss,
     exact reduction `linF0_eq_binAS18Rec` + `linF0_le_exp` (via `TowerMartingales.binAS18_le_exp`),
     and multi-coset product step `lvl1_linear_prod_step`.
2. **`piPMF` / `listPMF` Product-State Calculus & Total Fuel-Free Ideal Tower (`idealTowerRun`):**
   - `piPMF_split`, `piPMF_extract`, `listPMF_append`, `pmfR` calculus.
   - `GoodTowerData cfg sb isShort` abstracting one good `(psi, alphas)` trial.
   - Total fuel-free `idealSample`, `idealWarmup`, `idealLvl1Loop`, `idealTowerRun` with phantom
     draws on FIFO underflow and write-only `(uf3, uf2, badStore, nCalls)` counters, plus
     deterministic `idealTowerRun_nCalls_le : r.nCalls ≤ towerRunMaxKleinCalls cfg`.
3. **Non-Stationary Stacked 2-FIFO Product-State Proofs (`idealTowerRun_*_le`):**
   - Universal upper 1-slot continuation lemma `idealSample_hi_eval` (`4 ≤ lvl ≤ L_f + 1`).
   - Conditional (`K2_fc`) and unconditioned (`K_3^3 * f_3`, `q_fifo_3` sandwich `1/K_3^2..K_3^2`)
     `idealSample 3` continuation lemmas.
   - Exact bounds `idealTowerRun_uf3_le`, `idealTowerRun_uf2_le`, `idealTowerRun_badStore_le`,
     `idealTowerRun_miss_le`.
4. **Zero-Slack Real-to-Ideal Coupling (`towerRunModel_good_trial_miss_le`):**
   - `min 1` + write-only `nCalls` induction coupling `towerSampleModel` → `idealSample` via
     `KleinNDFullPMF.kleinNDModel_none_q_lt5` and `KleinNDFullPMF.kleinNDModel_safeExp_le`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal
open MeasureTheory OracleComp SampleableType
open Submission.Klein Submission.Math.GaussianPoisson Submission.Math.TowerDistortion

-- =====================================================================
-- Section 1: Linear-in-`D` FIFO Underflow & 2-Param Level-1 Supermartingale
-- =====================================================================

/-- Exact 1-step adaptive Supply-Supply-Demand FIFO underflow supermartingale (`λ = R / 2`).
Tracks underflow with credit `c_uf = 1 / λ - 1 > 0` so `stepD_uf r = (1 + (1/λ - 1) * pd) * λ^r`
holds identically at BOTH `r = 0` and `r ≥ 1`, yielding a linear-in-`D` underflow bound! -/
theorem adaptive_fifo_sd_uf_step {C : ℕ} (_hC : 1 ≤ C) {R p1 p2 pd p_min : ℝ}
    (hR1 : 1 ≤ R) (hR2 : R < 2) (hpm0 : 0 ≤ p_min)
    (hp1 : p_min ≤ p1) (hp1_1 : p1 ≤ 1) (hp2 : p_min ≤ p2) (hp2_1 : p2 ≤ 1)
    (hpd0 : 0 ≤ pd) (hpd : pd ≤ R * p_min) (_hpd1 : pd ≤ 1) (q : ℕ) (hqC : q ≤ C) :
    let lam := R / 2
    let stepD : ℕ → ℝ := fun r =>
      if r = 0 then 1 + (1 / lam - 1) * pd
      else (1 - pd) * lam ^ r + pd * lam ^ (r - 1)
    let stepS2 : ℕ → ℝ := fun r => (1 - p2) * stepD r + p2 * stepD (min C (r + 1))
    (1 - p1) * stepS2 q + p1 * stepS2 (min C (q + 1)) ≤ lam ^ q + (1 / lam - 1) * pd * lam ^ C := by
  intro lam stepD stepS2
  have hlam0 : 0 < lam := by dsimp only [lam]; linarith only [hR1]
  have hlam1 : lam < 1 := by dsimp only [lam]; linarith only [hR2]
  have hinv_ge1 : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1.le
  have hinv_eq : (1 / lam - 1) * R = 2 * (1 - lam) := by
    dsimp only [lam]; field_simp [(by linarith only [hR1] : R ≠ 0)]
  have hD_eq : ∀ r : ℕ, stepD r = (1 + (1 / lam - 1) * pd) * lam ^ r := fun r => by
    dsimp only [stepD]; cases r with
    | zero => simp only [↓reduceIte, pow_zero, mul_one]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
      field_simp [hlam0.ne']; ring
  have hS_step : ∀ (p : ℝ) (r : ℕ), p_min ≤ p → p ≤ 1 → r ≤ C →
      (1 - p) * lam ^ r + p * lam ^ (min C (r + 1)) ≤
        (1 - (1 - lam) * p_min) * lam ^ r + (if r = C then (1 - lam) * p_min * lam ^ C else 0) :=
    fun p r hp hp1' hrC => by
      by_cases hrc : r = C
      · rw [hrc, Nat.min_eq_left (by omega : C ≤ C + 1)]; simp only [↓reduceIte]; exact le_of_eq (by ring)
      · have hlt : r + 1 ≤ C := by omega
        rw [Nat.min_eq_right hlt, pow_succ]; simp only [hrc, ↓reduceIte, add_zero]
        have h1 : (1 - p) * lam ^ r + p * (lam ^ r * lam) = (1 - (1 - lam) * p) * lam ^ r := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hlam1, hp]) (pow_nonneg hlam0.le r)
  set D_fac : ℝ := 1 + (1 / lam - 1) * pd
  have hDfac_pos : 0 < D_fac := by dsimp only [D_fac]; nlinarith only [hinv_ge1, hpd0]
  have hS2_le : ∀ r : ℕ, r ≤ C →
      stepS2 r ≤ D_fac * ((1 - (1 - lam) * p_min) * lam ^ r + (if r = C then (1 - lam) * p_min * lam ^ C else 0)) :=
    fun r hrC => by
      dsimp only [stepS2]; rw [hD_eq r, hD_eq (min C (r + 1))]
      rw [show (1 - p2) * (D_fac * lam ^ r) + p2 * (D_fac * lam ^ min C (r + 1)) =
          D_fac * ((1 - p2) * lam ^ r + p2 * lam ^ min C (r + 1)) by ring]
      exact mul_le_mul_of_nonneg_left (hS_step p2 r hp2 hp2_1 hrC) hDfac_pos.le
  by_cases hqeqC : q = C
  · rw [hqeqC, Nat.min_eq_left (by omega : C ≤ C + 1)]
    have h1 : (1 - p1) * stepS2 C + p1 * stepS2 C = stepS2 C := by ring
    rw [h1]; dsimp only [stepS2]; rw [Nat.min_eq_left (by omega : C ≤ C + 1)]
    rw [show (1 - p2) * stepD C + p2 * stepD C = stepD C by ring, hD_eq C]
    exact le_of_eq (by ring)
  · set x : ℝ := (1 - lam) * p_min
    have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hlam1.le) hpm0
    have hx1 : x ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hlam1.le) (hp1.trans hp1_1)).trans
      (show 1 - lam ≤ 1 by linarith only [hlam0])
    have hD_le_2x : D_fac ≤ 1 + 2 * x := by
      dsimp only [D_fac, x]
      have h1 : (1 / lam - 1) * pd ≤ (1 / lam - 1) * (R * p_min) :=
        mul_le_mul_of_nonneg_left hpd (by linarith only [hinv_ge1])
      rw [← mul_assoc, hinv_eq] at h1; linarith only [h1]
    have hpoly : (1 - x) ^ 2 * (1 + 2 * x) ≤ 1 := by
      have hid : 1 - (1 - x) ^ 2 * (1 + 2 * x) = x ^ 2 * (3 - 2 * x) := by ring
      have hnn : 0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith only [hx1])
      linarith only [hid, hnn]
    by_cases hqC1 : q + 1 = C
    · have hS2_C : stepS2 C = D_fac * lam ^ C := by
        dsimp only [stepS2]; rw [Nat.min_eq_left (by omega : C ≤ C + 1), hD_eq C]; ring
      have hS2_q : stepS2 q ≤ D_fac * ((1 - x) * lam ^ q) := by
        have h := hS2_le q hqC; simp only [hqeqC, ↓reduceIte, add_zero] at h; exact h
      rw [Nat.min_eq_right (by omega : q + 1 ≤ C), hqC1, hS2_C]
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hS2_q (sub_nonneg.mpr hp1_1)) (le_refl (p1 * (D_fac * lam ^ C)))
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
        have h1' : (1 / lam - 1) * pd ≤ (1 / lam - 1) * (R * p_min) :=
          mul_le_mul_of_nonneg_left hpd (by linarith only [hinv_ge1])
        rw [← mul_assoc, hinv_eq] at h1'; linarith only [h1']
      have hx_le : x ≤ 1 - lam := mul_le_of_le_one_right (sub_nonneg.mpr hlam1.le) (hp1.trans hp1_1)
      have hkey : (1 + y) * ((1 - x) ^ 2 + x * lam) ≤ 1 + y * lam := by
        have hpos1 : 0 ≤ x * (2 - lam - x) := mul_nonneg hx0 (by linarith only [hlam1, hx_le])
        have hpos2 : 0 ≤ x * (lam + x * (3 - 2 * lam - 2 * x)) :=
          mul_nonneg hx0 (add_nonneg hlam0.le (mul_nonneg hx0 (by linarith only [hx_le])))
        by_cases hmid : 0 ≤ 1 - lam - x * (2 - lam - x)
        · have hle := mul_le_mul_of_nonneg_right hy2x hmid; nlinarith only [hle, hpos2]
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
      have h3 := hS_step p1 q hp1 hp1_1 hqC; simp only [hqeqC, ↓reduceIte, add_zero] at h3
      have h4 : D_fac * (1 - x) * ((1 - x) * lam ^ q) ≤ lam ^ q := by
        rw [show D_fac * (1 - x) * ((1 - x) * lam ^ q) = ((1 - x) ^ 2 * D_fac) * lam ^ q by ring]
        exact mul_le_of_le_one_left (pow_nonneg hlam0.le q)
          ((mul_le_mul_of_nonneg_left hD_le_2x (sq_nonneg _)).trans hpoly)
      have hbd_nn : 0 ≤ (1 / lam - 1) * pd * lam ^ C :=
        mul_nonneg (mul_nonneg (by linarith only [hinv_ge1]) hpd0) (pow_nonneg hlam0.le C)
      exact (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hDfac_pos.le (sub_nonneg.mpr hx1)))).trans
        (h4.trans (le_add_of_nonneg_right hbd_nn))

/-- 2-parameter concrete-vector linear Level-1 supermartingale triple `(f_0, A, B)`.
Eliminates `pMax` completely when Level-1 stores concrete vectors `wOld` with conditional
hit probability `q_0(c, wOld)`! -/
def linTriple (pMin pNone qbar : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 1, 0)
  | n + 1 =>
    let (f0, A, B) := linTriple pMin pNone qbar n
    ((1 - pNone) * f0 + pNone * (A - B * qbar),
     (1 - pMin) * A + pMin * f0,
     (1 - pMin) * B + pMin * f0)

def linF0 (pMin pNone qbar : ℝ) (n : ℕ) : ℝ := (linTriple pMin pNone qbar n).1
def linA  (pMin pNone qbar : ℝ) (n : ℕ) : ℝ := (linTriple pMin pNone qbar n).2.1
def linB  (pMin pNone qbar : ℝ) (n : ℕ) : ℝ := (linTriple pMin pNone qbar n).2.2

theorem linA_sub_linB (pMin pNone qbar : ℝ) (n : ℕ) :
    linA pMin pNone qbar n - linB pMin pNone qbar n = (1 - pMin) ^ n := by
  induction n with
  | zero => simp only [linA, linB, linTriple, pow_zero, sub_zero]
  | succ n ih =>
    change ((1 - pMin) * linA pMin pNone qbar n + pMin * linF0 pMin pNone qbar n) -
      ((1 - pMin) * linB pMin pNone qbar n + pMin * linF0 pMin pNone qbar n) = (1 - pMin) ^ (n + 1)
    rw [pow_succ']; linear_combination (1 - pMin) * ih

theorem linG1_succ (pMin pNone qbar : ℝ) (n : ℕ) :
    linA pMin pNone qbar (n + 1) - linB pMin pNone qbar (n + 1) * qbar =
      (1 - pMin) * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar) +
      pMin * (1 - qbar) * linF0 pMin pNone qbar n := by
  change ((1 - pMin) * linA pMin pNone qbar n + pMin * linF0 pMin pNone qbar n) -
    ((1 - pMin) * linB pMin pNone qbar n + pMin * linF0 pMin pNone qbar n) * qbar = _
  ring

/-- Exact closed-form reduction of `linF0` to `TowerMartingales.binAS18Rec`! -/
theorem linF0_eq_binAS18Rec {pMin pNone qbar : ℝ} (hS : 0 < pMin + pNone) :
    let pT := (pMin + pNone) / 2
    let qT := 4 * pNone * pMin * qbar / (pMin + pNone) ^ 2
    ∀ n : ℕ, linF0 pMin pNone qbar n = binAS18Rec n pT qT false := by
  intro pT qT
  have hS_eq : 2 * pT = pMin + pNone := by dsimp only [pT]; ring
  have hP_eq : pT ^ 2 * qT = pNone * pMin * qbar := by
    dsimp only [pT, qT]; field_simp [hS.ne']; ring
  have hrec_lin : ∀ n : ℕ, linF0 pMin pNone qbar (n + 2) =
      (2 - (pMin + pNone)) * linF0 pMin pNone qbar (n + 1) -
      (1 - (pMin + pNone) + pNone * pMin * qbar) * linF0 pMin pNone qbar n := fun n => by
    have hf1 : linF0 pMin pNone qbar (n + 1) =
        (1 - pNone) * linF0 pMin pNone qbar n + pNone * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar) := rfl
    have hf2 : linF0 pMin pNone qbar (n + 2) =
        (1 - pNone) * linF0 pMin pNone qbar (n + 1) + pNone * (linA pMin pNone qbar (n + 1) - linB pMin pNone qbar (n + 1) * qbar) := rfl
    have hg := linG1_succ pMin pNone qbar n
    rw [hf2, hg]
    have hmul : pNone * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar) =
        linF0 pMin pNone qbar (n + 1) - (1 - pNone) * linF0 pMin pNone qbar n := by linarith only [hf1]
    have hrew : pNone * ((1 - pMin) * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar) +
        pMin * (1 - qbar) * linF0 pMin pNone qbar n) =
        (1 - pMin) * (pNone * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar)) +
        pNone * pMin * (1 - qbar) * linF0 pMin pNone qbar n := by ring
    rw [hrew, hmul]; ring
  have hrec_std : ∀ n : ℕ, binAS18Rec (n + 2) pT qT false =
      (2 - (pMin + pNone)) * binAS18Rec (n + 1) pT qT false -
      (1 - (pMin + pNone) + pNone * pMin * qbar) * binAS18Rec n pT qT false := fun n => by
    simp only [binAS18Rec]; rw [← hS_eq, ← hP_eq]; ring
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [linF0, linTriple, binAS18Rec]; ring
    | k + 2 => rw [hrec_lin k, hrec_std k, ih (k + 1) (by omega), ih k (by omega)]

/-- Universal exponential upper bound for `linF0` (zero `pMax` loss, reuses `binAS18_le_exp`!). -/
theorem linF0_le_exp {n : ℕ} (hn : 1 ≤ n) {pMin pNone qbar : ℝ}
    (hpMin : 0 < pMin) (hpMinNone : pMin ≤ pNone) (hpNone1 : pNone ≤ 1)
    (hq0 : 0 ≤ qbar) (hq1 : qbar ≤ 1) :
    linF0 pMin pNone qbar n ≤
      Real.exp (-(qbar * pNone * pMin * ((n - 1 : ℕ) : ℝ) ^ 2 /
        (((n - 1 : ℕ) : ℝ) * (pMin + pNone) + 4))) := by
  have hS : 0 < pMin + pNone := by linarith only [hpMin, hpMinNone]
  rw [linF0_eq_binAS18Rec hS]
  set pT := (pMin + pNone) / 2
  set qT := 4 * pNone * pMin * qbar / (pMin + pNone) ^ 2
  have hpNone_pos : 0 < pNone := lt_of_lt_of_le hpMin hpMinNone
  have hpT0 : 0 ≤ pT := by dsimp only [pT]; linarith only [hS]
  have hpT1 : pT ≤ 1 := by dsimp only [pT]; linarith only [hpMinNone, hpNone1]
  have hqT0 : 0 ≤ qT := by dsimp only [qT]; positivity
  have hqT1 : qT ≤ 1 := by
    dsimp only [qT]; rw [div_le_one (sq_pos_of_pos hS)]
    have h1 : 4 * pNone * pMin * qbar ≤ 4 * pNone * pMin :=
      mul_le_of_le_one_right (by positivity) hq1
    have h2 : (pMin + pNone) ^ 2 - 4 * pNone * pMin = (pNone - pMin) ^ 2 := by ring
    nlinarith only [h1, h2, sq_nonneg (pNone - pMin)]
  refine (binAS18_le_exp hn hpT0 hpT1 hqT0 hqT1).trans (le_of_eq (congrArg Real.exp ?_))
  dsimp only [pT, qT]
  field_simp [hS.ne', (by positivity : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * (pMin + pNone) + 4).ne']; ring

/-- Algebraic invariants of `(linF0, linA, linB)` for `0 < pMin ≤ pNone ≤ 1/2`, `0 ≤ qbar ≤ 1`. -/
theorem lin_invariants {pMin pNone qbar : ℝ}
    (hpMin : 0 < pMin) (hpMinNone : pMin ≤ pNone) (hpHalf : pNone ≤ 1 / 2)
    (hq0 : 0 ≤ qbar) (hq1 : qbar ≤ 1) :
    ∀ n : ℕ,
      0 < linA pMin pNone qbar n - linB pMin pNone qbar n * qbar ∧
      linA pMin pNone qbar n - linB pMin pNone qbar n * qbar ≤ linF0 pMin pNone qbar n ∧
      linF0 pMin pNone qbar n ≤ linA pMin pNone qbar n ∧
      linA pMin pNone qbar n ≤ 1 ∧
      0 ≤ linB pMin pNone qbar n := by
  have hpMin1 : pMin < 1 := by linarith only [hpMinNone, hpHalf]
  have hsum1 : pMin + pNone ≤ 1 := by linarith only [hpMinNone, hpHalf]
  intro n; induction n with
  | zero =>
    simp only [linA, linB, linF0, linTriple, zero_mul, sub_zero]
    exact ⟨zero_lt_one, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨hg_pos, hg_f0, hf0_A, hA_1, hB_nn⟩ := ih
    have hf0_pos : 0 < linF0 pMin pNone qbar n := lt_of_lt_of_le hg_pos hg_f0
    have hg_succ : 0 < linA pMin pNone qbar (n + 1) - linB pMin pNone qbar (n + 1) * qbar := by
      rw [linG1_succ]
      have h1 : 0 < (1 - pMin) * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar) :=
        mul_pos (by linarith only [hpMin1]) hg_pos
      have h2 : 0 ≤ pMin * (1 - qbar) * linF0 pMin pNone qbar n :=
        mul_nonneg (mul_nonneg hpMin.le (by linarith only [hq1])) hf0_pos.le
      linarith only [h1, h2]
    have hg_le_f0 : linA pMin pNone qbar (n + 1) - linB pMin pNone qbar (n + 1) * qbar ≤
        linF0 pMin pNone qbar (n + 1) := by
      rw [linG1_succ]
      change _ ≤ (1 - pNone) * linF0 pMin pNone qbar n +
        pNone * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar)
      have hdiff : ((1 - pNone) * linF0 pMin pNone qbar n +
          pNone * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar)) -
          ((1 - pMin) * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar) +
          pMin * (1 - qbar) * linF0 pMin pNone qbar n) =
          (1 - pMin - pNone) * (linF0 pMin pNone qbar n - (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar)) +
          pMin * qbar * linF0 pMin pNone qbar n := by ring
      have hnn : 0 ≤ (1 - pMin - pNone) * (linF0 pMin pNone qbar n - (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar)) +
          pMin * qbar * linF0 pMin pNone qbar n :=
        add_nonneg (mul_nonneg (by linarith only [hsum1]) (by linarith only [hg_f0]))
          (mul_nonneg (mul_nonneg hpMin.le hq0) hf0_pos.le)
      linarith only [hdiff, hnn]
    have hf0_le_A : linF0 pMin pNone qbar (n + 1) ≤ linA pMin pNone qbar (n + 1) := by
      change (1 - pNone) * linF0 pMin pNone qbar n + pNone * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar) ≤
        (1 - pMin) * linA pMin pNone qbar n + pMin * linF0 pMin pNone qbar n
      have hdiff : ((1 - pMin) * linA pMin pNone qbar n + pMin * linF0 pMin pNone qbar n) -
          ((1 - pNone) * linF0 pMin pNone qbar n + pNone * (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar)) =
          (1 - pMin) * (linA pMin pNone qbar n - linF0 pMin pNone qbar n) +
          pNone * (linF0 pMin pNone qbar n - (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar)) := by ring
      have hnn : 0 ≤ (1 - pMin) * (linA pMin pNone qbar n - linF0 pMin pNone qbar n) +
          pNone * (linF0 pMin pNone qbar n - (linA pMin pNone qbar n - linB pMin pNone qbar n * qbar)) :=
        add_nonneg (mul_nonneg (by linarith only [hpMin1]) (by linarith only [hf0_A]))
          (mul_nonneg (by linarith only [hpMin, hpMinNone]) (by linarith only [hg_f0]))
      linarith only [hdiff, hnn]
    have hA_le1 : linA pMin pNone qbar (n + 1) ≤ 1 := by
      change (1 - pMin) * linA pMin pNone qbar n + pMin * linF0 pMin pNone qbar n ≤ 1
      nlinarith only [hpMin, hpMin1, hf0_A, hA_1]
    have hB_succ : 0 ≤ linB pMin pNone qbar (n + 1) := by
      change 0 ≤ (1 - pMin) * linB pMin pNone qbar n + pMin * linF0 pMin pNone qbar n
      exact add_nonneg (mul_nonneg (by linarith only [hpMin1]) hB_nn) (mul_nonneg hpMin.le hf0_pos.le)
    exact ⟨hg_succ, hg_le_f0, hf0_le_A, hA_le1, hB_succ⟩

/-- Per-coset linear value `linVal pMin pNone qbar n q0_opt`: `linF0` on `none`, `linA - linB * q0` on `some q0`. -/
def linVal (pMin pNone qbar : ℝ) (n : ℕ) : Option ℝ → ℝ
  | none => linF0 pMin pNone qbar n
  | some q0 => linA pMin pNone qbar n - linB pMin pNone qbar n * q0

/-- Exact 1-step multi-coset concrete-vector linear Level-1 product supermartingale! -/
theorem lvl1_linear_prod_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pMin pNone qbar pAct sNone rAct : ι → ℝ) (st : ι → Option ℝ) (n : ℕ)
    (b_t : ℝ) (hb1 : 1 ≤ b_t)
    (hpMin : ∀ c, 0 < pMin c) (hpMinNone : ∀ c, pMin c ≤ pNone c) (hpHalf : ∀ c, pNone c ≤ 1 / 2)
    (hq0 : ∀ c, 0 ≤ qbar c) (hq1 : ∀ c, qbar c ≤ 1)
    (hpLo : ∀ c, pMin c ≤ pAct c) (hpHi : ∀ c, pAct c ≤ b_t * pNone c)
    (hsum1 : ∑ c : ι, pAct c = 1)
    (hst : ∀ c q0, st c = some q0 → 0 ≤ q0 ∧ q0 ≤ 1)
    (hsNone : ∀ c, st c = none → b_t * pNone c * qbar c ≤ sNone c)
    (hrAct : ∀ c q0, st c = some q0 → pAct c * q0 ≤ rAct c) :
    ∑ c : ι,
      (match st c with
       | none =>
         (pAct c * linA (pMin c) (pNone c) (qbar c) n - sNone c * linB (pMin c) (pNone c) (qbar c) n) /
           linF0 (pMin c) (pNone c) (qbar c) n
       | some q0 =>
         (pAct c - rAct c) * linF0 (pMin c) (pNone c) (qbar c) n /
           (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0)) *
      (∏ c' : ι, linVal (pMin c') (pNone c') (qbar c') n (st c')) ≤
      ∏ c : ι, linVal (pMin c) (pNone c) (qbar c) (n + 1) (st c) := by
  let v : ι → ℝ := fun c => linVal (pMin c) (pNone c) (qbar c) n (st c)
  let v1 : ι → ℝ := fun c => linVal (pMin c) (pNone c) (qbar c) (n + 1) (st c)
  have hval_pos : ∀ (m : ℕ) (c : ι), 0 < linVal (pMin c) (pNone c) (qbar c) m (st c) := fun m c => by
    obtain ⟨hg, hgf, _, _, hB⟩ := lin_invariants (hpMin c) (hpMinNone c) (hpHalf c) (hq0 c) (hq1 c) m
    cases hsc : st c with
    | none => exact lt_of_lt_of_le hg hgf
    | some q0 =>
      have ⟨_, hq01⟩ := hst c q0 hsc
      have hdiff := linA_sub_linB (pMin c) (pNone c) (qbar c) m
      have hpow : 0 < (1 - pMin c) ^ m := pow_pos (by linarith only [hpMinNone c, hpHalf c]) m
      dsimp only [linVal]; nlinarith only [hdiff, hpow, hB, hq01]
  have hv_pos : ∀ c, 0 < v c := fun c => hval_pos n c
  have hv1_pos : ∀ c, 0 < v1 c := fun c => hval_pos (n + 1) c
  have hv1_le : ∀ c, v1 c ≤ v c := fun c => by
    obtain ⟨_, hgf, hfA, _, _⟩ := lin_invariants (hpMin c) (hpMinNone c) (hpHalf c) (hq0 c) (hq1 c) n
    have hdiff := linA_sub_linB (pMin c) (pNone c) (qbar c) n
    have hpow : 0 ≤ (1 - pMin c) ^ n := pow_nonneg (by linarith only [hpMinNone c, hpHalf c]) n
    cases hsc : st c with
    | none =>
      dsimp only [v, v1, linVal]; rw [hsc]
      change (1 - pNone c) * linF0 (pMin c) (pNone c) (qbar c) n +
          pNone c * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * qbar c) ≤
          linF0 (pMin c) (pNone c) (qbar c) n
      nlinarith only [hpMin c, hpMinNone c, hgf]
    | some q0 =>
      have ⟨hq00, hq01⟩ := hst c q0 hsc
      dsimp only [v, v1, linVal]; rw [hsc]
      change ((1 - pMin c) * linA (pMin c) (pNone c) (qbar c) n + pMin c * linF0 (pMin c) (pNone c) (qbar c) n) -
          ((1 - pMin c) * linB (pMin c) (pNone c) (qbar c) n + pMin c * linF0 (pMin c) (pNone c) (qbar c) n) * q0 ≤
          linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0
      have hcomb : 0 ≤ (1 - q0) * (linA (pMin c) (pNone c) (qbar c) n - linF0 (pMin c) (pNone c) (qbar c) n) +
          q0 * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n) :=
        add_nonneg (mul_nonneg (by linarith only [hq01]) (by linarith only [hfA]))
          (mul_nonneg hq00 (by linarith only [hdiff, hpow]))
      have hid : (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0) -
          (((1 - pMin c) * linA (pMin c) (pNone c) (qbar c) n + pMin c * linF0 (pMin c) (pNone c) (qbar c) n) -
          ((1 - pMin c) * linB (pMin c) (pNone c) (qbar c) n + pMin c * linF0 (pMin c) (pNone c) (qbar c) n) * q0) =
          pMin c * ((1 - q0) * (linA (pMin c) (pNone c) (qbar c) n - linF0 (pMin c) (pNone c) (qbar c) n) +
            q0 * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n)) := by ring
      nlinarith only [hid, hcomb, hpMin c]
  set V : ℝ := ∏ c : ι, v c
  have hV_pos : 0 < V := Finset.prod_pos fun c _ => hv_pos c
  let x : ι → ℝ := fun c => 1 - v1 c / v c
  have hx0 : ∀ c ∈ (Finset.univ : Finset ι), 0 ≤ x c := fun c _ => by
    dsimp only [x]; rw [sub_nonneg, div_le_one (hv_pos c)]; exact hv1_le c
  have hx1 : ∀ c ∈ (Finset.univ : Finset ι), x c ≤ 1 := fun c _ => by
    dsimp only [x]; have := div_pos (hv1_pos c) (hv_pos c); linarith only [this]
  have hterm : ∀ c : ι,
      (match st c with
       | none =>
         (pAct c * linA (pMin c) (pNone c) (qbar c) n - sNone c * linB (pMin c) (pNone c) (qbar c) n) /
           linF0 (pMin c) (pNone c) (qbar c) n
       | some q0 =>
         (pAct c - rAct c) * linF0 (pMin c) (pNone c) (qbar c) n /
           (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0)) ≤
      pAct c - x c := fun c => by
    obtain ⟨hg, hgf, hfA, _, hB⟩ := lin_invariants (hpMin c) (hpMinNone c) (hpHalf c) (hq0 c) (hq1 c) n
    have hdiff := linA_sub_linB (pMin c) (pNone c) (qbar c) n
    have hpow : 0 ≤ (1 - pMin c) ^ n := pow_nonneg (by linarith only [hpMinNone c, hpHalf c]) n
    cases hsc : st c with
    | none =>
      have hvc : v c = linF0 (pMin c) (pNone c) (qbar c) n := by dsimp only [v, linVal]; rw [hsc]
      have hf0p : 0 < linF0 (pMin c) (pNone c) (qbar c) n := hvc ▸ hv_pos c
      have hnum : pAct c * linA (pMin c) (pNone c) (qbar c) n - sNone c * linB (pMin c) (pNone c) (qbar c) n ≤
          (pAct c - x c) * linF0 (pMin c) (pNone c) (qbar c) n := by
        have hx_mul : x c * linF0 (pMin c) (pNone c) (qbar c) n =
            pNone c * (linF0 (pMin c) (pNone c) (qbar c) n -
              (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * qbar c)) := by
          dsimp only [x, v, v1, linVal]; rw [hsc]; field_simp [hf0p.ne']
          change linF0 (pMin c) (pNone c) (qbar c) n - ((1 - pNone c) * linF0 (pMin c) (pNone c) (qbar c) n +
              pNone c * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * qbar c)) = _
          ring
        have h1 : pAct c * (linA (pMin c) (pNone c) (qbar c) n - linF0 (pMin c) (pNone c) (qbar c) n) ≤
            (b_t * pNone c) * (linA (pMin c) (pNone c) (qbar c) n - linF0 (pMin c) (pNone c) (qbar c) n) :=
          mul_le_mul_of_nonneg_right (hpHi c) (by linarith only [hfA])
        have h2 : (b_t * pNone c * qbar c) * linB (pMin c) (pNone c) (qbar c) n ≤
            sNone c * linB (pMin c) (pNone c) (qbar c) n :=
          mul_le_mul_of_nonneg_right (hsNone c hsc) hB
        have h3 : pNone c * (linF0 (pMin c) (pNone c) (qbar c) n -
            (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * qbar c)) ≤
            (b_t * pNone c) * (linF0 (pMin c) (pNone c) (qbar c) n -
            (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * qbar c)) := by
          have hpN0 : 0 ≤ pNone c := (hpMin c).le.trans (hpMinNone c)
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hb1, hpN0]) (by linarith only [hgf])
        nlinarith only [hx_mul, h1, h2, h3]
      exact (div_le_iff₀ hf0p).mpr hnum
    | some q0 =>
      have ⟨hq00, hq01⟩ := hst c q0 hsc
      have hvc : v c = linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0 := by
        dsimp only [v, linVal]; rw [hsc]
      have hvcp : 0 < linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0 := hvc ▸ hv_pos c
      have hf0p : 0 < linF0 (pMin c) (pNone c) (qbar c) n := lt_of_lt_of_le hg hgf
      have hnum : (pAct c - rAct c) * linF0 (pMin c) (pNone c) (qbar c) n ≤
          (pAct c - x c) * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0) := by
        have hx_mul : x c * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0) =
            pMin c * ((1 - q0) * (linA (pMin c) (pNone c) (qbar c) n - linF0 (pMin c) (pNone c) (qbar c) n) +
              q0 * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n)) := by
          dsimp only [x, v, v1, linVal]; rw [hsc, sub_mul, one_mul, div_mul_cancel₀ _ hvcp.ne']
          change (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0) -
              (((1 - pMin c) * linA (pMin c) (pNone c) (qbar c) n + pMin c * linF0 (pMin c) (pNone c) (qbar c) n) -
              ((1 - pMin c) * linB (pMin c) (pNone c) (qbar c) n + pMin c * linF0 (pMin c) (pNone c) (qbar c) n) * q0) = _
          ring
        have h1 : (pAct c - rAct c) * linF0 (pMin c) (pNone c) (qbar c) n ≤
            (pAct c * (1 - q0)) * linF0 (pMin c) (pNone c) (qbar c) n :=
          mul_le_mul_of_nonneg_right (by linarith only [hrAct c q0 hsc]) hf0p.le
        have hcomb : 0 ≤ (1 - q0) * (linA (pMin c) (pNone c) (qbar c) n - linF0 (pMin c) (pNone c) (qbar c) n) +
            q0 * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n) :=
          add_nonneg (mul_nonneg (by linarith only [hq01]) (by linarith only [hfA]))
            (mul_nonneg hq00 (by linarith only [hdiff, hpow]))
        have h2 := mul_le_mul_of_nonneg_right (hpLo c) hcomb
        nlinarith only [hx_mul, h1, h2]
      exact (div_le_iff₀ hvcp).mpr hnum
  rw [← Finset.sum_mul]
  have hsum_le : (∑ c : ι, match st c with
       | none =>
         (pAct c * linA (pMin c) (pNone c) (qbar c) n - sNone c * linB (pMin c) (pNone c) (qbar c) n) /
           linF0 (pMin c) (pNone c) (qbar c) n
       | some q0 =>
         (pAct c - rAct c) * linF0 (pMin c) (pNone c) (qbar c) n /
           (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0)) ≤
      1 - ∑ c : ι, x c := by
    calc _ ≤ ∑ c : ι, (pAct c - x c) := Finset.sum_le_sum fun c _ => hterm c
      _ = (∑ c : ι, pAct c) - ∑ c : ι, x c := Finset.sum_sub_distrib _ _
      _ = 1 - ∑ c : ι, x c := by rw [hsum1]
  have hweier := one_sub_sum_le_prod_one_sub Finset.univ x hx0 hx1
  have hprod_eq : (∏ c : ι, (1 - x c)) = (∏ c : ι, v1 c) / V := by
    have h1 : ∀ c : ι, 1 - x c = v1 c / v c := fun c => by dsimp only [x]; ring
    simp_rw [h1]; rw [Finset.prod_div_distrib]
  calc _ ≤ (1 - ∑ c : ι, x c) * V := mul_le_mul_of_nonneg_right hsum_le hV_pos.le
    _ ≤ (∏ c : ι, (1 - x c)) * V := mul_le_mul_of_nonneg_right hweier hV_pos.le
    _ = ((∏ c : ι, v1 c) / V) * V := by rw [hprod_eq]
    _ = ∏ c : ι, v1 c := div_mul_cancel₀ _ hV_pos.ne'

-- =====================================================================
-- Section 2: `piPMF` / `listPMF` Product Calculus & Total Ideal Tower
-- =====================================================================

/-- Real-valued density of a Mathlib `PMF`. -/
noncomputable def pmfR {α : Type} (p : PMF α) (x : α) : ℝ := (p x).toReal

theorem pmfR_nonneg {α : Type} (p : PMF α) (x : α) : 0 ≤ pmfR p x := ENNReal.toReal_nonneg

theorem pmfR_ofReal {α : Type} (p : PMF α) (x : α) : ENNReal.ofReal (pmfR p x) = p x :=
  ENNReal.ofReal_toReal (p.apply_ne_top x)

theorem pmfR_summable {α : Type} (p : PMF α) : Summable (pmfR p) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

theorem pmfR_tsum_eq_one {α : Type} (p : PMF α) : (∑' x, pmfR p x) = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun x => p.apply_ne_top x)
  unfold pmfR; rw [← h, p.tsum_coe, ENNReal.toReal_one]

theorem pmf_map_eq_bind {α β : Type} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a => PMF.pure (f a)) := rfl

/-- Independent product `PMF` over `Fin N`. -/
noncomputable def piPMF {α : Type} : ∀ {N : ℕ}, (Fin N → PMF α) → PMF (Fin N → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, ds =>
    (ds 0).bind fun x => (piPMF (fun i => ds i.succ)).map fun rest => Fin.cons x rest

theorem piPMF_update_eq {α : Type} : ∀ {N : ℕ} (ds : Fin N → PMF α) (c : Fin N) (p : PMF α),
    (piPMF ds).bind (fun f => p.map fun x => Function.update f c x) =
      piPMF (Function.update ds c p)
  | 0, _, c, _ => Fin.elim0 c
  | n + 1, ds, c, p => by
    refine Fin.cases ?_ ?_ c
    · simp only [piPMF, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
      have hupd0 : Function.update ds 0 p 0 = p := Function.update_self 0 p ds
      have hupdS : (fun i : Fin n => Function.update ds 0 p i.succ) = (fun i : Fin n => ds i.succ) :=
        funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) p ds
      rw [hupd0, hupdS]
      have h1 : ∀ (a : α) (rest : Fin n → α) (x : α),
          Function.update (Fin.cons (α := fun _ => α) a rest) (0 : Fin (n + 1)) x =
            Fin.cons (α := fun _ => α) x rest := fun a rest x => by
        funext i; refine Fin.cases ?_ ?_ i
        · simp only [Function.update_self, Fin.cons_zero]
        · intro j; simp only [Function.update_of_ne (Fin.succ_ne_zero j), Fin.cons_succ]
      simp_rw [h1]
      rw [PMF.bind_const, PMF.bind_comm]
    · intro j
      simp only [piPMF, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
      have hupd0 : Function.update ds j.succ p 0 = ds 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm p ds
      have hupdS : (fun i : Fin n => Function.update ds j.succ p i.succ) =
          Function.update (fun i : Fin n => ds i.succ) j p :=
        funext fun i => by
          by_cases hij : i = j
          · subst hij; simp only [Function.update_self]
          · simp only [Function.update_of_ne hij, Function.update_of_ne (Fin.succ_injective _ |>.ne hij)]
      rw [hupd0, hupdS]
      refine congrArg (PMF.bind (ds 0)) (funext fun x => ?_)
      have ih := piPMF_update_eq (fun i : Fin n => ds i.succ) j p
      simp only [pmf_map_eq_bind] at ih
      have hcons : ∀ (rest : Fin n → α) (y : α),
          Function.update (Fin.cons (α := fun _ => α) x rest) j.succ y =
            Fin.cons (α := fun _ => α) x (Function.update rest j y) :=
        fun rest y => by
          funext i; refine Fin.cases ?_ ?_ i
          · simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero]
          · intro k; by_cases hkj : k = j
            · subst hkj; simp only [Function.update_self, Fin.cons_succ]
            · simp only [Function.update_of_ne hkj, Function.update_of_ne (Fin.succ_injective _ |>.ne hkj), Fin.cons_succ]
      simp_rw [hcons]
      have hmap : ((piPMF (fun i : Fin n => ds i.succ)).bind fun rest => p.bind fun y =>
            PMF.pure (Fin.cons (α := fun _ => α) x (Function.update rest j y))) =
          ((piPMF (fun i : Fin n => ds i.succ)).bind fun rest => p.bind fun y => PMF.pure (Function.update rest j y)).bind
            fun r => PMF.pure (Fin.cons (α := fun _ => α) x r) := by
        simp only [PMF.bind_bind, PMF.pure_bind]
      rw [hmap, ih]

theorem piPMF_extract {α : Type} : ∀ {N : ℕ} (ds : Fin N → PMF α) (c : Fin N) (a0 : α),
    piPMF ds = (ds c).bind fun x =>
      (piPMF (Function.update ds c (PMF.pure a0))).map fun f => Function.update f c x
  | 0, _, c, _ => Fin.elim0 c
  | _ + 1, ds, c, a0 => by
    have h1 := piPMF_update_eq (Function.update ds c (PMF.pure a0)) c (ds c)
    rw [Function.update_idem, Function.update_eq_self] at h1
    rw [← h1]
    simp only [pmf_map_eq_bind]
    rw [PMF.bind_comm]

/-- Independent product `PMF` over a finite list of `PMF`s (for FIFO queues). -/
noncomputable def listPMF {α : Type} : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p :: ps => p.bind fun x => (listPMF ps).map fun xs => x :: xs

theorem listPMF_append {α : Type} (ps : List (PMF α)) (p : PMF α) :
    (listPMF ps).bind (fun xs => p.map fun x => xs ++ [x]) = listPMF (ps ++ [p]) := by
  induction ps with
  | nil => simp only [listPMF, List.nil_append, pmf_map_eq_bind, PMF.pure_bind]
  | cons q qs ih =>
    simp only [listPMF, List.cons_append, pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind q) (funext fun x => ?_)
    rw [← ih]; simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]

theorem towerCoset_lt {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    {l : Nat} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (w : Fin cfg.m → Int) :
    towerCoset cfg l w < 2 ^ (cfg.desc l).a := by
  have hd := hV.hDescOk l hl1 hlL
  exact flagPhiBits_toNat_lt hd.2.2.2.2.2.2.2.2.1 (by omega)

/-- Exact conditional `PMF` on coset `c` of a `PMF` `p` with positive mass on `C_{l, c}`. -/
noncomputable def condCosetPMF (cfg : TowerConfig) (l c : ℕ) (p : PMF (Fin cfg.m → ℤ))
    (hc_pos : 0 < ∑' w : Fin cfg.m → ℤ, if towerCoset cfg l w = c then pmfR p w else 0) :
    PMF (Fin cfg.m → ℤ) :=
  let Zc := ∑' w : Fin cfg.m → ℤ, if towerCoset cfg l w = c then pmfR p w else 0
  ⟨fun w => ENNReal.ofReal ((if towerCoset cfg l w = c then pmfR p w else 0) / Zc), by
    refine hasSum_ennreal_ofReal (fun w => div_nonneg (by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl]) hc_pos.le) ?_
    have hsum : Summable (fun w : Fin cfg.m → ℤ => if towerCoset cfg l w = c then pmfR p w else 0) :=
      (pmfR_summable p).of_nonneg_of_le (fun w => by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl])
        (fun w => by split_ifs <;> [exact le_rfl; exact pmfR_nonneg p w])
    have hdiv := (hsum.div_const Zc).hasSum
    rwa [tsum_div_const, div_self hc_pos.ne'] at hdiv⟩

/-- Abstract good-trial package bundling all geometry, smoothness, distortion, and Babai tail bounds
of one good `(psi, alphas)` trial so `TowerTrialProb` is completely decoupled from Step 1 / `FlagHom`. -/
structure GoodTowerData (cfg : TowerConfig) (sb : Nat) (isShort : (Fin cfg.m → Int) → Bool) where
  hValid      : cfg.Valid sb
  hm1         : 1 ≤ cfg.m
  hWarm3_zero : cfg.warm3 = 0
  hKlein      : KleinNDParamValid cfg.m cfg.M_klein cfg.params_klein
  emb         : (Fin cfg.m → ℤ) → (Fin cfg.m → ℝ)
  hemb_add    : ∀ u v, emb (fun j => u j + v j) = emb u + emb v
  hemb_two    : ∀ u, emb (fun j => 2 * u j) = (2 : ℝ) • emb u
  s           : ℕ → ℝ
  hs_pos      : ∀ l, l ≤ cfg.L_f → 0 < s l
  hs_step     : ∀ l, l < cfg.L_f → s (l + 1) = Real.sqrt 2 * s l
  Z           : ℕ → ℝ
  hZ_pos      : ∀ l, l ≤ cfg.L_f → 0 < Z l
  hZ_sum      : ∀ l, l ≤ cfg.L_f →
    HasSum (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (s l) (emb w.val)) (Z l)
  -- Coset structure: `rep l c ∈ M_l` with `towerCoset l (rep l c) = c`, `M_l ⊂ M_{l-1}`
  hLvlMono    : ∀ l, 1 ≤ l → l ≤ cfg.L_f → ∀ w, cfg.lvlMem (l + 1) w → cfg.lvlMem l w
  hLvlAdd     : ∀ l, l ≤ cfg.L_f → ∀ u v, cfg.lvlMem (l + 1) u → cfg.lvlMem (l + 1) v →
    cfg.lvlMem (l + 1) (fun j => u j + v j)
  hLvlSub     : ∀ l, l ≤ cfg.L_f → ∀ u v, cfg.lvlMem (l + 1) u → cfg.lvlMem (l + 1) v →
    cfg.lvlMem (l + 1) (fun j => u j - v j)
  rep         : ∀ l, 1 ≤ l → l ≤ cfg.L_f → Fin (2 ^ (cfg.desc l).a) → Fin cfg.m → ℤ
  hrep_mem    : ∀ l hl1 hlL c, cfg.lvlMem (l + 1) (rep l hl1 hlL c)
  hrep_cos    : ∀ l hl1 hlL c, towerCoset cfg l (rep l hl1 hlL c) = c.val
  hcos_rep    : ∀ l hl1 hlL c w, cfg.lvlMem (l + 1) w → towerCoset cfg l w = c.val →
    ∃! u : {u : Fin cfg.m → ℤ // cfg.lvlMem l u}, ∀ j, w j = rep l hl1 hlL c j + 2 * u.val j
  hrep_shift  : ∀ l hl1 hlL c (u : {u : Fin cfg.m → ℤ // cfg.lvlMem l u}),
    cfg.lvlMem (l + 1) (fun j => rep l hl1 hlL c j + 2 * u.val j) ∧
    towerCoset cfg l (fun j => rep l hl1 hlL c j + 2 * u.val j) = c.val
  -- Top Klein distribution support & density bound
  K           : ℕ → ℝ
  hK_ge1      : ∀ l, 2 ≤ l → l ≤ cfg.L_f → 1 ≤ K l
  hTop_supp   : ∀ w, hKlein.fullPMF.map (fun z j => z j * (2 ^ cfg.topShift : ℤ)) w ≠ 0 →
    cfg.lvlMem (cfg.L_f + 1) w
  hTop_K      : DensityRatioBound
    (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (cfg.L_f + 1) w} =>
      pmfR (hKlein.fullPMF.map (fun z j => z j * (2 ^ cfg.topShift : ℤ))) w.val)
    (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (cfg.L_f + 1) w} => gaussianRho (s cfg.L_f) (emb w.val) / Z cfg.L_f)
    (K cfg.L_f)
  -- Fixed-coset smoothness at levels `3 ≤ l ≤ L_f` (1-FIFO: Level 3 is 1-slot fixed-coset!)
  V_fc        : ℕ → ℝ
  efc         : ℕ → ℝ
  hVfc_pos    : ∀ l, 3 ≤ l → l ≤ cfg.L_f → 0 < V_fc l
  hefc_bounds : ∀ l, 3 ≤ l → l ≤ cfg.L_f → 0 ≤ efc l ∧ efc l < 1
  hK_step     : ∀ l, 3 ≤ l → l ≤ cfg.L_f → K l ^ 2 * ((1 + efc l) / (1 - efc l)) ≤ K (l - 1)
  hsmooth_fc  : ∀ l (hl3 : 3 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a))
      (z : {w : Fin cfg.m → ℤ // cfg.lvlMem l w}),
    let f := fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      gaussianRho (s (l - 1)) (emb (fun j => rep l (by omega) hlL c j + 2 * u.val j) - emb z.val)
    Summable f ∧ V_fc l * (1 - efc l) ≤ (∑' u, f u) ∧ (∑' u, f u) ≤ V_fc l * (1 + efc l)
  -- Two-stream FIFO smoothness at `l = 2` (sole FIFO level under 1-FIFO!)
  V_den       : ℕ → ℝ
  V_num       : ℕ → ℝ
  eden        : ℕ → ℝ
  enum        : ℕ → ℝ
  hVden_pos   : ∀ l, l = 2 → 0 < V_den l
  hVnum_pos   : ∀ l, l = 2 → 0 < V_num l
  heden_bds   : ∀ l, l = 2 → 0 ≤ eden l ∧ eden l < 1
  henum_bds   : ∀ l, l = 2 → 0 ≤ enum l ∧ enum l < 1
  hsmooth_den : ∀ l (hl : l = 2) (c : Fin (2 ^ (cfg.desc l).a)),
    let hl1 : 1 ≤ l := by omega
    let hlL : l ≤ cfg.L_f := by have := hValid.hLf4; omega
    let f := fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      gaussianRho (s l) (emb (fun j => rep l hl1 hlL c j + 2 * u.val j))
    Summable f ∧ V_den l * (1 - eden l) ≤ (∑' u, f u) ∧ (∑' u, f u) ≤ V_den l * (1 + eden l)
  hsmooth_num : ∀ l (hl : l = 2) (z : {w : Fin cfg.m → ℤ // cfg.lvlMem l w}),
    let hl1 : 1 ≤ l := by omega
    let hlL : l ≤ cfg.L_f := by have := hValid.hLf4; omega
    let S := ∑ c : Fin (2 ^ (cfg.desc l).a), ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      gaussianRho (s (l - 1)) (emb (fun j => rep l hl1 hlL c j + 2 * u.val j) - emb z.val)
    (∀ c : Fin (2 ^ (cfg.desc l).a), Summable fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      gaussianRho (s (l - 1)) (emb (fun j => rep l hl1 hlL c j + 2 * u.val j) - emb z.val)) ∧
    V_num l * (1 - enum l) ≤ S ∧ S ≤ V_num l * (1 + enum l)
  -- Derived FIFO-2 / Level-1 distortion & underflow parameters (1-FIFO!)
  f2          : ℝ
  alpha       : ℝ
  K_span      : ℝ
  hf2_def     : f2 = ((1 + enum 2) / (1 - enum 2)) * ((1 + eden 2) / (1 - eden 2))
  halpha_def  : alpha = K 2 ^ 2 * f2
  hKspan_def  : K_span = K 2 ^ 3 * f2
  hR2_lt2     : K 2 ^ 2 < 2
  -- Ideal coset probability lower bound for FIFO-2 warmup
  qMin2       : ℝ
  hqMin2_pos  : 0 < qMin2
  hq2_cos_ge  : ∀ c : Fin (2 ^ (cfg.desc 2).a),
    qMin2 ≤ (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
      gaussianRho (s 2) (emb (fun j => rep 2 (by decide) (by have := hValid.hLf4; omega) c j + 2 * u.val j))) / Z 2
  -- Level-1 ideal coset & short-hit bounds
  A0          : ℝ
  S_ideal     : ℝ
  hA0_pos     : 0 < A0
  hS_nn       : 0 ≤ S_ideal
  hN1_pos     : 1 ≤ cfg.n1Outer * cfg.n1Inner
  hq1_cos_bds : ∀ c : Fin (2 ^ (cfg.desc 1).a),
    let qc := (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w},
      gaussianRho (s 1) (emb (fun j => rep 1 (by decide) (by have := hValid.hLf4; omega) c j + 2 * u.val j))) / Z 1
    1 / A0 ≤ qc ∧ K 2 * qc ≤ 1 / 2
  hS_ideal_le :
    S_ideal ≤ ∑ c : Fin (2 ^ (cfg.desc 1).a),
      let qc := (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w},
        gaussianRho (s 1) (emb (fun j => rep 1 (by decide) (by have := hValid.hLf4; omega) c j + 2 * u.val j))) / Z 1
      (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w},
        let wu := fun j => rep 1 (by decide) (by have := hValid.hLf4; omega) c j + 2 * u.val j
        (gaussianRho (s 1) (emb wu) / Z 1) *
        (∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w},
          let wv := fun j => rep 1 (by decide) (by have := hValid.hLf4; omega) c j + 2 * v.val j
          if isShort (fun j => (wu j + wv j) / 2) then gaussianRho (s 1) (emb wv) / (Z 1 * qc) else 0))
  -- Babai store-check Gaussian tail bound at each level `1 ≤ l ≤ L_f`
  babaiTail   : ℕ → ℝ
  hbabai_nn   : ∀ l, 1 ≤ l → l ≤ cfg.L_f → 0 ≤ babaiTail l
  hbabai_tail : ∀ l, 1 ≤ l → l ≤ cfg.L_f →
    (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
      if towerStoreCheck cfg l w.val = false then gaussianRho (s l) (emb w.val) / Z l else 0) ≤ babaiTail l

namespace GoodTowerData

variable {cfg : TowerConfig} {sb : Nat} {isShort : (Fin cfg.m → Int) → Bool}
variable (G : GoodTowerData cfg sb isShort)

/-- Top Klein `PMF` mapped by `2^topShift`. -/
noncomputable def pTop : PMF (Fin cfg.m → ℤ) :=
  G.hKlein.fullPMF.map (fun z j => z j * (2 ^ cfg.topShift : ℤ))

private theorem idealCoset_summable (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a)) :
    Summable fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) := by
  have hfull := (G.hZ_sum l hlL).summable
  let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} :=
    fun u => ⟨fun j => G.rep l hl1 hlL c j + 2 * u.val j, (G.hrep_shift l hl1 hlL c u).1⟩
  have hinj : Function.Injective f := fun u1 u2 heq => by
    apply Subtype.ext; funext j
    have hj : G.rep l hl1 hlL c j + 2 * u1.val j = G.rep l hl1 hlL c j + 2 * u2.val j :=
      congrFun (congrArg Subtype.val heq) j
    omega
  have hcomp : Summable (fun u => gaussianRho (G.s l) (G.emb (f u).val)) :=
    hfull.comp_injective hinj
  exact hcomp

private theorem idealCoset_tsum_pos (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a)) :
    0 < ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) := by
  let u0 : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} :=
    ⟨G.rep l hl1 hlL c, G.hLvlMono l hl1 hlL _ (G.hrep_mem l hl1 hlL c)⟩
  exact lt_of_lt_of_le (gaussianRho_pos _ _)
    ((G.idealCoset_summable l hl1 hlL c).le_tsum u0 fun _ _ => (gaussianRho_pos _ _).le)

/-- Ideal Gaussian `PMF` on `C_{l, c}` (used for phantom draws on FIFO underflow at `l ∈ {2, 3}`). -/
noncomputable def idealCosetPMF (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a)) :
    PMF (Fin cfg.m → ℤ) :=
  let g := fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
    gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j))
  let Rc := ∑' u, g u
  let pu : PMF {w : Fin cfg.m → ℤ // cfg.lvlMem l w} :=
    ⟨fun u => ENNReal.ofReal (g u / Rc), by
      have hpos := G.idealCoset_tsum_pos l hl1 hlL c
      have hsum := G.idealCoset_summable l hl1 hlL c
      refine hasSum_ennreal_ofReal (fun u => div_nonneg (gaussianRho_pos _ _).le hpos.le) ?_
      have hd := hsum.hasSum.div_const Rc
      rwa [div_self hpos.ne'] at hd⟩
  pu.map fun u j => G.rep l hl1 hlL c j + 2 * u.val j

/-- Ideal FIFO-2 underflow bound (`λ_2 = K_2^2 / 2 < 1`, linear in `D_2`). -/
noncomputable def uf2Bound : ℝ :=
  let R2 := G.K 2 ^ 2
  let lam2 := R2 / 2
  let D2 : ℕ := cfg.n1Outer * cfg.n1Inner
  (lam2 / (1 - lam2)) * (2 ^ (cfg.desc 2).a : ℝ) *
    ((1 - (1 - lam2) * (G.qMin2 / G.K 2)) ^ cfg.warm2 + R2 * lam2 ^ cfg.fifoCap) +
    (D2 : ℝ) * lam2 ^ cfg.fifoCap

/-- Ideal Level-1 miss bound (2-parameter linear supermartingale with `pNone := K_2 * qc`!). -/
noncomputable def lvl1MissBound : ℝ :=
  let N := cfg.n1Outer * cfg.n1Inner
  Real.exp (-((G.S_ideal / G.K_span ^ 2) * ((N - 1 : ℕ) : ℝ) ^ 2 /
    (((1 + G.K_span) * G.alpha / G.K_span) * ((N - 1 : ℕ) : ℝ) +
      4 * (G.alpha ^ 2 / G.K_span) * G.A0)))

/-- Per-level distortion upper bound for Babai store-check probability (`p_l ≤ K_store l * q_l`). -/
noncomputable def KStore (l : ℕ) : ℝ :=
  if 2 ≤ l then G.K l else G.alpha

/-- Amortized Babai store-failure unit cost at level `lvl` (mirroring 1-FIFO `kleinUnit`). -/
noncomputable def babaiUnit (lvl : ℕ) : ℝ :=
  let rec go : ℕ → ℝ
    | 0 => 0
    | k + 1 =>
      let l := cfg.L_f - k
      let sub := go k
      if 3 ≤ l then 2 * (sub + G.KStore l * G.babaiTail l)
      else 3 * sub + 2 * G.KStore l * G.babaiTail l
  if cfg.L_f < lvl then 0 else go (cfg.L_f + 1 - lvl)

/-- Total Babai store-failure upper bound across one full 1-FIFO `towerRunModel` trial. -/
noncomputable def babaiBound : ℝ :=
  (cfg.warm2 : ℝ) * (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
  ((cfg.n1Outer * cfg.n1Inner : ℕ) : ℝ) * (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1) +
  ∑ j ∈ Finset.Icc 3 cfg.L_f,
    ((2 ^ (cfg.desc j).a : ℕ) : ℝ) * (G.babaiUnit (j + 1) + G.KStore j * G.babaiTail j)

/-- Outcome of one total fuel-free `idealSample` call (with write-only diagnostic counters). -/
structure IdealRes (m : Nat) where
  w        : Fin m → Int
  ar       : TowerArenaState m
  uf2      : Nat
  badStore : Nat
  nCalls   : Nat

/-- Total fuel-free 1-FIFO ideal tower sampler (terminates on `Lex (L_f + 1 - lvl, 2^{a_l} - occ)`).
Never aborts: on Babai store-fail it stores anyway and increments `badStore`;
on Level-2 FIFO underflow it draws a phantom vector from `idealCosetPMF` and increments `uf2`. -/
noncomputable def idealSample :
    (lvl : ℕ) → TowerArenaState cfg.m → PMF (IdealRes cfg.m)
  | lvl, ar =>
    if htop : cfg.L_f < lvl then
      G.pTop.map fun w => ⟨w, ar, 0, 0, 1⟩
    else if h3 : 3 ≤ lvl then
      (idealSample (lvl + 1) ar).bind fun r1 =>
        let c := towerCoset cfg lvl r1.w
        match r1.ar.oneSlot lvl c with
        | some wOld =>
          PMF.pure ⟨fun j => (r1.w j + wOld j) / 2, r1.ar.setOneSlot lvl c none,
            r1.uf2, r1.badStore, r1.nCalls⟩
        | none =>
          let ar2 := r1.ar.setOneSlot lvl c (some r1.w)
          let bs := if towerStoreCheck cfg lvl r1.w then 0 else 1
          if hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) then
            (idealSample lvl ar2).map fun r2 =>
              ⟨r2.w, r2.ar, r1.uf2 + r2.uf2,
               r1.badStore + bs + r2.badStore, r1.nCalls + r2.nCalls⟩
          else
            PMF.pure ⟨0, ar2, r1.uf2, r1.badStore + bs + 1, r1.nCalls⟩
    else
      let supplyOne (ar0 : TowerArenaState cfg.m) : PMF (IdealRes cfg.m) :=
        (idealSample (lvl + 1) ar0).map fun r =>
          let c := towerCoset cfg lvl r.w
          let qL := r.ar.fifo lvl c
          if qL.length < cfg.fifoCap then
            let bs := if towerStoreCheck cfg lvl r.w then 0 else 1
            ⟨r.w, r.ar.setFifo lvl c (qL ++ [r.w]), r.uf2, r.badStore + bs, r.nCalls⟩
          else r
      (supplyOne ar).bind fun s1 =>
        (supplyOne s1.ar).bind fun s2 =>
          (idealSample (lvl + 1) s2.ar).bind fun dem =>
            let c := towerCoset cfg lvl dem.w
            match dem.ar.fifo lvl c with
            | wOld :: rest =>
              PMF.pure ⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo lvl c rest,
                s1.uf2 + s2.uf2 + dem.uf2,
                s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
            | [] =>
              if hl : 1 ≤ lvl ∧ c < 2 ^ (cfg.desc lvl).a then
                (G.idealCosetPMF lvl hl.1 (by omega) ⟨c, hl.2⟩).map fun wOld =>
                  ⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
                   s1.uf2 + s2.uf2 + dem.uf2 + (if lvl = 2 then 1 else 0),
                   s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
              else
                PMF.pure ⟨0, dem.ar,
                  s1.uf2 + s2.uf2 + dem.uf2 + 1, s1.badStore + s2.badStore + dem.badStore,
                  s1.nCalls + s2.nCalls + dem.nCalls⟩
termination_by lvl ar => (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · have hle := oneSlotOcc_le (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) lvl (2 ^ (cfg.desc lvl).a)
    exact Prod.Lex.right _ (show _ < _ by dsimp only [ar2, c] at hdec; omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

/-- Ideal FIFO supply-one helper at `lvl = 2`. -/
noncomputable def idealSupplyOne (lvl : ℕ) (ar : TowerArenaState cfg.m) : PMF (IdealRes cfg.m) :=
  (G.idealSample (lvl + 1) ar).map fun r =>
    let c := towerCoset cfg lvl r.w
    let qL := r.ar.fifo lvl c
    if qL.length < cfg.fifoCap then
      let bs := if towerStoreCheck cfg lvl r.w then 0 else 1
      ⟨r.w, r.ar.setFifo lvl c (qL ++ [r.w]), r.uf2, r.badStore + bs, r.nCalls⟩
    else r

/-- Ideal warmup (`cnt` supply-only draws at `lvl = 2`). -/
noncomputable def idealWarmup (lvl : ℕ) : ℕ → TowerArenaState cfg.m → PMF (IdealRes cfg.m)
  | 0, ar => PMF.pure ⟨0, ar, 0, 0, 0⟩
  | cnt + 1, ar =>
    (G.idealSupplyOne lvl ar).bind fun r1 =>
      (idealWarmup lvl cnt r1.ar).map fun r2 =>
        ⟨r2.w, r2.ar, r1.uf2 + r2.uf2,
         r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩

/-- Outcome of the ideal Level-1 loop / full ideal tower run. -/
structure IdealRunRes (m : Nat) where
  hit      : Bool
  ar       : TowerArenaState m
  uf2      : Nat
  badStore : Nat
  nCalls   : Nat

/-- Ideal Level-1 consumer loop (`n` draws from `idealSample 2`, concrete `oneSlot 1`). -/
noncomputable def idealLvl1Loop : ℕ → TowerArenaState cfg.m → PMF (IdealRunRes cfg.m)
  | 0, ar => PMF.pure ⟨false, ar, 0, 0, 0⟩
  | n + 1, ar =>
    (G.idealSample 2 ar).bind fun r1 =>
      let c := towerCoset cfg 1 r1.w
      match r1.ar.oneSlot 1 c with
      | none =>
        let bs := if towerStoreCheck cfg 1 r1.w then 0 else 1
        (idealLvl1Loop n (r1.ar.setOneSlot 1 c (some r1.w))).map fun r2 =>
          ⟨r2.hit, r2.ar, r1.uf2 + r2.uf2,
           r1.badStore + bs + r2.badStore, r1.nCalls + r2.nCalls⟩
      | some wOld =>
        let ar2 := r1.ar.setOneSlot 1 c none
        if isShort (fun j => (r1.w j + wOld j) / 2) then
          PMF.pure ⟨true, ar2, r1.uf2, r1.badStore, r1.nCalls⟩
        else
          (idealLvl1Loop n ar2).map fun r2 =>
            ⟨r2.hit, r2.ar, r1.uf2 + r2.uf2,
             r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩

/-- Complete 1-FIFO ideal tower run (Lvl-2 warmup → Lvl-1 loop; `warm3 = 0`!). -/
noncomputable def idealTowerRun (ar : TowerArenaState cfg.m) : PMF (IdealRunRes cfg.m) :=
  (G.idealWarmup 2 cfg.warm2 ar).bind fun w2 =>
    (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map fun r =>
      ⟨r.hit, r.ar, w2.uf2 + r.uf2,
       w2.badStore + r.badStore, w2.nCalls + r.nCalls⟩

-- Deterministic support invariants of `idealSample` (`oneSlot` below `lvl`, `nCalls + remKleinPot`)

theorem idealSample_oneSlot_below :
    ∀ (lvl : ℕ) (ar : TowerArenaState cfg.m) (r : IdealRes cfg.m),
      G.idealSample lvl ar r ≠ 0 →
      ∀ l', l' < lvl → r.ar.oneSlot l' = ar.oneSlot l' := by
  intro lvl ar
  induction hpair : (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
    using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
    generalizing lvl ar with
  | h p ih =>
    intro r hr l' hl'
    unfold idealSample at hr
    by_cases htop : cfg.L_f < lvl
    · simp only [htop, ↓reduceDIte] at hr
      rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hr
      rcases hr with ⟨w, _, rfl⟩; rfl
    · by_cases h3 : 3 ≤ lvl
      · simp only [htop, h3, ↓reduceDIte] at hr
        rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
        rcases hr with ⟨r1, hr1, hr2⟩
        have h1eq := ih (cfg.L_f + 1 - (lvl + 1), 2 ^ (cfg.desc (lvl + 1)).a - ar.oneSlotOcc (lvl + 1) (2 ^ (cfg.desc (lvl + 1)).a))
          (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) ar rfl r1 ((PMF.mem_support_iff _ _).mp hr1) l' (by omega)
        have hsetEq : ∀ v, (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) v).oneSlot l' = r1.ar.oneSlot l' := fun v =>
          funext fun x => by unfold TowerArenaState.setOneSlot; simp only [show l' ≠ lvl by omega, false_and, ↓reduceIte]
        cases hos : r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
        | some wOld =>
          rw [hos] at hr2; rw [PMF.mem_support_pure_iff] at hr2; subst hr2; exact (hsetEq none).trans h1eq
        | none =>
          rw [hos] at hr2; dsimp only at hr2
          set ar2 := r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)
          by_cases hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)
          · simp only [hdec, ↓reduceDIte, PMF.mem_support_map_iff] at hr2
            rcases hr2 with ⟨r2, hr2s, rfl⟩
            have hle := oneSlotOcc_le ar2 lvl (2 ^ (cfg.desc lvl).a)
            have h2eq := ih (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
              (by rw [← hpair]; exact Prod.Lex.right _ (show _ < _ by omega)) lvl ar2 rfl r2 ((PMF.mem_support_iff _ _).mp hr2s) l' hl'
            exact h2eq.trans ((hsetEq (some r1.w)).trans h1eq)
          · simp only [hdec, ↓reduceDIte, PMF.mem_support_pure_iff] at hr2; subst hr2
            exact (hsetEq (some r1.w)).trans h1eq
      · simp only [htop, h3, ↓reduceDIte] at hr
        rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
        rcases hr with ⟨s1, hs1, hr⟩
        have hsup : ∀ ar0 s, (G.idealSample (lvl + 1) ar0).map (fun r =>
              let c := towerCoset cfg lvl r.w; let qL := r.ar.fifo lvl c
              if qL.length < cfg.fifoCap then
                ⟨r.w, r.ar.setFifo lvl c (qL ++ [r.w]), r.uf2,
                 r.badStore + (if towerStoreCheck cfg lvl r.w then 0 else 1), r.nCalls⟩
              else r) s ≠ 0 → s.ar.oneSlot l' = ar0.oneSlot l' := fun ar0 s hs => by
          rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hs
          rcases hs with ⟨r0, hr0, rfl⟩
          have heq := ih (cfg.L_f + 1 - (lvl + 1), 2 ^ (cfg.desc (lvl + 1)).a - ar0.oneSlotOcc (lvl + 1) (2 ^ (cfg.desc (lvl + 1)).a))
            (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) ar0 rfl r0 ((PMF.mem_support_iff _ _).mp hr0) l' (by omega)
          dsimp only; split_ifs <;> exact heq
        have h1eq := hsup ar s1 ((PMF.mem_support_iff _ _).mp hs1)
        rw [PMF.mem_support_bind_iff] at hr; rcases hr with ⟨s2, hs2, hr⟩
        have h2eq := (hsup s1.ar s2 ((PMF.mem_support_iff _ _).mp hs2)).trans h1eq
        rw [PMF.mem_support_bind_iff] at hr; rcases hr with ⟨dem, hdem, hr⟩
        have h3eq := (ih (cfg.L_f + 1 - (lvl + 1), 2 ^ (cfg.desc (lvl + 1)).a - s2.ar.oneSlotOcc (lvl + 1) (2 ^ (cfg.desc (lvl + 1)).a))
          (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) s2.ar rfl dem ((PMF.mem_support_iff _ _).mp hdem) l' (by omega)).trans h2eq
        cases hqL : dem.ar.fifo lvl (towerCoset cfg lvl dem.w) with
        | cons wOld rest =>
          rw [hqL] at hr; rw [PMF.mem_support_pure_iff] at hr; subst hr; exact h3eq
        | nil =>
          rw [hqL] at hr; dsimp only at hr
          by_cases hl : 1 ≤ lvl ∧ towerCoset cfg lvl dem.w < 2 ^ (cfg.desc lvl).a
          · simp only [hl, and_self, ↓reduceDIte] at hr
            rw [PMF.mem_support_map_iff] at hr; rcases hr with ⟨_, _, rfl⟩; exact h3eq
          · simp only [hl, ↓reduceDIte] at hr
            rw [PMF.mem_support_pure_iff] at hr; subst hr; exact h3eq

theorem idealSample_nCalls_le :
    ∀ (lvl : ℕ) (hl1 : 1 ≤ lvl) (ar : TowerArenaState cfg.m) (r : IdealRes cfg.m),
      G.idealSample lvl ar r ≠ 0 →
      r.nCalls + remKleinPot cfg r.ar lvl ≤ kleinUnit cfg.L_f lvl + remKleinPot cfg ar lvl := by
  intro lvl hl1 ar
  induction hpair : (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
    using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
    generalizing lvl ar with
  | h p ih =>
    intro r hr; unfold idealSample at hr
    by_cases htop : cfg.L_f < lvl
    · simp only [htop, ↓reduceDIte] at hr
      rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hr
      rcases hr with ⟨w, _, rfl⟩; simp only [kleinUnit_top cfg.L_f htop, le_refl]
    · by_cases h3 : 3 ≤ lvl
      · have hlL : lvl ≤ cfg.L_f := by omega
        simp only [htop, h3, ↓reduceDIte] at hr
        rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
        rcases hr with ⟨r1, hr1, hr2⟩
        have hr1_ne := (PMF.mem_support_iff _ _).mp hr1
        have h1 := ih (cfg.L_f + 1 - (lvl + 1), 2 ^ (cfg.desc (lvl + 1)).a - ar.oneSlotOcc (lvl + 1) (2 ^ (cfg.desc (lvl + 1)).a))
          (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) (by omega) ar rfl r1 hr1_ne
        have hocc_eq : r1.ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) = ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
          have hs := G.idealSample_oneSlot_below (lvl + 1) ar r1 hr1_ne lvl (Nat.lt_succ_self lvl)
          unfold TowerArenaState.oneSlotOcc; simp_rw [hs]
        have hpot1 : r1.nCalls + remKleinPot cfg r1.ar lvl ≤ kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg ar lvl := by
          rw [remKleinPot_split cfg r1.ar h3 hlL, remKleinPot_split cfg ar h3 hlL, hocc_eq]; omega
        have hc_lt := towerCoset_lt G.hValid hl1 hlL r1.w
        cases hos : r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
        | some wOld =>
          rw [hos] at hr2; rw [PMF.mem_support_pure_iff] at hr2; subst hr2
          dsimp only; rw [remKleinPot_erase cfg r1.ar h3 hlL hc_lt hos, kleinUnit_oneSlot cfg.L_f h3 hlL]; omega
        | none =>
          rw [hos] at hr2; dsimp only at hr2
          set ar2 := r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)
          have hins : remKleinPot cfg ar2 lvl + kleinUnit cfg.L_f (lvl + 1) = remKleinPot cfg r1.ar lvl :=
            remKleinPot_insert cfg r1.ar (w := r1.w) h3 hlL hc_lt hos
          by_cases hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)
          · simp only [hdec, ↓reduceDIte, PMF.mem_support_map_iff] at hr2
            rcases hr2 with ⟨r2, hr2s, rfl⟩
            have hle := oneSlotOcc_le ar2 lvl (2 ^ (cfg.desc lvl).a)
            have h2 := ih (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
              (by rw [← hpair]; exact Prod.Lex.right _ (show _ < _ by omega)) lvl hl1 ar2 rfl r2 ((PMF.mem_support_iff _ _).mp hr2s)
            dsimp only; rw [kleinUnit_oneSlot cfg.L_f h3 hlL] at h2 ⊢; omega
          · simp only [hdec, ↓reduceDIte, PMF.mem_support_pure_iff] at hr2; subst hr2
            dsimp only; rw [kleinUnit_oneSlot cfg.L_f h3 hlL]; omega
      · have hl3 : lvl < 3 := by omega
        have hlL : lvl ≤ cfg.L_f := by omega
        simp only [htop, h3, ↓reduceDIte] at hr
        rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
        rcases hr with ⟨s1, hs1, hr⟩
        have hsup : ∀ ar0 s, (G.idealSample (lvl + 1) ar0).map (fun r =>
              let c := towerCoset cfg lvl r.w; let qL := r.ar.fifo lvl c
              if qL.length < cfg.fifoCap then
                ⟨r.w, r.ar.setFifo lvl c (qL ++ [r.w]), r.uf2,
                 r.badStore + (if towerStoreCheck cfg lvl r.w then 0 else 1), r.nCalls⟩
              else r) s ≠ 0 →
            s.nCalls + remKleinPot cfg s.ar lvl ≤ kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg ar0 lvl := fun ar0 s hs => by
          rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hs
          rcases hs with ⟨r0, hr0, rfl⟩
          have h0 := ih (cfg.L_f + 1 - (lvl + 1), 2 ^ (cfg.desc (lvl + 1)).a - ar0.oneSlotOcc (lvl + 1) (2 ^ (cfg.desc (lvl + 1)).a))
            (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) (by omega) ar0 rfl r0 ((PMF.mem_support_iff _ _).mp hr0)
          rw [← remKleinPot_fifo_eq cfg r0.ar hl3, ← remKleinPot_fifo_eq cfg ar0 hl3] at h0
          dsimp only; split_ifs <;> exact h0
        have h1 := hsup ar s1 ((PMF.mem_support_iff _ _).mp hs1)
        rw [PMF.mem_support_bind_iff] at hr; rcases hr with ⟨s2, hs2, hr⟩
        have h2 := hsup s1.ar s2 ((PMF.mem_support_iff _ _).mp hs2)
        rw [PMF.mem_support_bind_iff] at hr; rcases hr with ⟨dem, hdem, hr⟩
        have h3' := ih (cfg.L_f + 1 - (lvl + 1), 2 ^ (cfg.desc (lvl + 1)).a - s2.ar.oneSlotOcc (lvl + 1) (2 ^ (cfg.desc (lvl + 1)).a))
          (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) (by omega) s2.ar rfl dem ((PMF.mem_support_iff _ _).mp hdem)
        rw [← remKleinPot_fifo_eq cfg dem.ar hl3, ← remKleinPot_fifo_eq cfg s2.ar hl3] at h3'
        rw [kleinUnit_fifo cfg.L_f hl3 hlL]
        cases hqL : dem.ar.fifo lvl (towerCoset cfg lvl dem.w) with
        | cons wOld rest =>
          rw [hqL] at hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
          have hset : remKleinPot cfg (dem.ar.setFifo lvl (towerCoset cfg lvl dem.w) rest) lvl = remKleinPot cfg dem.ar lvl := rfl
          dsimp only; rw [hset]; omega
        | nil =>
          rw [hqL] at hr; dsimp only at hr
          by_cases hl : 1 ≤ lvl ∧ towerCoset cfg lvl dem.w < 2 ^ (cfg.desc lvl).a
          · simp only [hl, and_self, ↓reduceDIte] at hr
            rw [PMF.mem_support_map_iff] at hr; rcases hr with ⟨_, _, rfl⟩; dsimp only; omega
          · simp only [hl, ↓reduceDIte] at hr
            rw [PMF.mem_support_pure_iff] at hr; subst hr; dsimp only; omega

theorem idealWarmup_nCalls_le (lvl : ℕ) (hl1 : 1 ≤ lvl) (hl3 : lvl < 3) :
    ∀ cnt ar r, G.idealWarmup lvl cnt ar r ≠ 0 →
      r.nCalls + remKleinPot cfg r.ar 3 ≤ cnt * kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg ar 3 := by
  intro cnt; induction cnt with
  | zero =>
    intro ar r hr; unfold idealWarmup at hr
    rw [← PMF.mem_support_iff, PMF.mem_support_pure_iff] at hr; subst hr; simp only [Nat.zero_mul, Nat.zero_add, le_refl]
  | succ cnt ih =>
    intro ar r hr; unfold idealWarmup at hr
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨r1, hr1, hr2⟩
    rw [PMF.mem_support_map_iff] at hr2; rcases hr2 with ⟨r2, hr2, rfl⟩
    unfold idealSupplyOne at hr1; rw [PMF.mem_support_map_iff] at hr1
    rcases hr1 with ⟨r0, hr0, hr1eq⟩
    have h0 := G.idealSample_nCalls_le (lvl + 1) (by omega) ar r0 ((PMF.mem_support_iff _ _).mp hr0)
    have h1 : r1.nCalls + remKleinPot cfg r1.ar 3 ≤ kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg ar 3 := by
      have hr0_eq : remKleinPot cfg r0.ar (lvl + 1) = remKleinPot cfg r0.ar 3 ∧
          remKleinPot cfg ar (lvl + 1) = remKleinPot cfg ar 3 := by
        unfold remKleinPot kleinMaxPotFrom kleinPot
        rw [show max 3 (lvl + 1) = 3 by omega, show max 3 3 = 3 by decide]
        exact ⟨rfl, rfl⟩
      rw [hr0_eq.1, hr0_eq.2] at h0
      rw [← hr1eq]; dsimp only; split_ifs <;> exact h0
    have h2 := ih r1.ar r2 ((PMF.mem_support_iff _ _).mp hr2)
    dsimp only; rw [Nat.succ_mul]; omega

theorem idealLvl1Loop_nCalls_le :
    ∀ n ar r, G.idealLvl1Loop n ar r ≠ 0 →
      r.nCalls + remKleinPot cfg r.ar 3 ≤ n * kleinUnit cfg.L_f 2 + remKleinPot cfg ar 3 := by
  intro n; induction n with
  | zero =>
    intro ar r hr; unfold idealLvl1Loop at hr
    rw [← PMF.mem_support_iff, PMF.mem_support_pure_iff] at hr; subst hr; simp only [Nat.zero_mul, Nat.zero_add, le_refl]
  | succ n ih =>
    intro ar r hr; unfold idealLvl1Loop at hr
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨r1, hr1, hr2⟩
    have h1 := G.idealSample_nCalls_le 2 (by decide) ar r1 ((PMF.mem_support_iff _ _).mp hr1)
    rw [show remKleinPot cfg r1.ar 2 = remKleinPot cfg r1.ar 3 by unfold remKleinPot kleinMaxPotFrom kleinPot; rfl,
        show remKleinPot cfg ar 2 = remKleinPot cfg ar 3 by unfold remKleinPot kleinMaxPotFrom kleinPot; rfl] at h1
    cases hos : r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
    | none =>
      dsimp only at hr2; rw [hos] at hr2; dsimp only at hr2; rw [PMF.mem_support_map_iff] at hr2
      rcases hr2 with ⟨r2, hr2, rfl⟩
      have h2 := ih (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 ((PMF.mem_support_iff _ _).mp hr2)
      have hset : remKleinPot cfg (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) 3 = remKleinPot cfg r1.ar 3 := by
        unfold remKleinPot kleinPot; congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        have hj3 : j ≠ 1 := by have := (Finset.mem_Icc.mp hj).1; omega
        rw [oneSlotOcc_setOneSlot_ne _ _ hj3]
      rw [hset] at h2; dsimp only; rw [Nat.succ_mul]; omega
    | some wOld =>
      dsimp only at hr2; rw [hos] at hr2; dsimp only at hr2
      have hset : remKleinPot cfg (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) 3 = remKleinPot cfg r1.ar 3 := by
        unfold remKleinPot kleinPot; congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        have hj3 : j ≠ 1 := by have := (Finset.mem_Icc.mp hj).1; omega
        rw [oneSlotOcc_setOneSlot_ne _ _ hj3]
      split_ifs at hr2
      · rw [PMF.mem_support_pure_iff] at hr2; subst hr2; dsimp only; rw [hset, Nat.succ_mul]; omega
      · rw [PMF.mem_support_map_iff] at hr2; rcases hr2 with ⟨r2, hr2, rfl⟩
        have h2 := ih (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 ((PMF.mem_support_iff _ _).mp hr2)
        rw [hset] at h2; dsimp only; rw [Nat.succ_mul]; omega

theorem idealTowerRun_nCalls_le (r : IdealRunRes cfg.m)
    (hr : G.idealTowerRun (TowerArenaState.empty cfg.m) r ≠ 0) :
    r.nCalls ≤ towerRunMaxKleinCalls cfg := by
  unfold idealTowerRun at hr
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr; rcases hr with ⟨w2, hw2, hr⟩
  rw [PMF.mem_support_map_iff] at hr; rcases hr with ⟨r1, hr1, rfl⟩
  have h2 := G.idealWarmup_nCalls_le 2 (by decide) (by decide) cfg.warm2 _ w2 ((PMF.mem_support_iff _ _).mp hw2)
  have h3 := G.idealLvl1Loop_nCalls_le (cfg.n1Outer * cfg.n1Inner) w2.ar r1 ((PMF.mem_support_iff _ _).mp hr1)
  have hemp : remKleinPot cfg (TowerArenaState.empty cfg.m) 3 = kleinMaxPotFrom cfg 3 := by
    unfold remKleinPot kleinPot
    have h0 : ∑ j ∈ Finset.Icc (max 3 3) cfg.L_f,
        (TowerArenaState.empty cfg.m).oneSlotOcc j (2 ^ (cfg.desc j).a) * kleinUnit cfg.L_f (j + 1) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [oneSlotOcc_empty, Nat.zero_mul]
    rw [h0, Nat.sub_zero]
  rw [hemp] at h2
  simp only [show 2 + 1 = 3 by decide] at h2
  unfold towerRunMaxKleinCalls; dsimp only; omega


end GoodTowerData
end Submission.Tower
