import Submission.BkzMath.CohnElkiesBounds160
import Submission.Bkz.BkzChernoffFarkas

/-!
# Wave-6 Elementary `ln θ_3` Step-Envelope, Contraction-Box, & Sparse Farkas Verifier (`W6MathElem`)

Zero calculus, zero `ConvexOn`, zero exact rational matrix inversion!
1. Proves the 6-breakpoint (`0, ±1/4, ±1/2, ±3/4, ±1, ±2`) elementary upper bound on
   `Real.log (theta3 (Real.pi * Real.exp (-u)))` using ONLY `theta3_antitone`, `theta3_eq_dual`,
   `theta3_le_of_exp_lower`, and `Real.log_le_sub_one_of_pos`.
2. Proves `checkLineAboveStepEnv_sound`: checking a line `m*u + q` at the clipped endpoints of
   the 12 subintervals dominates `ln θ_3(π e^{-u})` on ALL of `[a, b]` (within ~0.5 bits of exact!).
3. Proves `checkBoxContraction_sound`: verifies a full `per-u` box `[a_u, b_u]` using ONLY
   20-bit rounded integer Farkas duals (`scale = 2^20`), via the 4-line max-violation contraction
   argument (`M ≤ M / 2 → M = 0`), eliminating exact rational matrix inversion!
4. Proves `checkW6Cert_sound`: combines `checkBoxContraction` + `checkLineAboveStepEnv` +
   rounded `dualObj` + `lnCDivPiCheck_sound` to certify exact `1-Secant` upper bounds on BOTH
   `TOP` (`∑ z = 0`) and `INNER` bucketed `t`-split polytopes!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

namespace HermiteSVP.W6.MathElem

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas

/-! ## Section 1: Monotonicity & 6-Breakpoint Elementary Upper Bounds on `ln θ_3(π e^{-u})` -/

private theorem theta3_summable_pos {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  nlinarith

theorem theta3_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    theta3 b ≤ theta3 a := by
  rw [theta3_eq_one_add_two_pos ha, theta3_eq_one_add_two_pos (lt_of_lt_of_le ha hab)]
  have hts : (∑' n : ℕ, Real.exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    Summable.tsum_le_tsum
      (fun n => Real.exp_le_exp.mpr (by nlinarith))
      (theta3_summable_pos (lt_of_lt_of_le ha hab))
      (theta3_summable_pos ha)
  linarith

private theorem log_theta3_le_of_exp_lower {t E : ℝ} (ht : 0 < t) (hE1 : 1 < E)
    (hE : E ≤ Real.exp t) :
    Real.log (theta3 t) ≤ 2 / (E - 1) := by
  have hth_pos : 0 < theta3 t := by
    rw [theta3_eq_one_add_two_pos ht]
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    linarith
  have hth_le := theta3_le_of_exp_lower ht hE1 hE
  have hlog_le := Real.log_le_sub_one_of_pos hth_pos
  have hE3_pos : (0 : ℝ) < E ^ 3 - 1 := by nlinarith
  have hE1_pos : (0 : ℝ) < E - 1 := by linarith
  have hfrac : 2 * E ^ 2 / (E ^ 3 - 1) ≤ 2 / (E - 1) := by
    rw [div_le_div_iff₀ hE3_pos hE1_pos]
    nlinarith
  linarith

private theorem log_theta3_le_of_exp_lower_tight {t E : ℝ} {c : Rat}
    (ht : 0 < t) (hE1 : 1 < E) (hE : E ≤ Real.exp t)
    (hc0 : 0 ≤ c) (hcmp : 1 + 2 * E ^ 2 / (E ^ 3 - 1) ≤ (expLowerRat 4 c : ℝ)) :
    Real.log (theta3 t) ≤ (c : ℝ) := by
  have hth_pos : 0 < theta3 t := by
    rw [theta3_eq_one_add_two_pos ht]
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    linarith
  have hth_le := theta3_le_of_exp_lower ht hE1 hE
  have hexp := expLowerRat_le_exp hc0 4
  exact (Real.log_le_log hth_pos (hth_le.trans (hcmp.trans hexp))).trans_eq (Real.log_exp _)

private theorem pi_gt_314159 : (314159 : ℝ) / 100000 < Real.pi := by
  have := Real.pi_gt_d6; linarith

private theorem exp_16th_ge : ((106449 : ℝ) / 100000) ≤ Real.exp ((1 : ℝ) / 16) := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 1 / 16) 6
  rw [show ((1 / 16 : Rat) : ℝ) = (1 : ℝ) / 16 by norm_num] at h
  have hnum : (106449 : ℝ) / 100000 ≤ (expLowerRat 6 (1 / 16) : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

private theorem exp_8th_ge : ((56657 : ℝ) / 50000) ≤ Real.exp ((1 : ℝ) / 8) := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 1 / 8) 6
  rw [show ((1 / 8 : Rat) : ℝ) = (1 : ℝ) / 8 by norm_num] at h
  have hnum : (56657 : ℝ) / 50000 ≤ (expLowerRat 6 (1 / 8) : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

private theorem exp_qtr_ge_128402 : ((64201 : ℝ) / 50000) ≤ Real.exp ((1 : ℝ) / 4) := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 1 / 4) 6
  rw [show ((1 / 4 : Rat) : ℝ) = (1 : ℝ) / 4 by norm_num] at h
  have hnum : (64201 : ℝ) / 50000 ≤ (expLowerRat 6 (1 / 4) : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

private theorem exp_38th_ge : ((72749 : ℝ) / 50000) ≤ Real.exp ((3 : ℝ) / 8) := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 3 / 8) 6
  rw [show ((3 / 8 : Rat) : ℝ) = (3 : ℝ) / 8 by norm_num] at h
  have hnum : (72749 : ℝ) / 50000 ≤ (expLowerRat 6 (3 / 8) : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

private theorem exp_half_ge_16487 : ((16487 : ℝ) / 10000) ≤ Real.exp ((1 : ℝ) / 2) := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 1 / 2) 7
  rw [show ((1 / 2 : Rat) : ℝ) = (1 : ℝ) / 2 by norm_num] at h
  have hnum : (16487 : ℝ) / 10000 ≤ (expLowerRat 7 (1 / 2) : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

private theorem exp_3qtr_ge_2116 : ((2116 : ℝ) / 1000) ≤ Real.exp ((3 : ℝ) / 4) := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 3 / 4) 6
  rw [show ((3 / 4 : Rat) : ℝ) = (3 : ℝ) / 4 by norm_num] at h
  have hnum : (2116 : ℝ) / 1000 ≤ (expLowerRat 6 (3 / 4) : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

private theorem exp_one_ge_2718 : ((2718 : ℝ) / 1000) ≤ Real.exp 1 := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 1) 7
  rw [show ((1 : Rat) : ℝ) = (1 : ℝ) by norm_num] at h
  have hnum : (2718 : ℝ) / 1000 ≤ (expLowerRat 7 1 : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

private theorem exp_3half_ge : ((112023 : ℝ) / 25000) ≤ Real.exp ((3 : ℝ) / 2) := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 3 / 2) 8
  rw [show ((3 / 2 : Rat) : ℝ) = (3 : ℝ) / 2 by norm_num] at h
  have hnum : (112023 : ℝ) / 25000 ≤ (expLowerRat 8 (3 / 2) : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

private theorem exp_two_ge_738 : ((738 : ℝ) / 100) ≤ Real.exp 2 := by
  have h := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 2) 8
  rw [show ((2 : Rat) : ℝ) = (2 : ℝ) by norm_num] at h
  have hnum : (738 : ℝ) / 100 ≤ (expLowerRat 8 2 : ℝ) := by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  exact hnum.trans h

/-- Fixed-point Q24 constants (`D24 = 2^24 = 16777216`) for the 20-segment `step_20` envelope. -/
def D24 : Nat := 16777216
def C0_Q24   : Int := 1391864   -- >= ln theta3(pi)
def C16_Q24  : Int := 1187000   -- >= ln theta3(pi * exp(1/16))
def C8_Q24   : Int := 957000    -- >= ln theta3(pi * exp(1/8))
def C0q_Q24  : Int := 596000    -- >= ln theta3(pi * exp(1/4))
def C38_Q24  : Int := 348000    -- >= ln theta3(pi * exp(3/8))
def C1_Q24   : Int := 192000    -- >= ln theta3(pi * exp(1/2))
def C1q_Q24  : Int := 44800     -- >= ln theta3(pi * exp(3/4))
def C2_Q24   : Int := 6650      -- >= ln theta3(pi * exp(1))
def C32_Q24  : Int := 26        -- >= ln theta3(pi * exp(3/2))
def C3_Q24   : Int := 2         -- >= ln theta3(pi * exp(2))

theorem log_theta3_pi_le : Real.log (theta3 Real.pi) ≤ (C0_Q24 : ℝ) / (D24 : ℝ) := by
  have hpos : 0 < theta3 Real.pi := by
    rw [theta3_eq_one_add_two_pos Real.pi_pos]
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    linarith
  exact (Real.log_le_log hpos theta3_pi_le).trans (by
    simpa [C0_Q24, D24] using log_2173_div_2000_le)

private theorem exp_pow4_lower {x b : Rat} {t E : ℝ} (hx : 0 ≤ x)
    (ht : 4 * (x : ℝ) ≤ t) (hb : 0 ≤ (b : ℝ))
    (hpoly : b ≤ expLowerRat 10 x) (hE : E ≤ (b : ℝ) ^ 4) :
    E ≤ Real.exp t := by
  have h1 := expLowerRat_le_exp hx 10
  have hb_le : (b : ℝ) ≤ Real.exp (x : ℝ) := ((Rat.cast_le (K := ℝ)).mpr hpoly).trans h1
  have hpow : (b : ℝ) ^ 4 ≤ (Real.exp (x : ℝ)) ^ 4 := pow_le_pow_left₀ hb hb_le 4
  have hexp4 : (Real.exp (x : ℝ)) ^ 4 = Real.exp (4 * (x : ℝ)) := by
    simpa [Nat.cast_ofNat] using (Real.exp_nat_mul (x : ℝ) 4).symm
  rw [hexp4] at hpow
  exact (hE.trans hpow).trans (Real.exp_le_exp.mpr ht)

private theorem exp_pow8_lower {x b : Rat} {t E : ℝ} (hx : 0 ≤ x)
    (ht : 8 * (x : ℝ) ≤ t) (hb : 0 ≤ (b : ℝ))
    (hpoly : b ≤ expLowerRat 10 x) (hE : E ≤ (b : ℝ) ^ 8) :
    E ≤ Real.exp t := by
  have h1 := expLowerRat_le_exp hx 10
  have hb_le : (b : ℝ) ≤ Real.exp (x : ℝ) := ((Rat.cast_le (K := ℝ)).mpr hpoly).trans h1
  have hpow : (b : ℝ) ^ 8 ≤ (Real.exp (x : ℝ)) ^ 8 := pow_le_pow_left₀ hb hb_le 8
  have hexp8 : (Real.exp (x : ℝ)) ^ 8 = Real.exp (8 * (x : ℝ)) := by
    simpa [Nat.cast_ofNat] using (Real.exp_nat_mul (x : ℝ) 8).symm
  rw [hexp8] at hpow
  exact (hE.trans hpow).trans (Real.exp_le_exp.mpr ht)

theorem log_theta3_pi_exp_16th_le :
    Real.log (theta3 (Real.pi * Real.exp ((1 : ℝ) / 16))) ≤ (C16_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (418 : ℝ) / 125 ≤ Real.pi * Real.exp ((1 : ℝ) / 16) := by
    nlinarith [pi_gt_314159, exp_16th_ge]
  have hE : (283 : ℝ) / 10 ≤ Real.exp (Real.pi * Real.exp ((1 : ℝ) / 16)) := by
    apply exp_pow4_lower (x := 209 / 250) (b := 2307 / 1000) (by norm_num) (by norm_num; linarith) (by norm_num)
    · unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    · norm_num
  have h := log_theta3_le_of_exp_lower_tight (c := (1187000 : Rat) / 16777216) (by positivity) (by norm_num : (1 : ℝ) < 283 / 10) hE (by norm_num) (by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  exact h.trans_eq (by unfold C16_Q24 D24; norm_num)

theorem log_theta3_pi_exp_8th_le :
    Real.log (theta3 (Real.pi * Real.exp ((1 : ℝ) / 8))) ≤ (C8_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (3559 : ℝ) / 1000 ≤ Real.pi * Real.exp ((1 : ℝ) / 8) := by
    nlinarith [pi_gt_314159, exp_8th_ge]
  have hE : (35 : ℝ) ≤ Real.exp (Real.pi * Real.exp ((1 : ℝ) / 8)) := by
    apply exp_pow4_lower (x := 3559 / 4000) (b := 1217 / 500) (by norm_num) (by norm_num; linarith) (by norm_num)
    · unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    · norm_num
  have h := log_theta3_le_of_exp_lower_tight (c := (957000 : Rat) / 16777216) (by positivity) (by norm_num : (1 : ℝ) < 35) hE (by norm_num) (by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  exact h.trans_eq (by unfold C8_Q24 D24; norm_num)

theorem log_theta3_pi_exp_qtr_le :
    Real.log (theta3 (Real.pi * Real.exp ((1 : ℝ) / 4))) ≤ (C0q_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (4033 : ℝ) / 1000 ≤ Real.pi * Real.exp ((1 : ℝ) / 4) := by
    nlinarith [pi_gt_314159, exp_qtr_ge_128402]
  have hE : (563 : ℝ) / 10 ≤ Real.exp (Real.pi * Real.exp ((1 : ℝ) / 4)) := by
    apply exp_pow4_lower (x := 4033 / 4000) (b := 137 / 50) (by norm_num) (by norm_num; linarith) (by norm_num)
    · unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    · norm_num
  have h := log_theta3_le_of_exp_lower_tight (c := (596000 : Rat) / 16777216) (by positivity) (by norm_num : (1 : ℝ) < 563 / 10) hE (by norm_num) (by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  exact h.trans_eq (by unfold C0q_Q24 D24; norm_num)

theorem log_theta3_pi_exp_38th_le :
    Real.log (theta3 (Real.pi * Real.exp ((3 : ℝ) / 8))) ≤ (C38_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (457 : ℝ) / 100 ≤ Real.pi * Real.exp ((3 : ℝ) / 8) := by
    nlinarith [pi_gt_314159, exp_38th_ge]
  have hE : (482 : ℝ) / 5 ≤ Real.exp (Real.pi * Real.exp ((3 : ℝ) / 8)) := by
    apply exp_pow4_lower (x := 457 / 400) (b := 1567 / 500) (by norm_num) (by norm_num; linarith) (by norm_num)
    · unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    · norm_num
  have h := log_theta3_le_of_exp_lower_tight (c := (348000 : Rat) / 16777216) (by positivity) (by norm_num : (1 : ℝ) < 482 / 5) hE (by norm_num) (by
    unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
  exact h.trans_eq (by unfold C38_Q24 D24; norm_num)

theorem log_theta3_pi_exp_half_le :
    Real.log (theta3 (Real.pi * Real.exp ((1 : ℝ) / 2))) ≤ (C1_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (5175 : ℝ) / 1000 ≤ Real.pi * Real.exp ((1 : ℝ) / 2) := by
    nlinarith [pi_gt_314159, exp_half_ge_16487]
  have hE : (176 : ℝ) ≤ Real.exp (Real.pi * Real.exp ((1 : ℝ) / 2)) := by
    apply exp_pow4_lower (x := 5175 / 4000) (b := 3645 / 1000) (by norm_num) (by norm_num; linarith) (by norm_num)
    · unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    · norm_num
  have hlog := log_theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < 176) hE
  have hcmp : (2 : ℝ) / ((176 : ℝ) - 1) ≤ (C1_Q24 : ℝ) / (D24 : ℝ) := by
    unfold C1_Q24 D24; norm_num
  exact hlog.trans hcmp

theorem log_theta3_pi_exp_3qtr_le :
    Real.log (theta3 (Real.pi * Real.exp ((3 : ℝ) / 4))) ≤ (C1q_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (664 : ℝ) / 100 ≤ Real.pi * Real.exp ((3 : ℝ) / 4) := by
    nlinarith [pi_gt_314159, exp_3qtr_ge_2116]
  have hE : (755 : ℝ) ≤ Real.exp (Real.pi * Real.exp ((3 : ℝ) / 4)) := by
    apply exp_pow4_lower (x := 664 / 400) (b := 525 / 100) (by norm_num) (by norm_num; linarith) (by norm_num)
    · unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    · norm_num
  have hlog := log_theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < 755) hE
  have hcmp : (2 : ℝ) / (755 - 1) ≤ (C1q_Q24 : ℝ) / (D24 : ℝ) := by
    unfold C1q_Q24 D24; norm_num
  exact hlog.trans hcmp

theorem log_theta3_pi_exp_one_le :
    Real.log (theta3 (Real.pi * Real.exp 1)) ≤ (C2_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (853 : ℝ) / 100 ≤ Real.pi * Real.exp 1 := by
    nlinarith [pi_gt_314159, exp_one_ge_2718]
  have hE : (5050 : ℝ) ≤ Real.exp (Real.pi * Real.exp 1) := by
    apply exp_pow4_lower (x := 853 / 400) (b := 843 / 100) (by norm_num) (by norm_num; linarith) (by norm_num)
    · unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    · norm_num
  have hlog := log_theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < 5050) hE
  have hcmp : (2 : ℝ) / (5050 - 1) ≤ (C2_Q24 : ℝ) / (D24 : ℝ) := by
    unfold C2_Q24 D24; norm_num
  exact hlog.trans hcmp

theorem log_theta3_pi_exp_3half_le :
    Real.log (theta3 (Real.pi * Real.exp ((3 : ℝ) / 2))) ≤ (C32_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (14077 : ℝ) / 1000 ≤ Real.pi * Real.exp ((3 : ℝ) / 2) := by
    nlinarith [pi_gt_314159, exp_3half_ge]
  have hE : (1298401 : ℝ) ≤ Real.exp (Real.pi * Real.exp ((3 : ℝ) / 2)) := by
    apply exp_pow8_lower (x := 14077 / 8000) (b := 581 / 100) (by norm_num) (by norm_num; linarith) (by norm_num)
    · unfold expLowerRat; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    · norm_num
  have hlog := log_theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < 1298401) hE
  have hcmp : (2 : ℝ) / (1298401 - 1) ≤ (C32_Q24 : ℝ) / (D24 : ℝ) := by
    unfold C32_Q24 D24; norm_num
  exact hlog.trans hcmp

theorem log_theta3_pi_exp_two_le :
    Real.log (theta3 (Real.pi * Real.exp 2)) ≤ (C3_Q24 : ℝ) / (D24 : ℝ) := by
  have ht : (23 : ℝ) ≤ Real.pi * Real.exp 2 := by
    nlinarith [pi_gt_314159, exp_two_ge_738]
  have hE : (17000000 : ℝ) ≤ Real.exp (Real.pi * Real.exp 2) := by
    have h1 := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ 23 / 8) 9
    rw [show ((23 / 8 : Rat) : ℝ) = (23 : ℝ) / 8 by norm_num] at h1
    have h2 : (17 : ℝ) ≤ (expLowerRat 9 (23 / 8) : ℝ) := by
      unfold expLowerRat
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    have h3 : (17 : ℝ) ^ 8 ≤ (Real.exp ((23 : ℝ) / 8)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (h2.trans h1) 8
    have h4 : (Real.exp ((23 : ℝ) / 8)) ^ 8 = Real.exp 23 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h4] at h3
    exact ((by norm_num : (17000000 : ℝ) ≤ 17 ^ 8).trans h3).trans (Real.exp_le_exp.mpr ht)
  have hlog := log_theta3_le_of_exp_lower (by positivity) (by norm_num : (1 : ℝ) < 17000000) hE
  have hcmp : (2 : ℝ) / (17000000 - 1) ≤ (C3_Q24 : ℝ) / (D24 : ℝ) := by
    unfold C3_Q24 D24; norm_num
  exact hlog.trans hcmp

theorem log_theta3_pi_exp_neg (u : ℝ) :
    Real.log (theta3 (Real.pi * Real.exp (-u))) =
      u / 2 + Real.log (theta3 (Real.pi * Real.exp u)) := by
  have ha : 0 < Real.pi * Real.exp (-u) := by positivity
  have hdual := theta3_eq_dual ha
  have harg : Real.pi ^ 2 / (Real.pi * Real.exp (-u)) = Real.pi * Real.exp u := by
    rw [Real.exp_neg]; field_simp [Real.pi_ne_zero]
  have hsqrt : Real.sqrt (Real.pi / (Real.pi * Real.exp (-u))) = Real.exp (u / 2) := by
    have h1 : Real.pi / (Real.pi * Real.exp (-u)) = Real.exp u := by
      rw [Real.exp_neg]; field_simp [Real.pi_ne_zero]
    rw [h1, ← Real.exp_half]
  rw [hdual, harg, hsqrt]
  have hth_pos : 0 < theta3 (Real.pi * Real.exp u) := by
    rw [theta3_eq_one_add_two_pos (by positivity)]
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-(Real.pi * Real.exp u) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    linarith
  rw [Real.log_mul (Real.exp_pos _).ne' hth_pos.ne', Real.log_exp]

private theorem log_theta3_pi_exp_mono {x y : ℝ} (hxy : x ≤ y) :
    Real.log (theta3 (Real.pi * Real.exp y)) ≤ Real.log (theta3 (Real.pi * Real.exp x)) := by
  have hpos : 0 < theta3 (Real.pi * Real.exp y) := by
    rw [theta3_eq_one_add_two_pos (by positivity)]
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-(Real.pi * Real.exp y) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    linarith
  exact Real.log_le_log hpos (theta3_antitone (by positivity)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) Real.pi_pos.le))

/-! ## Section 2: Zero-Calculus 20-Segment Pure-`Int` Affine Envelope Check & Zero-Floor Check -/

def checkPtQ24 (mQ24 qQ24 slope2 cQ24 uQ24 : Int) : Bool :=
  decide ((slope2 * (D24 : Int) / 2) * uQ24 + cQ24 * (D24 : Int) ≤ mQ24 * uQ24 + qQ24 * (D24 : Int))

def checkSegQ24 (aQ24 bQ24 mQ24 qQ24 loQ24 hiQ24 slope2 cQ24 : Int) : Bool :=
  let L := max aQ24 loQ24
  let R := min bQ24 hiQ24
  if L ≤ R then
    checkPtQ24 mQ24 qQ24 slope2 cQ24 L && checkPtQ24 mQ24 qQ24 slope2 cQ24 R
  else true

def checkLineAboveZero (aQ24 bQ24 mQ24 qQ24 : Int) : Bool :=
  checkPtQ24 mQ24 qQ24 0 0 aQ24 && checkPtQ24 mQ24 qQ24 0 0 bQ24

def checkLineAboveStepEnv (aQ24 bQ24 mQ24 qQ24 : Int) : Bool :=
  let d : Int := (D24 : Int)
  let q16 : Int := d / 16
  let q8  : Int := d / 8
  let q4  : Int := d / 4
  let q38 : Int := 3 * q8
  let q2  : Int := d / 2
  let q34 : Int := 3 * q4
  let q32 : Int := 3 * q2
  let big : Int := 1000 * d
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-big) (-2 * d) 0 C3_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-2 * d) (-q32) 0 C32_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-q32) (-d) 0 C2_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-d) (-q34) 0 C1q_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-q34) (-q2) 0 C1_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-q2) (-q38) 0 C38_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-q38) (-q4) 0 C0q_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-q4) (-q8) 0 C8_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-q8) (-q16) 0 C16_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (-q16) 0 0 C0_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 0 q16 1 C0_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 q16 q8 1 C16_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 q8 q4 1 C8_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 q4 q38 1 C0q_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 q38 q2 1 C38_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 q2 q34 1 C1_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 q34 d 1 C1q_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 d q32 1 C2_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 q32 (2 * d) 1 C32_Q24 &&
  checkSegQ24 aQ24 bQ24 mQ24 qQ24 (2 * d) big 1 C3_Q24 &&
  decide (-big ≤ aQ24 ∧ bQ24 ≤ big)

private theorem checkPtQ24_sound {mQ24 qQ24 slope2 cQ24 uQ24 : Int}
    (hs2 : slope2 = 0 ∨ slope2 = 1)
    (h : checkPtQ24 mQ24 qQ24 slope2 cQ24 uQ24 = true) :
    ((slope2 : ℝ) / 2) * ((uQ24 : ℝ) / (D24 : ℝ)) + (cQ24 : ℝ) / (D24 : ℝ) ≤
      ((mQ24 : ℝ) / (D24 : ℝ)) * ((uQ24 : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
  have hi : (slope2 * (D24 : Int) / 2) * uQ24 + cQ24 * (D24 : Int) ≤ mQ24 * uQ24 + qQ24 * (D24 : Int) :=
    of_decide_eq_true h
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hd2_pos : (0 : ℝ) < (D24 : ℝ) * (D24 : ℝ) := mul_pos hd_pos hd_pos
  have hcast : ((slope2 * (D24 : Int) / 2 : Int) : ℝ) = ((slope2 : ℝ) / 2) * (D24 : ℝ) := by
    rcases hs2 with rfl | rfl <;> (unfold D24; norm_num)
  have hr : ((slope2 : ℝ) / 2) * (D24 : ℝ) * (uQ24 : ℝ) + (cQ24 : ℝ) * (D24 : ℝ) ≤
      (mQ24 : ℝ) * (uQ24 : ℝ) + (qQ24 : ℝ) * (D24 : ℝ) := by
    rw [← hcast]; exact_mod_cast hi
  have hdiv := div_le_div_of_nonneg_right hr hd2_pos.le
  have hlhs : (((slope2 : ℝ) / 2) * (D24 : ℝ) * (uQ24 : ℝ) + (cQ24 : ℝ) * (D24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) =
      ((slope2 : ℝ) / 2) * ((uQ24 : ℝ) / (D24 : ℝ)) + (cQ24 : ℝ) / (D24 : ℝ) := by
    field_simp [hd_pos.ne']
  have hrhs : ((mQ24 : ℝ) * (uQ24 : ℝ) + (qQ24 : ℝ) * (D24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) =
      ((mQ24 : ℝ) / (D24 : ℝ)) * ((uQ24 : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
    field_simp [hd_pos.ne']
  rw [hlhs, hrhs] at hdiv; exact hdiv

private theorem affine_le_on_interval {s1 c1 s2 c2 L R u : ℝ}
    (hL : L ≤ u) (hR : u ≤ R)
    (heL : s1 * L + c1 ≤ s2 * L + c2) (heR : s1 * R + c1 ≤ s2 * R + c2) :
    s1 * u + c1 ≤ s2 * u + c2 := by
  by_cases hLR : L = R
  · subst hLR; have : u = L := le_antisymm hR hL; subst this; exact heL
  · have hpos : 0 < R - L := sub_pos.mpr (lt_of_le_of_ne (le_trans hL hR) hLR)
    have ht0 : 0 ≤ (u - L) / (R - L) := div_nonneg (sub_nonneg.mpr hL) hpos.le
    have ht1 : 0 ≤ (R - u) / (R - L) := div_nonneg (sub_nonneg.mpr hR) hpos.le
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left heR ht0) (mul_le_mul_of_nonneg_left heL ht1)
    have hlin : ∀ (s c : ℝ),
        (u - L) / (R - L) * (s * R + c) + (R - u) / (R - L) * (s * L + c) = s * u + c := by
      intro s c; field_simp [hpos.ne']; ring
    rw [hlin s1 c1, hlin s2 c2] at hcomb; exact hcomb

theorem checkLineAboveZero_sound {aQ24 bQ24 mQ24 qQ24 : Int}
    (hchk : checkLineAboveZero aQ24 bQ24 mQ24 qQ24 = true)
    {u : ℝ} (ha : (aQ24 : ℝ) / (D24 : ℝ) ≤ u) (hb : u ≤ (bQ24 : ℝ) / (D24 : ℝ)) :
    (0 : ℝ) ≤ ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  unfold checkLineAboveZero at hchk
  simp only [Bool.and_eq_true] at hchk
  have hL := checkPtQ24_sound (Or.inl rfl) hchk.1
  have hR := checkPtQ24_sound (Or.inl rfl) hchk.2
  have h := affine_le_on_interval (s1 := 0) (c1 := 0) ha hb (by simpa using hL) (by simpa using hR)
  simpa using h

private theorem checkSegQ24_sound {aQ24 bQ24 mQ24 qQ24 loQ24 hiQ24 slope2 cQ24 : Int}
    (hs2 : slope2 = 0 ∨ slope2 = 1)
    (hchk : checkSegQ24 aQ24 bQ24 mQ24 qQ24 loQ24 hiQ24 slope2 cQ24 = true)
    {u : ℝ}
    (ha : (aQ24 : ℝ) / (D24 : ℝ) ≤ u) (hb : u ≤ (bQ24 : ℝ) / (D24 : ℝ))
    (hlo : (loQ24 : ℝ) / (D24 : ℝ) ≤ u) (hhi : u ≤ (hiQ24 : ℝ) / (D24 : ℝ)) :
    ((slope2 : ℝ) / 2) * u + (cQ24 : ℝ) / (D24 : ℝ) ≤
      ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have huL : ((max aQ24 loQ24 : Int) : ℝ) / (D24 : ℝ) ≤ u := by
    by_cases h : aQ24 ≤ loQ24
    · rw [max_eq_right h]; exact hlo
    · rw [max_eq_left (by omega)]; exact ha
  have huR : u ≤ ((min bQ24 hiQ24 : Int) : ℝ) / (D24 : ℝ) := by
    by_cases h : bQ24 ≤ hiQ24
    · rw [min_eq_left h]; exact hb
    · rw [min_eq_right (by omega)]; exact hhi
  have hLR : max aQ24 loQ24 ≤ min bQ24 hiQ24 := by
    have hmul := (div_le_div_iff_of_pos_right hd_pos).mp (huL.trans huR)
    exact_mod_cast hmul
  unfold checkSegQ24 at hchk
  simp only [hLR, ↓reduceIte, Bool.and_eq_true] at hchk
  exact affine_le_on_interval huL huR (checkPtQ24_sound hs2 hchk.1) (checkPtQ24_sound hs2 hchk.2)

theorem checkLineAboveStepEnv_sound {aQ24 bQ24 mQ24 qQ24 : Int}
    (hchk : checkLineAboveStepEnv aQ24 bQ24 mQ24 qQ24 = true)
    {u : ℝ} (ha : (aQ24 : ℝ) / (D24 : ℝ) ≤ u) (hb : u ≤ (bQ24 : ℝ) / (D24 : ℝ)) :
    Real.log (theta3 (Real.pi * Real.exp (-u))) ≤
      ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  unfold checkLineAboveStepEnv at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, hbig⟩ := hchk
  have ⟨hbigL, hbigR⟩ := of_decide_eq_true hbig
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hbigL_R : (-1000 : ℝ) ≤ u := by
    have : ((- (1000 * (D24 : Int)) : Int) : ℝ) / (D24 : ℝ) ≤ (aQ24 : ℝ) / (D24 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbigL) hd_pos.le
    have hv : ((- (1000 * (D24 : Int)) : Int) : ℝ) / (D24 : ℝ) = -1000 := by
      push_cast; field_simp [hd_pos.ne']
    linarith
  have hbigR_R : u ≤ (1000 : ℝ) := by
    have : (bQ24 : ℝ) / (D24 : ℝ) ≤ ((1000 * (D24 : Int) : Int) : ℝ) / (D24 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbigR) hd_pos.le
    have hv : ((1000 * (D24 : Int) : Int) : ℝ) / (D24 : ℝ) = 1000 := by
      push_cast; field_simp [hd_pos.ne']
    linarith
  have hm1000 : ((- (1000 * (D24 : Int)) : Int) : ℝ) / (D24 : ℝ) = -1000 := by unfold D24; norm_num
  have hp1000 : ((1000 * (D24 : Int) : Int) : ℝ) / (D24 : ℝ) = 1000 := by unfold D24; norm_num
  have hm2   : ((-2 * (D24 : Int) : Int) : ℝ) / (D24 : ℝ) = -2 := by unfold D24; norm_num
  have hm32  : ((- (3 * ((D24 : Int) / 2)) : Int) : ℝ) / (D24 : ℝ) = -(3 / 2 : ℝ) := by unfold D24; norm_num
  have hm1   : ((- (D24 : Int) : Int) : ℝ) / (D24 : ℝ) = -1 := by unfold D24; norm_num
  have hm34  : ((- (3 * ((D24 : Int) / 4)) : Int) : ℝ) / (D24 : ℝ) = -(3 / 4 : ℝ) := by unfold D24; norm_num
  have hm12  : ((- ((D24 : Int) / 2) : Int) : ℝ) / (D24 : ℝ) = -(1 / 2 : ℝ) := by unfold D24; norm_num
  have hm38  : ((- (3 * ((D24 : Int) / 8)) : Int) : ℝ) / (D24 : ℝ) = -(3 / 8 : ℝ) := by unfold D24; norm_num
  have hm14  : ((- ((D24 : Int) / 4) : Int) : ℝ) / (D24 : ℝ) = -(1 / 4 : ℝ) := by unfold D24; norm_num
  have hm18  : ((- ((D24 : Int) / 8) : Int) : ℝ) / (D24 : ℝ) = -(1 / 8 : ℝ) := by unfold D24; norm_num
  have hm116 : ((- ((D24 : Int) / 16) : Int) : ℝ) / (D24 : ℝ) = -(1 / 16 : ℝ) := by unfold D24; norm_num
  have h0    : ((0 : Int) : ℝ) / (D24 : ℝ) = 0 := by norm_num
  have hp116 : ((((D24 : Int) / 16) : Int) : ℝ) / (D24 : ℝ) = 1 / 16 := by unfold D24; norm_num
  have hp18  : ((((D24 : Int) / 8) : Int) : ℝ) / (D24 : ℝ) = 1 / 8 := by unfold D24; norm_num
  have hp14  : ((((D24 : Int) / 4) : Int) : ℝ) / (D24 : ℝ) = 1 / 4 := by unfold D24; norm_num
  have hp38  : (((3 * ((D24 : Int) / 8)) : Int) : ℝ) / (D24 : ℝ) = 3 / 8 := by unfold D24; norm_num
  have hp12  : ((((D24 : Int) / 2) : Int) : ℝ) / (D24 : ℝ) = 1 / 2 := by unfold D24; norm_num
  have hp34  : (((3 * ((D24 : Int) / 4)) : Int) : ℝ) / (D24 : ℝ) = 3 / 4 := by unfold D24; norm_num
  have hp1   : (((D24 : Int) : Int) : ℝ) / (D24 : ℝ) = 1 := by unfold D24; norm_num
  have hp32  : (((3 * ((D24 : Int) / 2)) : Int) : ℝ) / (D24 : ℝ) = 3 / 2 := by unfold D24; norm_num
  have hp2   : ((2 * (D24 : Int) : Int) : ℝ) / (D24 : ℝ) = 2 := by unfold D24; norm_num
  by_cases c1 : u ≤ -2
  · linarith [(log_theta3_pi_exp_mono (show (2 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_two_le,
      checkSegQ24_sound (Or.inl rfl) h1 ha hb (by linarith [hm1000]) (by linarith [hm2])]
  · by_cases c2 : u ≤ -(3 / 2 : ℝ)
    · linarith [(log_theta3_pi_exp_mono (show (3 / 2 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_3half_le,
        checkSegQ24_sound (Or.inl rfl) h2 ha hb (by linarith [hm2]) (by linarith [hm32])]
    · by_cases c3 : u ≤ -1
      · linarith [(log_theta3_pi_exp_mono (show (1 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_one_le,
          checkSegQ24_sound (Or.inl rfl) h3 ha hb (by linarith [hm32]) (by linarith [hm1])]
      · by_cases c4 : u ≤ -(3 / 4 : ℝ)
        · linarith [(log_theta3_pi_exp_mono (show (3 / 4 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_3qtr_le,
            checkSegQ24_sound (Or.inl rfl) h4 ha hb (by linarith [hm1]) (by linarith [hm34])]
        · by_cases c5 : u ≤ -(1 / 2 : ℝ)
          · linarith [(log_theta3_pi_exp_mono (show (1 / 2 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_half_le,
              checkSegQ24_sound (Or.inl rfl) h5 ha hb (by linarith [hm34]) (by linarith [hm12])]
          · by_cases c6 : u ≤ -(3 / 8 : ℝ)
            · linarith [(log_theta3_pi_exp_mono (show (3 / 8 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_38th_le,
                checkSegQ24_sound (Or.inl rfl) h6 ha hb (by linarith [hm12]) (by linarith [hm38])]
            · by_cases c7 : u ≤ -(1 / 4 : ℝ)
              · linarith [(log_theta3_pi_exp_mono (show (1 / 4 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_qtr_le,
                  checkSegQ24_sound (Or.inl rfl) h7 ha hb (by linarith [hm38]) (by linarith [hm14])]
              · by_cases c8 : u ≤ -(1 / 8 : ℝ)
                · linarith [(log_theta3_pi_exp_mono (show (1 / 8 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_8th_le,
                    checkSegQ24_sound (Or.inl rfl) h8 ha hb (by linarith [hm14]) (by linarith [hm18])]
                · by_cases c9 : u ≤ -(1 / 16 : ℝ)
                  · linarith [(log_theta3_pi_exp_mono (show (1 / 16 : ℝ) ≤ -u by linarith)).trans log_theta3_pi_exp_16th_le,
                      checkSegQ24_sound (Or.inl rfl) h9 ha hb (by linarith [hm18]) (by linarith [hm116])]
                  · by_cases c10 : u ≤ 0
                    · have hm0 := log_theta3_pi_exp_mono (show (0 : ℝ) ≤ -u by linarith)
                      rw [Real.exp_zero, mul_one] at hm0
                      linarith [hm0.trans log_theta3_pi_le,
                        checkSegQ24_sound (Or.inl rfl) h10 ha hb (by linarith [hm116]) (by linarith [h0])]
                    · rw [log_theta3_pi_exp_neg]
                      by_cases c11 : u ≤ 1 / 16
                      · have hm0 := log_theta3_pi_exp_mono (show (0 : ℝ) ≤ u by linarith)
                        rw [Real.exp_zero, mul_one] at hm0
                        linarith [hm0.trans log_theta3_pi_le,
                          checkSegQ24_sound (Or.inr rfl) h11 ha hb (by linarith [h0]) (by linarith [hp116])]
                      · by_cases c12 : u ≤ 1 / 8
                        · linarith [(log_theta3_pi_exp_mono (show (1 / 16 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_16th_le,
                            checkSegQ24_sound (Or.inr rfl) h12 ha hb (by linarith [hp116]) (by linarith [hp18])]
                        · by_cases c13 : u ≤ 1 / 4
                          · linarith [(log_theta3_pi_exp_mono (show (1 / 8 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_8th_le,
                              checkSegQ24_sound (Or.inr rfl) h13 ha hb (by linarith [hp18]) (by linarith [hp14])]
                          · by_cases c14 : u ≤ 3 / 8
                            · linarith [(log_theta3_pi_exp_mono (show (1 / 4 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_qtr_le,
                                checkSegQ24_sound (Or.inr rfl) h14 ha hb (by linarith [hp14]) (by linarith [hp38])]
                            · by_cases c15 : u ≤ 1 / 2
                              · linarith [(log_theta3_pi_exp_mono (show (3 / 8 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_38th_le,
                                  checkSegQ24_sound (Or.inr rfl) h15 ha hb (by linarith [hp38]) (by linarith [hp12])]
                              · by_cases c16 : u ≤ 3 / 4
                                · linarith [(log_theta3_pi_exp_mono (show (1 / 2 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_half_le,
                                    checkSegQ24_sound (Or.inr rfl) h16 ha hb (by linarith [hp12]) (by linarith [hp34])]
                                · by_cases c17 : u ≤ 1
                                  · linarith [(log_theta3_pi_exp_mono (show (3 / 4 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_3qtr_le,
                                      checkSegQ24_sound (Or.inr rfl) h17 ha hb (by linarith [hp34]) (by linarith [hp1])]
                                  · by_cases c18 : u ≤ 3 / 2
                                    · linarith [(log_theta3_pi_exp_mono (show (1 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_one_le,
                                        checkSegQ24_sound (Or.inr rfl) h18 ha hb (by linarith [hp1]) (by linarith [hp32])]
                                    · by_cases c19 : u ≤ 2
                                      · linarith [(log_theta3_pi_exp_mono (show (3 / 2 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_3half_le,
                                          checkSegQ24_sound (Or.inr rfl) h19 ha hb (by linarith [hp32]) (by linarith [hp2])]
                                      · linarith [(log_theta3_pi_exp_mono (show (2 : ℝ) ≤ u by linarith)).trans log_theta3_pi_exp_two_le,
                                          checkSegQ24_sound (Or.inr rfl) h20 ha hb (by linarith [hp2]) (by linarith [hp1000])]

/-! ## Section 3: Pure-`Int` Sparse Farkas Combination & Contraction-Box Verifier -/

structure SparseConstraint where
  coeffs : List (Nat × Int)
  rhsQ24 : Int
  deriving DecidableEq, Repr

def evalSparse (cs : List (Nat × Int)) (z : Nat → ℝ) : ℝ :=
  cs.foldl (fun acc p => acc + (p.2 : ℝ) * z p.1) 0

private theorem evalSparse_acc (cs : List (Nat × Int)) (z : Nat → ℝ) (init : ℝ) :
    cs.foldl (fun acc p => acc + (p.2 : ℝ) * z p.1) init = init + evalSparse cs z := by
  induction cs generalizing init with
  | nil => simp [evalSparse]
  | cons p ps ih =>
    unfold evalSparse; simp only [List.foldl_cons, zero_add]
    rw [ih (init + (p.2 : ℝ) * z p.1), ih ((p.2 : ℝ) * z p.1)]; ring

theorem evalSparse_cons (p : Nat × Int) (ps : List (Nat × Int)) (z : Nat → ℝ) :
    evalSparse (p :: ps) z = (p.2 : ℝ) * z p.1 + evalSparse ps z := by
  unfold evalSparse; simp only [List.foldl_cons, zero_add]; exact evalSparse_acc ps z _

abbrev FarkasDual := List (Nat × Nat)

/-- Accumulate `∑_{(idx, w) ∈ dual} w * constrs[idx]` into `(acc, rhs)`. -/
def accumDual (s : Nat) (constrs : Array SparseConstraint) (dual : FarkasDual) : Array Int × Int :=
  dual.foldl (fun (st : Array Int × Int) (dw : Nat × Nat) =>
    match constrs[dw.1]? with
    | none => st
    | some c =>
      let w : Int := (dw.2 : Int)
      let acc' := c.coeffs.foldl (fun a (p : Nat × Int) =>
        if h : p.1 < a.size then a.set p.1 (a[p.1] + w * p.2) h else a) st.1
      (acc', st.2 + w * c.rhsQ24)) (Array.replicate s (0 : Int), 0)

/-- Core soundness of `accumDual`: `(accumDual s constrs dual).1 · z ≤ (accumDual ...).2 / D24`! -/
theorem accumDual_sound {s : Nat} {constrs : Array SparseConstraint} {dual : FarkasDual} {z : Nat → ℝ}
    (hvalid : ∀ c ∈ constrs.toList, evalSparse c.coeffs z ≤ (c.rhsQ24 : ℝ) / (D24 : ℝ))
    (hsupp : ∀ c ∈ constrs.toList, ∀ p ∈ c.coeffs, p.1 < s) :
    let res := accumDual s constrs dual
    res.1.size = s ∧ ∑ i ∈ Finset.range s, (res.1.getD i 0 : ℝ) * z i ≤ (res.2 : ℝ) / (D24 : ℝ) := by
  let step : (Array Int × Int) → (Nat × Nat) → (Array Int × Int) := fun st dw =>
    match constrs[dw.1]? with
    | none => st
    | some c =>
      let w : Int := (dw.2 : Int)
      let acc' := c.coeffs.foldl (fun a (p : Nat × Int) =>
        if h : p.1 < a.size then a.set p.1 (a[p.1] + w * p.2) h else a) st.1
      (acc', st.2 + w * c.rhsQ24)
  have hinner : ∀ (cs : List (Nat × Int)) (w : Int) (a : Array Int),
      a.size = s → (∀ p ∈ cs, p.1 < s) →
      let a' := cs.foldl (fun a (p : Nat × Int) =>
        if h : p.1 < a.size then a.set p.1 (a[p.1] + w * p.2) h else a) a
      a'.size = s ∧
      ∑ i ∈ Finset.range s, (a'.getD i 0 : ℝ) * z i =
        (∑ i ∈ Finset.range s, (a.getD i 0 : ℝ) * z i) + (w : ℝ) * evalSparse cs z := by
    intro cs w
    induction cs with
    | nil => intro a ha _; simp [evalSparse, ha]
    | cons p ps ih =>
      intro a ha hps
      simp only [List.foldl_cons]
      have hp : p.1 < a.size := by rw [ha]; exact hps p (List.mem_cons_self ..)
      simp only [hp, ↓reduceDIte]
      have ⟨hsz, hsum⟩ := ih (a.set p.1 (a[p.1] + w * p.2) hp) (by simp [ha])
        (fun q hq => hps q (List.mem_cons_of_mem p hq))
      refine ⟨hsz, ?_⟩
      rw [hsum, evalSparse_cons]
      have hp_mem : p.1 ∈ Finset.range s := Finset.mem_range.mpr (by omega)
      have hset_sum :
          ∑ i ∈ Finset.range s, ((a.set p.1 (a[p.1] + w * p.2) hp).getD i 0 : ℝ) * z i =
            (∑ i ∈ Finset.range s, (a.getD i 0 : ℝ) * z i) + (w : ℝ) * ((p.2 : ℝ) * z p.1) := by
        rw [← Finset.add_sum_erase _ _ hp_mem, ← Finset.add_sum_erase _ _ hp_mem]
        have hrest :
            ∑ i ∈ (Finset.range s).erase p.1,
              ((a.set p.1 (a[p.1] + w * p.2) hp).getD i 0 : ℝ) * z i =
            ∑ i ∈ (Finset.range s).erase p.1, (a.getD i 0 : ℝ) * z i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ p.1 := (Finset.mem_erase.mp hi).1
          have hi_lt : i < s := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
          have hi_a : i < a.size := by omega
          simp [Array.getD, hi_a, hne.symm]
        rw [hrest]
        have hget1 : (a.set p.1 (a[p.1] + w * p.2) hp).getD p.1 0 = a[p.1] + w * p.2 := by
          simp [Array.getD, hp]
        have hget2 : a.getD p.1 0 = a[p.1] := by simp [Array.getD, hp]
        rw [hget1, hget2]
        push_cast; ring
      rw [hset_sum]; ring
  have hfold : ∀ (ds : FarkasDual) (st : Array Int × Int),
      st.1.size = s →
      ∑ i ∈ Finset.range s, (st.1.getD i 0 : ℝ) * z i ≤ (st.2 : ℝ) / (D24 : ℝ) →
      let st' := ds.foldl step st
      st'.1.size = s ∧
      ∑ i ∈ Finset.range s, (st'.1.getD i 0 : ℝ) * z i ≤ (st'.2 : ℝ) / (D24 : ℝ) := by
    intro ds
    induction ds with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons dw dws ih =>
      intro st h1 h2
      simp only [List.foldl_cons]
      apply ih
      · dsimp only [step]
        cases hget : constrs[dw.1]? with
        | none => exact h1
        | some c =>
          have hlt : dw.1 < constrs.size := by
            by_contra hge; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          rw [Array.getElem?_eq_getElem hlt] at hget; injection hget with hc
          have hmem : c ∈ constrs.toList := hc ▸ Array.getElem_mem_toList hlt
          exact (hinner c.coeffs (dw.2 : Int) st.1 h1 (hsupp c hmem)).1
      · dsimp only [step]
        cases hget : constrs[dw.1]? with
        | none => exact h2
        | some c =>
          have hlt : dw.1 < constrs.size := by
            by_contra hge; simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          rw [Array.getElem?_eq_getElem hlt] at hget; injection hget with hc
          have hmem : c ∈ constrs.toList := hc ▸ Array.getElem_mem_toList hlt
          rw [(hinner c.coeffs (dw.2 : Int) st.1 h1 (hsupp c hmem)).2]
          have hmul := mul_le_mul_of_nonneg_left (hvalid c hmem) (by positivity : (0 : ℝ) ≤ ((dw.2 : Int) : ℝ))
          have hrhs_eq : (st.2 : ℝ) / (D24 : ℝ) + ((dw.2 : Int) : ℝ) * ((c.rhsQ24 : ℝ) / (D24 : ℝ)) =
              ((st.2 + (dw.2 : Int) * c.rhsQ24 : Int) : ℝ) / (D24 : ℝ) := by push_cast; ring
          linarith
  have hinit_le : ∑ i ∈ Finset.range s, ((Array.replicate s (0 : Int)).getD i 0 : ℝ) * z i ≤
      ((0 : Int) : ℝ) / (D24 : ℝ) := by
    rw [Finset.sum_eq_zero (fun i hi => by
      simp [Array.getD, Finset.mem_range.mp hi])]
    norm_num
  exact hfold dual (Array.replicate s (0 : Int), 0) (by simp) hinit_le

/-- Verify one rounded contraction-box inequality (`isHi = false` for `a_u ≤ z_u`, `isHi = true` for `z_u ≤ b_u`). -/
def checkOneBoxDual (s scale u : Nat) (isHi : Bool) (constrs : Array SparseConstraint)
    (aQ24 bQ24 : Array Int) (dual : FarkasDual) : Bool :=
  let (acc, rhs) := accumDual s constrs dual
  let (l1, lhsSum) := (List.range s).foldl (fun (st : Nat × Int) j =>
    let rj : Int := acc.getD j 0 - (if j == u then (if isHi then (scale : Int) else -(scale : Int)) else 0)
    let term : Int := if rj ≥ 0 then rj * aQ24.getD j 0 else rj * bQ24.getD j 0
    (st.1 + rj.natAbs, st.2 - term))
    (0, rhs + (if isHi then -(scale : Int) * bQ24.getD u 0 else (scale : Int) * aQ24.getD u 0))
  decide (0 < scale ∧ l1 * 2 ≤ scale ∧ lhsSum ≤ 0)

/-- Verify ALL `2*s` rounded contraction-box duals simultaneously! -/
def checkBoxContraction (s scale : Nat) (constrs : Array SparseConstraint)
    (aQ24 bQ24 : Array Int) (dualLo dualHi : Array FarkasDual) : Bool :=
  (0 < s) && (aQ24.size == s) && (bQ24.size == s) && (dualLo.size == s) && (dualHi.size == s) &&
  (List.range s).all (fun u =>
    checkOneBoxDual s scale u false constrs aQ24 bQ24 (dualLo.getD u []) &&
    checkOneBoxDual s scale u true  constrs aQ24 bQ24 (dualHi.getD u []))

private theorem list_range_map_sum {α : Type*} [AddCommMonoid α] (s : Nat) (f : Nat → α) :
    ((List.range s).map f).sum = ∑ j ∈ Finset.range s, f j := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem oneBoxDual_ineq {s scale u : Nat} {isHi : Bool} {constrs : Array SparseConstraint}
    {aQ24 bQ24 : Array Int} {dual : FarkasDual} {z : Nat → ℝ} {M : ℝ}
    (hu : u < s) (hM_nn : 0 ≤ M)
    (hM_lo : ∀ j < s, (aQ24.getD j 0 : ℝ) / (D24 : ℝ) - M ≤ z j)
    (hM_hi : ∀ j < s, z j ≤ (bQ24.getD j 0 : ℝ) / (D24 : ℝ) + M)
    (hvalid : ∀ c ∈ constrs.toList, evalSparse c.coeffs z ≤ (c.rhsQ24 : ℝ) / (D24 : ℝ))
    (hsupp : ∀ c ∈ constrs.toList, ∀ p ∈ c.coeffs, p.1 < s)
    (hchk : checkOneBoxDual s scale u isHi constrs aQ24 bQ24 dual = true) :
    (if isHi then z u - (bQ24.getD u 0 : ℝ) / (D24 : ℝ) else (aQ24.getD u 0 : ℝ) / (D24 : ℝ) - z u) ≤ M / 2 := by
  unfold checkOneBoxDual at hchk
  have hacc := (accumDual_sound (dual := dual) hvalid hsupp).2
  set res := accumDual s constrs dual
  let rFn : Nat → Int := fun j =>
    res.1.getD j 0 - (if j == u then (if isHi then (scale : Int) else -(scale : Int)) else 0)
  let tFn : Nat → Int := fun j =>
    if rFn j ≥ 0 then rFn j * aQ24.getD j 0 else rFn j * bQ24.getD j 0
  have hfold_eq : ∀ (ls : List Nat) (st : Nat × Int),
      ls.foldl (fun (st : Nat × Int) j =>
        (st.1 + (rFn j).natAbs, st.2 - tFn j)) st =
      (st.1 + (ls.map fun j => (rFn j).natAbs).sum, st.2 - (ls.map tFn).sum) := by
    intro ls
    induction ls with
    | nil => intro st; simp
    | cons j js ih =>
      intro st; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ext <;> omega
  have hchk' : 0 < scale ∧
      ((List.range s).foldl (fun (st : Nat × Int) j => (st.1 + (rFn j).natAbs, st.2 - tFn j))
        (0, res.2 + (if isHi then -(scale : Int) * bQ24.getD u 0 else (scale : Int) * aQ24.getD u 0))).1 * 2 ≤ scale ∧
      ((List.range s).foldl (fun (st : Nat × Int) j => (st.1 + (rFn j).natAbs, st.2 - tFn j))
        (0, res.2 + (if isHi then -(scale : Int) * bQ24.getD u 0 else (scale : Int) * aQ24.getD u 0))).2 ≤ 0 :=
    of_decide_eq_true hchk
  rw [hfold_eq] at hchk'
  obtain ⟨hscale_pos, hl1_le, hlhs_le⟩ := hchk'
  simp only [Nat.zero_add] at hl1_le
  have hsum_l1 : ((List.range s).map fun j => (rFn j).natAbs).sum =
      ∑ j ∈ Finset.range s, (rFn j).natAbs := list_range_map_sum s _
  have hsum_t : ((List.range s).map tFn).sum = ∑ j ∈ Finset.range s, tFn j :=
    list_range_map_sum s _
  rw [hsum_l1] at hl1_le
  rw [hsum_t] at hlhs_le
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  -- Bound each residual term `rFn j * z j >= tFn j / D24 - |rFn j| * M`
  have hterm : ∀ j ∈ Finset.range s,
      (tFn j : ℝ) / (D24 : ℝ) - ((rFn j).natAbs : ℝ) * M ≤ (rFn j : ℝ) * z j := by
    intro j hj
    have hj_lt : j < s := Finset.mem_range.mp hj
    dsimp only [tFn]
    by_cases hr : rFn j ≥ 0
    · simp only [hr, ↓reduceIte]
      have hrR : (0 : ℝ) ≤ (rFn j : ℝ) := by exact_mod_cast hr
      have habs : ((rFn j).natAbs : ℝ) = (rFn j : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr]
      rw [habs]
      have hmul := mul_le_mul_of_nonneg_left (hM_lo j hj_lt) hrR
      have hrew : (rFn j : ℝ) * ((aQ24.getD j 0 : ℝ) / (D24 : ℝ) - M) =
          ((rFn j * aQ24.getD j 0 : Int) : ℝ) / (D24 : ℝ) - (rFn j : ℝ) * M := by push_cast; ring
      linarith
    · simp only [hr, ↓reduceIte]
      have hr_neg : rFn j < 0 := by omega
      have hrR : (rFn j : ℝ) ≤ 0 := by exact_mod_cast hr_neg.le
      have habs : ((rFn j).natAbs : ℝ) = -(rFn j : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hr_neg.le]; push_cast; ring
      rw [habs]
      have hmul := mul_le_mul_of_nonpos_left (hM_hi j hj_lt) hrR
      have hrew : (rFn j : ℝ) * ((bQ24.getD j 0 : ℝ) / (D24 : ℝ) + M) =
          ((rFn j * bQ24.getD j 0 : Int) : ℝ) / (D24 : ℝ) - (-(rFn j : ℝ)) * M := by push_cast; ring
      linarith
  have hsum_term := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul] at hsum_term
  -- Relate `∑ res.1[j] * z j` to `∑ rFn j * z j ± scale * z u`
  have hu_mem : u ∈ Finset.range s := Finset.mem_range.mpr hu
  have hsplit : ∑ j ∈ Finset.range s, (res.1.getD j 0 : ℝ) * z j =
      (∑ j ∈ Finset.range s, (rFn j : ℝ) * z j) +
        (if isHi then (scale : ℝ) * z u else -(scale : ℝ) * z u) := by
    have hdiff : ∀ j ∈ Finset.range s,
        (res.1.getD j 0 : ℝ) * z j - (rFn j : ℝ) * z j =
          if j = u then (if isHi then (scale : ℝ) * z u else -(scale : ℝ) * z u) else 0 := by
      intro j _
      dsimp only [rFn]
      by_cases hju : j = u
      · subst hju; cases isHi <;> simp <;> ring
      · simp [hju]
    have hs := Finset.sum_congr rfl hdiff
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range s) u] at hs
    simp only [hu_mem, ↓reduceIte] at hs
    linarith
  have hl1_R : (∑ j ∈ Finset.range s, ((rFn j).natAbs : ℝ)) * 2 ≤ (scale : ℝ) := by
    have : (∑ j ∈ Finset.range s, (rFn j).natAbs) * 2 ≤ scale := hl1_le
    exact_mod_cast this
  have hM_bound : (∑ j ∈ Finset.range s, ((rFn j).natAbs : ℝ)) * M ≤ (scale : ℝ) * (M / 2) := by
    nlinarith
  have hlhs_R : (res.2 : ℝ) / (D24 : ℝ) +
      (if isHi then -(scale : ℝ) * ((bQ24.getD u 0 : ℝ) / (D24 : ℝ))
       else (scale : ℝ) * ((aQ24.getD u 0 : ℝ) / (D24 : ℝ))) -
      (∑ j ∈ Finset.range s, (tFn j : ℝ)) / (D24 : ℝ) ≤ 0 := by
    have hlhs_cast : ((res.2 + (if isHi then -(scale : Int) * bQ24.getD u 0 else (scale : Int) * aQ24.getD u 0) -
        ∑ j ∈ Finset.range s, tFn j : Int) : ℝ) ≤ 0 := by exact_mod_cast hlhs_le
    have hdiv := div_le_div_of_nonneg_right hlhs_cast hd_pos.le
    rw [zero_div] at hdiv
    cases isHi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdiv ⊢
      have hrew : ((res.2 + (scale : Int) * aQ24.getD u 0 - ∑ j ∈ Finset.range s, tFn j : Int) : ℝ) / (D24 : ℝ) =
          (res.2 : ℝ) / (D24 : ℝ) + (scale : ℝ) * ((aQ24.getD u 0 : ℝ) / (D24 : ℝ)) -
          (∑ j ∈ Finset.range s, (tFn j : ℝ)) / (D24 : ℝ) := by push_cast; ring
      linarith
    | true =>
      simp only [↓reduceIte] at hdiv ⊢
      have hrew : ((res.2 + -(scale : Int) * bQ24.getD u 0 - ∑ j ∈ Finset.range s, tFn j : Int) : ℝ) / (D24 : ℝ) =
          (res.2 : ℝ) / (D24 : ℝ) + -(scale : ℝ) * ((bQ24.getD u 0 : ℝ) / (D24 : ℝ)) -
          (∑ j ∈ Finset.range s, (tFn j : ℝ)) / (D24 : ℝ) := by push_cast; ring
      linarith
  have hscale_R : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale_pos
  cases isHi <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hsplit hlhs_R ⊢; nlinarith)

/-- Master Contraction-Box Theorem (`M ≤ M / 2 → M = 0`):
Zero exact rational matrix inversion! Certifies `a_u ≤ z u ≤ b_u` for ALL `u < s` simultaneously! -/
theorem checkBoxContraction_sound {s scale : Nat} {constrs : Array SparseConstraint}
    {aQ24 bQ24 : Array Int} {dualLo dualHi : Array FarkasDual} {z : Nat → ℝ}
    (hvalid : ∀ c ∈ constrs.toList, evalSparse c.coeffs z ≤ (c.rhsQ24 : ℝ) / (D24 : ℝ))
    (hsupp : ∀ c ∈ constrs.toList, ∀ p ∈ c.coeffs, p.1 < s)
    (hchk : checkBoxContraction s scale constrs aQ24 bQ24 dualLo dualHi = true) :
    ∀ u < s, (aQ24.getD u 0 : ℝ) / (D24 : ℝ) ≤ z u ∧ z u ≤ (bQ24.getD u 0 : ℝ) / (D24 : ℝ) := by
  unfold checkBoxContraction at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hs_pos, _⟩, _⟩, _⟩, _⟩, hall⟩ := hchk
  have hall' := List.all_eq_true.mp hall
  let viol : Nat → ℝ := fun u =>
    max 0 (max ((aQ24.getD u 0 : ℝ) / (D24 : ℝ) - z u) (z u - (bQ24.getD u 0 : ℝ) / (D24 : ℝ)))
  have hne : (Finset.range s).Nonempty := ⟨0, Finset.mem_range.mpr hs_pos⟩
  let M : ℝ := (Finset.range s).sup' hne viol
  have hM_ge : ∀ j < s, viol j ≤ M := fun j hj => Finset.le_sup' viol (Finset.mem_range.mpr hj)
  have hM_nn : 0 ≤ M := le_trans (le_max_left 0 _) (hM_ge 0 hs_pos)
  have hM_lo : ∀ j < s, (aQ24.getD j 0 : ℝ) / (D24 : ℝ) - M ≤ z j := fun j hj => by
    have h1 := hM_ge j hj; dsimp only [viol] at h1
    have h2 : (aQ24.getD j 0 : ℝ) / (D24 : ℝ) - z j ≤ M :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h1)
    linarith
  have hM_hi : ∀ j < s, z j ≤ (bQ24.getD j 0 : ℝ) / (D24 : ℝ) + M := fun j hj => by
    have h1 := hM_ge j hj; dsimp only [viol] at h1
    have h2 : z j - (bQ24.getD j 0 : ℝ) / (D24 : ℝ) ≤ M :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h1)
    linarith
  have hM_half : M ≤ M / 2 := by
    apply Finset.sup'_le hne
    intro u hu
    have hu_lt : u < s := Finset.mem_range.mp hu
    have hpair := hall' u (List.mem_range.mpr hu_lt)
    simp only [Bool.and_eq_true] at hpair
    have hlo := oneBoxDual_ineq (isHi := false) hu_lt hM_nn hM_lo hM_hi hvalid hsupp hpair.1
    have hhi := oneBoxDual_ineq (isHi := true)  hu_lt hM_nn hM_lo hM_hi hvalid hsupp hpair.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hlo hhi
    dsimp only [viol]
    exact max_le (by linarith) (max_le hlo hhi)
  have hM_zero : M = 0 := by linarith
  intro u hu
  have h1 := hM_lo u hu; have h2 := hM_hi u hu
  rw [hM_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-! ## Section 4: Master 1-Secant Certificate Verifier (`checkW6Cert_sound`) -/

/-- Complete zero-calculus 1-Secant certificate for a polytope `constrs` at scale `scale`
(`scale ∣ D24`, e.g. `scale = 2^20`, `D24 / scale = 16`). -/
structure W6PolyCert where
  s          : Nat
  scale      : Nat           -- e.g. 2^20 = 1048576 (divides D24 = 2^24!)
  cInt       : Nat           -- integer c (e.g. 29)
  lnCDivPiLo : Nat           -- verified via lnCDivPiCheck cInt lnCDivPiLo lnCDivPiHi
  lnCDivPiHi : Nat
  lgsRLoQ24  : Int           -- lower bound on lgs_R * 2^24
  lgsRHiQ24  : Int           -- upper bound on lgs_R * 2^24
  aQ24       : Array Int     -- certified box lower bounds
  bQ24       : Array Int     -- certified box upper bounds
  dualLo     : Array FarkasDual
  dualHi     : Array FarkasDual
  dualObj    : FarkasDual
  qLinesQ24  : Array Int     -- certified intercepts q_u for checkLineAboveStepEnv
  boundQ24   : Int           -- certified total upper bound on `c + ∑ ln θ_3(...)` in Q24!
  deriving Repr

/-- Pure-`Int` boolean verifier for `W6PolyCert`. -/
def checkW6PolyCert (constrs : Array SparseConstraint) (cert : W6PolyCert) : Bool :=
  let s := cert.s
  let sc := cert.scale
  if sc == 0 || D24 % sc != 0 || cert.qLinesQ24.size != s then false
  else
    let mult : Int := (D24 / sc : Nat)
    let shLo : Int := cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)
    let shHi : Int := cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int)
    let (acc, rhsObj) := accumDual s constrs cert.dualObj
    let linesOk := (List.range s).all fun u =>
      let mQ24 : Int := -(acc.getD u 0) * mult
      let uaQ24 : Int := shLo - cert.bQ24.getD u 0
      let ubQ24 : Int := shHi - cert.aQ24.getD u 0
      checkLineAboveStepEnv uaQ24 ubQ24 mQ24 (cert.qLinesQ24.getD u 0)
    -- Total sum scaled by `D24 * sc` so zero division rounding needed:
    --   cInt * D24 * sc + rhsObj * D24 + ∑_u (max(mQ24*shLo, mQ24*shHi) * sc + q_u * D24 * sc) <= boundQ24 * D24 * sc
    -- Wait: simpler! `mQ24 * sh` is scaled by `D24 * D24`, and `rhsObj` is scaled by `sc * D24`,
    -- so multiply everything by `D24 * sc` (`rhsObj * D24`, `mQ24 * sh * sc`, `q_u * D24 * sc`)!
    let sumTerms : Int := (List.range s).foldl (fun tot u =>
      let mQ24 : Int := -(acc.getD u 0) * mult
      let shTerm : Int := max (mQ24 * shLo) (mQ24 * shHi)
      tot + shTerm * (sc : Int) + cert.qLinesQ24.getD u 0 * (D24 : Int) * (sc : Int)) 0
    let totalScaled : Int :=
      (cert.cInt : Int) * (D24 : Int) * (D24 : Int) * (sc : Int) +
      rhsObj * (D24 : Int) + sumTerms
    let boundScaled : Int := cert.boundQ24 * (D24 : Int) * (sc : Int)
    lnCDivPiCheck cert.cInt cert.lnCDivPiLo cert.lnCDivPiHi &&
    checkBoxContraction s sc constrs cert.aQ24 cert.bQ24 cert.dualLo cert.dualHi &&
    linesOk &&
    decide (totalScaled ≤ boundScaled)

/-- Master Theorem: `checkW6PolyCert constrs cert = true` proves
`c + ∑_{u<s} Real.log (theta3 (c * exp (-(lgs_R - z u)))) ≤ cert.boundQ24 / 2^24`! -/
theorem checkW6PolyCert_sound {constrs : Array SparseConstraint} {cert : W6PolyCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hvalid : ∀ c ∈ constrs.toList, evalSparse c.coeffs z ≤ (c.rhsQ24 : ℝ) / (D24 : ℝ))
    (hsupp : ∀ c ∈ constrs.toList, ∀ p ∈ c.coeffs, p.1 < cert.s)
    (hlgsLo : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ))
    (hchk : checkW6PolyCert constrs cert = true) :
    (cert.cInt : ℝ) +
      ∑ u ∈ Finset.range cert.s,
        Real.log (theta3 ((cert.cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      (cert.boundQ24 : ℝ) / (D24 : ℝ) := by
  unfold checkW6PolyCert at hchk
  by_cases hbad : (cert.scale == 0 || D24 % cert.scale != 0 || cert.qLinesQ24.size != cert.s) = true
  · simp [hbad] at hchk
  simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hlnC, hbox⟩, hlines⟩, htot⟩ := hchk
  have hsc_pos : 0 < cert.scale := by
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hbad; omega
  have hdiv_exact : (D24 / cert.scale) * cert.scale = D24 := by
    have hmod : D24 % cert.scale = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hbad; omega
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have ⟨hc4, hlnLoPi, hlnHiPi⟩ := lnCDivPiCheck_sound hlnC
  have hc_pos : 0 < cert.cInt := by omega
  have hc_R : (0 : ℝ) < (cert.cInt : ℝ) := Nat.cast_pos.mpr hc_pos
  have hlog_neg : Real.log (Real.pi / (cert.cInt : ℝ)) = -Real.log ((cert.cInt : ℝ) / Real.pi) := by
    rw [Real.log_div Real.pi_pos.ne' hc_R.ne', Real.log_div hc_R.ne' Real.pi_pos.ne']; ring
  have hlnLo : (cert.lnCDivPiLo : ℝ) / 16777216 ≤ Real.log ((cert.cInt : ℝ) / Real.pi) := by
    rw [hlog_neg] at hlnHiPi; linarith
  have hlnHi : Real.log ((cert.cInt : ℝ) / Real.pi) ≤ (cert.lnCDivPiHi : ℝ) / 16777216 := by
    rw [hlog_neg] at hlnLoPi; linarith
  have hbox_z := checkBoxContraction_sound hvalid hsupp hbox
  have hlines' := List.all_eq_true.mp hlines
  have htot_le := of_decide_eq_true htot
  have hacc := (accumDual_sound (dual := cert.dualObj) hvalid hsupp).2
  set res := accumDual cert.s constrs cert.dualObj
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hsc_R : (0 : ℝ) < (cert.scale : ℝ) := Nat.cast_pos.mpr hsc_pos
  -- Define `shift = lgsR - ln(c / pi)`
  let shift : ℝ := lgsR - Real.log ((cert.cInt : ℝ) / Real.pi)
  have hshLo : ((cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int) : Int) : ℝ) / (D24 : ℝ) ≤ shift := by
    dsimp only [shift]; push_cast
    have h1 : Real.log ((cert.cInt : ℝ) / Real.pi) ≤ (cert.lnCDivPiHi : ℝ) / (D24 : ℝ) := by
      simpa [D24] using hlnHi
    linarith [sub_div (cert.lgsRLoQ24 : ℝ) (cert.lnCDivPiHi : ℝ) (D24 : ℝ)]
  have hshHi : shift ≤ ((cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int) : Int) : ℝ) / (D24 : ℝ) := by
    dsimp only [shift]; push_cast
    have h1 : (cert.lnCDivPiLo : ℝ) / (D24 : ℝ) ≤ Real.log ((cert.cInt : ℝ) / Real.pi) := by
      simpa [D24] using hlnLo
    linarith [sub_div (cert.lgsRHiQ24 : ℝ) (cert.lnCDivPiLo : ℝ) (D24 : ℝ)]
  let mult : Int := (D24 / cert.scale : Nat)
  have hmult_R : (mult : ℝ) / (D24 : ℝ) = 1 / (cert.scale : ℝ) := by
    have hm : (mult : ℝ) * (cert.scale : ℝ) = (D24 : ℝ) := by
      dsimp only [mult]; exact_mod_cast hdiv_exact
    field_simp [hd_pos.ne', hsc_R.ne']; linarith
  -- Per-coordinate bound using `checkLineAboveStepEnv_sound`
  have hcoord : ∀ u ∈ Finset.range cert.s,
      Real.log (theta3 ((cert.cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (max (-(res.1.getD u 0) * mult * (cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)))
             (-(res.1.getD u 0) * mult * (cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int))) : ℝ) /
          ((D24 : ℝ) * (D24 : ℝ)) +
        (cert.qLinesQ24.getD u 0 : ℝ) / (D24 : ℝ) +
        ((res.1.getD u 0 : ℝ) / (cert.scale : ℝ)) * z u := by
    intro u hu
    have hu_lt : u < cert.s := Finset.mem_range.mp hu
    have harg : (cert.cInt : ℝ) * Real.exp (-(lgsR - z u)) = Real.pi * Real.exp (-(shift - z u)) := by
      dsimp only [shift]
      have hrew : -((lgsR - Real.log ((cert.cInt : ℝ) / Real.pi)) - z u) =
          Real.log ((cert.cInt : ℝ) / Real.pi) + (-(lgsR - z u)) := by ring
      rw [hrew, Real.exp_add, Real.exp_log (div_pos hc_R Real.pi_pos)]
      field_simp [Real.pi_ne_zero]
    rw [harg]
    have ⟨hzu_lo, hzu_hi⟩ := hbox_z u hu_lt
    have hua : (((cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)) - cert.bQ24.getD u 0 : Int) : ℝ) / (D24 : ℝ) ≤
        shift - z u := by
      push_cast at hshLo ⊢; rw [sub_div]; linarith
    have hub : shift - z u ≤
        (((cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int)) - cert.aQ24.getD u 0 : Int) : ℝ) / (D24 : ℝ) := by
      push_cast at hshHi ⊢; rw [sub_div]; linarith
    have hline := checkLineAboveStepEnv_sound (hlines' u (List.mem_range.mpr hu_lt)) hua hub
    -- Split `m * (shift - z u) = m * shift + (res.1[u] / scale) * z u`
    let mR : ℝ := ((-(res.1.getD u 0) * mult : Int) : ℝ) / (D24 : ℝ)
    have hm_z : mR * (-z u) = ((res.1.getD u 0 : ℝ) / (cert.scale : ℝ)) * z u := by
      dsimp only [mR]; push_cast
      have : (mult : ℝ) / (D24 : ℝ) = 1 / (cert.scale : ℝ) := hmult_R
      calc
        -(res.1.getD u 0 : ℝ) * (mult : ℝ) / (D24 : ℝ) * -z u
            = (res.1.getD u 0 : ℝ) * ((mult : ℝ) / (D24 : ℝ)) * z u := by ring
        _ = (res.1.getD u 0 : ℝ) * (1 / (cert.scale : ℝ)) * z u := by rw [this]
        _ = (res.1.getD u 0 : ℝ) / (cert.scale : ℝ) * z u := by ring
    have hm_sh : mR * shift ≤
        (max (-(res.1.getD u 0) * mult * (cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)))
             (-(res.1.getD u 0) * mult * (cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int))) : ℝ) /
          ((D24 : ℝ) * (D24 : ℝ)) := by
      dsimp only [mR]
      by_cases hm_nn : 0 ≤ (-(res.1.getD u 0) * mult : Int)
      · have h1 : 0 ≤ ((-(res.1.getD u 0) * mult : Int) : ℝ) / (D24 : ℝ) :=
          div_nonneg (by exact_mod_cast hm_nn) hd_pos.le
        have h2 := mul_le_mul_of_nonneg_left hshHi h1
        have h3 : ((-(res.1.getD u 0) * mult : Int) : ℝ) / (D24 : ℝ) *
            (((cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int) : Int) : ℝ) / (D24 : ℝ)) =
            (((-(res.1.getD u 0) * mult * (cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int)) : Int) : ℝ)) /
              ((D24 : ℝ) * (D24 : ℝ)) := by push_cast; ring
        rw [h3] at h2
        exact h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (mul_pos hd_pos hd_pos).le)
      · have h1 : ((-(res.1.getD u 0) * mult : Int) : ℝ) / (D24 : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show (-(res.1.getD u 0) * mult : Int) ≤ 0 by omega)) hd_pos.le
        have h2 := mul_le_mul_of_nonpos_left hshLo h1
        have h3 : ((-(res.1.getD u 0) * mult : Int) : ℝ) / (D24 : ℝ) *
            (((cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int) : Int) : ℝ) / (D24 : ℝ)) =
            (((-(res.1.getD u 0) * mult * (cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)) : Int) : ℝ)) /
              ((D24 : ℝ) * (D24 : ℝ)) := by push_cast; ring
        rw [h3] at h2
        exact h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (mul_pos hd_pos hd_pos).le)
    have hsplit_lin : mR * (shift - z u) = mR * shift + mR * (-z u) := by ring
    linarith [hline, hsplit_lin, hm_z, hm_sh]
  have hsum_c := Finset.sum_le_sum hcoord
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_c
  -- Combine `∑ (res.1[u] / scale) * z u <= (res.2 / D24) / scale`
  have hdual_div :
      ∑ u ∈ Finset.range cert.s, ((res.1.getD u 0 : ℝ) / (cert.scale : ℝ)) * z u ≤
        (res.2 : ℝ) / ((D24 : ℝ) * (cert.scale : ℝ)) := by
    have hrew : ∑ u ∈ Finset.range cert.s, ((res.1.getD u 0 : ℝ) / (cert.scale : ℝ)) * z u =
        (∑ u ∈ Finset.range cert.s, (res.1.getD u 0 : ℝ) * z u) / (cert.scale : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have hdiv := div_le_div_of_nonneg_right hacc hsc_R.le
    simpa [div_div] using hdiv
  -- Relate `sumTerms` foldl to Finset.sum
  let termA : Nat → Int := fun u =>
    let mQ24 : Int := -(res.1.getD u 0) * mult
    max (mQ24 * (cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)))
        (mQ24 * (cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int))) * (cert.scale : Int)
  let termB : Nat → Int := fun u =>
    cert.qLinesQ24.getD u 0 * (D24 : Int) * (cert.scale : Int)
  have hfold_sum : ∀ (ls : List Nat) (init : Int),
      ls.foldl (fun tot u => tot + termA u + termB u) init =
        init + (ls.map fun u => termA u + termB u).sum := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons u us ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have htot_le' :
      (cert.cInt : Int) * (D24 : Int) * (D24 : Int) * (cert.scale : Int) +
        res.2 * (D24 : Int) + (List.range cert.s).foldl (fun tot u => tot + termA u + termB u) 0 ≤
      cert.boundQ24 * (D24 : Int) * (cert.scale : Int) := htot_le
  rw [hfold_sum, Int.zero_add, list_range_map_sum] at htot_le'
  -- Divide `htot_le'` by `D24 * D24 * scale > 0`!
  have hden_pos : (0 : ℝ) < (D24 : ℝ) * (D24 : ℝ) * (cert.scale : ℝ) := by positivity
  have htot_R :
      (((cert.cInt : Int) * (D24 : Int) * (D24 : Int) * (cert.scale : Int) +
        res.2 * (D24 : Int) + ∑ u ∈ Finset.range cert.s, (termA u + termB u) : Int) : ℝ) ≤
      ((cert.boundQ24 * (D24 : Int) * (cert.scale : Int) : Int) : ℝ) := Int.cast_le.mpr htot_le'
  have hdiv_all := div_le_div_of_nonneg_right htot_R hden_pos.le
  have hrhs_simp : ((cert.boundQ24 * (D24 : Int) * (cert.scale : Int) : Int) : ℝ) /
      ((D24 : ℝ) * (D24 : ℝ) * (cert.scale : ℝ)) = (cert.boundQ24 : ℝ) / (D24 : ℝ) := by
    push_cast; field_simp [hd_pos.ne', hsc_R.ne']
  have hlhs_simp :
      (((cert.cInt : Int) * (D24 : Int) * (D24 : Int) * (cert.scale : Int) +
        res.2 * (D24 : Int) + ∑ u ∈ Finset.range cert.s, (termA u + termB u) : Int) : ℝ) /
      ((D24 : ℝ) * (D24 : ℝ) * (cert.scale : ℝ)) =
      (cert.cInt : ℝ) + (res.2 : ℝ) / ((D24 : ℝ) * (cert.scale : ℝ)) +
        ((∑ u ∈ Finset.range cert.s,
          (max (-(res.1.getD u 0) * mult * (cert.lgsRLoQ24 - (cert.lnCDivPiHi : Int)))
               (-(res.1.getD u 0) * mult * (cert.lgsRHiQ24 - (cert.lnCDivPiLo : Int))) : ℝ) /
            ((D24 : ℝ) * (D24 : ℝ))) +
         (∑ u ∈ Finset.range cert.s, (cert.qLinesQ24.getD u 0 : ℝ) / (D24 : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    push_cast
    rw [add_div, add_div, Finset.sum_div]
    have hc_eq : (cert.cInt : ℝ) * (D24 : ℝ) * (D24 : ℝ) * (cert.scale : ℝ) /
        ((D24 : ℝ) * (D24 : ℝ) * (cert.scale : ℝ)) = (cert.cInt : ℝ) := by
      field_simp [hd_pos.ne', hsc_R.ne']
    have hr_eq : (res.2 : ℝ) * (D24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ) * (cert.scale : ℝ)) =
        (res.2 : ℝ) / ((D24 : ℝ) * (cert.scale : ℝ)) := by
      field_simp [hd_pos.ne', hsc_R.ne']
    rw [hc_eq, hr_eq]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [termA, termB]; push_cast
    field_simp [hd_pos.ne', hsc_R.ne']
  rw [hlhs_simp, hrhs_simp] at hdiv_all
  linarith [hsum_c, hdual_div, hdiv_all]

#print axioms checkLineAboveStepEnv_sound
#print axioms checkBoxContraction_sound
#print axioms checkW6PolyCert_sound

end HermiteSVP.W6.MathElem
