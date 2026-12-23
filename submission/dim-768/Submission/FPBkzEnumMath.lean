import Submission.FPBkzBounds26
import Submission.Labels

/-!
# Pure Fixed-Point Mathematics for BKZ-26 Enumeration

Certifies all pure numerical, fixed-point accuracy, pruning completeness, Blichfeldt
optimality, and weighted Gaussian `θ₃` subtree-cost bounds used by `Submission.GenFPBkzEnum`:

1. `radMax`, `cMagBound`, `cSumBound`: 26-entry bounds giving `|c_u| < 2^20` and `∑ |c_u| < 2^22`
   for every visited enumeration candidate (and every short vector with projected norm `< 0.998 ‖b*_{pos}‖²`).
2. `fpCenter`, `fpDiff`, `fpTerm`, `fpRho`: exact integer recurrences matching `fpbkz_enum`,
   proved accurate to `≤ (m - u) * (1 / 2^22) * gsSqQ B pos` under `FPCholeskyInv` and
   `gsSqQ B r ≤ 2^522 * gsSqQ B pos` (with `k ≤ 768`, `FP_P = 2112`).
3. Pruning completeness: any integer `z ∉ [⌊fpCenter / 2^P⌋ - rad, ⌊fpCenter / 2^P⌋ + rad + 1]`
   satisfies `fpRho (update c u z) u > R_cur`.
4. Blichfeldt conclusion: combining `exists_short_proj_blichfeldt` with `ceConst m ≥ 1`
   and `gsSqQ B pos ≤ 207 * (∏ u, gsSqQ B (pos + u))^(1/m)` yields the `1005/1000`-relaxed
   Blichfeldt inequality in both `found = 1` and `found = 0` outcomes.
5. Weighted `θ₃` subtree cost bound: `enumSubtreeCost ≤ 1950000000000000000000000000000` (`1.95 × 10^30`).
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

-- =====================================================================
-- 1. Lookup Tables (`radMax`, `cMagBound`, `cSumBound`, `radRatNum`, `prodCeil`)
-- =====================================================================

/-- Upper bound on the enumeration radius `rad` at level `u ∈ 0..35` (`(339/250)^u < (radMax u)^2`). -/
def radMax : Nat → Nat
  | 0  => 2 | 1  => 2 | 2  => 2 | 3  => 2 | 4  => 2
  | 5  => 3 | 6  => 3 | 7  => 3 | 8  => 4 | 9  => 4
  | 10 => 5 | 11 => 6 | 12 => 7 | 13 => 8 | 14 => 9
  | 15 => 10 | 16 => 12 | 17 => 14 | 18 => 16 | 19 => 19
  | 20 => 22 | 21 => 25 | 22 => 29 | 23 => 34 | 24 => 39
  | 25 => 46 | 26 => 53 | 27 => 62 | 28 => 72 | 29 => 83
  | 30 => 97 | 31 => 113 | 32 => 131 | 33 => 153 | 34 => 178
  | _  => 207

theorem radMax_pos (u : Nat) : 1 ≤ radMax u := by
  by_cases h : u < 36
  · interval_cases u <;> decide
  · unfold radMax; split <;> omega

theorem radMax_le_46 (u : Nat) : radMax u ≤ 207 := by
  by_cases h : u < 36
  · interval_cases u <;> decide
  · unfold radMax; split <;> omega

theorem alpha_pow_lt_radMax_sq {u : Nat} (hu : u < 36) :
    (1341 / 1000 : ℚ) ^ u < (radMax u : ℚ) ^ 2 := by
  by_cases h18 : u < 18
  · interval_cases u <;> norm_num [radMax]
  · interval_cases u <;> norm_num [radMax]

/-- Structural-recursion helper for `cSumBound`: `cSumBoundAux d = cSumBound (36 - d)`. -/
def cSumBoundAux : Nat → ℚ
  | 0 => 0
  | d + 1 => ((radMax (35 - d) + 1 : Nat) : ℚ) + (1502 / 1000 : ℚ) * cSumBoundAux d

/-- Recursive rational upper bound on `∑_{j=u}^{m-1} |c_j|` (`u ≤ 36`). -/
def cSumBound (u : Nat) : ℚ := cSumBoundAux (36 - u)

/-- Recursive rational upper bound on `|c_u|` (`u < 36`). -/
def cMagBound (u : Nat) : ℚ :=
  ((radMax u + 1 : Nat) : ℚ) + (502 / 1000 : ℚ) * cSumBound (u + 1)

private theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := h a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := ih hfs (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hs (Finset.prod_nonneg hfs) (hfa.trans hga)

theorem cSumBound_eq_add {u : Nat} (hu : u < 36) :
    cSumBound u = cMagBound u + cSumBound (u + 1) := by
  unfold cMagBound cSumBound
  have h1 : 36 - u = (36 - (u + 1)) + 1 := by omega
  have h2 : 35 - (36 - (u + 1)) = u := by omega
  rw [h1, cSumBoundAux, h2]
  ring

theorem cSumBound_nonneg (u : Nat) : 0 ≤ cSumBound u := by
  unfold cSumBound
  have haux : ∀ d, 0 ≤ cSumBoundAux d := by
    intro d
    induction d with
    | zero => simp [cSumBoundAux]
    | succ d ih => unfold cSumBoundAux; positivity
  exact haux (36 - u)

theorem cSumBound_antitone {a b : Nat} (hab : a ≤ b) : cSumBound b ≤ cSumBound a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : cSumBound (a + d + 1) ≤ cSumBound (a + d) := by
      by_cases h : a + d < 36
      · rw [cSumBound_eq_add h]
        have hm : 0 ≤ cMagBound (a + d) := by
          unfold cMagBound
          exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (cSumBound_nonneg _))
        linarith
      · unfold cSumBound
        rw [show 36 - (a + d + 1) = 0 by omega, show 36 - (a + d) = 0 by omega]
    rw [← Nat.add_assoc]
    exact hstep.trans ih

/-- Integer ceiling table for `cSumBoundAux d` (`0 ≤ d ≤ 36`). -/
def cSumCeil : Nat → Nat
  | 0  => 0 | 1  => 208 | 2  => 492 | 3  => 893 | 4  => 1474
  | 5  => 2328 | 6  => 3595 | 7  => 5484 | 8  => 8310 | 9  => 12545
  | 10 => 18897 | 11 => 28431 | 12 => 42744 | 13 => 64237 | 14 => 96514
  | 15 => 144991 | 16 => 217800 | 17 => 327156 | 18 => 491406 | 19 => 738107
  | 20 => 1108650 | 21 => 1665204 | 22 => 2501147 | 23 => 3756732 | 24 => 5642620
  | 25 => 8475223 | 26 => 12729791 | 27 => 19120152 | 28 => 28718474 | 29 => 43135152
  | 30 => 64789003 | 31 => 97313087 | 32 => 146164260 | 33 => 219538722 | 34 => 329747164
  | 35 => 495280244
  | _  => 743910930

theorem cSumBoundAux_le_ceil {d : Nat} (hd : d ≤ 36) : cSumBoundAux d ≤ (cSumCeil d : ℚ) := by
  induction d with
  | zero => simp [cSumBoundAux, cSumCeil]
  | succ d ih =>
    unfold cSumBoundAux
    have h1 := ih (by omega)
    have h2 : ((radMax (35 - d) + 1 : Nat) : ℚ) + (1502 / 1000 : ℚ) * (cSumCeil d : ℚ) ≤
        (cSumCeil (d + 1) : ℚ) := by
      have hd35 : d < 36 := by omega
      by_cases h18 : d < 18
      · interval_cases d <;> norm_num [radMax, cSumCeil]
      · interval_cases d <;> norm_num [radMax, cSumCeil]
    linarith

theorem cSumBound_lt_pow22 {u : Nat} (hu : u ≤ 36) : cSumBound u < (2 : ℚ) ^ 30 := by
  have h1 := cSumBoundAux_le_ceil (d := 36 - u) (by omega)
  have h2 : (cSumCeil (36 - u) : ℚ) < (2 : ℚ) ^ 30 := by
    have hd : 36 - u ≤ 36 := by omega
    set d := 36 - u
    by_cases h18 : d ≤ 18
    · interval_cases d <;> norm_num [cSumCeil]
    · interval_cases d <;> norm_num [cSumCeil]
  exact h1.trans_lt h2

theorem cMagBound_lt_pow20 {u : Nat} (hu : u < 36) : cMagBound u < (2 : ℚ) ^ 28 := by
  unfold cMagBound cSumBound
  have h1 := cSumBoundAux_le_ceil (d := 36 - (u + 1)) (by omega)
  have h2 : ((radMax u + 1 : Nat) : ℚ) + (502 / 1000 : ℚ) * (cSumCeil (36 - (u + 1)) : ℚ) < (2 : ℚ) ^ 28 := by
    by_cases h18 : u < 18
    · interval_cases u <;> norm_num [radMax, cSumCeil]
    · interval_cases u <;> norm_num [radMax, cSumCeil]
  linarith

/-- Certified Jacobi-theta factors `thetaFac36 u / 10000 ≥ θ₃(π (11/5)² / ((1001/1000) * (1341/1000)^u))`. -/
def thetaFac36 : Nat → Nat
  |  0 => 10001 |  1 => 10001 |  2 => 10005 |  3 => 10038 |  4 => 10185 |  5 => 10608
  |  6 => 11475 |  7 => 12862 |  8 => 14741 |  9 => 17035 | 10 => 19723 | 11 => 22839
  | 12 => 26448 | 13 => 30627 | 14 => 35466 | 15 => 41070 | 16 => 47560 | 17 => 55076
  | 18 => 63778 | 19 => 73855 | 20 => 85525 | 21 => 99039 | 22 => 114690 | 23 => 132812
  | 24 => 153799 | 25 => 178100 | 26 => 206243 | 27 => 238832 | 28 => 276572 | 29 => 320274
  | 30 => 370882 | 31 => 429487 | 32 => 497352 | 33 => 575942 | 34 => 666950 | 35 => 772338
  | _  => 900000

private theorem taylor4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one] at h
  linarith

private theorem exp_lower_pow {x E : ℝ} {k : Nat} (hx : 0 ≤ x) (hk : 0 < k)
    (hE : E ≤ (1 + (x / (k : ℝ)) + (x / (k : ℝ)) ^ 2 / 2 + (x / (k : ℝ)) ^ 3 / 6 + (x / (k : ℝ)) ^ 4 / 24) ^ k) :
    E ≤ Real.exp x := by
  have hxk : 0 ≤ x / (k : ℝ) := div_nonneg hx (by positivity)
  have h1 := taylor4_le_exp hxk
  have h2 := pow_le_pow_left₀ (by positivity) h1 k
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Real.exp_nat_mul, mul_div_cancel₀ x hk0] at h2
  exact hE.trans h2

private theorem theta3_direct_case (u fNum ENum k : Nat)
    (hk : 0 < k) (hE1 : (1 : ℝ) < (ENum : ℝ) / 100)
    (hEtay : (ENum : ℝ) / 100 ≤
      (1 + ((3141592 / 1000000 : ℝ) * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) / (k : ℝ)) +
           ((3141592 / 1000000 : ℝ) * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) / (k : ℝ)) ^ 2 / 2 +
           ((3141592 / 1000000 : ℝ) * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) / (k : ℝ)) ^ 3 / 6 +
           ((3141592 / 1000000 : ℝ) * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) / (k : ℝ)) ^ 4 / 24) ^ k)
    (hf : 1 + 2 * ((ENum : ℝ) / 100) ^ 2 / (((ENum : ℝ) / 100) ^ 3 - 1) ≤ (fNum : ℝ) / 10000) :
    HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) ≤
      (fNum : ℝ) / 10000 := by
  have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hden : (0 : ℝ) < (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u := by positivity
  have ha_ge : (3141592 / 1000000 : ℝ) * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) ≤
      Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (by norm_num)) hden.le
  have hE : (ENum : ℝ) / 100 ≤ Real.exp (Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) :=
    (exp_lower_pow (by positivity) hk hEtay).trans (Real.exp_le_exp.mpr ha_ge)
  exact (HermiteSVP.Bkz.Chernoff.theta3_le_of_exp_lower (by positivity) hE1 hE).trans hf

private theorem theta3_dual_case (u fNum qNum ENum k : Nat)
    (hk : 0 < k) (hE1 : (1 : ℝ) < (ENum : ℝ) / 100)
    (hqsq : (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2 ≤ ((qNum : ℝ) / 10000) ^ 2)
    (hEtay : (ENum : ℝ) / 100 ≤
      (1 + ((3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2) / (k : ℝ)) +
           ((3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2) / (k : ℝ)) ^ 2 / 2 +
           ((3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2) / (k : ℝ)) ^ 3 / 6 +
           ((3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2) / (k : ℝ)) ^ 4 / 24) ^ k)
    (hf : ((qNum : ℝ) / 10000) * (1 + 2 * ((ENum : ℝ) / 100) ^ 2 / (((ENum : ℝ) / 100) ^ 3 - 1)) ≤ (fNum : ℝ) / 10000) :
    HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) ≤
      (fNum : ℝ) / 10000 := by
  set a := Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)
  have ha : 0 < a := by positivity
  have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hpi_div : Real.pi / a = (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2 := by
    dsimp only [a]; field_simp [Real.pi_pos.ne']
  have hq : Real.sqrt (Real.pi / a) ≤ (qNum : ℝ) / 10000 := by
    rw [hpi_div]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hqsq⟩
  have hpi2_div : Real.pi ^ 2 / a = Real.pi * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2) := by
    dsimp only [a]; field_simp [Real.pi_pos.ne']
  have hb_ge : (3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2) ≤ Real.pi ^ 2 / a := by
    rw [hpi2_div]; exact mul_le_mul_of_nonneg_right hpi (by positivity)
  have hE : (ENum : ℝ) / 100 ≤ Real.exp (Real.pi ^ 2 / a) :=
    (exp_lower_pow (by positivity) hk hEtay).trans (Real.exp_le_exp.mpr hb_ge)
  exact (HermiteSVP.Bkz.Chernoff.theta3_le_dual_of_exp_lower ha hq hE1 hE).trans hf

private theorem theta3_dual_large_case (u fNum qNum : Nat)
    (hqsq : (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2 ≤ ((qNum : ℝ) / 10000) ^ 2)
    (hb12 : (12 : ℝ) ≤ (3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2))
    (hf : ((qNum : ℝ) / 10000) * (1 + 2 * (100000 : ℝ) ^ 2 / ((100000 : ℝ) ^ 3 - 1)) ≤ (fNum : ℝ) / 10000) :
    HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) ≤
      (fNum : ℝ) / 10000 := by
  set a := Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)
  have ha : 0 < a := by positivity
  have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hpi_div : Real.pi / a = (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2 := by
    dsimp only [a]; field_simp [Real.pi_pos.ne']
  have hq : Real.sqrt (Real.pi / a) ≤ (qNum : ℝ) / 10000 := by
    rw [hpi_div]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hqsq⟩
  have hpi2_div : Real.pi ^ 2 / a = Real.pi * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (11 / 5 : ℝ) ^ 2) := by
    dsimp only [a]; field_simp [Real.pi_pos.ne']
  have hb_ge : (12 : ℝ) ≤ Real.pi ^ 2 / a := by
    rw [hpi2_div]; exact hb12.trans (mul_le_mul_of_nonneg_right hpi (by positivity))
  have hE : (100000 : ℝ) ≤ Real.exp (Real.pi ^ 2 / a) := by
    have h1 : (100000 : ℝ) ≤ (1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 : ℝ) ^ 12 := by norm_num
    have h2 : (1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 : ℝ) ^ 12 ≤ Real.exp 12 := by
      have ht := taylor4_le_exp (x := (1 : ℝ)) (by norm_num)
      have hp := pow_le_pow_left₀ (by norm_num) ht 12
      rw [← Real.exp_nat_mul] at hp; simpa [mul_one] using hp
    exact (h1.trans h2).trans (Real.exp_le_exp.mpr hb_ge)
  exact (HermiteSVP.Bkz.Chernoff.theta3_le_dual_of_exp_lower ha hq (by norm_num) hE).trans hf

theorem theta3_bound_36 {u : Nat} (hu : u < 36) :
    HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) ≤
      (thetaFac36 u : ℝ) / 10000 := by
  unfold thetaFac36
  by_cases h18 : u < 18
  · interval_cases u
    · exact theta3_direct_case 0 10001 377151160 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case 1 10001 8025426 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case 2 10005 454492 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case 3 10038 53519 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case 4 10185 10811 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case 5 10608 3293 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_case 6 11475 10967 4324 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_case 7 12862 12700 15698 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_case 8 14741 14707 87308 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_case 9 17035 17031 883894 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 10 19723 19722 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 11 22839 22838 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 12 26448 26447 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 13 30627 30626 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 14 35466 35465 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 15 41070 41069 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 16 47560 47559 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 17 55076 55074 (by norm_num) (by norm_num) (by norm_num)
  · interval_cases u
    · exact theta3_dual_large_case 18 63778 63776 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 19 73855 73853 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 20 85525 85523 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 21 99039 99037 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 22 114690 114687 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 23 132812 132809 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 24 153799 153795 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 25 178100 178096 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 26 206243 206238 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 27 238832 238827 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 28 276572 276566 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 29 320274 320267 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 30 370882 370874 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 31 429487 429478 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 32 497352 497342 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 33 575942 575930 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 34 666950 666936 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case 35 772338 772322 (by norm_num) (by norm_num) (by norm_num)

def prodCeil : Nat → Nat
  |  0 => 96546357344058907003465982719 |  1 => 96536703673691537849681014617
  |  2 => 96488459443969553073144442395 |  3 => 96123191316965085747304684593
  |  4 => 94377212878708969805895615702 |  5 => 88967960858511472290625580412
  |  6 => 77531992033561195895970004716 |  7 => 60279888068388427846345828577
  |  8 => 40892672185325573466078168765 |  9 => 24005090804417712630512573387
  | 10 => 12171115349803636683320272467 | 11 => 5329092933054703219633203059
  | 12 => 2014932294712153364955082826 | 13 => 657894111310984871177419540
  | 14 => 185499946797209967624603716 | 15 => 45166775455858282840176215
  | 16 => 9496798876336897148901643 | 17 => 1724308024609066952738333
  | 18 => 270360943367472632057815 | 19 => 36606992535031159983456
  | 20 => 4280268054373710608998 | 21 => 432180055773352983067
  | 22 => 37682453201966429773 | 23 => 2837277746134869573
  | 24 => 184479596495092268 | 25 => 10358203059803047
  | 26 => 502232951411832 | 27 => 21028712710685
  | 28 => 760334115915 | 29 => 23740113650
  | 30 => 640098836 | 31 => 14903800
  | 32 => 299663 | 33 => 5203
  | 34 => 78 | _  => 1

def enumNodeCy (u : Nat) : Nat :=
  13900000 + (35 - u) * 122000 + (2 * radMax u + 2) * 247000

theorem prodCeil_step {v : Nat} (hv : v < 35) :
    thetaFac36 (v + 1) * prodCeil (v + 1) ≤ 10000 * prodCeil v := by
  by_cases h18 : v < 18
  · interval_cases v <;> decide
  · interval_cases v <;> decide

theorem prod_thetaFac_le_prodCeil {v m : Nat} (hm : m ≤ 36) (hv : v < m) :
    ∏ j : Fin (m - 1 - v), ((thetaFac36 (v + 1 + j.val) : ℝ) / 10000) ≤ (prodCeil v : ℝ) := by
  have hfac_ge1 : ∀ j : Nat, (1 : ℝ) ≤ (thetaFac36 j : ℝ) / 10000 := fun j => by
    by_cases hj : j < 36
    · by_cases h18 : j < 18
      · interval_cases j <;> norm_num [thetaFac36]
      · interval_cases j <;> norm_num [thetaFac36]
    · unfold thetaFac36; split <;> norm_num
  have h1 : ∏ j : Fin (m - 1 - v), ((thetaFac36 (v + 1 + j.val) : ℝ) / 10000) ≤
      ∏ j : Fin (35 - v), ((thetaFac36 (v + 1 + j.val) : ℝ) / 10000) := by
    have hle : m - 1 - v ≤ 35 - v := by omega
    rw [Fin.prod_univ_eq_prod_range (fun t => (thetaFac36 (v + 1 + t) : ℝ) / 10000),
        Fin.prod_univ_eq_prod_range (fun t => (thetaFac36 (v + 1 + t) : ℝ) / 10000)]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he]; clear he hle
    induction e with
    | zero => simp
    | succ e ih =>
      rw [← Nat.add_assoc, Finset.prod_range_succ]
      have hnn : 0 ≤ ∏ t ∈ Finset.range (m - 1 - v + e), ((thetaFac36 (v + 1 + t) : ℝ) / 10000) :=
        Finset.prod_nonneg fun t _ => by linarith [hfac_ge1 (v + 1 + t)]
      exact ih.trans (le_mul_of_one_le_right hnn (hfac_ge1 _))
  suffices h2 : ∀ d, d ≤ 35 →
      ∏ j : Fin d, ((thetaFac36 (35 - d + 1 + j.val) : ℝ) / 10000) ≤ (prodCeil (35 - d) : ℝ) by
    have hv_eq : 35 - (35 - v) = v := by omega
    have h := h2 (35 - v) (by omega)
    rw [hv_eq] at h
    exact h1.trans h
  intro d
  induction d with
  | zero => intro _; simp [prodCeil]
  | succ d ih =>
    intro hd
    have hstep := prodCeil_step (v := 35 - (d + 1)) (by omega)
    have hstepR : ((thetaFac36 (35 - d) : Nat) : ℝ) * (prodCeil (35 - d) : ℝ) ≤
        10000 * (prodCeil (35 - (d + 1)) : ℝ) := by
      have hidx : 35 - (d + 1) + 1 = 35 - d := by omega
      rw [hidx] at hstep
      exact_mod_cast hstep
    have hprod_split :
        ∏ j : Fin (d + 1), ((thetaFac36 (35 - (d + 1) + 1 + j.val) : ℝ) / 10000) =
        ((thetaFac36 (35 - d) : ℝ) / 10000) *
        ∏ j : Fin d, ((thetaFac36 (35 - d + 1 + j.val) : ℝ) / 10000) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · have h0 : 35 - (d + 1) + 1 + (0 : Fin (d + 1)).val = 35 - d := by simp; omega
        rw [h0]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hs : 35 - (d + 1) + 1 + j.succ.val = 35 - d + 1 + j.val := by simp [Fin.val_succ]; omega
        rw [hs]
    rw [hprod_split]
    have hih := ih (by omega)
    have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (thetaFac36 (35 - d) : ℝ) / 10000)
    have hdiv : (thetaFac36 (35 - d) : ℝ) / 10000 * (prodCeil (35 - d) : ℝ) ≤ (prodCeil (35 - (d + 1)) : ℝ) := by
      linarith
    exact hmul.trans hdiv

theorem sum_prodCeil_nodeCy_le :
    ∑ v ∈ Finset.range 36, 4019337 * prodCeil v * enumNodeCy v ≤ 62100000000000000000000000000000000000000000 := by
  decide

-- =====================================================================
-- 2. Fixed-Point Recurrences & Accuracy Bounds
-- =====================================================================

/-- Exact integer `center[u]` computed by `enum_center_lp`. -/
def fpCenter (MU : Nat → Nat → Int) (pos m : Nat) (c : Fin m → Int) (u : Nat) : Int :=
  - ∑ j : Fin m, if u < j.val then c j * MU (pos + j.val) (pos + u) else 0

/-- Exact integer `diff = c[u] * 2^P - center[u]` computed in `enum_try_c`. -/
def fpDiff (MU : Nat → Nat → Int) (pos m : Nat) (c : Fin m → Int) (u : Nat) (hu : u < m) : Int :=
  c ⟨u, hu⟩ * (2 : Int) ^ FP_P - fpCenter MU pos m c u

/-- Exact integer `term = floor(floor(diff^2 / 2^P) * D[pos+u] / 2^P)` computed in `enum_try_c`. -/
def fpTerm (MU : Nat → Nat → Int) (D : Nat → Int) (pos m : Nat) (c : Fin m → Int)
    (u : Nat) (hu : u < m) : Int :=
  (((fpDiff MU pos m c u hu) ^ 2 / (2 : Int) ^ FP_P) * D (pos + u)) / (2 : Int) ^ FP_P

/-- Exact integer partial sum `rho[u] = ∑_{t=u}^{m-1} term[t]`. -/
def fpRho (MU : Nat → Nat → Int) (D : Nat → Int) (pos m : Nat) (c : Fin m → Int) (u : Nat) : Int :=
  ∑ t : Fin m, if u ≤ t.val then fpTerm MU D pos m c t.val t.isLt else 0

/-- Exact rational center `- ∑_{j > u} c[j] * gsMuQ(pos+j, pos+u)`. -/
noncomputable def exactCenter {k : Nat} (B : Fin k → Fin k → Int) (pos m : Nat) (hstop : pos + m ≤ k)
    (c : Fin m → Int) (u : Nat) (hu : u < m) : ℚ :=
  - ∑ j : Fin m, if u < j.val then
      (c j : ℚ) * gsMuQ B (pos + j.val) (pos + u) (by omega) (by omega)
    else 0

/-- Exact rational partial projected squared norm `∑_{t=u}^{m-1} (c[t] - exactCenter[t])^2 * gsSqQ(pos+t)`. -/
noncomputable def partialProjSqQ {k : Nat} (B : Fin k → Fin k → Int) (pos m : Nat) (hstop : pos + m ≤ k)
    (c : Fin m → Int) (u : Nat) : ℚ :=
  ∑ t : Fin m, if u ≤ t.val then
    ((c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt) ^ 2 * gsSqQ B (pos + t.val) (by omega)
  else 0

theorem partialProjSqQ_zero {k : Nat} (B : Fin k → Fin k → Int) (pos m : Nat) (hstop : pos + m ≤ k)
    (c : Fin m → Int) :
    partialProjSqQ B pos m hstop c 0 = projSqNormQ B pos m hstop c := by
  unfold partialProjSqQ projSqNormQ exactCenter
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Nat.zero_le, ↓reduceIte, sub_neg_eq_add]

theorem partialProjSqQ_m {k : Nat} (B : Fin k → Fin k → Int) (pos m : Nat) (hstop : pos + m ≤ k)
    (c : Fin m → Int) :
    partialProjSqQ B pos m hstop c m = 0 := by
  unfold partialProjSqQ
  refine Finset.sum_eq_zero fun t _ => by simp [show ¬ m ≤ t.val by omega]

theorem partialProjSqQ_step {k : Nat} (B : Fin k → Fin k → Int) (pos m : Nat) (hstop : pos + m ≤ k)
    (c : Fin m → Int) {u : Nat} (hu : u < m) :
    partialProjSqQ B pos m hstop c u =
      partialProjSqQ B pos m hstop c (u + 1) +
        ((c ⟨u, hu⟩ : ℚ) - exactCenter B pos m hstop c u hu) ^ 2 * gsSqQ B (pos + u) (by omega) := by
  unfold partialProjSqQ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, hu⟩ : Fin m)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, hu⟩ : Fin m))]
  simp only [le_refl, ↓reduceIte, show ¬ u + 1 ≤ u by omega, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hne : t.val ≠ u := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
  have hiff : u ≤ t.val ↔ u + 1 ≤ t.val := by omega
  simp only [hiff]

theorem fpCenter_congr {MU : Nat → Nat → Int} {pos m u : Nat} {c1 c2 : Fin m → Int}
    (h : ∀ j : Fin m, u < j.val → c1 j = c2 j) :
    fpCenter MU pos m c1 u = fpCenter MU pos m c2 u := by
  unfold fpCenter; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [h j hj]
  · rfl

theorem fpTerm_congr {MU : Nat → Nat → Int} {D : Nat → Int} {pos m u : Nat} {hu : u < m}
    {c1 c2 : Fin m → Int} (h : ∀ j : Fin m, u ≤ j.val → c1 j = c2 j) :
    fpTerm MU D pos m c1 u hu = fpTerm MU D pos m c2 u hu := by
  unfold fpTerm fpDiff
  rw [h ⟨u, hu⟩ (by dsimp; omega), fpCenter_congr (fun j hj => h j (by omega))]

theorem fpRho_congr {MU : Nat → Nat → Int} {D : Nat → Int} {pos m u : Nat}
    {c1 c2 : Fin m → Int} (h : ∀ j : Fin m, u ≤ j.val → c1 j = c2 j) :
    fpRho MU D pos m c1 u = fpRho MU D pos m c2 u := by
  unfold fpRho
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · exact fpTerm_congr (fun j hj => h j (by omega))
  · rfl

theorem fpRho_m (MU : Nat → Nat → Int) (D : Nat → Int) (pos m : Nat) (c : Fin m → Int) :
    fpRho MU D pos m c m = 0 := by
  unfold fpRho
  refine Finset.sum_eq_zero fun t _ => by simp [show ¬ m ≤ t.val by omega]

theorem fpRho_step (MU : Nat → Nat → Int) (D : Nat → Int) (pos m : Nat) (c : Fin m → Int)
    {u : Nat} (hu : u < m) :
    fpRho MU D pos m c u = fpRho MU D pos m c (u + 1) + fpTerm MU D pos m c u hu := by
  unfold fpRho
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, hu⟩ : Fin m)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, hu⟩ : Fin m))]
  simp only [le_refl, ↓reduceIte, show ¬ u + 1 ≤ u by omega, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hne : t.val ≠ u := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
  have hiff : u ≤ t.val ↔ u + 1 ≤ t.val := by omega
  simp only [hiff]

theorem fpTerm_nonneg {MU : Nat → Nat → Int} {D : Nat → Int} {pos m u : Nat} (hu : u < m)
    (c : Fin m → Int) (hD : 0 ≤ D (pos + u)) :
    0 ≤ fpTerm MU D pos m c u hu := by
  unfold fpTerm
  have h1 : (0 : Int) ≤ (fpDiff MU pos m c u hu) ^ 2 := sq_nonneg _
  have h2 : (0 : Int) ≤ (fpDiff MU pos m c u hu) ^ 2 / (2 : Int) ^ FP_P := Int.ediv_nonneg h1 (by positivity)
  exact Int.ediv_nonneg (mul_nonneg h2 hD) (by positivity)

theorem fpRho_nonneg {MU : Nat → Nat → Int} {D : Nat → Int} {pos m u : Nat}
    (c : Fin m → Int) (hD : ∀ t : Fin m, 0 ≤ D (pos + t.val)) :
    0 ≤ fpRho MU D pos m c u := by
  unfold fpRho
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · exact fpTerm_nonneg t.isLt c (hD t)
  · exact le_rfl

theorem fpRho_antitone {MU : Nat → Nat → Int} {D : Nat → Int} {pos m a b : Nat}
    (hab : a ≤ b) (c : Fin m → Int) (hD : ∀ t : Fin m, 0 ≤ D (pos + t.val)) :
    fpRho MU D pos m c b ≤ fpRho MU D pos m c a := by
  unfold fpRho
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact fpTerm_nonneg t.isLt c (hD t)
  · exact le_rfl

/-- `32 * (13/4)^a / 2^FP_P ≤ 1 / 2^832` for any `a ≤ 768` and `FP_P = 2176`. -/
theorem pow8_div_powP_le {a : Nat} (ha : a ≤ 768) :
    32 * ((13 / 4 : ℚ) ^ a / (2 : ℚ) ^ FP_P) ≤ 1 / (2 : ℚ) ^ 832 := by
  have h1 : (13 / 4 : ℚ) ^ a ≤ (2 : ℚ) ^ 1308 := by
    have h4 : (13 / 4 : ℚ) ^ 4 ≤ (112 : ℚ) := by norm_num
    have h16 : (112 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 109 := by norm_num
    have h192 : (112 : ℚ) ^ 192 ≤ (2 : ℚ) ^ 1308 := by
      calc (112 : ℚ) ^ 192 = ((112 : ℚ) ^ 16) ^ 12 := by rw [← pow_mul]
        _ ≤ ((2 : ℚ) ^ 109) ^ 12 := pow_le_pow_left₀ (by positivity) h16 12
        _ = (2 : ℚ) ^ 1308 := by rw [← pow_mul]
    calc (13 / 4 : ℚ) ^ a ≤ (13 / 4 : ℚ) ^ 768 := pow_le_pow_right₀ (by norm_num) ha
      _ = ((13 / 4 : ℚ) ^ 4) ^ 192 := by rw [← pow_mul]
      _ ≤ (112 : ℚ) ^ 192 := pow_le_pow_left₀ (by positivity) h4 192
      _ ≤ (2 : ℚ) ^ 1308 := h192
  have h32 : 32 * (13 / 4 : ℚ) ^ a ≤ (2 : ℚ) ^ 1344 := by
    have hle : (2 : ℚ) ^ 1313 ≤ (2 : ℚ) ^ 1344 := pow_le_pow_right₀ (by norm_num) (by decide)
    calc 32 * (13 / 4 : ℚ) ^ a ≤ (2 : ℚ) ^ 5 * (2 : ℚ) ^ 1308 := by
          have : (32 : ℚ) = (2 : ℚ) ^ 5 := by norm_num
          rw [this]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℚ) ^ 1313 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1344 := hle
  have hP : (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 1344 * (2 : ℚ) ^ 832 := by
    unfold FP_P; rw [← pow_add]
  rw [mul_div_assoc', hP, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ 832 := by positivity
  simpa [one_mul] using mul_le_mul_of_nonneg_right h32 hpos

/-- Under `FPCholeskyInv` with `k ≤ 768`, `|MU a b / 2^P| ≤ 502 / 1000`. -/
theorem fp_MU_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {a b : Nat} (ha : a < k) (hb : b < a) :
    |(MU a b : ℚ) / (2 : ℚ) ^ FP_P| ≤ 502 / 1000 := by
  have h1 := inv.hMU_err a b ha hb
  have h2 := inv.hmu a b ha hb
  have h3 : 32 * ((13 / 4 : ℚ) ^ b / (2 : ℚ) ^ FP_P) ≤ 1 / 1000 := by
    have hle := pow8_div_powP_le (a := b) (by omega)
    have hpow : (1 : ℚ) / (2 : ℚ) ^ 832 ≤ 1 / 1000 := by
      have : (1000 : ℚ) ≤ (2 : ℚ) ^ 832 := by
        calc (1000 : ℚ) ≤ (2 : ℚ) ^ 10 := by norm_num
          _ ≤ (2 : ℚ) ^ 832 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact one_div_le_one_div_of_le (by norm_num) this
    linarith
  have htri : |(MU a b : ℚ) / (2 : ℚ) ^ FP_P| ≤
      |(MU a b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B a b ha (by omega)| + |gsMuQ B a b ha (by omega)| := by
    have := abs_add_le ((MU a b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B a b ha (by omega)) (gsMuQ B a b ha (by omega))
    simpa using this
  linarith

/-- Under `FPCholeskyInv` with `k ≤ 768`, `|(D a : ℚ) / 2^P - gsSqQ B a| ≤ (1 / 2^832) * gsSqQ B a`. -/
theorem fp_D_err_576 {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {a : Nat} (ha : a < k) :
    |(D a : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B a ha| ≤ (1 / (2 : ℚ) ^ 832) * gsSqQ B a ha := by
  have h1 := inv.hD_err a ha
  have h2 : 20 * ((13 / 4 : ℚ) ^ a / (2 : ℚ) ^ FP_P) ≤ 1 / (2 : ℚ) ^ 832 := by
    have hle := pow8_div_powP_le (a := a) (by omega)
    have hnn : (0 : ℚ) ≤ (13 / 4 : ℚ) ^ a / (2 : ℚ) ^ FP_P := by positivity
    linarith
  have hgs : 0 ≤ gsSqQ B a ha := (bStar_props B inv.hdet a ha).2.1.le
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hgs)

theorem fp_D_pos_576 {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {a : Nat} (ha : a < k) :
    (1 - 1 / (2 : ℚ) ^ 832) * gsSqQ B a ha ≤ (D a : ℚ) / (2 : ℚ) ^ FP_P ∧
    (D a : ℚ) / (2 : ℚ) ^ FP_P ≤ (1 + 1 / (2 : ℚ) ^ 832) * gsSqQ B a ha ∧
    0 < D a := by
  have herr := fp_D_err_576 hk inv ha
  rw [abs_le] at herr
  have hgs_pos : 0 < gsSqQ B a ha := (bStar_props B inv.hdet a ha).2.1
  have hlo : (1 - 1 / (2 : ℚ) ^ 832) * gsSqQ B a ha ≤ (D a : ℚ) / (2 : ℚ) ^ FP_P := by linarith
  have hhi : (D a : ℚ) / (2 : ℚ) ^ FP_P ≤ (1 + 1 / (2 : ℚ) ^ 832) * gsSqQ B a ha := by linarith
  have hposQ : (0 : ℚ) < (D a : ℚ) / (2 : ℚ) ^ FP_P := by
    have h1 : (1 / 2 : ℚ) ≤ 1 - 1 / (2 : ℚ) ^ 832 := by
      have : (2 : ℚ) ≤ (2 : ℚ) ^ 832 := by
        calc (2 : ℚ) = (2 : ℚ) ^ 1 := by ring
          _ ≤ (2 : ℚ) ^ 832 := pow_le_pow_right₀ (by norm_num) (by decide)
      have : 1 / (2 : ℚ) ^ 832 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have : (1 / 2 : ℚ) * gsSqQ B a ha ≤ (D a : ℚ) / (2 : ℚ) ^ FP_P := by nlinarith
    linarith
  have hposD : (0 : ℚ) < (D a : ℚ) := by
    have hP : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    exact (div_pos_iff_of_pos_right hP).mp hposQ
  exact ⟨hlo, hhi, by exact_mod_cast hposD⟩

/-- Initial threshold `R0 = (999 * D[pos]) / 1000` satisfies tight rational bounds around `0.999 * gsSqQ B pos`. -/
theorem fp_R0_bounds {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos : Nat} (hpos : pos < k) :
    let R0 : Int := (999 * D pos) / 1000
    0 ≤ R0 ∧ R0 ≤ D pos ∧
    (9988 / 10000 : ℚ) * gsSqQ B pos hpos ≤ (R0 : ℚ) / (2 : ℚ) ^ FP_P ∧
    (R0 : ℚ) / (2 : ℚ) ^ FP_P ≤ (9991 / 10000 : ℚ) * gsSqQ B pos hpos := by
  intro R0
  obtain ⟨hlo, hhi, hDpos⟩ := fp_D_pos_576 hk inv hpos
  have hgs_pos : 0 < gsSqQ B pos hpos := (bStar_props B inv.hdet pos hpos).2.1
  have hR0_nn : 0 ≤ R0 := Int.ediv_nonneg (by omega) (by decide)
  have hR0_le : R0 ≤ D pos := by dsimp only [R0]; omega
  -- 999 * D pos - 999 ≤ 1000 * R0 ≤ 999 * D pos
  have hdiv_lo : 999 * D pos - 999 ≤ 1000 * R0 := by dsimp only [R0]; omega
  have hdiv_hi : 1000 * R0 ≤ 999 * D pos := by dsimp only [R0]; omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  -- Lower bound on gsSqQ B pos: ≥ (339/250)^(-511) ≥ 1 / 2^225
  have halpha_511 : (1341 / 1000 : ℚ) ^ pos ≤ (2 : ℚ) ^ 338 := by
    have h1 : (1341 / 1000 : ℚ) ^ pos ≤ (1341 / 1000 : ℚ) ^ 768 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1341 / 1000 : ℚ) ^ 64 ≤ 291487631 := by norm_num
    have h3 : ((1341 / 1000 : ℚ) ^ 64) ^ 12 ≤ (291487631 : ℚ) ^ 12 := pow_le_pow_left₀ (by positivity) h2 12
    have h4a : (291487631 : ℚ) ^ 6 ≤ (2 : ℚ) ^ 169 := by norm_num
    have h4b : (291487631 : ℚ) ^ 6 ≤ (2 : ℚ) ^ 169 := by norm_num
    have h4 : (291487631 : ℚ) ^ 12 ≤ (2 : ℚ) ^ 338 := by
      rw [show (12 : Nat) = 6 + 6 by decide, show (338 : Nat) = 169 + 169 by decide, pow_add, pow_add]
      exact mul_le_mul h4a h4b (by positivity) (by positivity)
    calc (1341 / 1000 : ℚ) ^ pos ≤ (1341 / 1000 : ℚ) ^ 768 := h1
      _ = ((1341 / 1000 : ℚ) ^ 64) ^ 12 := by rw [← pow_mul]
      _ ≤ (291487631 : ℚ) ^ 12 := h3
      _ ≤ (2 : ℚ) ^ 338 := h4
  have hgs_lo : 1 ≤ (2 : ℚ) ^ 338 * gsSqQ B pos hpos := by
    have h := fp_gsSqQ_lower inv hpos
    exact h.trans (mul_le_mul_of_nonneg_right halpha_511 hgs_pos.le)
  have h1_div_P : 1 / (2 : ℚ) ^ FP_P ≤ (1 / 100000 : ℚ) * gsSqQ B pos hpos := by
    have h2 : (100000 : ℚ) * (2 : ℚ) ^ 338 ≤ (2 : ℚ) ^ FP_P := by
      calc (100000 : ℚ) * (2 : ℚ) ^ 338 ≤ (2 : ℚ) ^ 17 * (2 : ℚ) ^ 338 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 : ℚ) ^ 355 := by rw [← pow_add]
        _ ≤ (2 : ℚ) ^ FP_P := pow_le_pow_right₀ (by norm_num) (by unfold FP_P; decide)
    have h3 : (100000 : ℚ) ≤ (2 : ℚ) ^ FP_P * gsSqQ B pos hpos := by
      calc (100000 : ℚ) ≤ (100000 : ℚ) * ((2 : ℚ) ^ 338 * gsSqQ B pos hpos) :=
            le_mul_of_one_le_right (by norm_num) hgs_lo
        _ = ((100000 : ℚ) * (2 : ℚ) ^ 338) * gsSqQ B pos hpos := by ring
        _ ≤ (2 : ℚ) ^ FP_P * gsSqQ B pos hpos := mul_le_mul_of_nonneg_right h2 hgs_pos.le
    rw [div_le_iff₀ hP_pos]
    linarith
  have h576_small : 1 / (2 : ℚ) ^ 832 ≤ (1 / 100000 : ℚ) := by
    have : (100000 : ℚ) ≤ (2 : ℚ) ^ 832 := by
      calc (100000 : ℚ) ≤ (2 : ℚ) ^ 17 := by norm_num
        _ ≤ (2 : ℚ) ^ 832 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact one_div_le_one_div_of_le (by norm_num) this
  have hR0_hi_Q : (R0 : ℚ) / (2 : ℚ) ^ FP_P ≤ (999 / 1000 : ℚ) * ((D pos : ℚ) / (2 : ℚ) ^ FP_P) := by
    have hcast : (1000 : ℚ) * (R0 : ℚ) ≤ 999 * (D pos : ℚ) := by exact_mod_cast hdiv_hi
    have : (1000 : ℚ) * ((R0 : ℚ) / (2 : ℚ) ^ FP_P) ≤ 999 * ((D pos : ℚ) / (2 : ℚ) ^ FP_P) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcast hP_pos.le
    linarith
  have hR0_lo_Q : (999 / 1000 : ℚ) * ((D pos : ℚ) / (2 : ℚ) ^ FP_P) - 1 / (2 : ℚ) ^ FP_P ≤
      (R0 : ℚ) / (2 : ℚ) ^ FP_P := by
    have hcast : 999 * (D pos : ℚ) - 999 ≤ 1000 * (R0 : ℚ) := by exact_mod_cast hdiv_lo
    have : (999 * (D pos : ℚ) - 999) / (2 : ℚ) ^ FP_P ≤ 1000 * (R0 : ℚ) / (2 : ℚ) ^ FP_P :=
      div_le_div_of_nonneg_right hcast hP_pos.le
    have hsub : (999 * (D pos : ℚ) - 999) / (2 : ℚ) ^ FP_P =
        999 * ((D pos : ℚ) / (2 : ℚ) ^ FP_P) - 999 * (1 / (2 : ℚ) ^ FP_P) := by ring
    rw [hsub, mul_div_assoc] at this
    linarith
  have hlo_fin : (9988 / 10000 : ℚ) * gsSqQ B pos hpos ≤ (R0 : ℚ) / (2 : ℚ) ^ FP_P := by
    have h1 : (99999 / 100000 : ℚ) * gsSqQ B pos hpos ≤ (D pos : ℚ) / (2 : ℚ) ^ FP_P := by nlinarith
    linarith
  have hhi_fin : (R0 : ℚ) / (2 : ℚ) ^ FP_P ≤ (9991 / 10000 : ℚ) * gsSqQ B pos hpos := by
    have h1 : (D pos : ℚ) / (2 : ℚ) ^ FP_P ≤ (100001 / 100000 : ℚ) * gsSqQ B pos hpos := by nlinarith
    linarith
  exact ⟨hR0_nn, hR0_le, hlo_fin, hhi_fin⟩

/-- Quotient `q_rem = rem / D[pos + u]` is strictly less than `(radMax u)^2` whenever `0 ≤ rem ≤ R0`. -/
theorem fp_qrem_lt_radMax_sq {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos m u : Nat} (hstop : pos + m ≤ k) (hm26 : m ≤ 36) (hu : u < m)
    {rem : Int} (hrem_nn : 0 ≤ rem) (hrem_le : rem ≤ (999 * D pos) / 1000) :
    (rem / D (pos + u)).toNat < (radMax u) ^ 2 := by
  obtain ⟨_, _, _, hR0_hi⟩ := fp_R0_bounds hk inv (by omega : pos < k)
  obtain ⟨hDu_lo, _, hDu_pos⟩ := fp_D_pos_576 hk inv (by omega : pos + u < k)
  have hratio := fp_gsSqQ_ratio inv (l := pos) (j := pos + u) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at hratio
  have hgs_u_pos : 0 < gsSqQ B (pos + u) (by omega) := (bStar_props B inv.hdet (pos + u) (by omega)).2.1
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have h576_le : 1 / (2 : ℚ) ^ 832 ≤ 1 / 10000 := by
    have : (10000 : ℚ) ≤ (2 : ℚ) ^ 832 := by
      calc (10000 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
        _ ≤ (2 : ℚ) ^ 832 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact one_div_le_one_div_of_le (by norm_num) this
  have hrem_Q : (rem : ℚ) / (2 : ℚ) ^ FP_P ≤ (9991 / 10000 : ℚ) * gsSqQ B pos (by omega) := by
    have h1 : (rem : ℚ) ≤ (((999 * D pos) / 1000 : Int) : ℚ) := by exact_mod_cast hrem_le
    exact (div_le_div_of_nonneg_right h1 hP_pos.le).trans hR0_hi
  have hDu_Q : (9999 / 10000 : ℚ) * gsSqQ B (pos + u) (by omega) ≤ (D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P := by
    nlinarith
  have hlt : (rem : ℚ) < (1341 / 1000 : ℚ) ^ u * (D (pos + u) : ℚ) := by
    have hmul1 : (rem : ℚ) / (2 : ℚ) ^ FP_P ≤
        (9991 / 10000 : ℚ) * ((1341 / 1000 : ℚ) ^ u * gsSqQ B (pos + u) (by omega)) :=
      hrem_Q.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
    have hstrict : (9991 / 10000 : ℚ) * ((1341 / 1000 : ℚ) ^ u * gsSqQ B (pos + u) (by omega)) <
        (1341 / 1000 : ℚ) ^ u * ((9999 / 10000 : ℚ) * gsSqQ B (pos + u) (by omega)) := by
      have hpos_p : (0 : ℚ) < (1341 / 1000 : ℚ) ^ u * gsSqQ B (pos + u) (by omega) := by positivity
      linarith
    have hmul2 : (1341 / 1000 : ℚ) ^ u * ((9999 / 10000 : ℚ) * gsSqQ B (pos + u) (by omega)) ≤
        (1341 / 1000 : ℚ) ^ u * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P) :=
      mul_le_mul_of_nonneg_left hDu_Q (by positivity)
    have hcomb : (rem : ℚ) / (2 : ℚ) ^ FP_P < (1341 / 1000 : ℚ) ^ u * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P) :=
      lt_of_le_of_lt hmul1 (lt_of_lt_of_le hstrict hmul2)
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hP_pos] at hcomb
    exact hcomb
  have hrad := alpha_pow_lt_radMax_sq (u := u) (by omega)
  have hDu_posQ : (0 : ℚ) < (D (pos + u) : ℚ) := by exact_mod_cast hDu_pos
  have hrem_lt_rad : (rem : ℚ) < (radMax u : ℚ) ^ 2 * (D (pos + u) : ℚ) :=
    hlt.trans (mul_lt_mul_of_pos_right hrad hDu_posQ)
  have hrem_lt_int : rem < ((radMax u) ^ 2 : Int) * D (pos + u) := by exact_mod_cast hrem_lt_rad
  have hq_nn : 0 ≤ rem / D (pos + u) := Int.ediv_nonneg hrem_nn hDu_pos.le
  have hq_mul : (rem / D (pos + u)) * D (pos + u) ≤ rem := by
    have := Int.mul_ediv_add_emod rem (D (pos + u))
    have hmod := Int.emod_nonneg rem (ne_of_gt hDu_pos)
    linarith
  have hq_lt_int : rem / D (pos + u) < ((radMax u) ^ 2 : Int) := by nlinarith
  have hq_cast : (((rem / D (pos + u)).toNat : Nat) : Int) < (((radMax u) ^ 2 : Nat) : Int) := by
    rw [Int.toNat_of_nonneg hq_nn]; push_cast; exact hq_lt_int
  exact_mod_cast hq_cast

/-- Single-level fixed-point accuracy for `fpCenter` and `fpTerm`. -/
theorem fp_level_accuracy {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos m u : Nat} (hstop : pos + m ≤ k) (hu : u < m)
    (hgs_ratio_ub : gsSqQ B (pos + u) (by omega) ≤ (2 : ℚ) ^ 752 * gsSqQ B pos (by omega))
    (c : Fin m → Int)
    (hsum_tail : (∑ j : Fin m, if u < j.val then |(c j : ℚ)| else 0) < (2 : ℚ) ^ 30)
    (hdiff_le : |(c ⟨u, hu⟩ : ℚ) - (fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P| ≤ 208) :
    |(fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P - exactCenter B pos m hstop c u hu| ≤
      1 / (2 : ℚ) ^ 800 ∧
    |(fpTerm MU D pos m c u hu : ℚ) / (2 : ℚ) ^ FP_P -
      ((c ⟨u, hu⟩ : ℚ) - exactCenter B pos m hstop c u hu) ^ 2 * gsSqQ B (pos + u) (by omega)| ≤
      (1 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hgs_pos : 0 < gsSqQ B pos (by omega) := (bStar_props B inv.hdet pos (by omega)).2.1
  have hgs_u_pos : 0 < gsSqQ B (pos + u) (by omega) := (bStar_props B inv.hdet (pos + u) (by omega)).2.1
  -- 1. Center error ≤ 1 / 2^552
  have hcent_err : |(fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P - exactCenter B pos m hstop c u hu| ≤
      1 / (2 : ℚ) ^ 800 := by
    have hdiff_eq : (fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P - exactCenter B pos m hstop c u hu =
        - ∑ j : Fin m, if u < j.val then
          (c j : ℚ) * ((MU (pos + j.val) (pos + u) : ℚ) / (2 : ℚ) ^ FP_P -
            gsMuQ B (pos + j.val) (pos + u) (by omega) (by omega))
        else 0 := by
      unfold fpCenter exactCenter
      push_cast
      rw [neg_div, Finset.sum_div, neg_sub_neg, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · ring
      · simp
    rw [hdiff_eq, abs_neg]
    calc |∑ j : Fin m, if u < j.val then
            (c j : ℚ) * ((MU (pos + j.val) (pos + u) : ℚ) / (2 : ℚ) ^ FP_P -
              gsMuQ B (pos + j.val) (pos + u) (by omega) (by omega))
          else 0|
        ≤ ∑ j : Fin m, |if u < j.val then
            (c j : ℚ) * ((MU (pos + j.val) (pos + u) : ℚ) / (2 : ℚ) ^ FP_P -
              gsMuQ B (pos + j.val) (pos + u) (by omega) (by omega))
          else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, (if u < j.val then |(c j : ℚ)| else 0) * (4 / (2 : ℚ) ^ 832) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · rw [abs_mul]
            have hmu_err := inv.hMU_err (pos + j.val) (pos + u) (by omega) (by omega)
            have h8 := pow8_div_powP_le (a := pos + u) (by omega)
            have h4 : 32 * ((13 / 4 : ℚ) ^ (pos + u) / (2 : ℚ) ^ FP_P) ≤ 4 / (2 : ℚ) ^ 832 :=
              h8.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
            exact mul_le_mul_of_nonneg_left (hmu_err.trans h4) (abs_nonneg _)
          · simp
      _ = (∑ j : Fin m, if u < j.val then |(c j : ℚ)| else 0) * (4 / (2 : ℚ) ^ 832) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 : ℚ) ^ 30 * (4 / (2 : ℚ) ^ 832) :=
          mul_le_mul_of_nonneg_right hsum_tail.le (by positivity)
      _ = 1 / (2 : ℚ) ^ 800 := by
          have hpow : (2 : ℚ) ^ 832 = (2 : ℚ) ^ 30 * 4 * (2 : ℚ) ^ 800 := by
            have : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
            rw [this, ← pow_add, ← pow_add]
          rw [hpow]; field_simp
  -- 2. Term error ≤ (1 / 2^22) * gsSqQ B pos
  set d_fp : ℚ := (c ⟨u, hu⟩ : ℚ) - (fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P
  set d_ex : ℚ := (c ⟨u, hu⟩ : ℚ) - exactCenter B pos m hstop c u hu
  have hd_diff : |d_fp - d_ex| ≤ 1 / (2 : ℚ) ^ 800 := by
    have : d_fp - d_ex = -((fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P - exactCenter B pos m hstop c u hu) := by
      dsimp only [d_fp, d_ex]; ring
    rw [this, abs_neg]; exact hcent_err
  have hd_ex_le : |d_ex| ≤ 209 := by
    have htri : |d_ex| ≤ |d_fp| + |d_fp - d_ex| := by
      have := abs_sub_le d_ex d_fp 0
      simpa [abs_sub_comm] using abs_add_le d_fp (d_ex - d_fp)
    have h552 : 1 / (2 : ℚ) ^ 800 ≤ (1 : ℚ) := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    linarith
  have hd_sq_err : |d_fp ^ 2 - d_ex ^ 2| ≤ 417 / (2 : ℚ) ^ 800 := by
    rw [show d_fp ^ 2 - d_ex ^ 2 = (d_fp - d_ex) * (d_fp + d_ex) by ring, abs_mul]
    have hsum_le : |d_fp + d_ex| ≤ 417 := (abs_add_le d_fp d_ex).trans (by linarith)
    calc |d_fp - d_ex| * |d_fp + d_ex| ≤ (1 / (2 : ℚ) ^ 800) * 417 :=
          mul_le_mul hd_diff hsum_le (abs_nonneg _) (by positivity)
      _ = 417 / (2 : ℚ) ^ 800 := by ring
  -- t1 = fpDiff^2 / 2^P
  set diffI : Int := fpDiff MU pos m c u hu
  set t1 : Int := diffI ^ 2 / (2 : Int) ^ FP_P
  have hdiff_Q : (diffI : ℚ) / (2 : ℚ) ^ FP_P = d_fp := by
    dsimp only [diffI, fpDiff, d_fp]; push_cast; field_simp [hP_pos.ne']
  have ht1_err : |(t1 : ℚ) / (2 : ℚ) ^ FP_P - d_fp ^ 2| ≤ 1 / (2 : ℚ) ^ FP_P := by
    have hmod_nn : (0 : Int) ≤ diffI ^ 2 % (2 : Int) ^ FP_P := Int.emod_nonneg _ (by positivity)
    have hmod_lt : diffI ^ 2 % (2 : Int) ^ FP_P < (2 : Int) ^ FP_P := Int.emod_lt_of_pos _ (by positivity)
    have heq := Int.mul_ediv_add_emod (diffI ^ 2) ((2 : Int) ^ FP_P)
    have hQ : (t1 : ℚ) * (2 : ℚ) ^ FP_P ≤ (diffI : ℚ) ^ 2 ∧
        (diffI : ℚ) ^ 2 < ((t1 : ℚ) + 1) * (2 : ℚ) ^ FP_P := by
      have h1 : t1 * (2 : Int) ^ FP_P ≤ diffI ^ 2 := by dsimp only [t1]; linarith
      have h2 : diffI ^ 2 < (t1 + 1) * (2 : Int) ^ FP_P := by dsimp only [t1]; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hP2_pos : (0 : ℚ) < ((2 : ℚ) ^ FP_P) ^ 2 := by positivity
    have hlo : (t1 : ℚ) / (2 : ℚ) ^ FP_P ≤ d_fp ^ 2 := by
      rw [← hdiff_Q, div_pow, div_le_div_iff₀ hP_pos hP2_pos]
      have hmul := mul_le_mul_of_nonneg_right hQ.1 hP_pos.le
      calc (t1 : ℚ) * ((2 : ℚ) ^ FP_P) ^ 2 = (t1 : ℚ) * (2 : ℚ) ^ FP_P * (2 : ℚ) ^ FP_P := by ring
        _ ≤ (diffI : ℚ) ^ 2 * (2 : ℚ) ^ FP_P := hmul
    have hhi : d_fp ^ 2 - (t1 : ℚ) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ FP_P := by
      have h1 : (diffI : ℚ) ^ 2 / ((2 : ℚ) ^ FP_P) ^ 2 ≤ ((t1 : ℚ) + 1) * (2 : ℚ) ^ FP_P / ((2 : ℚ) ^ FP_P) ^ 2 :=
        div_le_div_of_nonneg_right hQ.2.le hP2_pos.le
      rw [← hdiff_Q, div_pow]
      have hsimp : ((t1 : ℚ) + 1) * (2 : ℚ) ^ FP_P / ((2 : ℚ) ^ FP_P) ^ 2 =
          (t1 : ℚ) / (2 : ℚ) ^ FP_P + 1 / (2 : ℚ) ^ FP_P := by field_simp [hP_pos.ne']
      linarith
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  -- term = (t1 * D(pos+u)) / 2^P
  set termI : Int := fpTerm MU D pos m c u hu
  have hterm_floor : |(termI : ℚ) / (2 : ℚ) ^ FP_P -
      ((t1 : ℚ) / (2 : ℚ) ^ FP_P) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P)| ≤ 1 / (2 : ℚ) ^ FP_P := by
    have hmod_nn : (0 : Int) ≤ (t1 * D (pos + u)) % (2 : Int) ^ FP_P := Int.emod_nonneg _ (by positivity)
    have hmod_lt : (t1 * D (pos + u)) % (2 : Int) ^ FP_P < (2 : Int) ^ FP_P := Int.emod_lt_of_pos _ (by positivity)
    have heq := Int.mul_ediv_add_emod (t1 * D (pos + u)) ((2 : Int) ^ FP_P)
    have hQ : (termI : ℚ) * (2 : ℚ) ^ FP_P ≤ (t1 : ℚ) * (D (pos + u) : ℚ) ∧
        (t1 : ℚ) * (D (pos + u) : ℚ) < ((termI : ℚ) + 1) * (2 : ℚ) ^ FP_P := by
      have h1 : termI * (2 : Int) ^ FP_P ≤ t1 * D (pos + u) := by dsimp only [termI, fpTerm, t1, diffI]; linarith
      have h2 : t1 * D (pos + u) < (termI + 1) * (2 : Int) ^ FP_P := by dsimp only [termI, fpTerm, t1, diffI]; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hP2_pos : (0 : ℚ) < ((2 : ℚ) ^ FP_P) ^ 2 := by positivity
    have hprod_eq : ((t1 : ℚ) / (2 : ℚ) ^ FP_P) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P) =
        ((t1 : ℚ) * (D (pos + u) : ℚ)) / ((2 : ℚ) ^ FP_P) ^ 2 := by ring
    rw [hprod_eq]
    have hlo : (termI : ℚ) / (2 : ℚ) ^ FP_P ≤ ((t1 : ℚ) * (D (pos + u) : ℚ)) / ((2 : ℚ) ^ FP_P) ^ 2 := by
      rw [div_le_div_iff₀ hP_pos hP2_pos]
      have hmul := mul_le_mul_of_nonneg_right hQ.1 hP_pos.le
      calc (termI : ℚ) * ((2 : ℚ) ^ FP_P) ^ 2 = (termI : ℚ) * (2 : ℚ) ^ FP_P * (2 : ℚ) ^ FP_P := by ring
        _ ≤ (t1 : ℚ) * (D (pos + u) : ℚ) * (2 : ℚ) ^ FP_P := hmul
    have hhi : ((t1 : ℚ) * (D (pos + u) : ℚ)) / ((2 : ℚ) ^ FP_P) ^ 2 - (termI : ℚ) / (2 : ℚ) ^ FP_P ≤
        1 / (2 : ℚ) ^ FP_P := by
      have h1 := div_le_div_of_nonneg_right hQ.2.le hP2_pos.le
      have hsimp : ((termI : ℚ) + 1) * (2 : ℚ) ^ FP_P / ((2 : ℚ) ^ FP_P) ^ 2 =
          (termI : ℚ) / (2 : ℚ) ^ FP_P + 1 / (2 : ℚ) ^ FP_P := by field_simp [hP_pos.ne']
      linarith
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  -- Combine all 3 error terms!
  obtain ⟨_, hDu_hi, _⟩ := fp_D_pos_576 hk inv (by omega : pos + u < k)
  have hDu_err := fp_D_err_576 hk inv (by omega : pos + u < k)
  have ht1_ex : |(t1 : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2| ≤ 418 / (2 : ℚ) ^ 800 := by
    have htri := abs_add_le ((t1 : ℚ) / (2 : ℚ) ^ FP_P - d_fp ^ 2) (d_fp ^ 2 - d_ex ^ 2)
    have hP_le : 1 / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 800 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold FP_P; decide))
    have heq : (t1 : ℚ) / (2 : ℚ) ^ FP_P - d_fp ^ 2 + (d_fp ^ 2 - d_ex ^ 2) =
        (t1 : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2 := by ring
    have hsum : 1 / (2 : ℚ) ^ 800 + 417 / (2 : ℚ) ^ 800 = 418 / (2 : ℚ) ^ 800 := by ring
    rw [heq] at htri; linarith
  have hDu_le2 : (D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P ≤ 2 * gsSqQ B (pos + u) (by omega) := by
    have h576 : 1 / (2 : ℚ) ^ 832 ≤ (1 : ℚ) := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    nlinarith
  have hDu_nn : 0 ≤ (D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P := by
    have := (fp_D_pos_576 hk inv (by omega : pos + u < k)).2.2
    positivity
  -- Triangle: |term/2^P - d_ex^2 * gs_u| ≤ |term/2^P - (t1/2^P)*(Du/2^P)| + |t1/2^P - d_ex^2|*(Du/2^P) + d_ex^2 * |Du/2^P - gs_u|
  have hsplit : (termI : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2 * gsSqQ B (pos + u) (by omega) =
      ((termI : ℚ) / (2 : ℚ) ^ FP_P - ((t1 : ℚ) / (2 : ℚ) ^ FP_P) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P)) +
      ((t1 : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P) +
      d_ex ^ 2 * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B (pos + u) (by omega)) := by ring
  have htri1 : |(termI : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2 * gsSqQ B (pos + u) (by omega)| ≤
      1 / (2 : ℚ) ^ FP_P +
      (418 / (2 : ℚ) ^ 800) * (2 * gsSqQ B (pos + u) (by omega)) +
      (209 ^ 2) * ((1 / (2 : ℚ) ^ 832) * gsSqQ B (pos + u) (by omega)) := by
    rw [hsplit]
    have h1 := abs_add_le
      (((termI : ℚ) / (2 : ℚ) ^ FP_P - ((t1 : ℚ) / (2 : ℚ) ^ FP_P) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P)) +
        ((t1 : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P))
      (d_ex ^ 2 * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B (pos + u) (by omega)))
    have h2 := abs_add_le
      ((termI : ℚ) / (2 : ℚ) ^ FP_P - ((t1 : ℚ) / (2 : ℚ) ^ FP_P) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P))
      (((t1 : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P))
    have h3 : |((t1 : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2) * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P)| ≤
        (418 / (2 : ℚ) ^ 800) * (2 * gsSqQ B (pos + u) (by omega)) := by
      rw [abs_mul, abs_of_nonneg hDu_nn]
      exact mul_le_mul ht1_ex hDu_le2 hDu_nn (by positivity)
    have h4 : |d_ex ^ 2 * ((D (pos + u) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B (pos + u) (by omega))| ≤
        209 ^ 2 * ((1 / (2 : ℚ) ^ 832) * gsSqQ B (pos + u) (by omega)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hd_sq : d_ex ^ 2 ≤ 209 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg d_ex]
      exact mul_le_mul hd_sq hDu_err (abs_nonneg _) (by positivity)
    linarith
  -- Convert each term to a fraction of `gsSqQ B pos`
  -- 1/2^P ≤ (1 / 2^24) * gsSqQ B pos
  have halpha_511 : (1341 / 1000 : ℚ) ^ pos ≤ (2 : ℚ) ^ 338 := by
    have h1 : (1341 / 1000 : ℚ) ^ pos ≤ (1341 / 1000 : ℚ) ^ 768 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1341 / 1000 : ℚ) ^ 64 ≤ 291487631 := by norm_num
    have h3 : ((1341 / 1000 : ℚ) ^ 64) ^ 12 ≤ (291487631 : ℚ) ^ 12 := pow_le_pow_left₀ (by positivity) h2 12
    have h4a : (291487631 : ℚ) ^ 6 ≤ (2 : ℚ) ^ 169 := by norm_num
    have h4b : (291487631 : ℚ) ^ 6 ≤ (2 : ℚ) ^ 169 := by norm_num
    have h4 : (291487631 : ℚ) ^ 12 ≤ (2 : ℚ) ^ 338 := by
      rw [show (12 : Nat) = 6 + 6 by decide, show (338 : Nat) = 169 + 169 by decide, pow_add, pow_add]
      exact mul_le_mul h4a h4b (by positivity) (by positivity)
    calc (1341 / 1000 : ℚ) ^ pos ≤ (1341 / 1000 : ℚ) ^ 768 := h1
      _ = ((1341 / 1000 : ℚ) ^ 64) ^ 12 := by rw [← pow_mul]
      _ ≤ (291487631 : ℚ) ^ 12 := h3
      _ ≤ (2 : ℚ) ^ 338 := h4
  have hgs_lo : 1 ≤ (2 : ℚ) ^ 338 * gsSqQ B pos (by omega) :=
    (fp_gsSqQ_lower inv (by omega : pos < k)).trans (mul_le_mul_of_nonneg_right halpha_511 hgs_pos.le)
  have htA : 1 / (2 : ℚ) ^ FP_P ≤ (1 / (2 : ℚ) ^ 25) * gsSqQ B pos (by omega) := by
    have hpow : (2 : ℚ) ^ 25 * (2 : ℚ) ^ 338 ≤ (2 : ℚ) ^ FP_P := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold FP_P; decide)
    have h1 : (2 : ℚ) ^ 25 ≤ (2 : ℚ) ^ FP_P * gsSqQ B pos (by omega) := by
      calc (2 : ℚ) ^ 25 ≤ (2 : ℚ) ^ 25 * ((2 : ℚ) ^ 338 * gsSqQ B pos (by omega)) :=
            le_mul_of_one_le_right (by positivity) hgs_lo
        _ = ((2 : ℚ) ^ 25 * (2 : ℚ) ^ 338) * gsSqQ B pos (by omega) := by ring
        _ ≤ (2 : ℚ) ^ FP_P * gsSqQ B pos (by omega) := mul_le_mul_of_nonneg_right hpow hgs_pos.le
    rw [div_le_iff₀ hP_pos]; linarith
  have htB : (418 / (2 : ℚ) ^ 800) * (2 * gsSqQ B (pos + u) (by omega)) ≤
      (836 / (2 : ℚ) ^ 48) * gsSqQ B pos (by omega) := by
    have hpow : (2 : ℚ) ^ 800 = (2 : ℚ) ^ 752 * (2 : ℚ) ^ 48 := by rw [← pow_add]
    calc (418 / (2 : ℚ) ^ 800) * (2 * gsSqQ B (pos + u) (by omega))
        ≤ (418 / (2 : ℚ) ^ 800) * (2 * ((2 : ℚ) ^ 752 * gsSqQ B pos (by omega))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs_ratio_ub (by norm_num)) (by positivity)
      _ = (836 / (2 : ℚ) ^ 48) * gsSqQ B pos (by omega) := by rw [hpow]; field_simp; ring
  have htC : 209 ^ 2 * ((1 / (2 : ℚ) ^ 832) * gsSqQ B (pos + u) (by omega)) ≤
      (43681 / (2 : ℚ) ^ 80) * gsSqQ B pos (by omega) := by
    have hpow : (2 : ℚ) ^ 832 = (2 : ℚ) ^ 752 * (2 : ℚ) ^ 80 := by rw [← pow_add]
    calc 209 ^ 2 * ((1 / (2 : ℚ) ^ 832) * gsSqQ B (pos + u) (by omega))
        ≤ 209 ^ 2 * ((1 / (2 : ℚ) ^ 832) * ((2 : ℚ) ^ 752 * gsSqQ B pos (by omega))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs_ratio_ub (by positivity)) (by positivity)
      _ = (43681 / (2 : ℚ) ^ 80) * gsSqQ B pos (by omega) := by rw [hpow]; field_simp; ring
  have hcoef : (1 / (2 : ℚ) ^ 25) + (836 / (2 : ℚ) ^ 48) + (43681 / (2 : ℚ) ^ 80) ≤ 1 / (2 : ℚ) ^ 22 := by
    norm_num
  have hfin : |(termI : ℚ) / (2 : ℚ) ^ FP_P - d_ex ^ 2 * gsSqQ B (pos + u) (by omega)| ≤
      (1 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
    have hmul := mul_le_mul_of_nonneg_right hcoef hgs_pos.le
    linarith
  exact ⟨hcent_err, hfin⟩

/-- Accumulated `fpRho` accuracy from level `u` to `m - 1`. -/
theorem fp_rho_accuracy {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos m : Nat} (hm : 1 ≤ m) (hstop : pos + m ≤ k) (hm26 : m ≤ 36)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos (by omega))
    (c : Fin m → Int) {u : Nat} (hu : u ≤ m)
    (hdiff_le : ∀ t : Fin m, u ≤ t.val →
      |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) :
    (∀ t : Fin m, u ≤ t.val → |(c t : ℚ)| ≤ cMagBound t.val) ∧
    (∑ t : Fin m, if u ≤ t.val then |(c t : ℚ)| else 0) ≤ cSumBound u ∧
    |(fpRho MU D pos m c u : ℚ) / (2 : ℚ) ^ FP_P - partialProjSqQ B pos m hstop c u| ≤
      ((m - u : Nat) : ℚ) * (1 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
  suffices h : ∀ d, d ≤ m →
      (∀ t : Fin m, m - d ≤ t.val →
        |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) →
      (∀ t : Fin m, m - d ≤ t.val → |(c t : ℚ)| ≤ cMagBound t.val) ∧
      (∑ t : Fin m, if m - d ≤ t.val then |(c t : ℚ)| else 0) ≤ cSumBound (m - d) ∧
      |(fpRho MU D pos m c (m - d) : ℚ) / (2 : ℚ) ^ FP_P - partialProjSqQ B pos m hstop c (m - d)| ≤
        (d : ℚ) * (1 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) by
    have hres := h (m - u) (by omega)
    have heq : m - (m - u) = u := by omega
    rw [heq] at hres
    exact hres hdiff_le
  intro d
  induction d with
  | zero =>
    intro _ _
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul]
    refine ⟨fun t ht => absurd ht (by omega), ?_, ?_⟩
    · have h0 : ∑ t : Fin m, (if m ≤ t.val then |(c t : ℚ)| else 0) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [show ¬ m ≤ t.val by omega]
      rw [h0]; exact cSumBound_nonneg m
    · rw [fpRho_m, partialProjSqQ_m]; simp
  | succ d ih =>
    intro hd hdl
    set u0 := m - (d + 1)
    have hu0_lt : u0 < m := by omega
    have hu01 : m - d = u0 + 1 := by omega
    obtain ⟨ih_mag, ih_sum, ih_rho⟩ := ih (by omega) (fun t ht => hdl t (by omega))
    rw [hu01] at ih_mag ih_sum ih_rho
    -- Bound |fpCenter u0 / 2^P| ≤ (502/1000) * cSumBound (u0 + 1)
    have htail_eq : (∑ j : Fin m, if u0 < j.val then |(c j : ℚ)| else 0) =
        ∑ j : Fin m, if u0 + 1 ≤ j.val then |(c j : ℚ)| else 0 := by
      refine Finset.sum_congr rfl fun j _ => by simp only [Nat.lt_iff_add_one_le]
    have hcent_mag : |(fpCenter MU pos m c u0 : ℚ) / (2 : ℚ) ^ FP_P| ≤
        (502 / 1000 : ℚ) * cSumBound (u0 + 1) := by
      unfold fpCenter
      push_cast
      rw [neg_div, abs_neg, Finset.sum_div]
      calc |∑ j : Fin m, (if u0 < j.val then (c j : ℚ) * (MU (pos + j.val) (pos + u0) : ℚ) else 0) / (2 : ℚ) ^ FP_P|
          ≤ ∑ j : Fin m, |(if u0 < j.val then (c j : ℚ) * (MU (pos + j.val) (pos + u0) : ℚ) else 0) / (2 : ℚ) ^ FP_P| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (if u0 < j.val then |(c j : ℚ)| else 0) * (502 / 1000 : ℚ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hj
            · rw [mul_div_assoc, abs_mul]
              exact mul_le_mul_of_nonneg_left (fp_MU_abs_le hk inv (by omega) (by omega)) (abs_nonneg _)
            · simp
        _ = (∑ j : Fin m, if u0 < j.val then |(c j : ℚ)| else 0) * (502 / 1000 : ℚ) := by rw [← Finset.sum_mul]
        _ ≤ cSumBound (u0 + 1) * (502 / 1000 : ℚ) := by
            rw [htail_eq]; exact mul_le_mul_of_nonneg_right ih_sum (by norm_num)
        _ = (502 / 1000 : ℚ) * cSumBound (u0 + 1) := by ring
    have hcu0_mag : |(c ⟨u0, hu0_lt⟩ : ℚ)| ≤ cMagBound u0 := by
      have h1 := hdl ⟨u0, hu0_lt⟩ (by dsimp; omega)
      have htri : |(c ⟨u0, hu0_lt⟩ : ℚ)| ≤
          |(c ⟨u0, hu0_lt⟩ : ℚ) - (fpCenter MU pos m c u0 : ℚ) / (2 : ℚ) ^ FP_P| +
          |(fpCenter MU pos m c u0 : ℚ) / (2 : ℚ) ^ FP_P| := by
        simpa using abs_add_le ((c ⟨u0, hu0_lt⟩ : ℚ) - (fpCenter MU pos m c u0 : ℚ) / (2 : ℚ) ^ FP_P)
          ((fpCenter MU pos m c u0 : ℚ) / (2 : ℚ) ^ FP_P)
      unfold cMagBound; linarith
    have hmag : ∀ t : Fin m, u0 ≤ t.val → |(c t : ℚ)| ≤ cMagBound t.val := by
      intro t ht
      by_cases heq : t.val = u0
      · have hfin : t = ⟨u0, hu0_lt⟩ := Fin.ext heq
        rw [hfin]; exact hcu0_mag
      · exact ih_mag t (by omega)
    have hsum : (∑ t : Fin m, if u0 ≤ t.val then |(c t : ℚ)| else 0) ≤ cSumBound u0 := by
      have hsplit : (∑ t : Fin m, if u0 ≤ t.val then |(c t : ℚ)| else 0) =
          |(c ⟨u0, hu0_lt⟩ : ℚ)| + ∑ t : Fin m, if u0 + 1 ≤ t.val then |(c t : ℚ)| else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u0, hu0_lt⟩ : Fin m)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u0, hu0_lt⟩ : Fin m))]
        simp only [le_refl, ↓reduceIte, show ¬ u0 + 1 ≤ u0 by omega, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t.val ≠ u0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        simp only [show u0 ≤ t.val ↔ u0 + 1 ≤ t.val by omega]
      rw [hsplit, cSumBound_eq_add (by omega)]
      linarith
    have htail_lt22 : (∑ j : Fin m, if u0 < j.val then |(c j : ℚ)| else 0) < (2 : ℚ) ^ 30 := by
      rw [htail_eq]; exact ih_sum.trans_lt (cSumBound_lt_pow22 (by omega))
    have hdiff_47 : |(c ⟨u0, hu0_lt⟩ : ℚ) - (fpCenter MU pos m c u0 : ℚ) / (2 : ℚ) ^ FP_P| ≤ 208 := by
      have h1 := hdl ⟨u0, hu0_lt⟩ (by dsimp; omega)
      have h2 : ((radMax u0 + 1 : Nat) : ℚ) ≤ 208 := by
        have := radMax_le_46 u0; exact_mod_cast (show radMax u0 + 1 ≤ 208 by omega)
      linarith
    have hacc := (fp_level_accuracy hk inv hstop hu0_lt (hgs_ratio_ub (pos + u0) (by omega)) c htail_lt22 hdiff_47).2
    have hrho : |(fpRho MU D pos m c u0 : ℚ) / (2 : ℚ) ^ FP_P - partialProjSqQ B pos m hstop c u0| ≤
        ((d + 1 : Nat) : ℚ) * (1 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
      rw [fpRho_step MU D pos m c hu0_lt, partialProjSqQ_step B pos m hstop c hu0_lt]
      push_cast
      rw [add_div]
      have hrearr : (fpRho MU D pos m c (u0 + 1) : ℚ) / (2 : ℚ) ^ FP_P +
          (fpTerm MU D pos m c u0 hu0_lt : ℚ) / (2 : ℚ) ^ FP_P -
          (partialProjSqQ B pos m hstop c (u0 + 1) +
            ((c ⟨u0, hu0_lt⟩ : ℚ) - exactCenter B pos m hstop c u0 hu0_lt) ^ 2 * gsSqQ B (pos + u0) (by omega)) =
          ((fpRho MU D pos m c (u0 + 1) : ℚ) / (2 : ℚ) ^ FP_P - partialProjSqQ B pos m hstop c (u0 + 1)) +
          ((fpTerm MU D pos m c u0 hu0_lt : ℚ) / (2 : ℚ) ^ FP_P -
            ((c ⟨u0, hu0_lt⟩ : ℚ) - exactCenter B pos m hstop c u0 hu0_lt) ^ 2 * gsSqQ B (pos + u0) (by omega)) := by ring
      rw [hrearr]
      have htri := abs_add_le
        ((fpRho MU D pos m c (u0 + 1) : ℚ) / (2 : ℚ) ^ FP_P - partialProjSqQ B pos m hstop c (u0 + 1))
        ((fpTerm MU D pos m c u0 hu0_lt : ℚ) / (2 : ℚ) ^ FP_P -
          ((c ⟨u0, hu0_lt⟩ : ℚ) - exactCenter B pos m hstop c u0 hu0_lt) ^ 2 * gsSqQ B (pos + u0) (by omega))
      linarith
    exact ⟨hmag, hsum, hrho⟩

/-- Every short vector with `projSqNormQ ≤ (998/1000) * gsSqQ B pos` satisfies the per-level
`radMax + 1` bound AND has `fpRho ≤ R0 - 1` (in fact `< (9985/10000) * gsSqQ B pos`). -/
theorem fp_short_vec_bounds {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos m : Nat} (hm : 1 ≤ m) (hstop : pos + m ≤ k) (hm26 : m ≤ 36)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos (by omega))
    (c : Fin m → Int)
    (hshort : projSqNormQ B pos m hstop c < (998 / 1000 : ℚ) * gsSqQ B pos (by omega)) :
    (∀ t : Fin m, |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) ∧
    |(fpRho MU D pos m c 0 : ℚ) / (2 : ℚ) ^ FP_P - projSqNormQ B pos m hstop c| ≤
      (36 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) ∧
    fpRho MU D pos m c 0 < (999 * D pos) / 1000 := by
  have hgs_pos : 0 < gsSqQ B pos (by omega) := (bStar_props B inv.hdet pos (by omega)).2.1
  -- First bound exact |c_t - exactCenter_t| < radMax t for every t!
  have hex_diff : ∀ t : Fin m, |(c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt| < (radMax t.val : ℚ) := by
    intro t
    have hterm_le : ((c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt) ^ 2 *
        gsSqQ B (pos + t.val) (by omega) ≤ projSqNormQ B pos m hstop c := by
      rw [← partialProjSqQ_zero]
      unfold partialProjSqQ
      have hle := Finset.single_le_sum
        (f := fun s : Fin m => if 0 ≤ s.val then
          ((c s : ℚ) - exactCenter B pos m hstop c s.val s.isLt) ^ 2 * gsSqQ B (pos + s.val) (by omega) else 0)
        (fun s _ => by
          simp only [Nat.zero_le, ↓reduceIte]
          exact mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet (pos + s.val) (by omega)).2.1.le)
        (Finset.mem_univ t)
      simpa using hle
    have hratio := fp_gsSqQ_ratio inv (l := pos) (j := pos + t.val) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hratio
    have hgs_t_pos : 0 < gsSqQ B (pos + t.val) (by omega) := (bStar_props B inv.hdet (pos + t.val) (by omega)).2.1
    have hrad := alpha_pow_lt_radMax_sq (u := t.val) (by omega)
    have hsq_lt : ((c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt) ^ 2 < (radMax t.val : ℚ) ^ 2 := by
      have h1 : ((c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt) ^ 2 * gsSqQ B (pos + t.val) (by omega) <
          (1341 / 1000 : ℚ) ^ t.val * gsSqQ B (pos + t.val) (by omega) := by
        have : (998 / 1000 : ℚ) * gsSqQ B pos (by omega) ≤ gsSqQ B pos (by omega) := by linarith
        linarith
      have h2 : ((c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt) ^ 2 < (1341 / 1000 : ℚ) ^ t.val :=
        lt_of_mul_lt_mul_right h1 hgs_t_pos.le
      exact h2.trans hrad
    have hrad_nn : (0 : ℚ) ≤ (radMax t.val : ℚ) := Nat.cast_nonneg _
    rw [← sq_abs] at hsq_lt
    nlinarith [abs_nonneg ((c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt)]
  -- Downward induction from m to 0 to prove fpCenter diff ≤ radMax + 1
  have hfp_diff : ∀ d, d ≤ m → ∀ t : Fin m, m - d ≤ t.val →
      |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat) := by
    intro d
    induction d with
    | zero => intro _ t ht; omega
    | succ d ih =>
      intro hd t ht
      by_cases hteq : t.val = m - (d + 1)
      · have hih_acc := fp_rho_accuracy hk inv hm hstop hm26 hgs_ratio_ub c (u := m - d) (by omega) (ih (by omega))
        have htail_lt22 : (∑ j : Fin m, if t.val < j.val then |(c j : ℚ)| else 0) < (2 : ℚ) ^ 30 := by
          have heq : (∑ j : Fin m, if t.val < j.val then |(c j : ℚ)| else 0) =
              ∑ j : Fin m, if m - d ≤ j.val then |(c j : ℚ)| else 0 := by
            refine Finset.sum_congr rfl fun j _ => by simp [show t.val < j.val ↔ m - d ≤ j.val by omega]
          rw [heq]; exact hih_acc.2.1.trans_lt (cSumBound_lt_pow22 (by omega))
        -- Center error ≤ 1 / 2^552 ≤ 1 directly
        have hcent_err : |(fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P - exactCenter B pos m hstop c t.val t.isLt| ≤ 1 := by
          have hdiff_eq : (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P - exactCenter B pos m hstop c t.val t.isLt =
              - ∑ j : Fin m, if t.val < j.val then
                (c j : ℚ) * ((MU (pos + j.val) (pos + t.val) : ℚ) / (2 : ℚ) ^ FP_P -
                  gsMuQ B (pos + j.val) (pos + t.val) (by omega) (by omega))
              else 0 := by
            unfold fpCenter exactCenter; push_cast
            rw [neg_div, Finset.sum_div, neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> [ring; simp]
          rw [hdiff_eq, abs_neg]
          calc |∑ j : Fin m, if t.val < j.val then
                  (c j : ℚ) * ((MU (pos + j.val) (pos + t.val) : ℚ) / (2 : ℚ) ^ FP_P -
                    gsMuQ B (pos + j.val) (pos + t.val) (by omega) (by omega))
                else 0|
              ≤ ∑ j : Fin m, |if t.val < j.val then
                  (c j : ℚ) * ((MU (pos + j.val) (pos + t.val) : ℚ) / (2 : ℚ) ^ FP_P -
                    gsMuQ B (pos + j.val) (pos + t.val) (by omega) (by omega))
                else 0| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin m, (if t.val < j.val then |(c j : ℚ)| else 0) * (4 / (2 : ℚ) ^ 832) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs with hj
                · rw [abs_mul]
                  have hmu_err := inv.hMU_err (pos + j.val) (pos + t.val) (by omega) (by omega)
                  have h8 := pow8_div_powP_le (a := pos + t.val) (by omega)
                  have h4 : 32 * ((13 / 4 : ℚ) ^ (pos + t.val) / (2 : ℚ) ^ FP_P) ≤ 4 / (2 : ℚ) ^ 832 :=
                    h8.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
                  exact mul_le_mul_of_nonneg_left (hmu_err.trans h4) (abs_nonneg _)
                · simp
            _ = (∑ j : Fin m, if t.val < j.val then |(c j : ℚ)| else 0) * (4 / (2 : ℚ) ^ 832) := by rw [← Finset.sum_mul]
            _ ≤ (2 : ℚ) ^ 30 * (4 / (2 : ℚ) ^ 832) := mul_le_mul_of_nonneg_right htail_lt22.le (by positivity)
            _ ≤ 1 := by
                have hpow : (2 : ℚ) ^ 30 * 4 ≤ (2 : ℚ) ^ 832 := by
                  have : (2 : ℚ) ^ 30 * 4 = (2 : ℚ) ^ 32 := by
                    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
                  rw [this]; exact pow_le_pow_right₀ (by norm_num) (by decide)
                rw [mul_div_assoc', div_le_one (by positivity)]; exact hpow
        have htri : |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤
            |(c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt| +
            |(fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P - exactCenter B pos m hstop c t.val t.isLt| := by
          have := abs_add_le ((c t : ℚ) - exactCenter B pos m hstop c t.val t.isLt)
            (exactCenter B pos m hstop c t.val t.isLt - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P)
          rw [abs_sub_comm (exactCenter B pos m hstop c t.val t.isLt)] at this
          simpa using this
        have h1 := hex_diff t
        push_cast; linarith
      · exact ih (by omega) t (by omega)
  have hdl0 : ∀ t : Fin m, |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat) :=
    fun t => hfp_diff m le_rfl t (by omega)
  have hacc := (fp_rho_accuracy hk inv hm hstop hm26 hgs_ratio_ub c (u := 0) (Nat.zero_le m) (fun t _ => hdl0 t)).2.2
  rw [partialProjSqQ_zero, Nat.sub_zero] at hacc
  have hm_le26 : (m : ℚ) ≤ 36 := by exact_mod_cast hm26
  have hrho_err : |(fpRho MU D pos m c 0 : ℚ) / (2 : ℚ) ^ FP_P - projSqNormQ B pos m hstop c| ≤
      (36 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
    have hmul : (m : ℚ) * (1 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) ≤
        (36 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
      have : (m : ℚ) * (1 / (2 : ℚ) ^ 22) ≤ 36 / (2 : ℚ) ^ 22 := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hm_le26 (by positivity)
      exact mul_le_mul_of_nonneg_right this hgs_pos.le
    exact hacc.trans hmul
  -- Compare fpRho c 0 with R0
  obtain ⟨_, _, hR0_lo, _⟩ := fp_R0_bounds hk inv (by omega : pos < k)
  have hrho_lt_R0_Q : (fpRho MU D pos m c 0 : ℚ) / (2 : ℚ) ^ FP_P <
      (((999 * D pos) / 1000 : Int) : ℚ) / (2 : ℚ) ^ FP_P := by
    rw [abs_le] at hrho_err
    have h26 : (36 / (2 : ℚ) ^ 22) < 8 / 10000 := by norm_num
    have : (fpRho MU D pos m c 0 : ℚ) / (2 : ℚ) ^ FP_P < (9988 / 10000 : ℚ) * gsSqQ B pos (by omega) := by
      nlinarith
    linarith
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  rw [div_lt_div_iff_of_pos_right hP_pos] at hrho_lt_R0_Q
  exact ⟨hdl0, hrho_err, by exact_mod_cast hrho_lt_R0_Q⟩

-- =====================================================================
-- 3. Pruning Completeness for `[c_mid - rad, c_mid + rad + 1]`
-- =====================================================================

/-- If `z : Int` satisfies `fpTerm ≤ rem` where `0 ≤ rem`, `0 < D (pos + u)`,
`rem / D (pos + u) < rad^2` (`1 ≤ rad`), and `c_mid = fpCenter / 2^P`, then
`c_mid - rad ≤ z ≤ c_mid + rad + 1`. -/
theorem fp_pruning_interval {MU : Nat → Nat → Int} {D : Nat → Int} {pos m u : Nat} (hu : u < m)
    (c : Fin m → Int) {rem : Int} {rad : Nat}
    (hD_pos : 0 < D (pos + u)) (hrem_nn : 0 ≤ rem)
    (hrad_pos : 1 ≤ rad) (hq_lt : rem / D (pos + u) < (rad : Int) ^ 2)
    (hterm_le : fpTerm MU D pos m c u hu ≤ rem) :
    fpCenter MU pos m c u / (2 : Int) ^ FP_P - (rad : Int) ≤ c ⟨u, hu⟩ ∧
    c ⟨u, hu⟩ ≤ fpCenter MU pos m c u / (2 : Int) ^ FP_P + (rad : Int) + 1 := by
  set c_mid : Int := fpCenter MU pos m c u / (2 : Int) ^ FP_P
  set diff : Int := fpDiff MU pos m c u hu
  have hP_pos : (0 : Int) < (2 : Int) ^ FP_P := by positivity
  have hcent_lo : c_mid * (2 : Int) ^ FP_P ≤ fpCenter MU pos m c u := by
    have := Int.mul_ediv_add_emod (fpCenter MU pos m c u) ((2 : Int) ^ FP_P)
    have hm := Int.emod_nonneg (fpCenter MU pos m c u) (ne_of_gt hP_pos)
    dsimp only [c_mid]; linarith
  have hcent_hi : fpCenter MU pos m c u < (c_mid + 1) * (2 : Int) ^ FP_P := by
    have := Int.mul_ediv_add_emod (fpCenter MU pos m c u) ((2 : Int) ^ FP_P)
    have hm := Int.emod_lt_of_pos (fpCenter MU pos m c u) hP_pos
    dsimp only [c_mid]; linarith
  have hrem_lt_rad : rem < (rad : Int) ^ 2 * D (pos + u) := by
    have := Int.mul_ediv_add_emod rem (D (pos + u))
    have hm := Int.emod_lt_of_pos rem hD_pos
    have hq1 : rem / D (pos + u) + 1 ≤ (rad : Int) ^ 2 := by omega
    nlinarith
  -- If |diff| ≥ rad * 2^P, then fpTerm ≥ rad^2 * D(pos+u) > rem, contradiction!
  have hdiff_lt : |diff| < (rad : Int) * (2 : Int) ^ FP_P := by
    by_contra hge
    push Not at hge
    have hsq : ((rad : Int) * (2 : Int) ^ FP_P) ^ 2 ≤ diff ^ 2 := by
      rw [← sq_abs diff, sq, sq]
      exact mul_self_le_mul_self (by positivity) hge
    have ht1 : (rad : Int) ^ 2 * (2 : Int) ^ FP_P ≤ diff ^ 2 / (2 : Int) ^ FP_P := by
      have hmul : ((rad : Int) ^ 2 * (2 : Int) ^ FP_P) * (2 : Int) ^ FP_P ≤ diff ^ 2 := by
        calc ((rad : Int) ^ 2 * (2 : Int) ^ FP_P) * (2 : Int) ^ FP_P
            = ((rad : Int) * (2 : Int) ^ FP_P) ^ 2 := by ring
          _ ≤ diff ^ 2 := hsq
      exact (Int.le_ediv_iff_mul_le hP_pos).mpr hmul
    have hterm_ge : (rad : Int) ^ 2 * D (pos + u) ≤ fpTerm MU D pos m c u hu := by
      unfold fpTerm
      have hmul : ((rad : Int) ^ 2 * D (pos + u)) * (2 : Int) ^ FP_P ≤
          (diff ^ 2 / (2 : Int) ^ FP_P) * D (pos + u) := by
        have := mul_le_mul_of_nonneg_right ht1 hD_pos.le
        linarith
      exact (Int.le_ediv_iff_mul_le hP_pos).mpr hmul
    linarith
  rw [abs_lt] at hdiff_lt
  have hdiff_def : diff = c ⟨u, hu⟩ * (2 : Int) ^ FP_P - fpCenter MU pos m c u := rfl
  constructor
  · have h1 : (c_mid - (rad : Int) - 1) * (2 : Int) ^ FP_P < c ⟨u, hu⟩ * (2 : Int) ^ FP_P := by
      nlinarith [hdiff_lt.1, hcent_lo, hdiff_def]
    have h2 : c_mid - (rad : Int) - 1 < c ⟨u, hu⟩ := by nlinarith
    omega
  · have h1 : c ⟨u, hu⟩ * (2 : Int) ^ FP_P < (c_mid + (rad : Int) + 1) * (2 : Int) ^ FP_P := by
      nlinarith [hdiff_lt.2, hcent_hi, hdiff_def]
    have h2 : c ⟨u, hu⟩ < c_mid + (rad : Int) + 1 := by nlinarith
    omega

/-- Any `z ∈ [c_mid - rad, c_mid + rad + 1]` satisfies `|z - fpCenter / 2^P| ≤ rad + 1`. -/
theorem fp_in_interval_diff_le {MU : Nat → Nat → Int} {pos m u : Nat}
    (c : Fin m → Int) {rad : Nat} {z : Int}
    (hlo : fpCenter MU pos m c u / (2 : Int) ^ FP_P - (rad : Int) ≤ z)
    (hhi : z ≤ fpCenter MU pos m c u / (2 : Int) ^ FP_P + (rad : Int) + 1) :
    |(z : ℚ) - (fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P| ≤ ((rad + 1 : Nat) : ℚ) := by
  set c_mid : Int := fpCenter MU pos m c u / (2 : Int) ^ FP_P
  have hP_pos : (0 : Int) < (2 : Int) ^ FP_P := by positivity
  have hP_posQ : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hcent_lo : c_mid * (2 : Int) ^ FP_P ≤ fpCenter MU pos m c u := by
    have := Int.mul_ediv_add_emod (fpCenter MU pos m c u) ((2 : Int) ^ FP_P)
    have hm := Int.emod_nonneg (fpCenter MU pos m c u) (ne_of_gt hP_pos)
    dsimp only [c_mid]; linarith
  have hcent_hi : fpCenter MU pos m c u < (c_mid + 1) * (2 : Int) ^ FP_P := by
    have := Int.mul_ediv_add_emod (fpCenter MU pos m c u) ((2 : Int) ^ FP_P)
    have hm := Int.emod_lt_of_pos (fpCenter MU pos m c u) hP_pos
    dsimp only [c_mid]; linarith
  have hcm_lo : (c_mid : ℚ) ≤ (fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P := by
    rw [le_div_iff₀ hP_posQ]; exact_mod_cast hcent_lo
  have hcm_hi : (fpCenter MU pos m c u : ℚ) / (2 : ℚ) ^ FP_P < (c_mid : ℚ) + 1 := by
    rw [div_lt_iff₀ hP_posQ]
    have : ((fpCenter MU pos m c u : Int) : ℚ) < (((c_mid + 1) * (2 : Int) ^ FP_P : Int) : ℚ) := by
      exact_mod_cast hcent_hi
    push_cast at this; exact this
  have hz_lo : (c_mid : ℚ) - (rad : ℚ) ≤ (z : ℚ) := by exact_mod_cast hlo
  have hz_hi : (z : ℚ) ≤ (c_mid : ℚ) + (rad : ℚ) + 1 := by exact_mod_cast hhi
  rw [abs_le]; push_cast; constructor <;> linarith

-- =====================================================================
-- 4. Blichfeldt Lower Bound & Optimality Bridge
-- =====================================================================

private theorem gamma_half_eq' (r : Nat) :
    Real.Gamma ((r : ℝ) + 1 / 2) =
      (∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
  induction r with
  | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ,
        show (r : ℝ) + 1 + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity), ih]
    ring

/-- Blichfeldt's constant satisfies `1 ≤ ceConst m` for every `2 ≤ m ≤ 36`. -/
theorem one_le_blichConst {m : Nat} (hm2 : 2 ≤ m) (hm26 : m ≤ 36) :
    (1 : ℝ) ≤ ceConst m :=
  one_le_ceConst hm2 hm26

/-- Under `FPCholeskyInv`, `gsSqQ B pos ≤ 207 * (∏ u, gsSqQ B (pos + u))^(1/m)`. -/
theorem gsSqQ_pos_le_46_gmean {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos m : Nat} (hm2 : 2 ≤ m) (hstop : pos + m ≤ k) (hm26 : m ≤ 36) :
    (gsSqQ B pos (by omega) : ℝ) ≤
      207 * (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
  have hgs_pos : ∀ u : Fin m, (0 : ℝ) < (gsSqQ B (pos + u.val) (by omega) : ℝ) := fun u => by
    exact_mod_cast (bStar_props B inv.hdet (pos + u.val) (by omega)).2.1
  have h0_pos : (0 : ℝ) < (gsSqQ B pos (by omega) : ℝ) := by
    exact_mod_cast (bStar_props B inv.hdet pos (by omega)).2.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  -- For each u : Fin m, gsSqQ B pos ≤ (339/250)^25 * gsSqQ B (pos + u) ≤ 46^2 * gsSqQ B (pos + u)
  -- Actually even tighter: ∏ gsSqQ B pos ≤ (339/250)^(∑ u) * ∏ gsSqQ B (pos + u), and ∑ u = m*(m-1)/2 ≤ m * 25 / 2!
  -- Wait: 46^m ≥ (339/250)^(m * 25 / 2) since 46^2 = 2116 > 2029.88 = (339/250)^25!
  have hpow25 : ((1341 / 1000 : ℝ) ^ 35) ≤ (207 : ℝ) ^ 2 := by norm_num
  have hprod : (gsSqQ B pos (by omega) : ℝ) ^ m ≤
      (207 : ℝ) ^ m * ∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ) := by
    -- Square both sides: gsSqQ^(2m) ≤ (46^2)^m * (∏ gs_u)^2
    -- Actually simpler: for every u, gsSqQ B pos ≤ (339/250)^u * gsSqQ B (pos + u)
    have hstep : ∀ u : Fin m, (gsSqQ B pos (by omega) : ℝ) ≤
        (1341 / 1000 : ℝ) ^ u.val * (gsSqQ B (pos + u.val) (by omega) : ℝ) := fun u => by
      have h := fp_gsSqQ_ratio inv (l := pos) (j := pos + u.val) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at h
      have hR := Rat.cast_le (K := ℝ).mpr h
      simpa using hR
    have hprod_le : ∏ _u : Fin m, (gsSqQ B pos (by omega) : ℝ) ≤
        ∏ u : Fin m, ((1341 / 1000 : ℝ) ^ u.val * (gsSqQ B (pos + u.val) (by omega) : ℝ)) :=
      real_prod_le_prod Finset.univ (fun _ _ => h0_pos.le) (fun u _ => hstep u)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib] at hprod_le
    have hsum_pow : ∏ u : Fin m, (1341 / 1000 : ℝ) ^ u.val = (1341 / 1000 : ℝ) ^ (∑ u : Fin m, u.val) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hsum_pow] at hprod_le
    -- 2 * ∑_{u < m} u = m * (m - 1) ≤ 35 * m
    have hsum_le : 2 * ∑ u : Fin m, u.val ≤ 35 * m := by
      have h1 : ∑ u : Fin m, u.val = ∑ i ∈ Finset.range m, i := Fin.sum_univ_eq_sum_range id m
      rw [h1, mul_comm 2, Finset.sum_range_id_mul_two, mul_comm 35 m]
      exact Nat.mul_le_mul_left m (by omega)
    -- Wait: let's prove (339/250)^(∑ u) ≤ 46^m by squaring!
    have hpow_le : (1341 / 1000 : ℝ) ^ (∑ u : Fin m, u.val) ≤ (207 : ℝ) ^ m := by
      have hsq : ((1341 / 1000 : ℝ) ^ (∑ u : Fin m, u.val)) ^ 2 ≤ ((207 : ℝ) ^ m) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm (∑ u : Fin m, u.val) 2, mul_comm m 2]
        calc (1341 / 1000 : ℝ) ^ (2 * ∑ u : Fin m, u.val)
            ≤ (1341 / 1000 : ℝ) ^ (35 * m) := pow_le_pow_right₀ (by norm_num) hsum_le
          _ = ((1341 / 1000 : ℝ) ^ 35) ^ m := by rw [pow_mul]
          _ ≤ ((207 : ℝ) ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hpow25 m
          _ = (207 : ℝ) ^ (2 * m) := by rw [← pow_mul]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1341 / 1000) (∑ u : Fin m, u.val),
                 pow_nonneg (by norm_num : (0 : ℝ) ≤ 207) m]
    have hprod_nn : 0 ≤ ∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ) :=
      Finset.prod_nonneg fun u _ => (hgs_pos u).le
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hpow_le hprod_nn)
  have h1 := Real.rpow_le_rpow (by positivity) hprod (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [← Real.rpow_natCast _ m, ← Real.rpow_mul h0_pos.le,
      show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp [hm_pos.ne'], Real.rpow_one] at h1
  rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun u _ => (hgs_pos u).le),
      ← Real.rpow_natCast (207 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 207),
      show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp [hm_pos.ne'], Real.rpow_one] at h1
  exact h1

/-- Final Blichfeldt optimality conclusion for `run_fpbkz_enum`:
given final `R_cur ≤ R0`, if `found = 1` (with `best_c` having `fpRho best_c 0 = R_cur`),
and for EVERY nonzero `c*` with `fpRho c* 0 < R0` we have `R_cur ≤ fpRho c* 0`, then:
- if `found = 1`: `(projSqNormQ best_c : ℝ) ≤ (1005/1000) * ceConst m * (∏ gs_u)^(1/m)`
- if `found = 0`: `(gsSqQ B pos : ℝ) ≤ (1005/1000) * ceConst m * (∏ gs_u)^(1/m)`. -/
theorem enum_blichfeldt_conclusion {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos m : Nat} (hm2 : 2 ≤ m) (hstop : pos + m ≤ k) (hm26 : m ≤ 36)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos (by omega))
    {found : Nat} {R_cur : Int} (best_c : Fin m → Int)
    (hopt : ∀ c : Fin m → Int, c ≠ 0 → fpRho MU D pos m c 0 < (999 * D pos) / 1000 →
      (∀ t : Fin m, |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat)) →
      R_cur ≤ fpRho MU D pos m c 0)
    (hfound0 : found = 0 → R_cur = (999 * D pos) / 1000)
    (hfound1 : found = 1 → R_cur < (999 * D pos) / 1000 ∧
      R_cur = fpRho MU D pos m best_c 0 ∧
      (∀ t : Fin m, |(best_c t : ℚ) - (fpCenter MU pos m best_c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat))) :
    (found = 1 → (projSqNormQ B pos m hstop best_c : ℝ) ≤
      (1005 / 1000 : ℝ) * ceConst m *
        (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) ∧
    (found = 0 → (gsSqQ B pos (by omega) : ℝ) ≤
      (1005 / 1000 : ℝ) * ceConst m *
        (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
  obtain ⟨cStar, hcStar_ne, hcStar_le⟩ := exists_short_proj_ce B inv.hdet hm2 hm26 hstop
  have hgs_pos : (0 : ℝ) < (gsSqQ B pos (by omega) : ℝ) := by
    exact_mod_cast (bStar_props B inv.hdet pos (by omega)).2.1
  have hblich1 : (1 : ℝ) ≤ ceConst m := one_le_ceConst hm2 hm26
  have hgmean := gsSqQ_pos_le_46_gmean inv hm2 hstop hm26
  have hB_gmean_nn : 0 ≤ (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun u _ => by exact_mod_cast (bStar_props B inv.hdet (pos + u.val) (by omega)).2.1.le) _
  have hgs_le_blich : (gsSqQ B pos (by omega) : ℝ) ≤
      207 * (ceConst m * (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
    have : 207 * (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
        207 * (ceConst m * (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
      nlinarith
    exact hgmean.trans this
  obtain ⟨_, _, _, hR0_hi⟩ := fp_R0_bounds hk inv (by omega : pos < k)
  by_cases hcase : projSqNormQ B pos m hstop cStar < (998 / 1000 : ℚ) * gsSqQ B pos (by omega)
  · -- Case 2: cStar is strictly below 0.998 * gsSqQ B pos, so R_cur ≤ fpRho cStar 0 < R0!
    obtain ⟨hdl_s, herr_s, hlt_R0⟩ := fp_short_vec_bounds hk inv (by omega) hstop hm26 hgs_ratio_ub cStar hcase
    have hR_le_s : R_cur ≤ fpRho MU D pos m cStar 0 := hopt cStar hcStar_ne hlt_R0 hdl_s
    constructor
    · intro hf1
      obtain ⟨_, hR_eq, hdl_b⟩ := hfound1 hf1
      have herr_b := (fp_rho_accuracy hk inv (by omega) hstop hm26 hgs_ratio_ub best_c (u := 0) (Nat.zero_le m) (fun t _ => hdl_b t)).2.2
      rw [partialProjSqQ_zero, Nat.sub_zero] at herr_b
      have hm_le26 : (m : ℚ) ≤ 36 := by exact_mod_cast hm26
      have herr_b26 : |(fpRho MU D pos m best_c 0 : ℚ) / (2 : ℚ) ^ FP_P - projSqNormQ B pos m hstop best_c| ≤
          (36 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
        have : (m : ℚ) * (1 / (2 : ℚ) ^ 22) ≤ 36 / (2 : ℚ) ^ 22 := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hm_le26 (by positivity)
        exact herr_b.trans (mul_le_mul_of_nonneg_right this (bStar_props B inv.hdet pos (by omega)).2.1.le)
      have hbest_Q : projSqNormQ B pos m hstop best_c ≤
          projSqNormQ B pos m hstop cStar + (72 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
        rw [abs_le] at herr_b26 herr_s
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        have hR_Q : (fpRho MU D pos m best_c 0 : ℚ) / (2 : ℚ) ^ FP_P ≤
            (fpRho MU D pos m cStar 0 : ℚ) / (2 : ℚ) ^ FP_P := by
          rw [← hR_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hR_le_s) hP_pos.le
        linarith
      have hbest_R : (projSqNormQ B pos m hstop best_c : ℝ) ≤
          (projSqNormQ B pos m hstop cStar : ℝ) + (72 / (2 : ℝ) ^ 22) * (gsSqQ B pos (by omega) : ℝ) := by
        have hR := Rat.cast_le (K := ℝ).mpr hbest_Q
        simpa using hR
      have herr_R : (72 / (2 : ℝ) ^ 22) * (gsSqQ B pos (by omega) : ℝ) ≤
          (5 / 1000 : ℝ) * (ceConst m * (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
        have h1 : (72 / (2 : ℝ) ^ 22) * 207 ≤ 5 / 1000 := by norm_num
        have h2 := mul_le_mul_of_nonneg_left hgs_le_blich (by positivity : (0 : ℝ) ≤ 72 / (2 : ℝ) ^ 22)
        have hblich_nn : (0 : ℝ) ≤ ceConst m := by linarith
        have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hblich_nn hB_gmean_nn)
        linarith
      linarith
    · intro hf0
      have hReq := hfound0 hf0
      omega
  · -- Case 1: projSqNormQ cStar ≥ 0.998 * gsSqQ B pos, so gsSqQ B pos ≤ (1000/998) * blichConst * gmean!
    push Not at hcase
    have hcaseR : (998 / 1000 : ℝ) * (gsSqQ B pos (by omega) : ℝ) ≤ (projSqNormQ B pos m hstop cStar : ℝ) := by
      have hR := Rat.cast_le (K := ℝ).mpr hcase
      simpa using hR
    have hgs_bound : (gsSqQ B pos (by omega) : ℝ) ≤
        (1005 / 1000 : ℝ) * ceConst m *
          (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
      have hmul : (1000 / 998 : ℝ) ≤ 1005 / 1000 := by norm_num
      have : (998 / 1000 : ℝ) * (gsSqQ B pos (by omega) : ℝ) ≤
          ceConst m * (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) :=
        hcaseR.trans hcStar_le
      nlinarith
    constructor
    · intro hf1
      obtain ⟨hR_lt, hR_eq, hdl_b⟩ := hfound1 hf1
      have herr_b := (fp_rho_accuracy hk inv (by omega) hstop hm26 hgs_ratio_ub best_c (u := 0) (Nat.zero_le m) (fun t _ => hdl_b t)).2.2
      rw [partialProjSqQ_zero, Nat.sub_zero] at herr_b
      have hm_le26 : (m : ℚ) ≤ 36 := by exact_mod_cast hm26
      have herr_b26 : |(fpRho MU D pos m best_c 0 : ℚ) / (2 : ℚ) ^ FP_P - projSqNormQ B pos m hstop best_c| ≤
          (36 / (2 : ℚ) ^ 22) * gsSqQ B pos (by omega) := by
        have : (m : ℚ) * (1 / (2 : ℚ) ^ 22) ≤ 36 / (2 : ℚ) ^ 22 := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hm_le26 (by positivity)
        exact herr_b.trans (mul_le_mul_of_nonneg_right this (bStar_props B inv.hdet pos (by omega)).2.1.le)
      have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
      have hbest_le_gs : projSqNormQ B pos m hstop best_c ≤ gsSqQ B pos (by omega) := by
        rw [abs_le] at herr_b26
        have h1 : (fpRho MU D pos m best_c 0 : ℚ) / (2 : ℚ) ^ FP_P ≤ (9991 / 10000 : ℚ) * gsSqQ B pos (by omega) := by
          rw [← hR_eq]
          exact (div_le_div_of_nonneg_right (by exact_mod_cast hR_lt.le) hP_pos.le).trans hR0_hi
        have h26 : (36 / (2 : ℚ) ^ 22) ≤ 9 / 10000 := by norm_num
        nlinarith [(bStar_props B inv.hdet pos (by omega)).2.1]
      have hbest_R : (projSqNormQ B pos m hstop best_c : ℝ) ≤ (gsSqQ B pos (by omega) : ℝ) := by
        exact_mod_cast hbest_le_gs
      exact hbest_R.trans hgs_bound
    · intro _; exact hgs_bound

-- =====================================================================
-- 5. Weighted `θ₃` Subtree Cycle Bound (`≤ 1.95 × 10^30` per block)
-- =====================================================================

/-- Finite box of valid integer coordinates `[-2^20, 2^20]` for recursive subtree counting. -/
irreducible_def enumCoordBox : Finset Int := Finset.Icc (-(2 ^ 28 : Int)) (2 ^ 28)

theorem mem_enumCoordBox {z : Int} : z ∈ enumCoordBox ↔ -(2 ^ 28 : Int) ≤ z ∧ z ≤ 2 ^ 28 := by
  rw [enumCoordBox_def, Finset.mem_Icc]

/-- Update coordinate `u` of `c : Fin m → Int` to `z`. -/
def updC {m : Nat} (c : Fin m → Int) (u : Nat) (hu : u < m) (z : Int) : Fin m → Int :=
  fun j => if j.val = u then z else c j

/-- Weighted DFS subtree cycle cost starting at level `u < m` with fixed suffix `c[u+1..m-1]`. -/
def enumSubtreeCost (MU : Nat → Nat → Int) (D : Nat → Int) (pos m : Nat) (R0 : Int) :
    (u : Nat) → u < m → (Fin m → Int) → Nat
  | 0, _, _ => enumNodeCy 0
  | u + 1, hu, c =>
    enumNodeCy (u + 1) +
      ∑ z ∈ enumCoordBox.filter (fun z => fpRho MU D pos m (updC c (u + 1) hu z) (u + 1) ≤ R0),
        enumSubtreeCost MU D pos m R0 u (by omega) (updC c (u + 1) hu z)

theorem enumSubtreeCost_congr {MU : Nat → Nat → Int} {D : Nat → Int} {pos m : Nat} {R0 : Int} :
    ∀ (u : Nat) (hu : u < m) {c1 c2 : Fin m → Int},
      (∀ j : Fin m, u < j.val → c1 j = c2 j) →
      enumSubtreeCost MU D pos m R0 u hu c1 = enumSubtreeCost MU D pos m R0 u hu c2
  | 0, _, _, _, _ => rfl
  | u + 1, hu, c1, c2, h => by
    dsimp only [enumSubtreeCost]
    congr 1
    have hfilt : enumCoordBox.filter (fun z => fpRho MU D pos m (updC c1 (u + 1) hu z) (u + 1) ≤ R0) =
        enumCoordBox.filter (fun z => fpRho MU D pos m (updC c2 (u + 1) hu z) (u + 1) ≤ R0) := by
      ext z
      simp only [Finset.mem_filter]
      have hrho : fpRho MU D pos m (updC c1 (u + 1) hu z) (u + 1) =
          fpRho MU D pos m (updC c2 (u + 1) hu z) (u + 1) :=
        fpRho_congr fun j hj => by
          unfold updC
          split_ifs with heq
          · rfl
          · exact h j (by omega)
      rw [hrho]
    rw [hfilt]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact enumSubtreeCost_congr u (by omega) fun j hj => by
      unfold updC
      split_ifs with heq
      · rfl
      · exact h j (by omega)

/-- Suffix set `T_v` of all `(m - 1 - v)`-tuples `(c_{v+1}, ..., c_{m-1}) ∈ enumCoordBox` with `fpRho ≤ R0`. -/
def enumSuffixSet (MU : Nat → Nat → Int) (D : Nat → Int) (pos m : Nat) (R0 : Int) (v : Nat) :
    Finset (Fin (m - 1 - v) → Int) :=
  (Fintype.piFinset (fun _ : Fin (m - 1 - v) => enumCoordBox)).filter fun s =>
    let c : Fin m → Int := fun j => if h : v + 1 ≤ j.val then s ⟨j.val - (v + 1), by omega⟩ else 0
    fpRho MU D pos m c (v + 1) ≤ R0

/-- Exact expansion of `enumSubtreeCost (m - 1) _ 0` as `∑_{v=0}^{m-1} |T_v| * enumNodeCy v`. -/
theorem enumSubtreeCost_eq_sum_card {MU : Nat → Nat → Int} {D : Nat → Int} {pos m : Nat}
    (hm : 1 ≤ m) {R0 : Int} (hR0 : 0 ≤ R0)
    (hD_nn : ∀ t : Fin m, 0 ≤ D (pos + t.val)) :
    enumSubtreeCost MU D pos m R0 (m - 1) (by omega) (fun _ => 0) =
      ∑ v ∈ Finset.range m, (enumSuffixSet MU D pos m R0 v).card * enumNodeCy v := by
  -- Prove for every u < m by induction on u that
  -- ∑_{s ∈ T_u} enumSubtreeCost u (extend s) = ∑_{v=0}^u |T_v| * enumNodeCy v
  let ext (v : Nat) (s : Fin (m - 1 - v) → Int) : Fin m → Int :=
    fun j => if h : v + 1 ≤ j.val then s ⟨j.val - (v + 1), by omega⟩ else 0
  suffices h : ∀ u (hu : u < m),
      ∑ s ∈ enumSuffixSet MU D pos m R0 u, enumSubtreeCost MU D pos m R0 u hu (ext u s) =
        ∑ v ∈ Finset.range (u + 1), (enumSuffixSet MU D pos m R0 v).card * enumNodeCy v by
    have htop := h (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at htop
    let emptyS : Fin (m - 1 - (m - 1)) → Int := fun i => False.elim (by have := i.isLt; omega)
    have hcard_top : enumSuffixSet MU D pos m R0 (m - 1) = {emptyS} := by
      ext s
      simp only [enumSuffixSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact False.elim (by have := i.isLt; omega)
      · intro _
        refine ⟨fun i => False.elim (by have := i.isLt; omega), ?_⟩
        have hfp : fpRho MU D pos m (fun j => if h : m - 1 + 1 ≤ j.val then s ⟨j.val - (m - 1 + 1), by omega⟩ else 0) (m - 1 + 1) = 0 := by
          unfold fpRho
          refine Finset.sum_eq_zero fun t _ => by simp [show ¬ m - 1 + 1 ≤ t.val by omega]
        rw [hfp]; exact hR0
    rw [hcard_top, Finset.sum_singleton] at htop
    have hcongr : enumSubtreeCost MU D pos m R0 (m - 1) (by omega) (ext (m - 1) emptyS) =
        enumSubtreeCost MU D pos m R0 (m - 1) (by omega) (fun _ => 0) :=
      enumSubtreeCost_congr (m - 1) (by omega) fun j hj => by omega
    rw [← hcongr, htop]
  intro u
  induction u with
  | zero =>
    intro hu
    simp [enumSubtreeCost, Finset.range_one]
  | succ u ih =>
    intro hu
    conv_rhs => rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
    -- Split sum over T_{u+1} into enumNodeCy (u+1) + double sum over (s ∈ T_{u+1}, z ∈ valid)
    have hsplit : ∑ s ∈ enumSuffixSet MU D pos m R0 (u + 1),
          enumSubtreeCost MU D pos m R0 (u + 1) hu (ext (u + 1) s) =
        (enumSuffixSet MU D pos m R0 (u + 1)).card * enumNodeCy (u + 1) +
        ∑ s ∈ enumSuffixSet MU D pos m R0 (u + 1),
          ∑ z ∈ enumCoordBox.filter (fun z => fpRho MU D pos m (updC (ext (u + 1) s) (u + 1) hu z) (u + 1) ≤ R0),
            enumSubtreeCost MU D pos m R0 u (by omega) (updC (ext (u + 1) s) (u + 1) hu z) := by
      simp only [enumSubtreeCost, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [hsplit]
    congr 1
    -- Biject the sigma pairs (s ∈ T_{u+1}, z ∈ valid) with T_u!
    rw [← ih (by omega)]
    -- Map t ∈ T_u ↦ tail t ∈ T_{u+1} and head t = t 0 ∈ enumCoordBox
    let tail : (Fin (m - 1 - u) → Int) → (Fin (m - 1 - (u + 1)) → Int) :=
      fun t i => t ⟨i.val + 1, by omega⟩
    let head : (Fin (m - 1 - u) → Int) → Int := fun t => t ⟨0, by omega⟩
    have htail_mem : ∀ t ∈ enumSuffixSet MU D pos m R0 u, tail t ∈ enumSuffixSet MU D pos m R0 (u + 1) := by
      intro t ht
      simp only [enumSuffixSet, Finset.mem_filter, Fintype.mem_piFinset] at ht ⊢
      refine ⟨fun i => ht.1 ⟨i.val + 1, by omega⟩, ?_⟩
      have hmono := fpRho_antitone (MU := MU) (D := D) (pos := pos) (m := m) (a := u + 1) (b := u + 1 + 1)
        (by omega) (ext u t) hD_nn
      have heq : fpRho MU D pos m (ext (u + 1) (tail t)) (u + 1 + 1) =
          fpRho MU D pos m (ext u t) (u + 1 + 1) :=
        fpRho_congr fun j hj => by
          dsimp only [ext, tail]
          rw [dif_pos (by omega), dif_pos (by omega)]
          congr 1; ext; dsimp; omega
      rw [heq]; exact hmono.trans ht.2
    have hfib : (∑ s ∈ enumSuffixSet MU D pos m R0 (u + 1),
        ∑ t ∈ (enumSuffixSet MU D pos m R0 u).filter (fun t => tail t = s),
          enumSubtreeCost MU D pos m R0 u (by omega) (ext u t)) =
        ∑ t ∈ enumSuffixSet MU D pos m R0 u,
          enumSubtreeCost MU D pos m R0 u (by omega) (ext u t) :=
      Finset.sum_fiberwise_of_maps_to htail_mem _
    rw [← hfib]
    refine Finset.sum_congr rfl fun s hs => ?_
    symm
    -- Bijection between (T_u.filter (tail · = s)) and (enumCoordBox.filter (fpRho (updC ...) ≤ R0)) via head!
    refine Finset.sum_bij (fun t _ => head t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter] at ht ⊢
      have htu := ht.1
      have hts := ht.2
      simp only [enumSuffixSet, Finset.mem_filter, Fintype.mem_piFinset] at htu
      refine ⟨htu.1 ⟨0, by omega⟩, ?_⟩
      have heq : fpRho MU D pos m (updC (ext (u + 1) s) (u + 1) hu (head t)) (u + 1) =
          fpRho MU D pos m (ext u t) (u + 1) :=
        fpRho_congr fun j hj => by
          dsimp only [updC, ext, head]
          by_cases hj1 : j.val = u + 1
          · rw [if_pos hj1, dif_pos (by omega)]
            congr 1; ext; dsimp; omega
          · rw [if_neg hj1, dif_pos (by omega), dif_pos (by omega), ← hts]
            dsimp only [tail]; congr 1; ext; dsimp; omega
      rw [heq]; exact htu.2
    · intro t1 ht1 t2 ht2 hhead
      simp only [Finset.mem_filter] at ht1 ht2
      funext i
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this]; exact hhead
      · have h1 := congrFun ht1.2 ⟨i.val - 1, by omega⟩
        have h2 := congrFun ht2.2 ⟨i.val - 1, by omega⟩
        dsimp only [tail] at h1 h2
        have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin (m - 1 - u)) = i := Fin.ext (by dsimp; omega)
        rw [hi_eq] at h1 h2; exact h1.trans h2.symm
    · intro z hz
      simp only [Finset.mem_filter] at hz
      let t : Fin (m - 1 - u) → Int := fun i =>
        if hi : i.val = 0 then z else s ⟨i.val - 1, by omega⟩
      refine ⟨t, ?_, by simp [head, t]⟩
      simp only [Finset.mem_filter]
      have htail_t : tail t = s := by
        funext i; dsimp only [tail, t]; rw [dif_neg (by omega)]; congr 1
      refine ⟨?_, htail_t⟩
      simp only [enumSuffixSet, Finset.mem_filter, Fintype.mem_piFinset] at hs ⊢
      refine ⟨fun i => by dsimp only [t]; split_ifs; exact hz.1; exact hs.1 _, ?_⟩
      have heq : fpRho MU D pos m (ext u t) (u + 1) =
          fpRho MU D pos m (updC (ext (u + 1) s) (u + 1) hu z) (u + 1) :=
        fpRho_congr fun j hj => by
          dsimp only [ext, updC, t]
          by_cases hj1 : j.val = u + 1
          · rw [dif_pos (by omega), if_pos hj1, dif_pos (by omega)]
          · rw [dif_pos (by omega), if_neg hj1, dif_neg (by omega), dif_pos (by omega)]
            congr 1
      rw [heq]; exact hz.2
    · intro t ht
      simp only [Finset.mem_filter] at ht
      exact enumSubtreeCost_congr u (by omega) fun j hj => by
        dsimp only [ext, updC, head]
        by_cases hj1 : j.val = u + 1
        · rw [dif_pos (by omega), if_pos hj1]; congr 1; ext; dsimp; omega
        · rw [dif_pos (by omega), if_neg hj1, dif_pos (by omega), ← ht.2]
          dsimp only [tail]; congr 1; ext; dsimp; omega

/-- Exponential bound `Real.exp (Real.pi * (11 / 5)^2) ≤ 4019337`. -/
theorem exp_pi_11_5_sq_le : Real.exp (Real.pi * (11 / 5 : ℝ) ^ 2) ≤ 4019337 := by
  have hpi : Real.pi < 3141593 / 1000000 := by have := Real.pi_lt_d6; linarith
  have harg : Real.pi * (11 / 5 : ℝ) ^ 2 ≤ (3141593 / 1000000 : ℝ) * (121 / 25) := by nlinarith
  have h1 := Real.exp_le_exp.mpr harg
  have hstep : Real.exp ((3141593 / 1000000 : ℝ) * (121 / 25) / 24) ≤ 18844 / 10000 := by
    have h := Real.exp_bound (x := ((3141593 / 1000000 : ℝ) * (121 / 25) / 24)) (n := 6) (by norm_num) (by decide)
    rw [abs_le] at h
    have hsum : (∑ m ∈ Finset.range 6, ((3141593 / 1000000 : ℝ) * (121 / 25) / 24) ^ m / (m.factorial : ℝ)) +
        |((3141593 / 1000000 : ℝ) * (121 / 25) / 24)| ^ 6 * ((6 + 1 : Nat) / ((6 : Nat).factorial * 6 : ℝ)) ≤
        18844 / 10000 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
      norm_num
    linarith [h.2]
  have hpow : Real.exp ((3141593 / 1000000 : ℝ) * (121 / 25)) =
      (Real.exp ((3141593 / 1000000 : ℝ) * (121 / 25) / 24)) ^ 24 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 24
  have h3 : (18844 / 10000 : ℝ) ^ 24 ≤ 4019337 := by norm_num
  linarith

theorem enumSuffixSet_card_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos m v : Nat} (hv : v < m) (hstop : pos + m ≤ k) (hm26 : m ≤ 36)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos (by omega)) :
    (enumSuffixSet MU D pos m ((999 * D pos) / 1000) v).card ≤ 4019337 * prodCeil v := by
  set R0 : Int := (999 * D pos) / 1000
  set n : Nat := m - 1 - v
  set T := enumSuffixSet MU D pos m R0 v
  have hgs_pos : (0 : ℝ) < (gsSqQ B pos (by omega) : ℝ) := by
    exact_mod_cast (bStar_props B inv.hdet pos (by omega)).2.1
  let d : Fin n → ℝ := fun i => (gsSqQ B (pos + (v + 1 + i.val)) (by omega) : ℝ)
  have hd : ∀ i, 0 < d i := fun i => by
    dsimp only [d]; exact_mod_cast (bStar_props B inv.hdet (pos + (v + 1 + i.val)) (by omega)).2.1
  let mu : Fin n → Fin n → ℝ := fun j i =>
    if i.val < j.val then (gsMuQ B (pos + (v + 1 + j.val)) (pos + (v + 1 + i.val)) (by omega) (by omega) : ℝ) else 0
  let R : ℝ := (1001 / 1000 : ℝ) * (gsSqQ B pos (by omega) : ℝ)
  have hR : 0 < R := by positivity
  -- Every s ∈ T satisfies the exact quadratic bound ≤ R!
  have hT : ∀ s ∈ T,
      ∑ i : Fin n, ((s i : ℝ) + ∑ j : Fin n, if i.val < j.val then (s j : ℝ) * mu j i else 0) ^ 2 * d i ≤ R := by
    intro s hs
    simp only [T, enumSuffixSet, Finset.mem_filter, Fintype.mem_piFinset] at hs
    let c : Fin m → Int := fun j => if h : v + 1 ≤ j.val then s ⟨j.val - (v + 1), by omega⟩ else 0
    have hrho_le : fpRho MU D pos m c (v + 1) ≤ R0 := hs.2
    -- Every coordinate t ≥ v + 1 has fpTerm ≤ R0, hence |c_t - fpCenter_t / 2^P| ≤ radMax t + 1!
    have hdl : ∀ t : Fin m, v + 1 ≤ t.val →
        |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat) := by
      intro t ht
      have hD_nn : ∀ t' : Fin m, 0 ≤ D (pos + t'.val) := fun t' =>
        (fp_D_pos_576 hk inv (by omega)).2.2.le
      have hterm_le : fpTerm MU D pos m c t.val t.isLt ≤ R0 := by
        have h1 : fpTerm MU D pos m c t.val t.isLt ≤ fpRho MU D pos m c t.val := by
          rw [fpRho_step MU D pos m c t.isLt]
          have := fpRho_nonneg (MU := MU) (D := D) (pos := pos) (m := m) (u := t.val + 1) c hD_nn
          linarith
        exact h1.trans ((fpRho_antitone ht c hD_nn).trans hrho_le)
      have hR0_nn : 0 ≤ R0 := (fp_R0_bounds hk inv (by omega)).1
      have hDt_pos : 0 < D (pos + t.val) := (fp_D_pos_576 hk inv (by omega)).2.2
      have hq_lt := fp_qrem_lt_radMax_sq hk inv hstop hm26 t.isLt hR0_nn le_rfl
      have hq_int : R0 / D (pos + t.val) < (radMax t.val : Int) ^ 2 := by
        have hnn : 0 ≤ R0 / D (pos + t.val) := Int.ediv_nonneg hR0_nn hDt_pos.le
        have h1 : (((R0 / D (pos + t.val)).toNat : Nat) : Int) < (((radMax t.val) ^ 2 : Nat) : Int) := by
          exact_mod_cast hq_lt
        rw [Int.toNat_of_nonneg hnn] at h1
        push_cast at h1; exact h1
      have hint := fp_pruning_interval t.isLt c hDt_pos hR0_nn (radMax_pos t.val) hq_int hterm_le
      exact fp_in_interval_diff_le c hint.1 hint.2
    have hacc := (fp_rho_accuracy hk inv (by omega) hstop hm26 hgs_ratio_ub c (u := v + 1) (by omega) hdl).2.2
    obtain ⟨_, _, _, hR0_hi⟩ := fp_R0_bounds hk inv (by omega : pos < k)
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have hpart_le : partialProjSqQ B pos m hstop c (v + 1) ≤ (1001 / 1000 : ℚ) * gsSqQ B pos (by omega) := by
      rw [abs_le] at hacc
      have h1 : (fpRho MU D pos m c (v + 1) : ℚ) / (2 : ℚ) ^ FP_P ≤ (9991 / 10000 : ℚ) * gsSqQ B pos (by omega) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hrho_le) hP_pos.le).trans hR0_hi
      have h2 : ((m - (v + 1) : Nat) : ℚ) * (1 / (2 : ℚ) ^ 22) ≤ 1 / 10000 := by
        have hm' : ((m - (v + 1) : Nat) : ℚ) ≤ 36 := by exact_mod_cast (show m - (v + 1) ≤ 36 by omega)
        have : (36 : ℚ) * (1 / (2 : ℚ) ^ 22) ≤ 1 / 10000 := by norm_num
        nlinarith
      nlinarith [(bStar_props B inv.hdet pos (by omega)).2.1]
    -- Show LHS equals (partialProjSqQ B pos m hstop c (v + 1) : ℝ)
    have hlhs_eq : ∑ i : Fin n, ((s i : ℝ) + ∑ j : Fin n, if i.val < j.val then (s j : ℝ) * mu j i else 0) ^ 2 * d i =
        (partialProjSqQ B pos m hstop c (v + 1) : ℝ) := by
      unfold partialProjSqQ exactCenter
      push_cast
      simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_sub, Rat.cast_neg, Rat.cast_sum, Rat.cast_intCast]
      rw [← Finset.sum_filter (p := fun t : Fin m => v + 1 ≤ t.val)]
      refine Finset.sum_bij (fun i _ => (⟨v + 1 + i.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro i _; simp [Finset.mem_filter]; omega
      · intro i1 _ i2 _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
      · intro t ht
        simp only [Finset.mem_filter] at ht
        refine ⟨⟨t.val - (v + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro i _
        dsimp only [d, c]
        rw [dif_pos (by omega), sub_neg_eq_add]
        have hi_idx : (⟨v + 1 + i.val - (v + 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [hi_idx]
        refine congrArg (fun x => ((s i : ℝ) + x) ^ 2 * (gsSqQ B (pos + (v + 1 + i.val)) (by omega) : ℝ)) ?_
        rw [← Finset.sum_filter (p := fun j : Fin m => v + 1 + i.val < j.val)]
        rw [← Finset.sum_filter (p := fun j : Fin n => i.val < j.val)]
        refine Finset.sum_bij (fun j _ => (⟨v + 1 + j.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by omega⟩
        · intro j1 _ j2 _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
        · intro j hj
          simp only [Finset.mem_filter] at hj
          refine ⟨⟨j.val - (v + 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
        · intro j hj
          simp only [Finset.mem_filter] at hj
          dsimp only [mu]
          have hj_idx : (⟨v + 1 + j.val - (v + 1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [if_pos hj.2, dif_pos (by omega), hj_idx]
    rw [hlhs_eq]
    dsimp only [R]
    have hR' := Rat.cast_le (K := ℝ).mpr hpart_le
    simpa using hR'
  have htheta := theta3_enum_card_bound_exact d hd mu hR (by norm_num : (0 : ℝ) < 11 / 5) T hT
  have hprod_le : ∏ i : Fin n, HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (11 / 5 : ℝ) ^ 2 * d i / R) ≤ (prodCeil v : ℝ) := by
    have h1 : ∏ i : Fin n, HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (11 / 5 : ℝ) ^ 2 * d i / R) ≤
        ∏ i : Fin n, ((thetaFac36 (v + 1 + i.val) : ℝ) / 10000) := by
      refine real_prod_le_prod Finset.univ (fun i _ => (theta3_pos (by have := hd i; positivity)).le) fun i _ => ?_
      have hrat := fp_gsSqQ_ratio inv (l := pos) (j := pos + (v + 1 + i.val)) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at hrat
      have hratR : (gsSqQ B pos (by omega) : ℝ) ≤ (1341 / 1000 : ℝ) ^ (v + 1 + i.val) * d i := by
        dsimp only [d]; have := Rat.cast_le (K := ℝ).mpr hrat; simpa using this
      have hR_le : R ≤ (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ (v + 1 + i.val) * d i := by
        dsimp only [R]; nlinarith
      have ha_lo : Real.pi * (11 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ (v + 1 + i.val)) ≤
          Real.pi * (11 / 5 : ℝ) ^ 2 * d i / R := by
        have hd_pos := hd i
        rw [div_le_div_iff₀ (by positivity) hR]
        have hmul := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ Real.pi * (11 / 5 : ℝ) ^ 2)
        linarith
      exact (theta3_anti (by positivity) ha_lo).trans (theta3_bound_36 (by omega))
    exact h1.trans (prod_thetaFac_le_prodCeil hm26 hv)
  have hcardR : (T.card : ℝ) ≤ ((4019337 * prodCeil v : Nat) : ℝ) := by
    push_cast
    exact htheta.trans (mul_le_mul exp_pi_11_5_sq_le hprod_le
      (Finset.prod_nonneg fun i _ => (theta3_pos (by have := hd i; positivity)).le) (by norm_num))
  exact_mod_cast hcardR

theorem enumSubtreeCost_le_bound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {pos m : Nat} (hm : 1 ≤ m) (hstop : pos + m ≤ k) (hm26 : m ≤ 36)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos (by omega)) :
    enumSubtreeCost MU D pos m ((999 * D pos) / 1000) (m - 1) (by omega) (fun _ => 0) ≤
      62100000000000000000000000000000000000000000 := by
  have hR0_nn := (fp_R0_bounds hk inv (by omega : pos < k)).1
  have hD_nn : ∀ t : Fin m, 0 ≤ D (pos + t.val) := fun t => (fp_D_pos_576 hk inv (by omega)).2.2.le
  rw [enumSubtreeCost_eq_sum_card hm hR0_nn hD_nn]
  calc ∑ v ∈ Finset.range m, (enumSuffixSet MU D pos m ((999 * D pos) / 1000) v).card * enumNodeCy v
      ≤ ∑ v ∈ Finset.range m, (4019337 * prodCeil v) * enumNodeCy v := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv_lt : v < m := Finset.mem_range.mp hv
        exact Nat.mul_le_mul_right _ (enumSuffixSet_card_le hk inv hv_lt hstop hm26 hgs_ratio_ub)
    _ ≤ ∑ v ∈ Finset.range 36, 4019337 * prodCeil v * enumNodeCy v :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hm26)
    _ ≤ 62100000000000000000000000000000000000000000 := sum_prodCeil_nodeCy_le


-- =====================================================================
-- 6. Universal β-Parameterized Subtree Cost Bound (s = 9/5, ∀ β ≤ 36)
-- =====================================================================

/-- Certified Jacobi-theta factors for `s = 9/5`: `thetaFac95 u / 10000 ≥ θ₃(π (9/5)² / ((1001/1000) * (1341/1000)^u))`. -/
def thetaFac95 : Nat → Nat
  |  0 => 10001 |  1 => 10011 |  2 => 10071 |  3 => 10296 |  4 => 10863 |  5 => 11920
  |  6 => 13500 |  7 => 15539 |  8 => 17977 |  9 => 20816 | 10 => 24105 | 11 => 27914
  | 12 => 32325 | 13 => 37433 | 14 => 43347 | 15 => 50197 | 16 => 58129 | 17 => 67314
  | 18 => 77950 | 19 => 90267 | 20 => 104531 | 21 => 121048 | 22 => 140175 | 23 => 162326
  | 24 => 187975 | 25 => 217678 | 26 => 252075 | 27 => 291906 | 28 => 338031 | 29 => 391445
  | 30 => 453301 | 31 => 524928 | 32 => 607875 | 33 => 703929 | 34 => 815160 | 35 => 943968
  | _  => 1000000

private theorem theta3_direct_case_95 (u fNum ENum k : Nat)
    (hk : 0 < k) (hE1 : (1 : ℝ) < (ENum : ℝ) / 100)
    (hEtay : (ENum : ℝ) / 100 ≤
      (1 + ((3141592 / 1000000 : ℝ) * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) / (k : ℝ)) +
           ((3141592 / 1000000 : ℝ) * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) / (k : ℝ)) ^ 2 / 2 +
           ((3141592 / 1000000 : ℝ) * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) / (k : ℝ)) ^ 3 / 6 +
           ((3141592 / 1000000 : ℝ) * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) / (k : ℝ)) ^ 4 / 24) ^ k)
    (hf : 1 + 2 * ((ENum : ℝ) / 100) ^ 2 / (((ENum : ℝ) / 100) ^ 3 - 1) ≤ (fNum : ℝ) / 10000) :
    HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) ≤
      (fNum : ℝ) / 10000 := by
  have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hden : (0 : ℝ) < (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u := by positivity
  have ha_ge : (3141592 / 1000000 : ℝ) * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) ≤
      Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (by norm_num)) hden.le
  have hE : (ENum : ℝ) / 100 ≤ Real.exp (Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) :=
    (exp_lower_pow (by positivity) hk hEtay).trans (Real.exp_le_exp.mpr ha_ge)
  exact (HermiteSVP.Bkz.Chernoff.theta3_le_of_exp_lower (by positivity) hE1 hE).trans hf

private theorem theta3_dual_case_95 (u fNum qNum ENum k : Nat)
    (hk : 0 < k) (hE1 : (1 : ℝ) < (ENum : ℝ) / 100)
    (hqsq : (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2 ≤ ((qNum : ℝ) / 10000) ^ 2)
    (hEtay : (ENum : ℝ) / 100 ≤
      (1 + ((3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2) / (k : ℝ)) +
           ((3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2) / (k : ℝ)) ^ 2 / 2 +
           ((3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2) / (k : ℝ)) ^ 3 / 6 +
           ((3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2) / (k : ℝ)) ^ 4 / 24) ^ k)
    (hf : ((qNum : ℝ) / 10000) * (1 + 2 * ((ENum : ℝ) / 100) ^ 2 / (((ENum : ℝ) / 100) ^ 3 - 1)) ≤ (fNum : ℝ) / 10000) :
    HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) ≤
      (fNum : ℝ) / 10000 := by
  set a := Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)
  have ha : 0 < a := by positivity
  have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hpi_div : Real.pi / a = (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2 := by
    dsimp only [a]; field_simp [Real.pi_pos.ne']
  have hq : Real.sqrt (Real.pi / a) ≤ (qNum : ℝ) / 10000 := by
    rw [hpi_div]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hqsq⟩
  have hpi2_div : Real.pi ^ 2 / a = Real.pi * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2) := by
    dsimp only [a]; field_simp [Real.pi_pos.ne']
  have hb_ge : (3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2) ≤ Real.pi ^ 2 / a := by
    rw [hpi2_div]; exact mul_le_mul_of_nonneg_right hpi (by positivity)
  have hE : (ENum : ℝ) / 100 ≤ Real.exp (Real.pi ^ 2 / a) :=
    (exp_lower_pow (by positivity) hk hEtay).trans (Real.exp_le_exp.mpr hb_ge)
  exact (HermiteSVP.Bkz.Chernoff.theta3_le_dual_of_exp_lower ha hq hE1 hE).trans hf

private theorem theta3_dual_large_case_95 (u fNum qNum : Nat)
    (hqsq : (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2 ≤ ((qNum : ℝ) / 10000) ^ 2)
    (hb12 : (12 : ℝ) ≤ (3141592 / 1000000 : ℝ) * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2))
    (hf : ((qNum : ℝ) / 10000) * (1 + 2 * (100000 : ℝ) ^ 2 / ((100000 : ℝ) ^ 3 - 1)) ≤ (fNum : ℝ) / 10000) :
    HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) ≤
      (fNum : ℝ) / 10000 := by
  set a := Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)
  have ha : 0 < a := by positivity
  have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d6; linarith
  have hpi_div : Real.pi / a = (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2 := by
    dsimp only [a]; field_simp [Real.pi_pos.ne']
  have hq : Real.sqrt (Real.pi / a) ≤ (qNum : ℝ) / 10000 := by
    rw [hpi_div]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hqsq⟩
  have hpi2_div : Real.pi ^ 2 / a = Real.pi * ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u / (9 / 5 : ℝ) ^ 2) := by
    dsimp only [a]; field_simp [Real.pi_pos.ne']
  have hb_ge : (12 : ℝ) ≤ Real.pi ^ 2 / a := by
    rw [hpi2_div]; exact hb12.trans (mul_le_mul_of_nonneg_right hpi (by positivity))
  have hE : (100000 : ℝ) ≤ Real.exp (Real.pi ^ 2 / a) := by
    have h1 : (100000 : ℝ) ≤ (1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 : ℝ) ^ 12 := by norm_num
    have h2 : (1 + 1 + 1 / 2 + 1 / 6 + 1 / 24 : ℝ) ^ 12 ≤ Real.exp 12 := by
      have ht := taylor4_le_exp (x := (1 : ℝ)) (by norm_num)
      have hp := pow_le_pow_left₀ (by norm_num) ht 12
      rw [← Real.exp_nat_mul] at hp; simpa [mul_one] using hp
    exact (h1.trans h2).trans (Real.exp_le_exp.mpr hb_ge)
  exact (HermiteSVP.Bkz.Chernoff.theta3_le_dual_of_exp_lower ha hq (by norm_num) hE).trans hf

theorem theta3_bound_95 {u : Nat} (hu : u < 36) :
    HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ u)) ≤
      (thetaFac95 u : ℝ) / 10000 := by
  unfold thetaFac95
  by_cases h18 : u < 18
  · interval_cases u
    · exact theta3_direct_case_95 0 10001 2593065 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case_95 1 10011 195738 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case_95 2 10071 28499 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case_95 3 10296 6769 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_direct_case_95 4 10863 2319 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_case_95 5 11920 11575 6717 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_case_95 6 13500 13404 28207 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_case_95 7 15539 15522 193060 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_case_95 8 17977 17975 2545600 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 9 20816 20815 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 10 24105 24104 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 11 27914 27913 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 12 32325 32324 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 13 37433 37432 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 14 43347 43346 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 15 50197 50195 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 16 58129 58127 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 17 67314 67312 (by norm_num) (by norm_num) (by norm_num)
  · interval_cases u
    · exact theta3_dual_large_case_95 18 77950 77948 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 19 90267 90265 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 20 104531 104528 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 21 121048 121045 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 22 140175 140172 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 23 162326 162322 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 24 187975 187971 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 25 217678 217673 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 26 252075 252069 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 27 291906 291900 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 28 338031 338024 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 29 391445 391437 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 30 453301 453291 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 31 524928 524917 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 32 607875 607862 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 33 703929 703914 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 34 815160 815143 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_dual_large_case_95 35 943968 943949 (by norm_num) (by norm_num) (by norm_num)

/-- Exponential bound `Real.exp (Real.pi * (9 / 5)^2) ≤ 26353`. -/
theorem exp_pi_9_5_sq_le : Real.exp (Real.pi * (9 / 5 : ℝ) ^ 2) ≤ 26353 := by
  have hpi : Real.pi < 3141593 / 1000000 := by have := Real.pi_lt_d6; linarith
  have harg : Real.pi * (9 / 5 : ℝ) ^ 2 ≤ (3141593 / 1000000 : ℝ) * (81 / 25) := by nlinarith
  have h1 := Real.exp_le_exp.mpr harg
  have hstep : Real.exp ((3141593 / 1000000 : ℝ) * (81 / 25) / 16) ≤ 18893 / 10000 := by
    have h := Real.exp_bound (x := ((3141593 / 1000000 : ℝ) * (81 / 25) / 16)) (n := 6) (by norm_num) (by decide)
    rw [abs_le] at h
    have hsum : (∑ m ∈ Finset.range 6, ((3141593 / 1000000 : ℝ) * (81 / 25) / 16) ^ m / (m.factorial : ℝ)) +
        |((3141593 / 1000000 : ℝ) * (81 / 25) / 16)| ^ 6 * ((6 + 1 : Nat) / ((6 : Nat).factorial * 6 : ℝ)) ≤
        18893 / 10000 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
      norm_num
    linarith [h.2]
  have hpow : Real.exp ((3141593 / 1000000 : ℝ) * (81 / 25)) =
      (Real.exp ((3141593 / 1000000 : ℝ) * (81 / 25) / 16)) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 16
  have h3 : (18893 / 10000 : ℝ) ^ 16 ≤ 26353 := by norm_num
  linarith

/-- Exact ceiling product `∏_{b=v+1}^{β-1} (thetaFac95 b / 10000)` for any `β ≤ 36`. -/
def prodCeilBeta : Nat → Nat → Nat
  | 0, _ => 1
  | β + 1, v => if β ≤ v then 1 else (thetaFac95 β * prodCeilBeta β v + 9999) / 10000

theorem thetaFac95_ge_10000 {u : Nat} (hu : u < 36) : 10000 ≤ thetaFac95 u := by
  by_cases h18 : u < 18
  · interval_cases u <;> decide
  · interval_cases u <;> decide

theorem prodCeilBeta_pos {β v : Nat} (hβ : β ≤ 36) : 1 ≤ prodCeilBeta β v := by
  induction β with
  | zero => simp [prodCeilBeta]
  | succ β ih =>
    unfold prodCeilBeta
    split_ifs
    · exact le_rfl
    · have htf : 10000 ≤ thetaFac95 β := thetaFac95_ge_10000 (by omega)
      have hih : 1 ≤ prodCeilBeta β v := ih (by omega)
      have hmul : 10000 ≤ thetaFac95 β * prodCeilBeta β v :=
        le_trans htf (Nat.le_mul_of_pos_right _ (by omega))
      omega

theorem prodCeilBeta_mono {β v : Nat} (hβ : β < 36) :
    prodCeilBeta β v ≤ prodCeilBeta (β + 1) v := by
  conv_rhs => unfold prodCeilBeta
  split_ifs with hle
  · have h1 : prodCeilBeta β v = 1 := by
      cases β with
      | zero => rfl
      | succ β' => simp [prodCeilBeta, show β' ≤ v by omega]
    omega
  · have htf : 10000 ≤ thetaFac95 β := thetaFac95_ge_10000 hβ
    have hmul : 10000 * prodCeilBeta β v ≤ thetaFac95 β * prodCeilBeta β v :=
      Nat.mul_le_mul_right _ htf
    omega

theorem prod_thetaFac_le_prodCeilBeta {β m v : Nat} (hβ : β ≤ 36) (hmβ : m ≤ β) (hv : v < m) :
    ∏ i : Fin (m - 1 - v), ((thetaFac95 (v + 1 + i.val) : ℝ) / 10000) ≤ (prodCeilBeta β v : ℝ) := by
  induction β generalizing m with
  | zero => omega
  | succ β ih =>
    by_cases hle : m ≤ β
    · exact (ih (by omega) hle hv).trans (by exact_mod_cast prodCeilBeta_mono (by omega : β < 36))
    · have hmeq : m = β + 1 := by omega
      subst hmeq
      by_cases hvb : β ≤ v
      · have hzero : β + 1 - 1 - v = 0 := by omega
        have hlhs : ∏ i : Fin (β + 1 - 1 - v), ((thetaFac95 (v + 1 + i.val) : ℝ) / 10000) = 1 := by
          have : IsEmpty (Fin (β + 1 - 1 - v)) := ⟨fun i => by have := i.isLt; omega⟩
          exact Finset.prod_eq_one fun i _ => (IsEmpty.false i).elim
        rw [hlhs]
        conv_rhs => unfold prodCeilBeta
        rw [ite_eq_left hvb]; norm_num
      · have hvlt : v < β := by omega
        have hstep_len : β + 1 - 1 - v = (β - 1 - v) + 1 := by omega
        have hsplit : ∏ i : Fin (β + 1 - 1 - v), ((thetaFac95 (v + 1 + i.val) : ℝ) / 10000) =
            (∏ i : Fin (β - 1 - v), ((thetaFac95 (v + 1 + i.val) : ℝ) / 10000)) *
              ((thetaFac95 β : ℝ) / 10000) := by
          have hcast : ∀ (m1 n : Nat), m1 = n + 1 →
              (∏ i : Fin m1, ((thetaFac95 (v + 1 + i.val) : ℝ) / 10000)) =
              (∏ i : Fin n, ((thetaFac95 (v + 1 + i.val) : ℝ) / 10000)) *
                ((thetaFac95 (v + 1 + n) : ℝ) / 10000) := by
            intro m1 n hn
            subst hn
            rw [Fin.prod_univ_castSucc]
            rfl
          rw [hcast (β + 1 - 1 - v) (β - 1 - v) hstep_len, show v + 1 + (β - 1 - v) = β by omega]
        rw [hsplit]
        have hih := ih (by omega) le_rfl hvlt
        have htf_nn : (0 : ℝ) ≤ (thetaFac95 β : ℝ) / 10000 := by positivity
        have hmul : (∏ i : Fin (β - 1 - v), ((thetaFac95 (v + 1 + i.val) : ℝ) / 10000)) *
            ((thetaFac95 β : ℝ) / 10000) ≤ (prodCeilBeta β v : ℝ) * ((thetaFac95 β : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_right hih htf_nn
        have hceil : (prodCeilBeta β v : ℝ) * ((thetaFac95 β : ℝ) / 10000) ≤ (prodCeilBeta (β + 1) v : ℝ) := by
          conv_rhs => unfold prodCeilBeta
          rw [ite_eq_right (by omega : ¬ β ≤ v)]
          have hnat : thetaFac95 β * prodCeilBeta β v ≤
              10000 * ((thetaFac95 β * prodCeilBeta β v + 9999) / 10000) := by omega
          have hR : ((thetaFac95 β : ℝ) * (prodCeilBeta β v : ℝ)) ≤
              10000 * (((thetaFac95 β * prodCeilBeta β v + 9999) / 10000 : Nat) : ℝ) := by
            exact_mod_cast hnat
          have hcomm : (prodCeilBeta β v : ℝ) * ((thetaFac95 β : ℝ) / 10000) =
              ((thetaFac95 β : ℝ) * (prodCeilBeta β v : ℝ)) / 10000 := by ring
          linarith
        exact hmul.trans hceil

theorem enumSuffixSet_card_le_beta {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {β pos m v : Nat} (hβ : β ≤ 36) (hmβ : m ≤ β) (hv : v < m) (hstop : pos + m ≤ k)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos (by omega)) :
    (enumSuffixSet MU D pos m ((999 * D pos) / 1000) v).card ≤ 26353 * prodCeilBeta β v := by
  have hm26 : m ≤ 36 := hmβ.trans hβ
  set R0 : Int := (999 * D pos) / 1000
  set n : Nat := m - 1 - v
  set T := enumSuffixSet MU D pos m R0 v
  let d : Fin n → ℝ := fun i => (gsSqQ B (pos + (v + 1 + i.val)) (by omega) : ℝ)
  have hd : ∀ i, 0 < d i := fun i => by
    dsimp only [d]; exact_mod_cast (bStar_props B inv.hdet (pos + (v + 1 + i.val)) (by omega)).2.1
  let mu : Fin n → Fin n → ℝ := fun j i =>
    if i.val < j.val then (gsMuQ B (pos + (v + 1 + j.val)) (pos + (v + 1 + i.val)) (by omega) (by omega) : ℝ) else 0
  let R : ℝ := (1001 / 1000 : ℝ) * (gsSqQ B pos (by omega) : ℝ)
  have hR : 0 < R := by
    have : (0 : ℝ) < (gsSqQ B pos (by omega) : ℝ) := by exact_mod_cast (bStar_props B inv.hdet pos (by omega)).2.1
    positivity
  have hT : ∀ s ∈ T,
      ∑ i : Fin n, ((s i : ℝ) + ∑ j : Fin n, if i.val < j.val then (s j : ℝ) * mu j i else 0) ^ 2 * d i ≤ R := by
    intro s hs
    simp only [T, enumSuffixSet, Finset.mem_filter, Fintype.mem_piFinset] at hs
    let c : Fin m → Int := fun j => if h : v + 1 ≤ j.val then s ⟨j.val - (v + 1), by omega⟩ else 0
    have hrho_le : fpRho MU D pos m c (v + 1) ≤ R0 := hs.2
    have hdl : ∀ t : Fin m, v + 1 ≤ t.val →
        |(c t : ℚ) - (fpCenter MU pos m c t.val : ℚ) / (2 : ℚ) ^ FP_P| ≤ (radMax t.val + 1 : Nat) := by
      intro t ht
      have hD_nn : ∀ t' : Fin m, 0 ≤ D (pos + t'.val) := fun t' =>
        (fp_D_pos_576 hk inv (by omega)).2.2.le
      have hterm_le : fpTerm MU D pos m c t.val t.isLt ≤ R0 := by
        have h1 : fpTerm MU D pos m c t.val t.isLt ≤ fpRho MU D pos m c t.val := by
          rw [fpRho_step MU D pos m c t.isLt]
          have := fpRho_nonneg (MU := MU) (D := D) (pos := pos) (m := m) (u := t.val + 1) c hD_nn
          linarith
        exact h1.trans ((fpRho_antitone ht c hD_nn).trans hrho_le)
      have hR0_nn : 0 ≤ R0 := (fp_R0_bounds hk inv (by omega)).1
      have hDt_pos : 0 < D (pos + t.val) := (fp_D_pos_576 hk inv (by omega)).2.2
      have hq_lt := fp_qrem_lt_radMax_sq hk inv hstop hm26 t.isLt hR0_nn le_rfl
      have hq_int : R0 / D (pos + t.val) < (radMax t.val : Int) ^ 2 := by
        have hnn : 0 ≤ R0 / D (pos + t.val) := Int.ediv_nonneg hR0_nn hDt_pos.le
        have h1 : (((R0 / D (pos + t.val)).toNat : Nat) : Int) < (((radMax t.val) ^ 2 : Nat) : Int) := by
          exact_mod_cast hq_lt
        rw [Int.toNat_of_nonneg hnn] at h1
        push_cast at h1; exact h1
      have hint := fp_pruning_interval t.isLt c hDt_pos hR0_nn (radMax_pos t.val) hq_int hterm_le
      exact fp_in_interval_diff_le c hint.1 hint.2
    have hacc := (fp_rho_accuracy hk inv (by omega) hstop hm26 hgs_ratio_ub c (u := v + 1) (by omega) hdl).2.2
    obtain ⟨_, _, _, hR0_hi⟩ := fp_R0_bounds hk inv (by omega : pos < k)
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have hpart_le : partialProjSqQ B pos m hstop c (v + 1) ≤ (1001 / 1000 : ℚ) * gsSqQ B pos (by omega) := by
      rw [abs_le] at hacc
      have h1 : (fpRho MU D pos m c (v + 1) : ℚ) / (2 : ℚ) ^ FP_P ≤ (9991 / 10000 : ℚ) * gsSqQ B pos (by omega) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hrho_le) hP_pos.le).trans hR0_hi
      have h2 : ((m - (v + 1) : Nat) : ℚ) * (1 / (2 : ℚ) ^ 22) ≤ 1 / 10000 := by
        have hm' : ((m - (v + 1) : Nat) : ℚ) ≤ 36 := by exact_mod_cast (show m - (v + 1) ≤ 36 by omega)
        have : (36 : ℚ) * (1 / (2 : ℚ) ^ 22) ≤ 1 / 10000 := by norm_num
        nlinarith
      nlinarith [(bStar_props B inv.hdet pos (by omega)).2.1]
    have hlhs_eq : ∑ i : Fin n, ((s i : ℝ) + ∑ j : Fin n, if i.val < j.val then (s j : ℝ) * mu j i else 0) ^ 2 * d i =
        (partialProjSqQ B pos m hstop c (v + 1) : ℝ) := by
      unfold partialProjSqQ exactCenter
      push_cast
      simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_sub, Rat.cast_neg, Rat.cast_sum, Rat.cast_intCast]
      rw [← Finset.sum_filter (p := fun t : Fin m => v + 1 ≤ t.val)]
      refine Finset.sum_bij (fun i _ => (⟨v + 1 + i.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro i _; simp [Finset.mem_filter]; omega
      · intro i1 _ i2 _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
      · intro t ht
        simp only [Finset.mem_filter] at ht
        refine ⟨⟨t.val - (v + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro i _
        dsimp only [d, c]
        rw [dif_pos (by omega), sub_neg_eq_add]
        have hi_idx : (⟨v + 1 + i.val - (v + 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [hi_idx]
        refine congrArg (fun x => ((s i : ℝ) + x) ^ 2 * (gsSqQ B (pos + (v + 1 + i.val)) (by omega) : ℝ)) ?_
        rw [← Finset.sum_filter (p := fun j : Fin m => v + 1 + i.val < j.val)]
        rw [← Finset.sum_filter (p := fun j : Fin n => i.val < j.val)]
        refine Finset.sum_bij (fun j _ => (⟨v + 1 + j.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by omega⟩
        · intro j1 _ j2 _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
        · intro j hj
          simp only [Finset.mem_filter] at hj
          refine ⟨⟨j.val - (v + 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
        · intro j hj
          simp only [Finset.mem_filter] at hj
          dsimp only [mu]
          have hj_idx : (⟨v + 1 + j.val - (v + 1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [if_pos hj.2, dif_pos (by omega), hj_idx]
    rw [hlhs_eq]
    dsimp only [R]
    have hR' := Rat.cast_le (K := ℝ).mpr hpart_le
    simpa using hR'
  have htheta := theta3_enum_card_bound_exact d hd mu hR (by norm_num : (0 : ℝ) < 9 / 5) T hT
  have hprod_le : ∏ i : Fin n, HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (9 / 5 : ℝ) ^ 2 * d i / R) ≤ (prodCeilBeta β v : ℝ) := by
    have h1 : ∏ i : Fin n, HermiteSVP.Bkz.Chernoff.theta3 (Real.pi * (9 / 5 : ℝ) ^ 2 * d i / R) ≤
        ∏ i : Fin n, ((thetaFac95 (v + 1 + i.val) : ℝ) / 10000) := by
      refine real_prod_le_prod Finset.univ (fun i _ => (theta3_pos (by have := hd i; positivity)).le) fun i _ => ?_
      have hrat := fp_gsSqQ_ratio inv (l := pos) (j := pos + (v + 1 + i.val)) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at hrat
      have hratR : (gsSqQ B pos (by omega) : ℝ) ≤ (1341 / 1000 : ℝ) ^ (v + 1 + i.val) * d i := by
        dsimp only [d]; have := Rat.cast_le (K := ℝ).mpr hrat; simpa using this
      have hR_le : R ≤ (1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ (v + 1 + i.val) * d i := by
        dsimp only [R]; nlinarith
      have ha_lo : Real.pi * (9 / 5 : ℝ) ^ 2 / ((1001 / 1000 : ℝ) * (1341 / 1000 : ℝ) ^ (v + 1 + i.val)) ≤
          Real.pi * (9 / 5 : ℝ) ^ 2 * d i / R := by
        have hd_pos := hd i
        rw [div_le_div_iff₀ (by positivity) hR]
        have hmul := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ Real.pi * (9 / 5 : ℝ) ^ 2)
        linarith
      exact (theta3_anti (by positivity) ha_lo).trans (theta3_bound_95 (by omega))
    exact h1.trans (prod_thetaFac_le_prodCeilBeta hβ hmβ hv)
  have hcardR : (T.card : ℝ) ≤ ((26353 * prodCeilBeta β v : Nat) : ℝ) := by
    push_cast
    exact htheta.trans (mul_le_mul exp_pi_9_5_sq_le hprod_le
      (Finset.prod_nonneg fun i _ => (theta3_pos (by have := hd i; positivity)).le) (by norm_num))
  exact_mod_cast hcardR

def enumCostBeta (β : Nat) : Nat :=
  1000025 + ∑ v ∈ Finset.range β, 26353 * prodCeilBeta β v * enumNodeCy v

theorem enumSubtreeCost_le_bound_beta {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ 768) (inv : FPCholeskyInv B MU D k FP_P (1341 / 1000))
    {β pos m : Nat} (hβ : β ≤ 36) (hm : 1 ≤ m) (hstop : pos + m ≤ k) (hmβ : m ≤ β)
    (hgs_ratio_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 752 * gsSqQ B pos (by omega)) :
    1000000 + enumSubtreeCost MU D pos m ((999 * D pos) / 1000) (m - 1) (by omega) (fun _ => 0) + 25 ≤
      enumCostBeta β := by
  have hR0_nn := (fp_R0_bounds hk inv (by omega : pos < k)).1
  have hD_nn : ∀ t : Fin m, 0 ≤ D (pos + t.val) := fun t => (fp_D_pos_576 hk inv (by omega)).2.2.le
  have hsum : enumSubtreeCost MU D pos m ((999 * D pos) / 1000) (m - 1) (by omega) (fun _ => 0) ≤
      ∑ v ∈ Finset.range β, 26353 * prodCeilBeta β v * enumNodeCy v := by
    rw [enumSubtreeCost_eq_sum_card hm hR0_nn hD_nn]
    calc ∑ v ∈ Finset.range m, (enumSuffixSet MU D pos m ((999 * D pos) / 1000) v).card * enumNodeCy v
        ≤ ∑ v ∈ Finset.range m, (26353 * prodCeilBeta β v) * enumNodeCy v := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv_lt : v < m := Finset.mem_range.mp hv
          exact Nat.mul_le_mul_right _ (enumSuffixSet_card_le_beta hk inv hβ hmβ hv_lt hstop hgs_ratio_ub)
      _ ≤ ∑ v ∈ Finset.range β, 26353 * prodCeilBeta β v * enumNodeCy v :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hmβ)
  unfold enumCostBeta; omega

end HermiteSVP.FPBkz
