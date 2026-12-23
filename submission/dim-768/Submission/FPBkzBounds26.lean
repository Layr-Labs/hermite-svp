import Submission.FPBkzInsertMath
import Submission.FPBkzTheta3
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Numerical Certificates for Amortized Half-Space BKZ-18 (`T = 2047`, `dim-768`)
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

def BKZ_RUN_TOURS : Nat := 2047

private theorem taylor7_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 ≤
      Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 8
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one] at h
  linarith

private theorem exp_le_taylor6_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 360 := by
  have h := Real.exp_bound (x := x) (n := 6) (by rw [abs_of_nonneg hx0]; exact hx1) (by decide)
  rw [abs_le] at h
  have hsum : (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one]
    ring
  have hrem : |x| ^ 6 * ((6 + 1 : Nat) / ((6 : Nat).factorial * 6 : ℝ)) ≤ x ^ 6 / 360 := by
    rw [abs_of_nonneg hx0]
    have hc : ((6 + 1 : Nat) : ℝ) / ((6 : Nat).factorial * 6 : ℝ) ≤ (1 / 360 : ℝ) := by
      norm_num [Nat.factorial]
    have hmul := mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 6)
    linarith
  linarith [h.2]

private theorem log_le_of_le_exp {a b : ℝ} (ha : 0 < a) (h : a ≤ Real.exp b) :
    Real.log a ≤ b := by
  rw [← Real.log_exp b]
  exact Real.log_le_log ha h

private theorem taylor9_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 +
      x ^ 8 / 40320 + x ^ 9 / 362880 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 10
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one] at h
  linarith

theorem log_C26_le :
    Real.log ((1005 / 1000 : ℝ) * ((ceNum36 18 : ℝ) / 100000)) ≤ 17 * (7014 / 100000 : ℝ) := by
  apply log_le_of_le_exp (by norm_num [ceNum36])
  have h1 := taylor9_le_exp (x := 17 * (7014 / 100000 : ℝ)) (by norm_num)
  have h2 : (1005 / 1000 : ℝ) * ((ceNum36 18 : ℝ) / 100000) ≤
      1 + 17 * (7014 / 100000 : ℝ) + (17 * (7014 / 100000 : ℝ)) ^ 2 / 2 +
      (17 * (7014 / 100000 : ℝ)) ^ 3 / 6 + (17 * (7014 / 100000 : ℝ)) ^ 4 / 24 +
      (17 * (7014 / 100000 : ℝ)) ^ 5 / 120 + (17 * (7014 / 100000 : ℝ)) ^ 6 / 720 +
      (17 * (7014 / 100000 : ℝ)) ^ 7 / 5040 + (17 * (7014 / 100000 : ℝ)) ^ 8 / 40320 +
      (17 * (7014 / 100000 : ℝ)) ^ 9 / 362880 := by
    unfold ceNum36; norm_num
  linarith

theorem log_Cm_tail_le {m : Nat} (hm2 : 2 ≤ m) (hm36 : m < 18) :
    Real.log ((1005 / 1000 : ℝ) * ((ceNum36 m : ℝ) / 100000)) ≤
      ((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ) := by
  apply log_le_of_le_exp (by
  interval_cases m <;> norm_num [ceNum36])
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h1 := taylor7_le_exp (x := ((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ))
    (by
      have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
      exact add_nonneg (mul_nonneg hm1 (by norm_num)) (div_nonneg (by norm_num) (by linarith)))
  suffices h2 : (1005 / 1000 : ℝ) * ((ceNum36 m : ℝ) / 100000) ≤
      1 + (((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ)) +
      (((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ)) ^ 2 / 2 +
      (((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ)) ^ 3 / 6 +
      (((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ)) ^ 4 / 24 +
      (((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ)) ^ 5 / 120 +
      (((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ)) ^ 6 / 720 +
      (((m : ℝ) - 1) * (7014 / 100000 : ℝ) + 2 * (100 / 100 : ℝ) / (m : ℝ)) ^ 7 / 5040 by
    linarith
  interval_cases m <;> norm_num [ceNum36]

theorem log_alpha_lll_le :
    Real.log (1341 / 1000 : ℝ) / 4 ≤ (7014 / 100000 : ℝ) / 2 + 383 / 10000 := by
  have h : Real.log (1341 / 1000 : ℝ) ≤ 4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000) := by
    apply log_le_of_le_exp (by norm_num)
    have h1 := taylor7_le_exp (x := 4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000)) (by norm_num)
    have h2 : (1341 / 1000 : ℝ) ≤
        1 + 4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000) +
        (4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000)) ^ 2 / 2 +
        (4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000)) ^ 3 / 6 +
        (4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000)) ^ 4 / 24 +
        (4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000)) ^ 5 / 120 +
        (4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000)) ^ 6 / 720 +
        (4 * ((7014 / 100000 : ℝ) / 2 + 383 / 10000)) ^ 7 / 5040 := by norm_num
    linarith
  linarith

theorem bkz26_contraction_900 :
    ((1 : ℝ) - (4 * 18 * 17 : ℝ) / (768 ^ 2 + 4 * 18 * 17)) ^ 2047 ≤ 14358 / 1000000 := by
  set x : ℝ := 1 - (4 * 18 * 17 : ℝ) / (768 ^ 2 + 4 * 18 * 17)
  have hx0 : 0 ≤ x := by dsimp only [x]; norm_num
  have hstep : x ^ 25 ≤ 949494 / 1000000 := by dsimp only [x]; norm_num
  have hq1 : (x ^ 25) ^ 9 ≤ 627235 / 1000000 := by
    have h1 := pow_le_pow_left₀ (pow_nonneg hx0 25) hstep 9
    have h2 : (949494 / 1000000 : ℝ) ^ 9 ≤ 627235 / 1000000 := by norm_num
    exact h1.trans h2
  have hq2 : ((x ^ 25) ^ 9) ^ 9 ≤ (627235 / 1000000 : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) hq1 9
  have hq3 : (x ^ 25) ^ 0 ≤ (949494 / 1000000 : ℝ) ^ 0 := pow_le_pow_left₀ (by positivity) hstep 0
  have hrem : x ^ 22 ≤ 955418 / 1000000 := by dsimp only [x]; norm_num
  have hcomb : ((x ^ 25) ^ 9) ^ 9 * (x ^ 25) ^ 0 * x ^ 22 = x ^ 2047 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hfin : (627235 / 1000000 : ℝ) ^ 9 * (949494 / 1000000 : ℝ) ^ 0 * (955418 / 1000000 : ℝ) ≤ 14358 / 1000000 := by norm_num
  rw [← hcomb]
  have hm1 := mul_le_mul hq2 hq3 (by positivity) (by positivity)
  have hm2 := mul_le_mul hm1 hrem (by positivity) (by positivity)
  exact hm2.trans hfin

theorem exp_bkz26_le_gamma : Real.exp (27322 / 1000 : ℝ) ≤ (736150000000 : ℝ) := by
  have hstep : Real.exp (27322 / 40000 : ℝ) ≤ 198004 / 100000 := by
    have h := exp_le_taylor6_unit (x := (27322 / 40000 : ℝ)) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) + 27322 / 40000 + (27322 / 40000) ^ 2 / 2 + (27322 / 40000) ^ 3 / 6 +
        (27322 / 40000) ^ 4 / 24 + (27322 / 40000) ^ 5 / 120 + (27322 / 40000) ^ 6 / 360 ≤
        198004 / 100000 := by norm_num
    linarith
  have hpow : Real.exp (27322 / 1000 : ℝ) = (Real.exp (27322 / 40000 : ℝ)) ^ 40 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 40
  have h10 : (198004 / 100000 : ℝ) ^ 10 ≤ 9262744 / 10000 := by norm_num
  have hpow2 : (198004 / 100000 : ℝ) ^ 40 = ((198004 / 100000 : ℝ) ^ 10) ^ 4 * (198004 / 100000 : ℝ) ^ 0 := by
    rw [← pow_mul, ← pow_add]
  have h2 : (198004 / 100000 : ℝ) ^ 40 ≤ (9262744 / 10000 : ℝ) ^ 4 * (198004 / 100000 : ℝ) ^ 0 := by
    rw [hpow2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h10 4) (by positivity)
  have h3 : (9262744 / 10000 : ℝ) ^ 4 * (198004 / 100000 : ℝ) ^ 0 ≤ (736150000000 : ℝ) := by norm_num
  exact h1.trans (h2.trans h3)

theorem bkz26_final_exp_le {k : Nat} (hk36 : 18 ≤ k) (hkMax : k ≤ 768) :
    let lam : ℝ := (4 * 18 * 17 : ℝ) / ((k : ℝ) ^ 2 + 4 * 18 * 17)
    (7014 / 100000 : ℝ) * ((k : ℝ) - 1) / 2 + (100 / 100 : ℝ) / ((k - 18 + 1 : Nat) : ℝ) +
      (1 - lam) ^ 2047 * (383 / 10000 : ℝ) * ((k : ℝ) - 1) ≤ 27322 / 1000 := by
  intro lam
  have hk_le : (k : ℝ) ≤ 768 := by exact_mod_cast hkMax
  have hk_ge : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk36
  have hlam_ge : (4 * 18 * 17 : ℝ) / (768 ^ 2 + 4 * 18 * 17) ≤ lam := by
    dsimp only [lam]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have h1m_le : 1 - lam ≤ 1 - (4 * 18 * 17 : ℝ) / (768 ^ 2 + 4 * 18 * 17) := by linarith
  have h1m_nn : 0 ≤ 1 - lam := by
    dsimp only [lam]
    have : (4 * 18 * 17 : ℝ) / ((k : ℝ) ^ 2 + 4 * 18 * 17) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hpow : (1 - lam) ^ 2047 ≤ 14358 / 1000000 :=
    (pow_le_pow_left₀ h1m_nn h1m_le 2047).trans bkz26_contraction_900
  have hrem : (1 - lam) ^ 2047 * (383 / 10000 : ℝ) * ((k : ℝ) - 1) ≤
      (14358 / 1000000 : ℝ) * (383 / 10000) * 767 := by
    have h1 : (1 - lam) ^ 2047 * (383 / 10000 : ℝ) ≤ (14358 / 1000000 : ℝ) * (383 / 10000) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    exact mul_le_mul h1 (by linarith only [hk_le]) (by linarith only [hk_ge]) (by norm_num)
  generalize (1 - lam) ^ 2047 * (383 / 10000 : ℝ) * ((k : ℝ) - 1) = R at hrem ⊢
  clear hpow h1m_le h1m_nn hlam_ge
  by_cases hsplit : k ≤ 738
  · have hks : (k : ℝ) ≤ 738 := by exact_mod_cast hsplit
    have hq1 : (1 : ℝ) ≤ ((k - 18 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 18 + 1)
    have htail : (100 / 100 : ℝ) / ((k - 18 + 1 : Nat) : ℝ) ≤ 100 / 100 :=
      div_le_self (by norm_num) hq1
    linarith only [hks, htail, hrem]
  · have hqlo : (722 : ℝ) ≤ ((k - 18 + 1 : Nat) : ℝ) := by
      exact_mod_cast (by omega : 722 ≤ k - 18 + 1)
    have htail : (100 / 100 : ℝ) / ((k - 18 + 1 : Nat) : ℝ) ≤ (100 / 100 : ℝ) / 722 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqlo
    linarith only [hk_le, htail, hrem]

end HermiteSVP.FPBkz
