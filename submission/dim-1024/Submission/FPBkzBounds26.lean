import Submission.FPBkzInsertMath
import Submission.FPBkzTheta3
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Numerical Certificates for Cohn–Elkies Fixed-Point Cholesky BKZ-36 (`dim-1024`)
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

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

theorem log_C26_le :
    Real.log ((1005 / 1000 : ℝ) * ((ceNum26 36 : ℝ) / 100000)) ≤ 35 * (4865 / 100000 : ℝ) := by
  apply log_le_of_le_exp (by norm_num [ceNum26])
  have h1 := taylor7_le_exp (x := 35 * (4865 / 100000 : ℝ)) (by norm_num)
  have h2 : (1005 / 1000 : ℝ) * ((ceNum26 36 : ℝ) / 100000) ≤
      1 + 35 * (4865 / 100000 : ℝ) + (35 * (4865 / 100000 : ℝ)) ^ 2 / 2 +
      (35 * (4865 / 100000 : ℝ)) ^ 3 / 6 + (35 * (4865 / 100000 : ℝ)) ^ 4 / 24 +
      (35 * (4865 / 100000 : ℝ)) ^ 5 / 120 + (35 * (4865 / 100000 : ℝ)) ^ 6 / 720 +
      (35 * (4865 / 100000 : ℝ)) ^ 7 / 5040 := by
    unfold ceNum26; norm_num
  linarith

theorem log_Cm_tail_le {m : Nat} (hm2 : 2 ≤ m) (hm36 : m < 36) :
    Real.log ((1005 / 1000 : ℝ) * ((ceNum26 m : ℝ) / 100000)) ≤
      ((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ) := by
  have hpos : (0 : ℝ) < (1005 / 1000 : ℝ) * ((ceNum26 m : ℝ) / 100000) := by
    by_cases h20 : m ≤ 20
    · interval_cases m <;> norm_num [ceNum26]
    · interval_cases m <;> norm_num [ceNum26]
  apply log_le_of_le_exp hpos
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h1 := taylor7_le_exp (x := ((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ))
    (by
      have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
      exact add_nonneg (mul_nonneg hm1 (by norm_num)) (div_nonneg (by norm_num) (by linarith)))
  suffices h2 : (1005 / 1000 : ℝ) * ((ceNum26 m : ℝ) / 100000) ≤
      1 + (((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ)) +
      (((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ)) ^ 2 / 2 +
      (((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ)) ^ 3 / 6 +
      (((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ)) ^ 4 / 24 +
      (((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ)) ^ 5 / 120 +
      (((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ)) ^ 6 / 720 +
      (((m : ℝ) - 1) * (4865 / 100000 : ℝ) + 2 * (345 / 100 : ℝ) / (m : ℝ)) ^ 7 / 5040 by
    linarith
  by_cases h20 : m ≤ 20
  · interval_cases m <;> norm_num [ceNum26]
  · interval_cases m <;> norm_num [ceNum26]

theorem log_alpha_lll_le :
    Real.log (1341 / 1000 : ℝ) / 4 ≤ (4865 / 100000 : ℝ) / 2 + 492 / 10000 := by
  have h : Real.log (1341 / 1000 : ℝ) ≤ 4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000) := by
    apply log_le_of_le_exp (by norm_num)
    have h1 := taylor7_le_exp (x := 4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000)) (by norm_num)
    have h2 : (1341 / 1000 : ℝ) ≤
        1 + 4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000) +
        (4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000)) ^ 2 / 2 +
        (4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000)) ^ 3 / 6 +
        (4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000)) ^ 4 / 24 +
        (4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000)) ^ 5 / 120 +
        (4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000)) ^ 6 / 720 +
        (4 * ((4865 / 100000 : ℝ) / 2 + 492 / 10000)) ^ 7 / 5040 := by norm_num
    linarith
  linarith

theorem bkz26_contraction_1450 :
    ((1 : ℝ) - (4 * 36 * 35 : ℝ) / (1024 ^ 2 + 4 * 36 * 35)) ^ 1450 ≤ 957 / 1000000 := by
  have h1 : ((1 : ℝ) - (4 * 36 * 35 : ℝ) / (1024 ^ 2 + 4 * 36 * 35)) ^ 25 ≤ 110879 / 125000 := by
    norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 58
  have h3 : (110879 / 125000 : ℝ) ^ 58 ≤ 957 / 1000000 := by norm_num
  have hpow : (((1 : ℝ) - (4 * 36 * 35 : ℝ) / (1024 ^ 2 + 4 * 36 * 35)) ^ 25) ^ 58 =
      ((1 : ℝ) - (4 * 36 * 35 : ℝ) / (1024 ^ 2 + 4 * 36 * 35)) ^ 1450 := by
    rw [← pow_mul]
  rw [← hpow]
  exact h2.trans h3

theorem exp_bkz26_le_gamma : Real.exp (1247 / 50 : ℝ) ≤ (68000000000 : ℝ) := by
  have hstep : Real.exp (1247 / 1800 : ℝ) ≤ 9997 / 5000 := by
    have h := exp_le_taylor6_unit (x := (1247 / 1800 : ℝ)) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) + 1247 / 1800 + (1247 / 1800) ^ 2 / 2 + (1247 / 1800) ^ 3 / 6 +
        (1247 / 1800) ^ 4 / 24 + (1247 / 1800) ^ 5 / 120 + (1247 / 1800) ^ 6 / 360 ≤
        9997 / 5000 := by norm_num
    linarith
  have hpow : Real.exp (1247 / 50 : ℝ) = (Real.exp (1247 / 1800 : ℝ)) ^ 36 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 36
  have h2 : (9997 / 5000 : ℝ) ^ 36 ≤ 68000000000 := by norm_num
  exact h1.trans h2

theorem bkz26_final_exp_le {k : Nat} (hk36 : 36 ≤ k) (hkMax : k ≤ 1024) :
    let lam : ℝ := (4 * 36 * 35 : ℝ) / ((k : ℝ) ^ 2 + 4 * 36 * 35)
    (4865 / 100000 : ℝ) * ((k : ℝ) - 1) / 2 + (345 / 100 : ℝ) / ((k - 36 + 1 : Nat) : ℝ) +
      (1 - lam) ^ 1450 * (492 / 10000 : ℝ) * ((k : ℝ) - 1) ≤ 1247 / 50 := by
  intro lam
  have hk_le : (k : ℝ) ≤ 1024 := by exact_mod_cast hkMax
  have hk_ge : (36 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk36
  have hlam_ge : (4 * 36 * 35 : ℝ) / (1024 ^ 2 + 4 * 36 * 35) ≤ lam := by
    dsimp only [lam]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have h1m_le : 1 - lam ≤ 1 - (4 * 36 * 35 : ℝ) / (1024 ^ 2 + 4 * 36 * 35) := by linarith
  have h1m_nn : 0 ≤ 1 - lam := by
    dsimp only [lam]
    have : (4 * 36 * 35 : ℝ) / ((k : ℝ) ^ 2 + 4 * 36 * 35) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hpow : (1 - lam) ^ 1450 ≤ 957 / 1000000 :=
    (pow_le_pow_left₀ h1m_nn h1m_le 1450).trans bkz26_contraction_1450
  have hrem : (1 - lam) ^ 1450 * (492 / 10000 : ℝ) * ((k : ℝ) - 1) ≤
      (957 / 1000000 : ℝ) * (492 / 10000) * 1023 := by
    have h1 : (1 - lam) ^ 1450 * (492 / 10000 : ℝ) ≤ (957 / 1000000 : ℝ) * (492 / 10000) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    exact mul_le_mul h1 (by linarith only [hk_le]) (by linarith only [hk_ge]) (by norm_num)
  generalize (1 - lam) ^ 1450 * (492 / 10000 : ℝ) * ((k : ℝ) - 1) = R at hrem ⊢
  clear hpow h1m_le h1m_nn hlam_ge
  by_cases hsplit : k ≤ 864
  · have hks : (k : ℝ) ≤ 864 := by exact_mod_cast hsplit
    have hq1 : (1 : ℝ) ≤ ((k - 36 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 36 + 1)
    have htail : (345 / 100 : ℝ) / ((k - 36 + 1 : Nat) : ℝ) ≤ 345 / 100 :=
      div_le_self (by norm_num) hq1
    linarith only [hks, htail, hrem]
  · have hqlo : (830 : ℝ) ≤ ((k - 36 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 830 ≤ k - 36 + 1)
    have htail : (345 / 100 : ℝ) / ((k - 36 + 1 : Nat) : ℝ) ≤ (345 / 100 : ℝ) / 830 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqlo
    linarith only [hk_le, htail, hrem]

end HermiteSVP.FPBkz
