import Submission.FPBkzInsertMath
import Submission.FPBkzTheta3
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Numerical Certificates for Cohn–Elkies Fixed-Point Cholesky BKZ-26 (`dim-768`)

Uses kernel-verified Cohn–Elkies (2003) block bounds (`ceNum26 m / 100000`, `2 ≤ m ≤ 26`),
tight Lovász ratio `α = 1341 / 1000` (`δ = 998 / 1000`), and `T = 1500` Gauss–Seidel tours
to certify `γ = 4,940,000,000` across all `1 ≤ k ≤ p ≤ 768`.
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

/-- Lower bound on `Real.exp x` via degree-7 Taylor partial sum for `0 ≤ x`. -/
private theorem taylor7_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 ≤
      Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 8
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one] at h
  linarith

/-- Upper bound on `Real.exp x` for `0 ≤ x ≤ 1`: `exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/360`. -/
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

/-- `Real.log (1005/1000 * ceNum26 26 / 100000) ≤ 25 * (5807 / 100000)`. -/
theorem log_C26_le :
    Real.log ((1005 / 1000 : ℝ) * ((ceNum26 26 : ℝ) / 100000)) ≤ 25 * (5807 / 100000 : ℝ) := by
  apply log_le_of_le_exp (by norm_num [ceNum26])
  have h1 := taylor7_le_exp (x := 25 * (5807 / 100000 : ℝ)) (by norm_num)
  have h2 : (1005 / 1000 : ℝ) * ((ceNum26 26 : ℝ) / 100000) ≤
      1 + 25 * (5807 / 100000 : ℝ) + (25 * (5807 / 100000 : ℝ)) ^ 2 / 2 +
      (25 * (5807 / 100000 : ℝ)) ^ 3 / 6 + (25 * (5807 / 100000 : ℝ)) ^ 4 / 24 +
      (25 * (5807 / 100000 : ℝ)) ^ 5 / 120 + (25 * (5807 / 100000 : ℝ)) ^ 6 / 720 +
      (25 * (5807 / 100000 : ℝ)) ^ 7 / 5040 := by
    unfold ceNum26; norm_num
  linarith

/-- For every `2 ≤ m < 26`, `Real.log (1005/1000 * ceNum26 m / 100000) ≤ (m - 1) * (5807 / 100000) + 2 * (195 / 100) / m`. -/
theorem log_Cm_tail_le {m : Nat} (hm2 : 2 ≤ m) (hm26 : m < 26) :
    Real.log ((1005 / 1000 : ℝ) * ((ceNum26 m : ℝ) / 100000)) ≤
      ((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ) := by
  apply log_le_of_le_exp (by interval_cases m <;> norm_num [ceNum26])
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h1 := taylor7_le_exp (x := ((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ))
    (by
      have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
      exact add_nonneg (mul_nonneg hm1 (by norm_num)) (div_nonneg (by norm_num) (by linarith)))
  suffices h2 : (1005 / 1000 : ℝ) * ((ceNum26 m : ℝ) / 100000) ≤
      1 + (((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) +
      (((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 2 / 2 +
      (((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 3 / 6 +
      (((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 4 / 24 +
      (((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 5 / 120 +
      (((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 6 / 720 +
      (((m : ℝ) - 1) * (5807 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 7 / 5040 by
    linarith
  interval_cases m <;> norm_num [ceNum26]

/-- Initial LLL slope: `(1/4) * log (1341/1000) ≤ (5807 / 100000) / 2 + 444 / 10000`. -/
theorem log_alpha_lll_le :
    Real.log (1341 / 1000 : ℝ) / 4 ≤ (5807 / 100000 : ℝ) / 2 + 444 / 10000 := by
  have h : Real.log (1341 / 1000 : ℝ) ≤ 4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000) := by
    apply log_le_of_le_exp (by norm_num)
    have h1 := taylor7_le_exp (x := 4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000)) (by norm_num)
    have h2 : (1341 / 1000 : ℝ) ≤
        1 + 4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000) +
        (4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000)) ^ 2 / 2 +
        (4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000)) ^ 3 / 6 +
        (4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000)) ^ 4 / 24 +
        (4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000)) ^ 5 / 120 +
        (4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000)) ^ 6 / 720 +
        (4 * ((5807 / 100000 : ℝ) / 2 + 444 / 10000)) ^ 7 / 5040 := by norm_num
    linarith
  linarith

/-- Contraction bound after 1500 tours at `k ≤ 768`, `β = 26`. -/
theorem bkz26_contraction_1500 :
    ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (768 ^ 2 + 4 * 26 * 25)) ^ 1500 ≤ 1364 / 1000000 := by
  have h1 : ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (768 ^ 2 + 4 * 26 * 25)) ^ 25 ≤ 895870 / 1000000 := by
    norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 60
  have h3 : (895870 / 1000000 : ℝ) ^ 60 ≤ 1364 / 1000000 := by norm_num
  have hpow : (((1 : ℝ) - (4 * 26 * 25 : ℝ) / (768 ^ 2 + 4 * 26 * 25)) ^ 25) ^ 60 =
      ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (768 ^ 2 + 4 * 26 * 25)) ^ 1500 := by
    rw [← pow_mul]
  rw [← hpow]
  exact h2.trans h3

/-- Final exponential bound: `Real.exp (22320 / 1000) ≤ 4954000000`. -/
theorem exp_bkz26_le_gamma : Real.exp (22320 / 1000 : ℝ) ≤ (4954000000 : ℝ) := by
  have hstep : Real.exp (22320 / 30000 : ℝ) ≤ 210456 / 100000 := by
    have h := exp_le_taylor6_unit (x := (22320 / 30000 : ℝ)) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) + 22320 / 30000 + (22320 / 30000) ^ 2 / 2 + (22320 / 30000) ^ 3 / 6 +
        (22320 / 30000) ^ 4 / 24 + (22320 / 30000) ^ 5 / 120 + (22320 / 30000) ^ 6 / 360 ≤
        210456 / 100000 := by norm_num
    linarith
  have hpow : Real.exp (22320 / 1000 : ℝ) = (Real.exp (22320 / 30000 : ℝ)) ^ 30 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 30
  have h2 : (210456 / 100000 : ℝ) ^ 30 ≤ 4954000000 := by norm_num
  exact h1.trans h2

/-- For any `26 ≤ k ≤ 768`, the final BKZ-26 exponent after 1500 tours is at most `22320 / 1000`. -/
theorem bkz26_final_exp_le {k : Nat} (hk26 : 26 ≤ k) (hkMax : k ≤ 768) :
    let lam : ℝ := (4 * 26 * 25 : ℝ) / ((k : ℝ) ^ 2 + 4 * 26 * 25)
    (5807 / 100000 : ℝ) * ((k : ℝ) - 1) / 2 + (195 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) +
      (1 - lam) ^ 1500 * (444 / 10000 : ℝ) * ((k : ℝ) - 1) ≤ 22320 / 1000 := by
  intro lam
  have hk_le : (k : ℝ) ≤ 768 := by exact_mod_cast hkMax
  have hk_ge : (26 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk26
  have hlam_ge : (4 * 26 * 25 : ℝ) / (768 ^ 2 + 4 * 26 * 25) ≤ lam := by
    dsimp only [lam]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have h1m_le : 1 - lam ≤ 1 - (4 * 26 * 25 : ℝ) / (768 ^ 2 + 4 * 26 * 25) := by linarith
  have h1m_nn : 0 ≤ 1 - lam := by
    dsimp only [lam]
    have : (4 * 26 * 25 : ℝ) / ((k : ℝ) ^ 2 + 4 * 26 * 25) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hpow : (1 - lam) ^ 1500 ≤ 1364 / 1000000 :=
    (pow_le_pow_left₀ h1m_nn h1m_le 1500).trans bkz26_contraction_1500
  have hrem : (1 - lam) ^ 1500 * (444 / 10000 : ℝ) * ((k : ℝ) - 1) ≤
      (1364 / 1000000 : ℝ) * (444 / 10000) * 767 := by
    have h1 : (1 - lam) ^ 1500 * (444 / 10000 : ℝ) ≤ (1364 / 1000000 : ℝ) * (444 / 10000) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    exact mul_le_mul h1 (by linarith only [hk_le]) (by linarith only [hk_ge]) (by norm_num)
  generalize (1 - lam) ^ 1500 * (444 / 10000 : ℝ) * ((k : ℝ) - 1) = R at hrem ⊢
  clear hpow h1m_le h1m_nn hlam_ge
  by_cases hsplit : k ≤ 620
  · have hks : (k : ℝ) ≤ 620 := by exact_mod_cast hsplit
    have hq1 : (1 : ℝ) ≤ ((k - 26 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 26 + 1)
    have htail : (195 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) ≤ 195 / 100 :=
      div_le_self (by norm_num) hq1
    linarith only [hks, htail, hrem]
  · have hqlo : (596 : ℝ) ≤ ((k - 26 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 596 ≤ k - 26 + 1)
    have htail : (195 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) ≤ (195 / 100 : ℝ) / 596 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqlo
    linarith only [hk_le, htail, hrem]

end HermiteSVP.FPBkz
