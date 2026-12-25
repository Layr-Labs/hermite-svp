import Submission.FPBkzInsertMath
import Submission.FPBkzTheta3
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Numerical Certificates for Fixed-Point Cholesky BKZ-36 (`dim-896`)
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

def blichNum26 : Nat → Nat
  | 2  => 12734 | 3  => 14179 | 4  => 15595 | 5  => 16989 | 6  => 18365
  | 7  => 19725 | 8  => 21072 | 9  => 22408 | 10 => 23734 | 11 => 25052
  | 12 => 26362 | 13 => 27665 | 14 => 28962 | 15 => 30254 | 16 => 31541
  | 17 => 32823 | 18 => 34101 | 19 => 35375 | 20 => 36645 | 21 => 37912
  | 22 => 39176 | 23 => 40437 | 24 => 41695 | 25 => 42951 | 26 => 44205
  | 27 => 45455 | 28 => 46704 | 29 => 47951 | 30 => 49197 | 31 => 50440
  | 32 => 51681 | 33 => 52921 | 34 => 54160 | 35 => 55397 | 36 => 56632
  | _  => 56632

private theorem gamma_half_eq (r : Nat) :
    Real.Gamma ((r : ℝ) + 1 / 2) =
      (∏ i ∈ Finset.range r, ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
  induction r with
  | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ,
        show (r : ℝ) + 1 + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity), ih]
    ring

private theorem blichConst_le_of_even {r : Nat} (hr : 1 ≤ r) (C : ℝ) (hC : 0 ≤ C)
    (hineq : ((r + 1).factorial : ℝ) ≤ (3.14159 * C / 2) ^ r) :
    blichConst (2 * r) ≤ C := by
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hG : Real.Gamma (((2 * r : Nat) : ℝ) / 2 + 2) = ((r + 1).factorial : ℝ) := by
    rw [show ((2 * r : Nat) : ℝ) / 2 + 2 = ((r + 1 : Nat) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (r + 1)
  have hexp : (2 : ℝ) / ((2 * r : Nat) : ℝ) = 1 / (r : ℝ) := by
    push_cast; field_simp [hr_pos.ne']
  unfold blichConst
  rw [hG, hexp]
  have hbase : ((r + 1).factorial : ℝ) ≤ (Real.pi * C / 2) ^ r :=
    hineq.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) r)
  have hrpow : (((r + 1).factorial : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤ Real.pi * C / 2 := by
    have h1 := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (r : ℝ) * (1 / (r : ℝ)) = 1 by field_simp [hr_pos.ne'], Real.rpow_one] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  have heq : 2 / Real.pi * (Real.pi * C / 2) = C := by field_simp [hpi_pos.ne']
  linarith

private theorem blichConst_le_of_odd {r : Nat} (C : ℝ) (hC : 0 ≤ C)
    (hineq : (∏ i ∈ Finset.range (r + 2), ((i : ℝ) + 1 / 2)) ^ 2 * 3.14160 ≤
      (3.14159 * C / 2) ^ (2 * r + 1)) :
    blichConst (2 * r + 1) ≤ C := by
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3.14160 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hm_pos : (0 : ℝ) < ((2 * r + 1 : Nat) : ℝ) := by positivity
  have hG : Real.Gamma (((2 * r + 1 : Nat) : ℝ) / 2 + 2) =
      (∏ i ∈ Finset.range (r + 2), ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
    rw [show ((2 * r + 1 : Nat) : ℝ) / 2 + 2 = ((r + 2 : Nat) : ℝ) + 1 / 2 by push_cast; ring]
    exact gamma_half_eq (r + 2)
  have hG_nn : 0 ≤ Real.Gamma (((2 * r + 1 : Nat) : ℝ) / 2 + 2) := by
    rw [hG]; positivity
  have hG_sq : (Real.Gamma (((2 * r + 1 : Nat) : ℝ) / 2 + 2)) ^ 2 ≤
      (Real.pi * C / 2) ^ (2 * r + 1) := by
    rw [hG, mul_pow, Real.sq_sqrt hpi_pos.le]
    have h1 : (∏ i ∈ Finset.range (r + 2), ((i : ℝ) + 1 / 2)) ^ 2 * Real.pi ≤
        (∏ i ∈ Finset.range (r + 2), ((i : ℝ) + 1 / 2)) ^ 2 * 3.14160 :=
      mul_le_mul_of_nonneg_left hpi_hi.le (sq_nonneg _)
    have h2 : (3.14159 * C / 2) ^ (2 * r + 1) ≤ (Real.pi * C / 2) ^ (2 * r + 1) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    linarith
  unfold blichConst
  have hrpow : (Real.Gamma (((2 * r + 1 : Nat) : ℝ) / 2 + 2)) ^ ((2 : ℝ) / ((2 * r + 1 : Nat) : ℝ)) ≤
      Real.pi * C / 2 := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) hG_sq (by positivity : (0 : ℝ) ≤ 1 / ((2 * r + 1 : Nat) : ℝ))
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hG_nn,
        show (2 : Nat) * (1 / ((2 * r + 1 : Nat) : ℝ)) = (2 : ℝ) / ((2 * r + 1 : Nat) : ℝ) by push_cast; ring] at h1
    rw [← Real.rpow_natCast _ (2 * r + 1), ← Real.rpow_mul (by positivity),
        show ((2 * r + 1 : Nat) : ℝ) * (1 / ((2 * r + 1 : Nat) : ℝ)) = 1 by field_simp [hm_pos.ne'],
        Real.rpow_one] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  have heq : 2 / Real.pi * (Real.pi * C / 2) = C := by field_simp [hpi_pos.ne']
  linarith


/-- Kernel-verified Blichfeldt bound for every `2 ≤ m ≤ 36`. -/
theorem blichConst_le_26 {m : Nat} (hm2 : 2 ≤ m) (hm36 : m ≤ 36) :
    blichConst m ≤ (blichNum26 m : ℝ) / 10000 := by
  by_cases h20 : m ≤ 20
  · interval_cases m
    · exact blichConst_le_of_even (r := 1) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 1) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 2) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 2) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 3) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 3) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 4) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 4) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 5) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 5) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 6) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 6) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 7) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 7) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 8) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 8) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 9) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 9) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 10) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
  · interval_cases m
    · exact blichConst_le_of_odd (r := 10) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 11) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 11) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 12) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 12) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 13) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 13) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 14) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 14) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 15) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 15) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 16) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 16) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 17) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
    · exact blichConst_le_of_odd (r := 17) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
    · exact blichConst_le_of_even (r := 18) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])

-- =====================================================================
-- 2. Exponential & Log Helpers and Multi-Tour BKZ-26 Hermite Bound
-- =====================================================================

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


/-- `Real.log (1005/1000 * blichNum26 36 / 10000) ≤ 35 * (497 / 10000)`. -/
theorem log_C26_le :
    Real.log ((1005 / 1000 : ℝ) * ((blichNum26 36 : ℝ) / 10000)) ≤ 35 * (497 / 10000 : ℝ) := by
  apply log_le_of_le_exp (by norm_num [blichNum26])
  have h1 := taylor7_le_exp (x := 35 * (497 / 10000 : ℝ)) (by norm_num)
  have h2 : (1005 / 1000 : ℝ) * ((blichNum26 36 : ℝ) / 10000) ≤
      1 + 35 * (497 / 10000 : ℝ) + (35 * (497 / 10000 : ℝ)) ^ 2 / 2 +
      (35 * (497 / 10000 : ℝ)) ^ 3 / 6 + (35 * (497 / 10000 : ℝ)) ^ 4 / 24 +
      (35 * (497 / 10000 : ℝ)) ^ 5 / 120 + (35 * (497 / 10000 : ℝ)) ^ 6 / 720 +
      (35 * (497 / 10000 : ℝ)) ^ 7 / 5040 := by
    unfold blichNum26; norm_num
  linarith

/-- For every `2 ≤ m < 36`, `Real.log (1005/1000 * blichNum26 m / 10000) ≤ (m - 1) * (497 / 10000) + 2 * (363 / 100) / m`. -/
theorem log_Cm_tail_le {m : Nat} (hm2 : 2 ≤ m) (hm36 : m < 36) :
    Real.log ((1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000)) ≤
      ((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ) := by
  have hpos : (0 : ℝ) < (1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000) := by
    by_cases h20 : m ≤ 20
    · interval_cases m <;> norm_num [blichNum26]
    · interval_cases m <;> norm_num [blichNum26]
  apply log_le_of_le_exp hpos
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h1 := taylor7_le_exp (x := ((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ))
    (by
      have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
      exact add_nonneg (mul_nonneg hm1 (by norm_num)) (div_nonneg (by norm_num) (by linarith)))
  suffices h2 : (1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000) ≤
      1 + (((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ)) +
      (((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ)) ^ 2 / 2 +
      (((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ)) ^ 3 / 6 +
      (((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ)) ^ 4 / 24 +
      (((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ)) ^ 5 / 120 +
      (((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ)) ^ 6 / 720 +
      (((m : ℝ) - 1) * (497 / 10000 : ℝ) + 2 * (363 / 100 : ℝ) / (m : ℝ)) ^ 7 / 5040 by
    linarith
  by_cases h20 : m ≤ 20
  · interval_cases m <;> norm_num [blichNum26]
  · interval_cases m <;> norm_num [blichNum26]

/-- Initial LLL slope: `(1/4) * log (339/250) ≤ (497 / 10000) / 2 + 53 / 1000`. -/
theorem log_alpha_lll_le :
    Real.log (339 / 250 : ℝ) / 4 ≤ (497 / 10000 : ℝ) / 2 + 53 / 1000 := by
  have h : Real.log (339 / 250 : ℝ) ≤ 4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000) := by
    apply log_le_of_le_exp (by norm_num)
    have h1 := taylor7_le_exp (x := 4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000)) (by norm_num)
    have h2 : (339 / 250 : ℝ) ≤
        1 + 4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000) +
        (4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000)) ^ 2 / 2 +
        (4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000)) ^ 3 / 6 +
        (4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000)) ^ 4 / 24 +
        (4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000)) ^ 5 / 120 +
        (4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000)) ^ 6 / 720 +
        (4 * ((497 / 10000 : ℝ) / 2 + 53 / 1000)) ^ 7 / 5040 := by norm_num
    linarith
  linarith

/-- Contraction bound after 1150 tours at `k ≤ 896`, `β = 36`. -/
theorem bkz26_contraction_1150 :
    ((1 : ℝ) - (4 * 36 * 35 : ℝ) / (896 ^ 2 + 4 * 36 * 35)) ^ 1150 ≤ 749 / 1000000 := by
  have h1 : ((1 : ℝ) - (4 * 36 * 35 : ℝ) / (896 ^ 2 + 4 * 36 * 35)) ^ 25 ≤ 855169 / 1000000 := by
    norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 46
  have h3 : (855169 / 1000000 : ℝ) ^ 46 ≤ 749 / 1000000 := by norm_num
  have hpow : (((1 : ℝ) - (4 * 36 * 35 : ℝ) / (896 ^ 2 + 4 * 36 * 35)) ^ 25) ^ 46 =
      ((1 : ℝ) - (4 * 36 * 35 : ℝ) / (896 ^ 2 + 4 * 36 * 35)) ^ 1150 := by
    rw [← pow_mul]
  rw [← hpow]
  exact h2.trans h3

/-- Final exponential bound: `Real.exp (2229 / 100) ≤ 4820000000`. -/
theorem exp_bkz26_le_gamma : Real.exp (2229 / 100 : ℝ) ≤ (4820000000 : ℝ) := by
  have hstep : Real.exp (2229 / 3200 : ℝ) ≤ 200699 / 100000 := by
    have h := exp_le_taylor6_unit (x := (2229 / 3200 : ℝ)) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) + 2229 / 3200 + (2229 / 3200) ^ 2 / 2 + (2229 / 3200) ^ 3 / 6 +
        (2229 / 3200) ^ 4 / 24 + (2229 / 3200) ^ 5 / 120 + (2229 / 3200) ^ 6 / 360 ≤
        200699 / 100000 := by norm_num
    linarith
  have hpow : Real.exp (2229 / 100 : ℝ) = (Real.exp (2229 / 3200 : ℝ)) ^ 32 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 32
  have h2 : (200699 / 100000 : ℝ) ^ 32 ≤ 4820000000 := by norm_num
  exact h1.trans h2

/-- For any `36 ≤ k ≤ 896`, the final BKZ-36 exponent after 1150 tours is at most `2229 / 100`. -/
theorem bkz26_final_exp_le {k : Nat} (hk36 : 36 ≤ k) (hkMax : k ≤ 896) :
    let lam : ℝ := (4 * 36 * 35 : ℝ) / ((k : ℝ) ^ 2 + 4 * 36 * 35)
    (497 / 10000 : ℝ) * ((k : ℝ) - 1) / 2 + (363 / 100 : ℝ) / ((k - 36 + 1 : Nat) : ℝ) +
      (1 - lam) ^ 1150 * (53 / 1000 : ℝ) * ((k : ℝ) - 1) ≤ 2229 / 100 := by
  intro lam
  have hk_le : (k : ℝ) ≤ 896 := by exact_mod_cast hkMax
  have hk_ge : (36 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk36
  have hlam_ge : (4 * 36 * 35 : ℝ) / (896 ^ 2 + 4 * 36 * 35) ≤ lam := by
    dsimp only [lam]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have h1m_le : 1 - lam ≤ 1 - (4 * 36 * 35 : ℝ) / (896 ^ 2 + 4 * 36 * 35) := by linarith
  have h1m_nn : 0 ≤ 1 - lam := by
    dsimp only [lam]
    have : (4 * 36 * 35 : ℝ) / ((k : ℝ) ^ 2 + 4 * 36 * 35) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hpow : (1 - lam) ^ 1150 ≤ 749 / 1000000 :=
    (pow_le_pow_left₀ h1m_nn h1m_le 1150).trans bkz26_contraction_1150
  have hrem : (1 - lam) ^ 1150 * (53 / 1000 : ℝ) * ((k : ℝ) - 1) ≤
      (749 / 1000000 : ℝ) * (53 / 1000) * 895 := by
    have h1 : (1 - lam) ^ 1150 * (53 / 1000 : ℝ) ≤ (749 / 1000000 : ℝ) * (53 / 1000) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    exact mul_le_mul h1 (by linarith only [hk_le]) (by linarith only [hk_ge]) (by norm_num)
  generalize (1 - lam) ^ 1150 * (53 / 1000 : ℝ) * ((k : ℝ) - 1) = R at hrem ⊢
  clear hpow h1m_le h1m_nn hlam_ge
  by_cases hsplit : k ≤ 736
  · have hks : (k : ℝ) ≤ 736 := by exact_mod_cast hsplit
    have hq1 : (1 : ℝ) ≤ ((k - 36 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 36 + 1)
    have htail : (363 / 100 : ℝ) / ((k - 36 + 1 : Nat) : ℝ) ≤ 363 / 100 :=
      div_le_self (by norm_num) hq1
    linarith only [hks, htail, hrem]
  · have hqlo : (702 : ℝ) ≤ ((k - 36 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 702 ≤ k - 36 + 1)
    have htail : (363 / 100 : ℝ) / ((k - 36 + 1 : Nat) : ℝ) ≤ (363 / 100 : ℝ) / 702 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqlo
    linarith only [hk_le, htail, hrem]

end HermiteSVP.FPBkz
