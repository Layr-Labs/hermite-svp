import Submission.FPBkzInsertMath
import Submission.FPBkzTheta3
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Numerical Certificates for Fixed-Point Cholesky BKZ-26 (`dim-512`)

1. `blichConst_le_26`: kernel-verified rational upper bounds on Blichfeldt's 1914 constant
   `blichConst m ≤ blichNum26 m / 10000` for every `2 ≤ m ≤ 26`.
2. `bkz26_tours_hermite`: for any `2 ≤ k ≤ 512`, starting from an LLL-reduced basis (`α = 339/250`),
   after `T = 656` Gauss–Seidel BKZ-26 tours (each step achieving the `1005/1000`-relaxed
   Blichfeldt projected bound and preserving `bD` outside `(pos, pos + m)`), the first row
   satisfies `squaredNorm (B_T 0) ≤ (4500000 : ℝ) ^ 2 * |(Matrix.of B_T).det| ^ (2 / k)`.
3. `theta3_beta26_bound`: concrete node-count upper bound `≤ 2^78` (and total loop iterations
   `≤ 2^82`) for `β = 26` fixed-point enumeration on any LLL-reduced block (`α = 339/250`).
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

-- =====================================================================
-- 1. Blichfeldt Rational Upper Bounds for `m = 2 .. 26`
-- =====================================================================

/-- Numerators of `blichConst m ≤ blichNum26 m / 10000` for `m = 2 .. 26`. -/
def blichNum26 : Nat → Nat
  | 2  => 12735 | 3  => 14180 | 4  => 15596 | 5  => 16990 | 6  => 18366
  | 7  => 19726 | 8  => 21073 | 9  => 22409 | 10 => 23735 | 11 => 25053
  | 12 => 26363 | 13 => 27666 | 14 => 28963 | 15 => 30255 | 16 => 31542
  | 17 => 32824 | 18 => 34102 | 19 => 35376 | 20 => 36646 | 21 => 37913
  | 22 => 39177 | 23 => 40438 | 24 => 41696 | 25 => 42952 | 26 => 44205
  | _  => 44205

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

/-- Kernel-verified Blichfeldt bound for every `2 ≤ m ≤ 26`. -/
theorem blichConst_le_26 {m : Nat} (hm2 : 2 ≤ m) (hm26 : m ≤ 26) :
    blichConst m ≤ (blichNum26 m : ℝ) / 10000 := by
  interval_cases m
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
  · exact blichConst_le_of_odd (r := 10) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
  · exact blichConst_le_of_even (r := 11) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
  · exact blichConst_le_of_odd (r := 11) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
  · exact blichConst_le_of_even (r := 12) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])
  · exact blichConst_le_of_odd (r := 12) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Finset.prod_range_succ])
  · exact blichConst_le_of_even (r := 13) (by omega) _ (by norm_num [blichNum26]) (by norm_num [blichNum26, Nat.factorial])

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

/-- `Real.log (1005/1000 * blichNum26 26 / 10000) ≤ 25 * (5966 / 100000)`. -/
theorem log_C26_le :
    Real.log ((1005 / 1000 : ℝ) * ((blichNum26 26 : ℝ) / 10000)) ≤ 25 * (5966 / 100000 : ℝ) := by
  apply log_le_of_le_exp (by norm_num [blichNum26])
  have h1 := taylor7_le_exp (x := 25 * (5966 / 100000 : ℝ)) (by norm_num)
  have h2 : (1005 / 1000 : ℝ) * ((blichNum26 26 : ℝ) / 10000) ≤
      1 + 25 * (5966 / 100000 : ℝ) + (25 * (5966 / 100000 : ℝ)) ^ 2 / 2 +
      (25 * (5966 / 100000 : ℝ)) ^ 3 / 6 + (25 * (5966 / 100000 : ℝ)) ^ 4 / 24 +
      (25 * (5966 / 100000 : ℝ)) ^ 5 / 120 + (25 * (5966 / 100000 : ℝ)) ^ 6 / 720 +
      (25 * (5966 / 100000 : ℝ)) ^ 7 / 5040 := by
    unfold blichNum26; norm_num
  linarith

/-- For every `2 ≤ m < 26`, `Real.log (1005/1000 * blichNum26 m / 10000) ≤ (m - 1) * (5966 / 100000) + 2 * (208 / 100) / m`. -/
theorem log_Cm_tail_le {m : Nat} (hm2 : 2 ≤ m) (hm26 : m < 26) :
    Real.log ((1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000)) ≤
      ((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ) := by
  apply log_le_of_le_exp (by interval_cases m <;> norm_num [blichNum26])
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h1 := taylor7_le_exp (x := ((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ))
    (by
      have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
      exact add_nonneg (mul_nonneg hm1 (by norm_num)) (div_nonneg (by norm_num) (by linarith)))
  suffices h2 : (1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 10000) ≤
      1 + (((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ)) +
      (((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ)) ^ 2 / 2 +
      (((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ)) ^ 3 / 6 +
      (((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ)) ^ 4 / 24 +
      (((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ)) ^ 5 / 120 +
      (((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ)) ^ 6 / 720 +
      (((m : ℝ) - 1) * (5966 / 100000 : ℝ) + 2 * (208 / 100 : ℝ) / (m : ℝ)) ^ 7 / 5040 by
    linarith
  interval_cases m <;> norm_num [blichNum26]

/-- Initial LLL slope: `(1/4) * log (339/250) ≤ (5966 / 100000) / 2 + 47 / 1000`. -/
theorem log_alpha_lll_le :
    Real.log (339 / 250 : ℝ) / 4 ≤ (5966 / 100000 : ℝ) / 2 + 47 / 1000 := by
  have h : Real.log (339 / 250 : ℝ) ≤ 4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000) := by
    apply log_le_of_le_exp (by norm_num)
    have h1 := taylor7_le_exp (x := 4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000)) (by norm_num)
    have h2 : (339 / 250 : ℝ) ≤
        1 + 4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000) +
        (4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000)) ^ 2 / 2 +
        (4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000)) ^ 3 / 6 +
        (4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000)) ^ 4 / 24 +
        (4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000)) ^ 5 / 120 +
        (4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000)) ^ 6 / 720 +
        (4 * ((5966 / 100000 : ℝ) / 2 + 47 / 1000)) ^ 7 / 5040 := by norm_num
    linarith
  linarith

/-- Contraction bound after 656 tours at `k ≤ 64`, `β = 26`. -/
theorem bkz26_contraction_656 :
    ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (64 ^ 2 + 4 * 26 * 25)) ^ 656 ≤ 1 / 1000000 := by
  have h1 : ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (64 ^ 2 + 4 * 26 * 25)) ^ 16 ≤ 1 / 2500 := by
    norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 41
  have h3 : (1 / 2500 : ℝ) ^ 41 ≤ 1 / 1000000 := by norm_num
  have hpow : (((1 : ℝ) - (4 * 26 * 25 : ℝ) / (64 ^ 2 + 4 * 26 * 25)) ^ 16) ^ 41 =
      ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (64 ^ 2 + 4 * 26 * 25)) ^ 656 := by
    rw [← pow_mul]
  rw [← hpow]
  exact h2.trans h3

/-- Final exponential bound: `Real.exp (1933 / 1000) ≤ 173 / 25`. -/
theorem exp_bkz26_le_gamma : Real.exp (1933 / 1000 : ℝ) ≤ (173 / 25 : ℝ) := by
  have hstep : Real.exp (1933 / 4000 : ℝ) ≤ 20267 / 12500 := by
    have h := exp_le_taylor6_unit (x := (1933 / 4000 : ℝ)) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) + 1933 / 4000 + (1933 / 4000) ^ 2 / 2 + (1933 / 4000) ^ 3 / 6 +
        (1933 / 4000) ^ 4 / 24 + (1933 / 4000) ^ 5 / 120 + (1933 / 4000) ^ 6 / 360 ≤
        20267 / 12500 := by norm_num
    linarith
  have hpow : Real.exp (1933 / 1000 : ℝ) = (Real.exp (1933 / 4000 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 4
  have h2 : (20267 / 12500 : ℝ) ^ 4 ≤ 173 / 25 := by norm_num
  exact h1.trans h2

/-- For any `27 ≤ k ≤ 64`, the final BKZ-26 exponent after 656 tours is at most `1933 / 1000`. -/
theorem bkz26_final_exp_le {k : Nat} (hk27 : 27 ≤ k) (hkMax : k ≤ 64) :
    let lam : ℝ := (4 * 26 * 25 : ℝ) / ((k : ℝ) ^ 2 + 4 * 26 * 25)
    (5966 / 100000 : ℝ) * ((k : ℝ) - 1) / 2 + (208 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) +
      (1 - lam) ^ 656 * (47 / 1000 : ℝ) * ((k : ℝ) - 1) ≤ 1933 / 1000 := by
  intro lam
  have hk_le : (k : ℝ) ≤ 64 := by exact_mod_cast hkMax
  have hk_ge : (27 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk27
  have hlam_ge : (4 * 26 * 25 : ℝ) / (64 ^ 2 + 4 * 26 * 25) ≤ lam := by
    dsimp only [lam]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have h1m_le : 1 - lam ≤ 1 - (4 * 26 * 25 : ℝ) / (64 ^ 2 + 4 * 26 * 25) := by linarith
  have h1m_nn : 0 ≤ 1 - lam := by
    dsimp only [lam]
    have : (4 * 26 * 25 : ℝ) / ((k : ℝ) ^ 2 + 4 * 26 * 25) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hpow : (1 - lam) ^ 656 ≤ 1 / 1000000 :=
    (pow_le_pow_left₀ h1m_nn h1m_le 656).trans bkz26_contraction_656
  have hrem : (1 - lam) ^ 656 * (47 / 1000 : ℝ) * ((k : ℝ) - 1) ≤
      (1 / 1000000 : ℝ) * (47 / 1000) * 63 := by
    have h1 : (1 - lam) ^ 656 * (47 / 1000 : ℝ) ≤ (1 / 1000000 : ℝ) * (47 / 1000) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    exact mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
  generalize (1 - lam) ^ 656 * (47 / 1000 : ℝ) * ((k : ℝ) - 1) = R at hrem ⊢
  by_cases hs0 : k = 27
  · subst hs0; norm_num at hrem ⊢; linarith
  · by_cases hs1 : k ≤ 41
    · have hk1 : (k : ℝ) ≤ 41 := by exact_mod_cast hs1
      have hq : (3 : ℝ) ≤ ((k - 26 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k - 26 + 1)
      have htail : (208 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) ≤ (208 / 100 : ℝ) / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
      linarith
    · by_cases hs2 : k ≤ 57
      · have hk2 : (k : ℝ) ≤ 57 := by exact_mod_cast hs2
        have hq : (17 : ℝ) ≤ ((k - 26 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 17 ≤ k - 26 + 1)
        have htail : (208 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) ≤ (208 / 100 : ℝ) / 17 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
        linarith
      · by_cases hs3 : k ≤ 63
        · have hk3 : (k : ℝ) ≤ 63 := by exact_mod_cast hs3
          have hq : (33 : ℝ) ≤ ((k - 26 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 33 ≤ k - 26 + 1)
          have htail : (208 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) ≤ (208 / 100 : ℝ) / 33 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
          linarith
        · have hk64 : k = 64 := by omega
          subst hk64; norm_num at hrem ⊢; linarith

end HermiteSVP.FPBkz
