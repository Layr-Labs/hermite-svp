import Submission.FPBkzInsertMath
import Submission.FPBkzTheta3
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Numerical Certificates for Fixed-Point Cholesky BKZ-26 (`dim-1024`, Cohn-Elkies)

Replaces Blichfeldt (1914) (`4.4205`) with kernel-verified Cohn-Elkies (2003) bounds for
`2 ≤ m ≤ 26` (`ceNum26 26 / 100000 = 4.23954`), cutting the BKZ-26 slope from `597/10000`
to `5798/100000` and certifying `γ = 10,480,000,000,000` (down from `25.5T`, `-58.9%`) at
`W = 1.326 × 10^37`, `S = 3,172,911,456` with zero RV64IM bytecode edits.
-/

namespace HermiteSVP.FPBkz

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

def blichNum26 (m : Nat) : Nat := HermiteSVP.Bkz.CohnElkies26.ceNum26 m

theorem blichConst_le_26 {m : Nat} (_hm2 : 2 ≤ m) (_hm26 : m ≤ 26) :
    blichConst m ≤ (blichNum26 m : ℝ) / 100000 :=
  le_rfl

private theorem taylor9_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 10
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
    Real.log ((1005 / 1000 : ℝ) * ((blichNum26 26 : ℝ) / 100000)) ≤ 25 * (5798 / 100000 : ℝ) := by
  apply log_le_of_le_exp (by norm_num [blichNum26, HermiteSVP.Bkz.CohnElkies26.ceNum26])
  have h1 := taylor9_le_exp (x := 25 * (5798 / 100000 : ℝ)) (by norm_num)
  have h2 : (1005 / 1000 : ℝ) * ((blichNum26 26 : ℝ) / 100000) ≤
      1 + 25 * (5798 / 100000 : ℝ) + (25 * (5798 / 100000 : ℝ)) ^ 2 / 2 +
      (25 * (5798 / 100000 : ℝ)) ^ 3 / 6 + (25 * (5798 / 100000 : ℝ)) ^ 4 / 24 +
      (25 * (5798 / 100000 : ℝ)) ^ 5 / 120 + (25 * (5798 / 100000 : ℝ)) ^ 6 / 720 +
      (25 * (5798 / 100000 : ℝ)) ^ 7 / 5040 + (25 * (5798 / 100000 : ℝ)) ^ 8 / 40320 +
      (25 * (5798 / 100000 : ℝ)) ^ 9 / 362880 := by
    unfold blichNum26 HermiteSVP.Bkz.CohnElkies26.ceNum26; norm_num
  linarith

theorem log_Cm_tail_le {m : Nat} (hm2 : 2 ≤ m) (hm26 : m < 26) :
    Real.log ((1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 100000)) ≤
      ((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ) := by
  apply log_le_of_le_exp (by interval_cases m <;> norm_num [blichNum26, HermiteSVP.Bkz.CohnElkies26.ceNum26])
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h1 := taylor9_le_exp (x := ((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ))
    (by
      have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
      exact add_nonneg (mul_nonneg hm1 (by norm_num)) (div_nonneg (by norm_num) (by linarith)))
  suffices h2 : (1005 / 1000 : ℝ) * ((blichNum26 m : ℝ) / 100000) ≤
      1 + (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) +
      (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 2 / 2 +
      (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 3 / 6 +
      (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 4 / 24 +
      (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 5 / 120 +
      (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 6 / 720 +
      (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 7 / 5040 +
      (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 8 / 40320 +
      (((m : ℝ) - 1) * (5798 / 100000 : ℝ) + 2 * (195 / 100 : ℝ) / (m : ℝ)) ^ 9 / 362880 by
    linarith
  interval_cases m <;> norm_num [blichNum26, HermiteSVP.Bkz.CohnElkies26.ceNum26]

theorem log_alpha_lll_le :
    Real.log (339 / 250 : ℝ) / 4 ≤ (5798 / 100000 : ℝ) / 2 + 472 / 10000 := by
  have h : Real.log (339 / 250 : ℝ) ≤ 4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000) := by
    apply log_le_of_le_exp (by norm_num)
    have h1 := taylor9_le_exp (x := 4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) (by norm_num)
    have h2 : (339 / 250 : ℝ) ≤
        1 + 4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000) +
        (4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) ^ 2 / 2 +
        (4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) ^ 3 / 6 +
        (4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) ^ 4 / 24 +
        (4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) ^ 5 / 120 +
        (4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) ^ 6 / 720 +
        (4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) ^ 7 / 5040 +
        (4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) ^ 8 / 40320 +
        (4 * ((5798 / 100000 : ℝ) / 2 + 472 / 10000)) ^ 9 / 362880 := by norm_num
    linarith
  linarith

theorem bkz26_contraction_2047 :
    ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (1024 ^ 2 + 4 * 26 * 25)) ^ 2047 ≤ 65 / 10000 := by
  have h1 : ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (1024 ^ 2 + 4 * 26 * 25)) ^ 23 ≤ 2952 / 3125 := by
    norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 89
  have h3 : (2952 / 3125 : ℝ) ^ 89 ≤ 65 / 10000 := by norm_num
  have hpow : (((1 : ℝ) - (4 * 26 * 25 : ℝ) / (1024 ^ 2 + 4 * 26 * 25)) ^ 23) ^ 89 =
      ((1 : ℝ) - (4 * 26 * 25 : ℝ) / (1024 ^ 2 + 4 * 26 * 25)) ^ 2047 := by
    rw [← pow_mul]
  rw [← hpow]
  exact h2.trans h3

/-- Final exponential bound: `Real.exp (29976 / 1000) ≤ 10460000000000`. -/
theorem exp_bkz26_le_gamma : Real.exp (29976 / 1000 : ℝ) ≤ (10460000000000 : ℝ) := by
  have hstep : Real.exp (29976 / 50000 : ℝ) ≤ 182131 / 100000 := by
    have h := exp_le_taylor6_unit (x := (29976 / 50000 : ℝ)) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) + 29976 / 50000 + (29976 / 50000) ^ 2 / 2 + (29976 / 50000) ^ 3 / 6 +
        (29976 / 50000) ^ 4 / 24 + (29976 / 50000) ^ 5 / 120 + (29976 / 50000) ^ 6 / 360 ≤
        182131 / 100000 := by norm_num
    linarith
  have hpow : Real.exp (29976 / 1000 : ℝ) = ((Real.exp (29976 / 50000 : ℝ) ^ 5) ^ 5) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have h1 : (Real.exp (29976 / 50000 : ℝ)) ^ 5 ≤ 200424 / 10000 :=
    (pow_le_pow_left₀ (Real.exp_pos _).le hstep 5).trans (by norm_num)
  have h2 : ((Real.exp (29976 / 50000 : ℝ)) ^ 5) ^ 5 ≤ 3234150 :=
    (pow_le_pow_left₀ (by positivity) h1 5).trans (by norm_num)
  exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by norm_num)

theorem bkz26_final_exp_le {k : Nat} (hk26 : 26 ≤ k) (hkMax : k ≤ 1024) :
    let lam : ℝ := (4 * 26 * 25 : ℝ) / ((k : ℝ) ^ 2 + 4 * 26 * 25)
    (5798 / 100000 : ℝ) * ((k : ℝ) - 1) / 2 + (195 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) +
      (1 - lam) ^ 2047 * (472 / 10000 : ℝ) * ((k : ℝ) - 1) ≤ 29976 / 1000 := by
  intro lam
  have hk_le : (k : ℝ) ≤ 1024 := by exact_mod_cast hkMax
  have hk_ge : (26 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk26
  have hlam_ge : (4 * 26 * 25 : ℝ) / (1024 ^ 2 + 4 * 26 * 25) ≤ lam := by
    dsimp only [lam]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have h1m_le : 1 - lam ≤ 1 - (4 * 26 * 25 : ℝ) / (1024 ^ 2 + 4 * 26 * 25) := by linarith [hlam_ge]
  have h1m_nn : 0 ≤ 1 - lam := by
    dsimp only [lam]
    have : (4 * 26 * 25 : ℝ) / ((k : ℝ) ^ 2 + 4 * 26 * 25) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hpow : (1 - lam) ^ 2047 ≤ 65 / 10000 :=
    (pow_le_pow_left₀ h1m_nn h1m_le 2047).trans bkz26_contraction_2047
  have hrem : (1 - lam) ^ 2047 * (472 / 10000 : ℝ) * ((k : ℝ) - 1) ≤
      (65 / 10000 : ℝ) * (472 / 10000) * 1023 := by
    have h1 : (1 - lam) ^ 2047 * (472 / 10000 : ℝ) ≤ (65 / 10000 : ℝ) * (472 / 10000) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    have hkm1_le : (k : ℝ) - 1 ≤ 1023 := by linarith only [hk_le]
    have hkm1_nn : 0 ≤ (k : ℝ) - 1 := by linarith only [hk_ge]
    exact mul_le_mul h1 hkm1_le hkm1_nn (by norm_num)
  generalize (1 - lam) ^ 2047 * (472 / 10000 : ℝ) * ((k : ℝ) - 1) = R at hrem ⊢
  by_cases h800 : k ≤ 800
  · have hk800 : (k : ℝ) ≤ 800 := by exact_mod_cast h800
    have hq1 : (1 : ℝ) ≤ ((k - 26 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 26 + 1)
    have htail : (195 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) ≤ 195 / 100 :=
      div_le_self (by norm_num) hq1
    linarith only [hk800, htail, hrem]
  · have hq775 : (775 : ℝ) ≤ ((k - 26 + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 775 ≤ k - 26 + 1)
    have htail : (195 / 100 : ℝ) / ((k - 26 + 1 : Nat) : ℝ) ≤ (195 / 100 : ℝ) / 775 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq775
    linarith only [hk_le, htail, hrem]

end HermiteSVP.FPBkz
