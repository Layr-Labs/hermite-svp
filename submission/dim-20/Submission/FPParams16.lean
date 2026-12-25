import Submission.FPLLLMain

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open HermiteSVP.FP

private theorem nat_pow2_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem int_pow2_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b := by
  have := nat_pow2_lt h; exact_mod_cast this

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h


private theorem int_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : (x : ℚ) < (2 : ℚ) ^ e) : x < (2 : Int) ^ e := by
  have : (x : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by rwa [Int.cast_pow, Int.cast_ofNat]
  exact Int.cast_lt.mp this

private theorem int_abs_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ e) : |x| < (2 : Int) ^ e := by
  have : ((|x| : Int) : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
  exact Int.cast_lt.mp this

private theorem mul_self_lt_of_abs_lt {u b : Int} (h : |u| < b) : u * u < b * b := by
  have hab := abs_lt.mp h; nlinarith only [hab.1, hab.2]

private theorem pow_48_25_64 : (48 / 25 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 61 := by
  have h16 : (48 / 25 : ℚ) ^ 16 ≤ 34172 := by norm_num
  have h64 : (48 / 25 : ℚ) ^ 64 ≤ (34172 : ℚ) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  exact h64.trans (by norm_num)

private theorem pow_48_25_256 : (48 / 25 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 244 := by
  rw [show (256 : Nat) = 64 * 4 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) pow_48_25_64 4).trans_eq (by rw [← pow_mul])

private theorem pow_10_64 : (10 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 213 := by
  have h16 : (10 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 53 * (11103 / 10000) := by norm_num
  have h64 : (10 : ℚ) ^ 64 ≤ ((2 : ℚ) ^ 53 * (11103 / 10000)) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  have hmul : ((2 : ℚ) ^ 53 * (11103 / 10000)) ^ 4 ≤ (2 : ℚ) ^ 213 := by
    rw [mul_pow, ← pow_mul, show 53 * 4 = 212 by decide, show (213 : Nat) = 212 + 1 by decide, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  exact h64.trans hmul

private theorem pow_10_256 : (10 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 852 := by
  rw [show (256 : Nat) = 64 * 4 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) pow_10_64 4).trans_eq (by rw [← pow_mul])

private theorem pow_50_37_le_pow2_256 {r : Nat} (hr : r ≤ 256) : (50 / 37 : ℚ) ^ r ≤ (2 : ℚ) ^ 112 := by
  have h16 : (50 / 37 : ℚ) ^ 16 ≤ 12368 / 100 := by norm_num
  have h64 : (50 / 37 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 28 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h16 4).trans (by norm_num)
  have hN : (50 / 37 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 112 := by
    rw [show (256 : Nat) = 64 * 4 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h64 4).trans_eq (by rw [← pow_mul])
  exact (pow_le_pow_right₀ (by norm_num) hr).trans hN

private theorem pow_1502_27_le : ∀ {r : Nat}, r ≤ 27 → (1502 / 1000 : ℚ) ^ r ≤ 60000 := by
  intro r hr
  have h9 : (1502 / 1000 : ℚ) ^ 9 ≤ 39 := by norm_num
  have h27 : (1502 / 1000 : ℚ) ^ 27 ≤ 60000 := by
    rw [show (27 : Nat) = 9 * 3 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h9 3).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h27

private theorem pow_1502_119_le : ∀ {r : Nat}, r ≤ 119 → (1502 / 1000 : ℚ) ^ r ≤ 1060000000000000000000 := by
  intro r hr
  have h17 : (1502 / 1000 : ℚ) ^ 17 ≤ 1008 := by norm_num
  have h119 : (1502 / 1000 : ℚ) ^ 119 ≤ 1060000000000000000000 := by
    rw [show (119 : Nat) = 17 * 7 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h17 7).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h119

private theorem pow_301_200_119_lt_R {r : Nat} (hr : r ≤ 119) : (301 / 200 : ℝ) ^ r < (2 : ℝ) ^ 71 := by
  have hQ : (301 / 200 : ℚ) ^ r < (2 : ℚ) ^ 71 := by
    have h17 : (301 / 200 : ℚ) ^ 17 ≤ 1043 := by norm_num
    have h119 : (301 / 200 : ℚ) ^ 119 < (2 : ℚ) ^ 71 := by
      rw [show (119 : Nat) = 17 * 7 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) h17 7).trans_lt (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num) hr).trans_lt h119
  have h' := Rat.cast_lt (K := ℝ).mpr hQ
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h'

private theorem pow_half_2479_83 : 2 * 2479 ^ 83 < 2500 ^ 83 := by
  have h11 : (2479 / 2500 : ℚ) ^ 11 ≤ 91145 / 100000 := by norm_num
  have h77 : (2479 / 2500 : ℚ) ^ 77 ≤ (91145 / 100000 : ℚ) ^ 7 := by
    rw [show (77 : Nat) = 11 * 7 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h11 7
  have h6 : (2479 / 2500 : ℚ) ^ 6 ≤ 95065 / 100000 := by norm_num
  have h83 : (2 : ℚ) * (2479 / 2500 : ℚ) ^ 83 < 1 := by
    rw [show (83 : Nat) = 77 + 6 by decide, pow_add]
    have hmul := mul_le_mul h77 h6 (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hmul (by norm_num)).trans_lt (by norm_num)
  rw [div_pow] at h83
  have hden : (0 : ℚ) < (2500 : ℚ) ^ 83 := by positivity
  have h5 : (2 : ℚ) * (2479 : ℚ) ^ 83 < (2500 : ℚ) ^ 83 := by
    rwa [mul_div_assoc', div_lt_one hden] at h83
  exact_mod_cast h5

private theorem pow_993_343_mul_50_37_8_lt_one :
    (993 / 1000 : ℚ) ^ 343 * (50 / 37 : ℚ) ^ 8 < 1 := by
  have h7 : (993 / 1000 : ℚ) ^ 7 ≤ 95202 / 100000 := by norm_num
  have h49 : (993 / 1000 : ℚ) ^ 49 ≤ 70882 / 100000 := by
    rw [show (49 : Nat) = 7 * 7 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h7 7).trans (by norm_num)
  have h343 : (993 / 1000 : ℚ) ^ 343 ≤ (70882 / 100000 : ℚ) ^ 7 := by
    rw [show (343 : Nat) = 49 * 7 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h49 7
  exact (mul_le_mul_of_nonneg_right h343 (by positivity)).trans_lt (by norm_num)

def fpParams256 : FPParams where
  alpha := 50 / 37
  M_sq_0 := (2 : ℚ) ^ 458
  S1_nat := 2 ^ 234
  d_swap_num := 2479
  d_swap_den := 2500
  e_half := 83
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h11Btmp_le_4W := by decide
  hLMU_le_W := by decide
  hP_lt_LMU := by decide
  hP_lt_W := by decide
  h2LB1_le_W := by decide
  hN_lt := by decide
  hW_lt := by decide
  hdelta_den_pos := by decide
  hdelta_le := by decide
  halpha_ge := by norm_num
  halpha_le := by norm_num
  hM_pos := by positivity
  hS1_pos := Nat.one_le_pow _ _ (by decide)
  hM_S1 := by
    change (1 + (256 : ℚ)) * (2 : ℚ) ^ 458 ≤ ((2 ^ 234 : Nat) : ℚ) ^ 2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (1 + (256 : ℚ)) * (2 : ℚ) ^ 458
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 458 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 467 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 468 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 234) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (8 : ℚ) ^ 256 * 1000000 ≤ (2 : ℚ) ^ 1152
    calc (8 : ℚ) ^ 256 * 1000000
        = ((2 : ℚ) ^ 3) ^ 256 * 1000000 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
      _ = (2 : ℚ) ^ 768 * 1000000 := by rw [← pow_mul]
      _ ≤ (2 : ℚ) ^ 768 * (2 : ℚ) ^ 20 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 788 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1152 := q_pow2_le (by decide)
  hP_unred := by
    change 7000 * (10 : ℚ) ^ 256 * ((2 ^ 234 : Nat) : ℚ) ≤ (2 : ℚ) ^ 1152
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 7000 * (10 : ℚ) ^ 256 * (2 : ℚ) ^ 234
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 852 * (2 : ℚ) ^ 234 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_10_256 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1099 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 1152 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_2479_83
  hS1_fit_B := by
    have he : 64 * FP_L_B - 1 = 255 := by decide
    change ((2 ^ 234 : Nat) : Int) < (2 : Int) ^ (64 * FP_L_B - 1)
    rw [he, Nat.cast_pow, Nat.cast_ofNat]
    exact int_pow2_lt (by decide)
  hGram_fit_sum := by
    have hnat : 256 * (2 ^ 234) ^ 2 < 2 ^ 575 := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 256 := rfl
    have he : 64 * (2 * FP_L_B + 1) - 1 = 575 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hGram_fit_shift := by
    have hnat : 256 * (2 ^ 234) ^ 2 < 2 ^ 959 := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 256 := rfl
    have he : 64 * (FP_L_W - FP_P_WORDS) - 1 = 959 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hChol_R_fit := by
    change (4 * (256 : ℚ) + 2) * ((2 ^ 234 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1152 < (2 : ℚ) ^ 2111
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (256 : ℚ) + 2) * ((2 : ℚ) ^ 234) ^ 2 * (2 : ℚ) ^ 1152
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 468 * (2 : ℚ) ^ 1152 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1631 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2111 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (48 / 25 : ℚ) ^ 256 * ((2 ^ 234 : Nat) : ℚ) < (2 : ℚ) ^ 767
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (48 / 25 : ℚ) ^ 256 * (2 : ℚ) ^ 234
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 244 * (2 : ℚ) ^ 234 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_256 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 480 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 767 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (48 / 25 : ℚ) ^ 256 * ((2 ^ 234 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 767
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (48 / 25 : ℚ) ^ 256 * ((2 : ℚ) ^ 234) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 244 * (2 : ℚ) ^ 468 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_256 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 715 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 767 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (48 / 25 : ℚ) ^ 256 * ((2 ^ 234 : Nat) : ℚ) * (2 : ℚ) ^ 1152 < (2 : ℚ) ^ 2111
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (48 / 25 : ℚ) ^ 256 * (2 : ℚ) ^ 234 * (2 : ℚ) ^ 1152
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 244 * (2 : ℚ) ^ 234 * (2 : ℚ) ^ 1152 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_256 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1632 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2111 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (48 / 25 : ℚ) ^ 256 * ((2 ^ 234 : Nat) : ℚ) * (2 : ℚ) ^ 1152 < (2 : ℚ) ^ 2111
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (48 / 25 : ℚ) ^ 256 * (2 : ℚ) ^ 234 * (2 : ℚ) ^ 1152
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 244 * (2 : ℚ) ^ 234 * (2 : ℚ) ^ 1152 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_256 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1633 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2111 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 1152 < (2 : ℚ) ^ 1279
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (256 : ℚ) + 2) * ((2 ^ 234 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1152 * (2000 : ℚ) < (2 : ℚ) ^ 2111
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (256 : ℚ) + 2) * ((2 : ℚ) ^ 234) ^ 2 * (2 : ℚ) ^ 1152 * (2000 : ℚ)
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 468 * (2 : ℚ) ^ 1152 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1642 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2111 := q_pow2_lt (by decide)


end HermiteSVP.Gen
