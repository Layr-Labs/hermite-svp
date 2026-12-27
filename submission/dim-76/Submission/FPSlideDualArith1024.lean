import Submission.FPSlideDualMathBridge

/-!
# Concrete `dim-1024` Fixed-Point `FP-SlideDual-96` Arithmetic & `SDCtrlArith` (`FPSlideDualArith1024`)

Instantiates all track-level numeric bounds for `dim-1024` (`FP_N = 1024`, `FP_MAX_Q = 96`,
`DBKZ_K = 96`, `SD_TOURS1 = 4200`, `SD_TOURS2 = 280`, `FP_P = 4096`, `FP_L_B = 10`,
`FP_L_BTMP = 34`, `FP_L_MU = 65`, `FP_L_W = 94`, `FP_DELTA = 1983/2000`, `alpha = 50/37`,
`M_sq_0 = 2^1160`, `S1 = 2^586`):
1. `fpParams1024 : FPParams` (`d_swap = 2479/2500`, `e_half = 83`),
2. Shared `c = 13` pure-LLL `ChernoffSpec` certificates (`nodeCapLLL30 = 2.3e26`, `nodeCapLLL37 = 2.03e39`)
   verified via pure `Nat` integer `decide` checks,
3. `hadamard_lllPhi_bound1024`, `lll_bounds1024`, `hfuel1_1024` (`56162304`), `hfuel3_1024` (`168486912`),
4. Runtime-`q` (`2 ≤ q ≤ 96`) primal & dual `FPEnumArithOk`, `DualSetupArithOk`, and exact
   forward-substitution dual suffix + shift bounds (`|z u| ≤ 4500`, `|fpSj| ≤ 4500 * 2^P`) via
   `dual_perturbation_identity`,
5. Complete `mkSDCtrlArith1024 : SDCtrlArith fpParams1024 B0 ...`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open HermiteSVP.FP HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Gen.FPSlideDualBarrier

-- =====================================================================
-- 1. Elementary Power Bounds & Concrete `dim-1024` LLL Parameters (`fpParams1024`)
-- =====================================================================

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem int_pow2_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b :=
  pow_lt_pow_right₀ (by decide) h

private theorem nat_pow2_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem rat_cast_pow2 (n : Nat) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n := by
  push_cast; rfl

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

private theorem pow_48_25_N : (48 / 25 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 976 := by
  rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) pow_48_25_64 16).trans_eq (by rw [← pow_mul])

private theorem pow_10_64 : (10 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 213 := by
  have h16 : (10 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 53 * (11103 / 10000) := by norm_num
  have h64 : (10 : ℚ) ^ 64 ≤ ((2 : ℚ) ^ 53 * (11103 / 10000)) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  have hmul : ((2 : ℚ) ^ 53 * (11103 / 10000)) ^ 4 ≤ (2 : ℚ) ^ 213 := by
    rw [mul_pow, ← pow_mul, show 53 * 4 = 212 by decide, show (213 : Nat) = 212 + 1 by decide, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  exact h64.trans hmul

private theorem pow_10_N : (10 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 3408 := by
  rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) pow_10_64 16).trans_eq (by rw [← pow_mul])

private theorem pow_50_37_le_pow2_N {r : Nat} (hr : r ≤ 1024) : (50 / 37 : ℚ) ^ r ≤ (2 : ℚ) ^ 445 := by
  have h16 : (50 / 37 : ℚ) ^ 16 ≤ 12368 / 100 := by norm_num
  have h64 : (50 / 37 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 28 * (874 / 1000) := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h16 4).trans (by norm_num)
  have hN : (50 / 37 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 445 := by
    rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
    have h1 := pow_le_pow_left₀ (by positivity) h64 16
    have h2 : ((2 : ℚ) ^ 28 * (874 / 1000)) ^ 16 ≤ (2 : ℚ) ^ 445 := by
      rw [mul_pow, ← pow_mul, show 28 * 16 = 445 + 3 by decide, pow_add, mul_assoc]
      have h874 : (2 : ℚ) ^ 3 * (874 / 1000 : ℚ) ^ 16 ≤ 1 := by
        have h4 : (874 / 1000 : ℚ) ^ 4 ≤ 58352 / 100000 := by norm_num
        have h16' : (874 / 1000 : ℚ) ^ 16 ≤ (58352 / 100000 : ℚ) ^ 4 := by
          rw [show (16 : Nat) = 4 * 4 by decide, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h4 4
        exact (mul_le_mul_of_nonneg_left h16' (by positivity)).trans (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h874 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 445)
    exact h1.trans h2
  exact (pow_le_pow_right₀ (by norm_num) hr).trans hN

private theorem pow_1502_36_le : ∀ {r : Nat}, r ≤ 36 → (1502 / 1000 : ℚ) ^ r ≤ 2292000 := by
  intro r hr
  have h12 : (1502 / 1000 : ℚ) ^ 12 ≤ 13184 / 100 := by norm_num
  have h36 : (1502 / 1000 : ℚ) ^ 36 ≤ 2292000 := by
    rw [show (36 : Nat) = 12 * 3 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h12 3).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h36

private theorem pow_1502_95_le : ∀ {r : Nat}, r ≤ 95 → (1502 / 1000 : ℚ) ^ r ≤ 60770000000000000 := by
  intro r hr
  have h19 : (1502 / 1000 : ℚ) ^ 19 ≤ 1421048 / 625 := by norm_num
  have h95 : (1502 / 1000 : ℚ) ^ 95 ≤ 60770000000000000 := by
    rw [show (95 : Nat) = 19 * 5 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h19 5).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h95

private theorem pow_301_200_95_lt_R {r : Nat} (hr : r ≤ 95) : (301 / 200 : ℝ) ^ r < (2 : ℝ) ^ 57 := by
  have hQ : (301 / 200 : ℚ) ^ r < (2 : ℚ) ^ 57 := by
    have h19 : (301 / 200 : ℚ) ^ 19 ≤ 2362 := by norm_num
    have h95 : (301 / 200 : ℚ) ^ 95 < (2 : ℚ) ^ 57 := by
      rw [show (95 : Nat) = 19 * 5 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) h19 5).trans_lt (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num) hr).trans_lt h95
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

private theorem pow_half_993_99 : 2 * 993 ^ 99 < 1000 ^ 99 := by
  have h33 : (993 / 1000 : ℚ) ^ 33 ≤ 79313 / 100000 := by norm_num
  have h99 : (2 : ℚ) * (993 / 1000 : ℚ) ^ 99 < 1 := by
    rw [show (99 : Nat) = 33 * 3 by decide, pow_mul]
    have h3 := pow_le_pow_left₀ (by positivity) h33 3
    exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_lt (by norm_num)
  rw [div_pow] at h99
  have hden : (0 : ℚ) < (1000 : ℚ) ^ 99 := by positivity
  have h5 : (2 : ℚ) * (993 : ℚ) ^ 99 < (1000 : ℚ) ^ 99 := by
    rwa [mul_div_assoc', div_lt_one hden] at h99
  exact_mod_cast h5

def fpParams1024 : FPParams where
  alpha := 50 / 37
  M_sq_0 := (2 : ℚ) ^ 1160
  S1_nat := 2 ^ 586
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
    change (1 + (1024 : ℚ)) * (2 : ℚ) ^ 1160 ≤ ((2 ^ 586 : Nat) : ℚ) ^ 2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (1 + (1024 : ℚ)) * (2 : ℚ) ^ 1160
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 1160 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1171 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1172 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 586) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (8 : ℚ) ^ 1024 * 1000000 ≤ (2 : ℚ) ^ 4096
    calc (8 : ℚ) ^ 1024 * 1000000
        = ((2 : ℚ) ^ 3) ^ 1024 * 1000000 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
      _ = (2 : ℚ) ^ 3072 * 1000000 := by rw [← pow_mul]
      _ ≤ (2 : ℚ) ^ 3072 * (2 : ℚ) ^ 20 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 3092 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 4096 := q_pow2_le (by decide)
  hP_unred := by
    change 7000 * (10 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) ≤ (2 : ℚ) ^ 4096
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 7000 * (10 : ℚ) ^ 1024 * (2 : ℚ) ^ 586
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 3408 * (2 : ℚ) ^ 586 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_10_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4007 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 4096 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_2479_83
  hS1_fit_B := by
    have he : 64 * FP_L_B - 1 = 639 := by decide
    change ((2 ^ 586 : Nat) : Int) < (2 : Int) ^ (64 * FP_L_B - 1)
    rw [he, Nat.cast_pow, Nat.cast_ofNat]
    exact int_pow2_lt (by decide)
  hGram_fit_sum := by
    have hnat : 1024 * (2 ^ 586) ^ 2 < 2 ^ 1343 := by
      rw [show (1024 : Nat) = 2 ^ 10 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 1024 := rfl
    have he : 64 * (2 * FP_L_B + 1) - 1 = 1343 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hGram_fit_shift := by
    have hnat : 1024 * (2 ^ 586) ^ 2 < 2 ^ 1919 := by
      rw [show (1024 : Nat) = 2 ^ 10 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 1024 := rfl
    have he : 64 * (FP_L_W - FP_P_WORDS) - 1 = 1919 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hChol_R_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 586 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 586) ^ 2 * (2 : ℚ) ^ 4096
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 1172 * (2 : ℚ) ^ 4096 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 5281 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) < (2 : ℚ) ^ 2175
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 586
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 976 * (2 : ℚ) ^ 586 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1564 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2175 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 2175
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (48 / 25 : ℚ) ^ 1024 * ((2 : ℚ) ^ 586) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 976 * (2 : ℚ) ^ 1172 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2151 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2175 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 586 * (2 : ℚ) ^ 4096
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 976 * (2 : ℚ) ^ 586 * (2 : ℚ) ^ 4096 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_N (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 5660 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 586 * (2 : ℚ) ^ 4096
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 976 * (2 : ℚ) ^ 586 * (2 : ℚ) ^ 4096 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_N (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 5661 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 4159
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 586 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 4096 * (2000 : ℚ) < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 586) ^ 2 * (2 : ℚ) ^ 4096 * (2000 : ℚ)
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 1172 * (2 : ℚ) ^ 4096 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 5292 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)

-- =====================================================================
-- 2. Shared `c = 13` Pure-LLL `ChernoffSpec` Table (Pure `Nat` `decide`!)
-- =====================================================================

def nodeCapLLL30 : Nat := 230000000000000000000000000
def nodeCapLLL37 : Nat := 2030000000000000000000000000000000000000

private theorem taylor5_pow4_le_exp' {x : ℝ} (hx : 0 ≤ x) :
    (1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120) ^ 4 ≤
      Real.exp x := by
  have hy : 0 ≤ x / 4 := by linarith
  have hsum : 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120 ≤
      Real.exp (x / 4) := by
    have h6 := Real.sum_le_exp_of_nonneg hy 6
    simp [Finset.sum_range_succ, Nat.factorial] at h6
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hsum 4
  rw [← Real.exp_nat_mul] at hpow
  simpa [show (4 : ℝ) * (x / 4) = x by ring] using hpow

private theorem two_mul_sq_div_cube_sub_one_le' {E : ℝ} (hE_gt1 : 1 < E) :
    2 * E ^ 2 / (E ^ 3 - 1) ≤ 2 / (E - 1) := by
  have hE1 : 0 < E - 1 := by linarith
  have hE3 : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg E]
  rw [div_le_div_iff₀ hE3 hE1]
  nlinarith [sq_nonneg E]

private theorem taylor5_nat_bridge {p D Tnum : Nat} (hD : 0 < D)
    (hT : Tnum * 120 * (4 * D) ^ 5 ≤
      10000 * (120 * (4 * D) ^ 5 + 120 * p * (4 * D) ^ 4 + 60 * p ^ 2 * (4 * D) ^ 3 +
        20 * p ^ 3 * (4 * D) ^ 2 + 5 * p ^ 4 * (4 * D) + p ^ 5)) :
    ((Tnum : ℝ) / 10000) ^ 4 ≤ Real.exp ((p : ℝ) / (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hTR : (Tnum : ℝ) / 10000 ≤
      1 + ((p : ℝ) / (D : ℝ) / 4) + ((p : ℝ) / (D : ℝ) / 4) ^ 2 / 2 +
        ((p : ℝ) / (D : ℝ) / 4) ^ 3 / 6 + ((p : ℝ) / (D : ℝ) / 4) ^ 4 / 24 +
        ((p : ℝ) / (D : ℝ) / 4) ^ 5 / 120 := by
    have hR : (Tnum : ℝ) * 120 * (4 * (D : ℝ)) ^ 5 ≤
        10000 * (120 * (4 * (D : ℝ)) ^ 5 + 120 * (p : ℝ) * (4 * (D : ℝ)) ^ 4 +
          60 * (p : ℝ) ^ 2 * (4 * (D : ℝ)) ^ 3 + 20 * (p : ℝ) ^ 3 * (4 * (D : ℝ)) ^ 2 +
          5 * (p : ℝ) ^ 4 * (4 * (D : ℝ)) + (p : ℝ) ^ 5) := by exact_mod_cast hT
    have hden : (0 : ℝ) < 10000 * (120 * (4 * (D : ℝ)) ^ 5) := by positivity
    have hdiv := div_le_div_of_nonneg_right hR hden.le
    have hL : (Tnum : ℝ) * 120 * (4 * (D : ℝ)) ^ 5 / (10000 * (120 * (4 * (D : ℝ)) ^ 5)) = (Tnum : ℝ) / 10000 := by
      field_simp [hDR.ne']
    have hR2 : 10000 * (120 * (4 * (D : ℝ)) ^ 5 + 120 * (p : ℝ) * (4 * (D : ℝ)) ^ 4 +
          60 * (p : ℝ) ^ 2 * (4 * (D : ℝ)) ^ 3 + 20 * (p : ℝ) ^ 3 * (4 * (D : ℝ)) ^ 2 +
          5 * (p : ℝ) ^ 4 * (4 * (D : ℝ)) + (p : ℝ) ^ 5) / (10000 * (120 * (4 * (D : ℝ)) ^ 5)) =
        1 + ((p : ℝ) / (D : ℝ) / 4) + ((p : ℝ) / (D : ℝ) / 4) ^ 2 / 2 +
          ((p : ℝ) / (D : ℝ) / 4) ^ 3 / 6 + ((p : ℝ) / (D : ℝ) / 4) ^ 4 / 24 +
          ((p : ℝ) / (D : ℝ) / 4) ^ 5 / 120 := by
      field_simp [hDR.ne']; ring
    rwa [hL, hR2] at hdiv
  exact (pow_le_pow_left₀ (by positivity) hTR 4).trans (taylor5_pow4_le_exp' (by positivity))

private structure ThetaRow13 where
  isLarge : Bool
  u : Nat
  pNum : Nat
  tNum : Nat
  qNum : Nat
  rNum : Nat

private def c13Rows : List ThetaRow13 := [
  ⟨true ,  0, 1300000,  229227,       0,   10001⟩,
  ⟨true ,  1,  961999,  106798,       0,   10002⟩,
  ⟨true ,  2,  711880,   58696,       0,   10017⟩,
  ⟨true ,  3,  526791,   37232,       0,   10105⟩,
  ⟨true ,  4,  389825,   26486,       0,   10415⟩,
  ⟨false,  5,    3421,   23513,   10436,   11142⟩,
  ⟨false,  6,    4623,   31724,   12132,   12374⟩,
  ⟨false,  7,    6247,   47414,   14103,   14159⟩,
  ⟨false,  8,    8443,   80819,   16394,   16402⟩,
  ⟨false,  9,   11409,  161179,   19058,   19059⟩,
  ⟨false, 10,   15418,  381151,   22154,   22155⟩,
  ⟨false, 11,   16000,  428666,   25754,   25755⟩,
  ⟨false, 12,   16000,  428666,   29938,   29939⟩,
  ⟨false, 13,   16000,  428666,   34802,   34803⟩,
  ⟨false, 14,   16000,  428666,   40456,   40457⟩,
  ⟨false, 15,   16000,  428666,   47029,   47030⟩,
  ⟨false, 16,   16000,  428666,   54671,   54672⟩,
  ⟨false, 17,   16000,  428666,   63553,   63554⟩,
  ⟨false, 18,   16000,  428666,   73879,   73880⟩,
  ⟨false, 19,   16000,  428666,   85882,   85883⟩,
  ⟨false, 20,   16000,  428666,   99836,   99837⟩,
  ⟨false, 21,   16000,  428666,  116057,  116058⟩,
  ⟨false, 22,   16000,  428666,  134914,  134915⟩,
  ⟨false, 23,   16000,  428666,  156834,  156835⟩,
  ⟨false, 24,   16000,  428666,  182316,  182317⟩,
  ⟨false, 25,   16000,  428666,  211938,  211939⟩,
  ⟨false, 26,   16000,  428666,  246372,  246373⟩,
  ⟨false, 27,   16000,  428666,  286402,  286403⟩,
  ⟨false, 28,   16000,  428666,  332935,  332936⟩,
  ⟨false, 29,   16000,  428666,  387029,  387030⟩,
  ⟨false, 30,   16000,  428666,  449912,  449913⟩,
  ⟨false, 31,   16000,  428666,  523012,  523013⟩,
  ⟨false, 32,   16000,  428666,  607990,  607991⟩,
  ⟨false, 33,   16000,  428666,  706773,  706774⟩,
  ⟨false, 34,   16000,  428666,  821607,  821608⟩,
  ⟨false, 35,   16000,  428666,  955099,  955100⟩,
  ⟨false, 36,   16000,  428666, 1110280, 1110281⟩
]

private def c13RNum (u : Nat) : Nat := (c13Rows.getD u ⟨true, 0, 1, 20000, 0, 10001⟩).rNum
private def c13FZ (u : Nat) : Rat := (c13RNum u : Rat) / 10000
private def c13FP (u : Nat) : Rat := (c13FZ u - 1) / 2

private def checkTaylorNat (p D Tnum : Nat) : Bool :=
  decide (10000 < Tnum) &&
  decide (Tnum * 120 * (4 * D) ^ 5 ≤
    10000 * (120 * (4 * D) ^ 5 + 120 * p * (4 * D) ^ 4 + 60 * p ^ 2 * (4 * D) ^ 3 +
      20 * p ^ 3 * (4 * D) ^ 2 + 5 * p ^ 4 * (4 * D) + p ^ 5))

private def checkRow13Nat (u : Nat) : Bool :=
  let row := c13Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
  if row.u != u then false
  else if row.isLarge then
    decide (10000 ≤ row.rNum) &&
    decide (row.pNum * 50 ^ u ≤ 13 * 100000 * 37 ^ u) &&
    checkTaylorNat row.pNum 100000 row.tNum &&
    decide (2 * 10000 ^ 5 ≤ (row.rNum - 10000) * (row.tNum ^ 4 - 10000 ^ 4))
  else
    decide (10000 ≤ row.rNum) &&
    decide (3141593 * 10000 ^ 2 * 50 ^ u ≤ row.qNum ^ 2 * 13 * 1000000 * 37 ^ u) &&
    decide (row.pNum * 13 * 10000 * 37 ^ u ≤ 98696 * 1000 * 50 ^ u) &&
    checkTaylorNat row.pNum 1000 row.tNum &&
    decide (row.qNum * (row.tNum ^ 4 + 10000 ^ 4) ≤ row.rNum * (row.tNum ^ 4 - 10000 ^ 4))

private theorem c13_rows_ok : (List.range 37).all checkRow13Nat = true := by decide

private theorem c13_rNum_ge : ∀ u, 10000 ≤ c13RNum u := by
  intro u
  by_cases hu : u < 37
  · have hchk := List.all_eq_true.mp c13_rows_ok u (List.mem_range.mpr hu)
    unfold checkRow13Nat at hchk
    set row := c13Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
    have hlen : u < c13Rows.length := by simpa [c13Rows] using hu
    have hreq : c13RNum u = row.rNum := by
      unfold c13RNum; dsimp only [row]
      rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
    rw [hreq]
    by_cases hne : row.u != u
    · simp [hne] at hchk
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hlg : row.isLarge <;> simp only [hlg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      · exact hchk.1.1.1.1
      · exact hchk.1.1.1
  · have hlen : c13Rows.length ≤ u := by simp [c13Rows]; omega
    unfold c13RNum; rw [List.getD_eq_default _ _ hlen]; decide

private theorem c13_fZ_ge1 (u : Nat) : (1 : Rat) ≤ c13FZ u := by
  unfold c13FZ
  have h : (10000 : Rat) ≤ (c13RNum u : Rat) := by exact_mod_cast c13_rNum_ge u
  linarith

private theorem c13_theta3_le {u : Nat} (hu : u < 37) :
    theta3 ((13 : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (c13FZ u : ℝ) := by
  have hchk := List.all_eq_true.mp c13_rows_ok u (List.mem_range.mpr hu)
  unfold checkRow13Nat checkTaylorNat at hchk
  set row := c13Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
  have hlen : u < c13Rows.length := by simpa [c13Rows] using hu
  have hreq : c13RNum u = row.rNum := by
    unfold c13RNum; dsimp only [row]
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
  have hfz : (c13FZ u : ℝ) = (row.rNum : ℝ) / 10000 := by unfold c13FZ; rw [hreq]; push_cast; rfl
  rw [hfz]
  have ha : 0 < (13 : ℝ) * (((37 : ℝ) / 50) ^ u) := by positivity
  by_cases hne : row.u != u
  · simp [hne] at hchk
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hlg : row.isLarge
    · -- Small branch (`isLarge = false`): dual Poisson bound
      simp only [hlg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨_, hsqN⟩, hyN⟩, ⟨hTgt, hTtay⟩⟩, hdualN⟩ := hchk
      have hsqQ : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤
          ((row.qNum : Rat) / 10000) ^ 2 * 13 * (37 : Rat) ^ u := by
        have hR : (3141593 : Rat) * 10000 ^ 2 * (50 : Rat) ^ u ≤
            (row.qNum : Rat) ^ 2 * 13 * 1000000 * (37 : Rat) ^ u := by exact_mod_cast hsqN
        rw [div_pow]; linarith only [hR]
      have hpi_eq : Real.pi / ((13 : ℝ) * (((37 : ℝ) / 50) ^ u)) =
          Real.pi / (13 : ℝ) * (((50 : ℝ) / 37) ^ u) := by rw [div_pow, div_pow]; field_simp
      have hsqrt_le : Real.sqrt (Real.pi / ((13 : ℝ) * (((37 : ℝ) / 50) ^ u))) ≤ (row.qNum : ℝ) / 10000 := by
        rw [hpi_eq]
        have h := sqrt_pi_div_c_alpha_le (c := 13) (q := (row.qNum : Rat) / 10000) (by norm_num) (by positivity) u hsqQ
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
      have hpi_sq_gt : (98696 / 10000 : ℝ) ≤ Real.pi ^ 2 := by
        have hlo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; linarith
        calc (98696 / 10000 : ℝ) ≤ (3141592 / 1000000 : ℝ) ^ 2 := by norm_num
          _ ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hlo.le 2
      have hy_le : (row.pNum : ℝ) / 1000 ≤ Real.pi ^ 2 / ((13 : ℝ) * (((37 : ℝ) / 50) ^ u)) := by
        have hR : (row.pNum : ℝ) * 13 * 10000 * (37 : ℝ) ^ u ≤ 98696 * 1000 * (50 : ℝ) ^ u := by exact_mod_cast hyN
        rw [le_div_iff₀ ha, div_pow]
        have h1 : (row.pNum : ℝ) / 1000 * (13 * ((37 : ℝ) ^ u / (50 : ℝ) ^ u)) ≤ 98696 / 10000 := by
          rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
          linarith only [hR]
        exact h1.trans hpi_sq_gt
      set E : ℝ := ((row.tNum : ℝ) / 10000) ^ 4
      have hTgtR : (1 : ℝ) < (row.tNum : ℝ) / 10000 := by
        have : (10000 : ℝ) < (row.tNum : ℝ) := by exact_mod_cast hTgt
        linarith
      have hE_gt1 : 1 < E := one_lt_pow₀ hTgtR (by decide)
      have hexp : E ≤ Real.exp (Real.pi ^ 2 / ((13 : ℝ) * (((37 : ℝ) / 50) ^ u))) :=
        (taylor5_nat_bridge (by decide : 0 < 1000) hTtay).trans (Real.exp_le_exp.mpr hy_le)
      have hE_sub : (0 : ℝ) < (row.tNum : ℝ) ^ 4 - 10000 ^ 4 := by
        have : (10000 : ℝ) ^ 4 < (row.tNum : ℝ) ^ 4 := pow_lt_pow_left₀ (by exact_mod_cast hTgt) (by norm_num) (by decide)
        linarith
      have hdualR : ((row.qNum : ℝ) / 10000) * (1 + 2 / (E - 1)) ≤ (row.rNum : ℝ) / 10000 := by
        have h1 : 10000 ^ 4 ≤ row.tNum ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hR : (row.qNum : ℝ) * ((row.tNum : ℝ) ^ 4 + 10000 ^ 4) ≤
            (row.rNum : ℝ) * ((row.tNum : ℝ) ^ 4 - 10000 ^ 4) := by
          have hcast : ((row.qNum * (row.tNum ^ 4 + 10000 ^ 4) : Nat) : ℝ) ≤
              ((row.rNum * (row.tNum ^ 4 - 10000 ^ 4) : Nat) : ℝ) := by exact_mod_cast hdualN
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul,
              Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow] at hcast
          simpa using hcast
        have hE_eq : 1 + 2 / (E - 1) = ((row.tNum : ℝ) ^ 4 + 10000 ^ 4) / ((row.tNum : ℝ) ^ 4 - 10000 ^ 4) := by
          dsimp only [E]; rw [div_pow]; field_simp [hE_sub.ne']; ring
        rw [hE_eq, mul_div_assoc', div_le_iff₀ hE_sub]
        linarith only [hR]
      have hE_cub := two_mul_sq_div_cube_sub_one_le' hE_gt1
      have hstep : ((row.qNum : ℝ) / 10000) * (1 + 2 * E ^ 2 / (E ^ 3 - 1)) ≤
          ((row.qNum : ℝ) / 10000) * (1 + 2 / (E - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact ((theta3_le_dual_of_exp_lower ha hsqrt_le hE_gt1 hexp).trans hstep).trans hdualR
    · -- Large branch (`isLarge = true`): direct geometric tail bound
      simp only [hlg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hr10k, hloN⟩, ⟨hTgt, hTtay⟩⟩, hgeoN⟩ := hchk
      have hloR : (row.pNum : ℝ) / 100000 ≤ (13 : ℝ) * (((37 : ℝ) / 50) ^ u) := by
        have hR : (row.pNum : ℝ) * (50 : ℝ) ^ u ≤ 13 * 100000 * (37 : ℝ) ^ u := by exact_mod_cast hloN
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
        linarith only [hR]
      set E : ℝ := ((row.tNum : ℝ) / 10000) ^ 4
      have hTgtR : (1 : ℝ) < (row.tNum : ℝ) / 10000 := by
        have : (10000 : ℝ) < (row.tNum : ℝ) := by exact_mod_cast hTgt
        linarith
      have hE_gt1 : 1 < E := one_lt_pow₀ hTgtR (by decide)
      have hexp : E ≤ Real.exp ((13 : ℝ) * (((37 : ℝ) / 50) ^ u)) :=
        (taylor5_nat_bridge (by decide : 0 < 100000) hTtay).trans (Real.exp_le_exp.mpr hloR)
      have hE_sub : (0 : ℝ) < (row.tNum : ℝ) ^ 4 - 10000 ^ 4 := by
        have : (10000 : ℝ) ^ 4 < (row.tNum : ℝ) ^ 4 := pow_lt_pow_left₀ (by exact_mod_cast hTgt) (by norm_num) (by decide)
        linarith
      have hgeoR : 2 / (E - 1) ≤ (row.rNum : ℝ) / 10000 - 1 := by
        have h1 : 10000 ^ 4 ≤ row.tNum ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hR : 2 * (10000 : ℝ) ^ 5 ≤ ((row.rNum : ℝ) - 10000) * ((row.tNum : ℝ) ^ 4 - 10000 ^ 4) := by
          have hcast : ((2 * 10000 ^ 5 : Nat) : ℝ) ≤
              (((row.rNum - 10000) * (row.tNum ^ 4 - 10000 ^ 4) : Nat) : ℝ) := by exact_mod_cast hgeoN
          simp only [Nat.cast_mul, Nat.cast_sub hr10k, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat] at hcast
          exact hcast
        have hE_eq : 2 / (E - 1) = (2 * (10000 : ℝ) ^ 4) / ((row.tNum : ℝ) ^ 4 - 10000 ^ 4) := by
          dsimp only [E]; rw [div_pow]; field_simp [hE_sub.ne']
        rw [hE_eq, div_le_iff₀ hE_sub]
        linarith only [hR]
      have hE_cub := two_mul_sq_div_cube_sub_one_le' hE_gt1
      linarith [theta3_le_of_exp_lower ha hE_gt1 hexp]

/-- Pure-`Nat` scaled ceiling upper bound for `chernoffH c13FZ` (`scale = 10000`). -/
private def c13HNat : Nat → Nat
  | 0 => 10000
  | 1 => 10000
  | u + 2 => 10000 + (c13RNum (u + 1) * c13HNat (u + 1) + 9999) / 10000

/-- Pure-`Nat` scaled ceiling upper bound for `chernoffS c13FZ c13FP` (`scale = 10000`). -/
private def c13SNat : Nat → Nat
  | 0 => 10000
  | u + 1 => 10000 + c13SNat u + ((c13RNum (u + 1) - 10000) * c13HNat (u + 1) + 19999) / 20000

private theorem chernoffH_le_c13HNat : ∀ u, chernoffH c13FZ u ≤ (c13HNat u : Rat) / 10000
  | 0 => by simp [chernoffH, c13HNat]
  | 1 => by simp [chernoffH, c13HNat]
  | u + 2 => by
    simp only [chernoffH, c13HNat]
    have ih := chernoffH_le_c13HNat (u + 1)
    have hfz : c13FZ (u + 1) = (c13RNum (u + 1) : Rat) / 10000 := rfl
    have hmul : c13FZ (u + 1) * chernoffH c13FZ (u + 1) ≤
        ((c13RNum (u + 1) * c13HNat (u + 1) : Nat) : Rat) / 100000000 := by
      rw [hfz, Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : Rat) ≤ (c13RNum (u + 1) : Rat) / 10000)
      linarith only [this]
    have hceil : (c13RNum (u + 1) * c13HNat (u + 1) : Nat) ≤
        ((c13RNum (u + 1) * c13HNat (u + 1) + 9999) / 10000) * 10000 := by omega
    have hceilQ : ((c13RNum (u + 1) * c13HNat (u + 1) : Nat) : Rat) / 100000000 ≤
        (((c13RNum (u + 1) * c13HNat (u + 1) + 9999) / 10000 : Nat) : Rat) / 10000 := by
      have h' : ((c13RNum (u + 1) * c13HNat (u + 1) : Nat) : Rat) ≤
          (((c13RNum (u + 1) * c13HNat (u + 1) + 9999) / 10000 : Nat) : Rat) * 10000 := by exact_mod_cast hceil
      linarith only [h']
    push_cast; linarith only [hmul, hceilQ]

private theorem chernoffS_le_c13SNat : ∀ u, chernoffS c13FZ c13FP u ≤ (c13SNat u : Rat) / 10000
  | 0 => by simp [chernoffS, c13SNat]
  | u + 1 => by
    simp only [chernoffS, c13SNat]
    have ihS := chernoffS_le_c13SNat u
    have ihH := chernoffH_le_c13HNat (u + 1)
    have hr := c13_rNum_ge (u + 1)
    have hfp : c13FP (u + 1) = ((c13RNum (u + 1) - 10000 : Nat) : Rat) / 20000 := by
      unfold c13FP c13FZ; rw [Nat.cast_sub hr]; push_cast; ring
    have hmul : c13FP (u + 1) * chernoffH c13FZ (u + 1) ≤
        (((c13RNum (u + 1) - 10000) * c13HNat (u + 1) : Nat) : Rat) / 200000000 := by
      rw [hfp, Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left ihH (by positivity : (0 : Rat) ≤ ((c13RNum (u + 1) - 10000 : Nat) : Rat) / 20000)
      linarith only [this]
    have hceil : ((c13RNum (u + 1) - 10000) * c13HNat (u + 1) : Nat) ≤
        (((c13RNum (u + 1) - 10000) * c13HNat (u + 1) + 19999) / 20000) * 20000 := by omega
    have hceilQ : (((c13RNum (u + 1) - 10000) * c13HNat (u + 1) : Nat) : Rat) / 200000000 ≤
        ((((c13RNum (u + 1) - 10000) * c13HNat (u + 1) + 19999) / 20000 : Nat) : Rat) / 10000 := by
      have h' : (((c13RNum (u + 1) - 10000) * c13HNat (u + 1) : Nat) : Rat) ≤
          ((((c13RNum (u + 1) - 10000) * c13HNat (u + 1) + 19999) / 20000 : Nat) : Rat) * 20000 := by exact_mod_cast hceil
      linarith only [h']
    push_cast; linarith only [ihS, hmul, hceilQ]

private theorem exp_13_le_442414 : Real.exp (13 : ℝ) ≤ (442414 : ℝ) := by
  have h1 : Real.exp ((13 : Rat) : ℝ) ≤ (expUpperRat 8 4 13 : ℝ) :=
    exp_le_expUpperRat (by norm_num) 8 4 (by decide) (by norm_num)
  have h2 : expUpperRat 8 4 13 ≤ (442414 : Rat) := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2R : (expUpperRat 8 4 13 : ℝ) ≤ (442414 : ℝ) := by exact_mod_cast h2
  simpa using h1.trans h2R

private theorem c13_S29_nat : 442414 * c13SNat 29 ≤ nodeCapLLL30 * 10000 := by decide
private theorem c13_S36_nat : 442414 * c13SNat 36 ≤ nodeCapLLL37 * 10000 := by decide

private theorem chernoffS_c13_nn (u : Nat) : (0 : ℝ) ≤ (chernoffS c13FZ c13FP u : ℝ) := by
  have h : (1 : ℝ) ≤ chernoffSR (fun k => (c13FZ k : ℝ)) (fun k => (c13FP k : ℝ)) u :=
    chernoffSR_ge_one _ _ (fun j => by have := c13_fZ_ge1 j; have h' := Rat.cast_le (K := ℝ).mpr this; simp at h'; linarith)
      (fun j => by unfold c13FP; have := c13_fZ_ge1 j; have h' := Rat.cast_le (K := ℝ).mpr this; simp at h' ⊢; linarith) u
  rw [chernoffSR_of_rat] at h; linarith

private def chernoffSpecC13_30 : ChernoffSpec 30 where
  c := 13
  hc_pos := by norm_num
  fZ := c13FZ
  fP := c13FP
  hfZ_nn := fun u => le_trans zero_le_one (c13_fZ_ge1 u)
  hfP_nn := fun u => by unfold c13FP; linarith [c13_fZ_ge1 u]
  hfZ := fun u hu => by simpa using c13_theta3_le (by omega)
  hfP := fun u hu => by
    have h1 := c13_theta3_le (u := u) (by omega)
    have h2 : (c13FP u : ℝ) = ((c13FZ u : ℝ) - 1) / 2 := by unfold c13FP; push_cast; rfl
    rw [h2]; simp at h1 ⊢; linarith
  nodeUB := nodeCapLLL30
  hnodeUB := by
    have h1 : Real.exp (13 : ℝ) * (chernoffS c13FZ c13FP 29 : ℝ) ≤
        (442414 : ℝ) * (chernoffS c13FZ c13FP 29 : ℝ) :=
      mul_le_mul_of_nonneg_right exp_13_le_442414 (chernoffS_c13_nn 29)
    have hS : (chernoffS c13FZ c13FP 29 : ℝ) ≤ (c13SNat 29 : ℝ) / 10000 := by
      have h' := Rat.cast_le (K := ℝ).mpr (chernoffS_le_c13SNat 29)
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h'
    have hN : (442414 : ℝ) * (c13SNat 29 : ℝ) ≤ (nodeCapLLL30 : ℝ) * 10000 := by exact_mod_cast c13_S29_nat
    have h2 : (442414 : ℝ) * (chernoffS c13FZ c13FP 29 : ℝ) ≤ (nodeCapLLL30 : ℝ) := by linarith only [hS, hN]
    simpa using h1.trans h2

private def chernoffSpecC13_37 : ChernoffSpec 37 where
  c := 13
  hc_pos := by norm_num
  fZ := c13FZ
  fP := c13FP
  hfZ_nn := fun u => le_trans zero_le_one (c13_fZ_ge1 u)
  hfP_nn := fun u => by unfold c13FP; linarith [c13_fZ_ge1 u]
  hfZ := fun u hu => by simpa using c13_theta3_le hu
  hfP := fun u hu => by
    have h1 := c13_theta3_le (u := u) hu
    have h2 : (c13FP u : ℝ) = ((c13FZ u : ℝ) - 1) / 2 := by unfold c13FP; push_cast; rfl
    rw [h2]; simp at h1 ⊢; linarith
  nodeUB := nodeCapLLL37
  hnodeUB := by
    have h1 : Real.exp (13 : ℝ) * (chernoffS c13FZ c13FP 36 : ℝ) ≤
        (442414 : ℝ) * (chernoffS c13FZ c13FP 36 : ℝ) :=
      mul_le_mul_of_nonneg_right exp_13_le_442414 (chernoffS_c13_nn 36)
    have hS : (chernoffS c13FZ c13FP 36 : ℝ) ≤ (c13SNat 36 : ℝ) / 10000 := by
      have h' := Rat.cast_le (K := ℝ).mpr (chernoffS_le_c13SNat 36)
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h'
    have hN : (442414 : ℝ) * (c13SNat 36 : ℝ) ≤ (nodeCapLLL37 : ℝ) * 10000 := by exact_mod_cast c13_S36_nat
    have h2 : (442414 : ℝ) * (chernoffS c13FZ c13FP 36 : ℝ) ≤ (nodeCapLLL37 : ℝ) := by linarith only [hS, hN]
    simpa using h1.trans h2

private theorem gsLoBound_le_of_lll37 {q : Nat} {gsRatio : Nat → ℝ}
    (hq37 : q ≤ 37) (hlll : ∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsRatio j) :
    ∀ j < q, gsLoBound q ≤ gsRatio j := fun j hj => by
  unfold gsLoBound; rw [ite_eq_left hq37]
  have h1 : (1 / 227 ^ 2 : ℝ) ≤ ((37 : ℝ) / 50) ^ 36 := by
    have hnat : (50 : Nat) ^ 36 ≤ 227 ^ 2 * 37 ^ 36 := by decide
    have hR : (50 : ℝ) ^ 36 ≤ (227 : ℝ) ^ 2 * (37 : ℝ) ^ 36 := by exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 : ((37 : ℝ) / 50) ^ 36 ≤ ((37 : ℝ) / 50) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (h1.trans h2).trans (hlll j hj)

-- =====================================================================
-- 3. Universal Hadamard Potential & LLL GS/Row Bounds (`dim-1024`)
-- =====================================================================

private theorem finset_prod_le_prod_q {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

theorem hadamard_lllPhi_bound1024 {k : Nat} (R : Fin k → Fin k → Int)
    (hdet : (Matrix.of R).det ≠ 0) (hk2 : 2 ≤ k)
    (hrows : ∀ r (hr : r < k), rowSqQ R r hr ≤ fpParams1024.M_sq_0) :
    (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * (1160 * (k * (k - 1) / 2))) * lllPhi (gramMat R) <
      (fpParams1024.d_swap_den : Int) ^ (fpParams1024.e_half * (1160 * (k * (k - 1) / 2))) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat R) m : ℚ) ≤ ((2 : ℚ) ^ 1160) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ R hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ R j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 1160 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props R hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum R hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ R j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ R l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props R hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ R j.val (by omega) ≤ rowSqQ R j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat R) : ℚ) ≤ (2 : ℚ) ^ (1160 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat R) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 1160) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos R hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat R) ≤ (2 : Int) ^ (1160 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 1160 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (fpParams1024.d_swap_num : Int) ^ fpParams1024.e_half <
      (fpParams1024.d_swap_den : Int) ^ fpParams1024.e_half := by exact_mod_cast fpParams1024.hpow_half
  have hpow_lt : ((2 : Int) * (fpParams1024.d_swap_num : Int) ^ fpParams1024.e_half) ^ E <
      ((fpParams1024.d_swap_den : Int) ^ fpParams1024.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * E) * (2 : Int) ^ E =
      ((2 : Int) * (fpParams1024.d_swap_num : Int) ^ fpParams1024.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (fpParams1024.d_swap_den : Int) ^ (fpParams1024.e_half * E) =
      ((fpParams1024.d_swap_den : Int) ^ fpParams1024.e_half) ^ E := by rw [← pow_mul]
  have hmul : (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * E) * lllPhi (gramMat R) ≤
      (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  rw [hR]; linarith

private theorem lll_bounds1024 {k : Nat} {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk1 : 1 ≤ k) (hkN : k ≤ 1024) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha) :
    (∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 999) ∧
    (∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 445 ≤ gsSqQ R r hr) ∧
    (∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 1010) ∧
    (∀ r < k, rowMax k (fromFinRow k R) r ≤ 2 ^ 505) ∧
    (∀ r (hr : r < k), (9999999 / 10000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * gsSqQ R r hr) ∧
    (∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 3650 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 5096) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hlll := lll_gsSqQ_and_rowSqQ_le_init (by omega) hdet0 hlat hrows0 (by positivity) inv
  have ha_pow : fpParams1024.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 445 := pow_50_37_le_pow2_N (by omega)
  have hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 999 := fun r hr =>
    (hlll.2.1 r hr).trans ((mul_le_mul_of_nonneg_right ha_pow (by positivity)).trans_eq (by rw [← pow_add]))
  have hm_gs : ∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 445 ≤ gsSqQ R r hr := fun r hr => by
    have hlow := fp_gsSqQ_lower inv hr
    have hpow : fpParams1024.alpha ^ r ≤ (2 : ℚ) ^ 445 := pow_50_37_le_pow2_N (by omega)
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℚ) ≤ fpParams1024.alpha ^ r * gsSqQ R r hr := hlow
      _ ≤ (2 : ℚ) ^ 445 * gsSqQ R r hr := mul_le_mul_of_nonneg_right hpow hgs_pos.le
      _ = gsSqQ R r hr * (2 : ℚ) ^ 445 := mul_comm _ _
  have hrow_le : ∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 1010 := fun r hr => by
    have h1 := hlll.2.2 r hr
    have hk_le : (1 + (k : ℚ)) ≤ (2 : ℚ) ^ 11 := by
      have : (k : ℚ) ≤ 1024 := by exact_mod_cast hkN
      linarith [show (1025 : ℚ) ≤ (2 : ℚ) ^ 11 by norm_num]
    calc rowSqQ R r hr ≤ (1 + (k : ℚ)) * (fpParams1024.alpha ^ (k - 1) * (2 : ℚ) ^ 554) := h1
      _ ≤ (2 : ℚ) ^ 11 * ((2 : ℚ) ^ 445 * (2 : ℚ) ^ 554) :=
          mul_le_mul hk_le (mul_le_mul_of_nonneg_right ha_pow (by positivity))
            (mul_nonneg (pow_nonneg (by unfold fpParams1024; norm_num) _) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1010 := by rw [← pow_add, ← pow_add]
  have hrmax : ∀ r (hr : r < k), rowMax k (fromFinRow k R) r ≤ 2 ^ 505 := fun r hr => by
    unfold rowMax
    refine Finset.sup_le fun c hc => ?_
    have hck := Finset.mem_range.mp hc
    simp only [fromFinRow, hr, hck, and_self, dite_true]
    have hsq : (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 ≤ rowSqQ R r hr := by
      rw [rowSqQ_eq_sum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (R ⟨r, hr⟩ j : ℚ)) (Finset.mem_univ (⟨c, hck⟩ : Fin k))
    have hle : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 ≤ ((2 ^ 505 : Nat) : ℚ) ^ 2 := by
      have h1 : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 = (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
      rw [h1]
      have hrhs : (2 : ℚ) ^ 1010 = ((2 ^ 505 : Nat) : ℚ) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      exact (hsq.trans (hrow_le r hr)).trans_eq hrhs
    have hq : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ≤ ((2 ^ 505 : Nat) : ℚ) := by
      nlinarith only [hle, show (0 : ℚ) ≤ ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) by positivity,
                      show (0 : ℚ) ≤ ((2 ^ 505 : Nat) : ℚ) by positivity]
    exact Nat.cast_le.mp hq
  have hD_err : ∀ r (hr : r < k), (9999999 / 10000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * gsSqQ R r hr := fun r hr => by
    have he := inv.hD_err r hr
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    have h8 : (8 : ℚ) ^ r / (2 : ℚ) ^ FP_P ≤ 1 / 10000000 := by
      rw [div_le_div_iff₀ h2P_pos (by norm_num)]
      calc (8 : ℚ) ^ r * 10000000 ≤ (8 : ℚ) ^ 1024 * (2 : ℚ) ^ 24 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num) (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 3096 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 4096 := q_pow2_le (by decide)
        _ = 1 * (2 : ℚ) ^ FP_P := by rw [one_mul]; rfl
    have hab := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right h8 hgs_pos.le))
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  have hD_rng : ∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 3650 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 5096 := fun r hr => by
    have hpos := (fp_D_pos inv hr).2
    have hlo1 := (hD_err r hr).1
    have hhi1 := (hD_err r hr).2
    have hlo : (2 : ℚ) ^ 3650 < (D r : ℚ) := by
      have h1 : (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 445) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P :=
        (mul_le_mul_of_nonneg_left (hm_gs r hr) (by norm_num)).trans hlo1
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (2 : ℚ) ^ 3650 < (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 445) * (2 : ℚ) ^ FP_P := by
        change (2 : ℚ) ^ 3650 < (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 445) * (2 : ℚ) ^ 4096
        rw [show (4096 : Nat) = 445 + 1 + 3650 by decide, pow_add, pow_add, pow_one]
        have ha_pos : (0 : ℚ) < (2 : ℚ) ^ 445 := by positivity
        have hlo_pos : (0 : ℚ) < (2 : ℚ) ^ 3650 := by positivity
        have hcancel : (1 / (2 : ℚ) ^ 445) * ((2 : ℚ) ^ 445 * 2 * (2 : ℚ) ^ 3650) = 2 * (2 : ℚ) ^ 3650 := by
          field_simp [ha_pos.ne']
        rw [mul_assoc, hcancel]
        calc (2 : ℚ) ^ 3650 = 1 * (2 : ℚ) ^ 3650 := (one_mul _).symm
          _ < ((9999999 / 10000000 : ℚ) * 2) * (2 : ℚ) ^ 3650 :=
              mul_lt_mul_of_pos_right (by norm_num) hlo_pos
          _ = (9999999 / 10000000 : ℚ) * (2 * (2 : ℚ) ^ 3650) := mul_assoc _ _ _
      exact h3.trans_le h2
    have hhi : (D r : ℚ) < (2 : ℚ) ^ 5096 := by
      have h1 : (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 999 :=
        hhi1.trans (mul_le_mul_of_nonneg_left (hM_gs r hr) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 999 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 5096 := by
        change (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 5096
        rw [show (5096 : Nat) = 1 + 999 + 4096 by decide, pow_add, pow_add, pow_one]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096 := by positivity
        calc (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096
            = (10000001 / 10000000 : ℚ) * ((2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096) := mul_assoc _ _ _
          _ < 2 * ((2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096) := mul_lt_mul_of_pos_right (by norm_num) hpos
          _ = 2 * (2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096 := (mul_assoc _ _ _).symm
      exact h2.trans_lt h3
    exact ⟨hpos, hlo, hhi⟩
  exact ⟨hM_gs, hm_gs, hrow_le, hrmax, hD_err, hD_rng⟩

-- =====================================================================
-- 4. Unified Runtime-`q` (`2 ≤ q ≤ 96`) `fpRTop`, `fpQ128`, & `TryArithBounds`
-- =====================================================================

private theorem mk_fpRTop_pos {P : Nat} {D : Nat → Int} {a q : Nat} (hq1 : 1 ≤ q)
    (hD_pos : ∀ j < q, 0 < D (a + j)) : 0 < fpRTop P D a q := by
  unfold fpRTop fpPadRem
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have h1 : (0 : ℝ) < (fpRem0 (D a) : ℝ) := (Int.cast_pos (R := ℝ)).mpr (lt_trans hDa_pos (fpRem0_gt hDa_pos))
  have h2 : 0 ≤ ∑ j ∈ Finset.range q, fpDelta P (D (a + j)) := Finset.sum_nonneg fun j hj => by
    unfold fpDelta
    have hDj : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
    exact add_nonneg (div_nonneg hDj.le (pow_nonneg (by norm_num) P)) zero_le_one
  linarith only [h1, h2]

private theorem block96_rtop_and_q128 {D : Nat → Int} {a q : Nat} {R_cap : Nat}
    (hq1 : 1 ≤ q) (hq96 : q ≤ 96) (hR_cap : R_cap = 227 ∨ R_cap = 73)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hDa_lo : (2 : ℚ) ^ 3650 < (D a : ℚ))
    (hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 5548)
    (hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2) :
    0 < fpRTop FP_P D a q ∧
    fpRTop FP_P D a q ≤ (1002 / 1000 : ℝ) * (D a : ℝ) ∧
    (∀ r < q, Real.sqrt (fpRTop FP_P D a q / (D (a + r) : ℝ)) ≤ (228000 : ℝ) / 1000) ∧
    (∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2) ∧
    (∀ r < q, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
      fpQ128 rem (D (a + r)) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < ((R_cap + 1 : Nat) : Int) * (2 : Int) ^ 64) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have hrem0_Q : (fpRem0 (D a) : ℚ) ≤ (10011 / 10000 : ℚ) * (D a : ℚ) := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h10k : (10000 : ℚ) < (D a : ℚ) :=
      (lt_of_lt_of_le (by norm_num : (10000 : ℚ) < (2 : ℚ) ^ 14) (q_pow2_le (by decide : 14 ≤ 3650))).trans hDa_lo
    linarith only [h1, h10k]
  have hRtop_pos : 0 < fpRTop FP_P D a q := by
    generalize FP_P = P; exact mk_fpRTop_pos hq1 hD_pos
  have hRtop_le : fpRTop FP_P D a q ≤ (10012 / 10000 : ℝ) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have hsum_le : ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 1460 : ℚ) : ℝ) := by
      have hterm : ∀ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 1453 : ℚ) : ℝ) := fun j hj => by
        unfold fpDelta
        have hdivQ : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P + 1 ≤ (2 : ℚ) ^ 1453 := by
          have hdiv : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 1452 := by
            rw [div_lt_iff₀ h2P_pos]
            have hpow : (2 : ℚ) ^ 1452 * (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 5548 := by
              change (2 : ℚ) ^ 1452 * (2 : ℚ) ^ 4096 = (2 : ℚ) ^ 5548; rw [← pow_add]
            rw [hpow]; exact hD_up j (Finset.mem_range.mp hj)
          have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1452 := one_le_pow₀ (by norm_num)
          have h129 : (2 : ℚ) ^ 1452 + (2 : ℚ) ^ 1452 = (2 : ℚ) ^ 1453 := by rw [← two_mul, ← pow_succ']
          rw [← h129]; exact add_le_add hdiv.le h1
        have h' := Rat.cast_le (K := ℝ).mpr hdivQ
        rwa [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P, Rat.cast_one] at h'
      have hq96_Q : (q : ℚ) * (2 : ℚ) ^ 1453 ≤ (2 : ℚ) ^ 1460 := by
        have hqQ : (q : ℚ) ≤ (2 : ℚ) ^ 7 := by exact_mod_cast (show q ≤ 2 ^ 7 by omega)
        calc (q : ℚ) * (2 : ℚ) ^ 1453 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 1453 :=
              mul_le_mul_of_nonneg_right hqQ (by positivity)
          _ = (2 : ℚ) ^ 1460 := by rw [← pow_add]
      calc ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
          ≤ ∑ _j ∈ Finset.range q, (((2 : ℚ) ^ 1453 : ℚ) : ℝ) := Finset.sum_le_sum hterm
        _ = (q : ℝ) * (((2 : ℚ) ^ 1453 : ℚ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((2 : ℚ) ^ 1460 : ℚ) : ℝ) := by
            have h' := Rat.cast_le (K := ℝ).mpr hq96_Q
            rwa [Rat.cast_mul, Rat.cast_natCast] at h'
    have hrem0_R : (fpRem0 (D a) : ℝ) ≤ (10011 / 10000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hrem0_Q
      rwa [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
    have hpad_Q : (2 : ℚ) ^ 1460 ≤ (1 / 10000 : ℚ) * (D a : ℚ) := by
      have h1 : (2 : ℚ) ^ 1460 * 10000 ≤ (2 : ℚ) ^ 3650 :=
        calc (2 : ℚ) ^ 1460 * 10000 ≤ (2 : ℚ) ^ 1460 * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = (2 : ℚ) ^ 1474 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 3650 := q_pow2_le (by decide)
      have h2 : (2 : ℚ) ^ 1460 * 10000 < (D a : ℚ) := h1.trans_lt hDa_lo
      have h3 := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1 / 10000)
      have hl : (1 / 10000 : ℚ) * ((2 : ℚ) ^ 1460 * 10000) = (2 : ℚ) ^ 1460 := by
        rw [mul_comm ((2 : ℚ) ^ 1460), ← mul_assoc, show (1 / 10000 : ℚ) * 10000 = 1 by norm_num, one_mul]
      rw [hl] at h3; exact h3.le
    have hpad_R : (((2 : ℚ) ^ 1460 : ℚ) : ℝ) ≤ (1 / 10000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hpad_Q
      rwa [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h'
    calc (fpRem0 (D a) : ℝ) + ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
        ≤ (10011 / 10000 : ℝ) * (D a : ℝ) + (1 / 10000 : ℝ) * (D a : ℝ) :=
          add_le_add hrem0_R (hsum_le.trans hpad_R)
      _ = (10012 / 10000 : ℝ) * (D a : ℝ) := by ring
  have hRtop_1002 : fpRTop FP_P D a q ≤ (1002 / 1000 : ℝ) * (D a : ℝ) := by
    have hDaR : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast hDa_pos
    linarith only [hRtop_le, hDaR]
  have hrem_rat : ∀ r < q, (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    calc (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ)
        ≤ ((10011 / 10000 : ℚ) * (D a : ℚ)) / (D (a + r) : ℚ) := div_le_div_of_nonneg_right hrem0_Q hDr_Q.le
      _ = (10011 / 10000 : ℚ) * ((D a : ℚ) / (D (a + r) : ℚ)) := by ring
      _ ≤ (10011 / 10000 : ℚ) * ((1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hratio r hr) (by norm_num)
      _ ≤ (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 := by
          have : (0 : ℚ) ≤ (R_cap : ℚ) ^ 2 := by positivity
          nlinarith only [this]
  have hRc_227 : (R_cap : ℝ) ≤ 227 := by rcases hR_cap with rfl | rfl <;> norm_num
  have habound : ∀ r < q, Real.sqrt (fpRTop FP_P D a q / (D (a + r) : ℝ)) ≤ (228000 : ℝ) / 1000 := fun r hr => by
    have hDr_R : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
    rw [Real.sqrt_le_left (by positivity)]
    have hrat_R : (D a : ℝ) / (D (a + r) : ℝ) ≤ (1000001 / 999999 : ℝ) * (R_cap : ℝ) ^ 2 := by
      have h' := Rat.cast_le (K := ℝ).mpr (hratio r hr)
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using h'
    have hR2 : (R_cap : ℝ) ^ 2 ≤ 227 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hRc_227 2
    calc fpRTop FP_P D a q / (D (a + r) : ℝ)
        ≤ ((10012 / 10000 : ℝ) * (D a : ℝ)) / (D (a + r) : ℝ) := div_le_div_of_nonneg_right hRtop_le hDr_R.le
      _ = (10012 / 10000 : ℝ) * ((D a : ℝ) / (D (a + r) : ℝ)) := by ring
      _ ≤ (10012 / 10000 : ℝ) * ((1000001 / 999999 : ℝ) * 227 ^ 2) :=
          mul_le_mul_of_nonneg_left (hrat_R.trans (mul_le_mul_of_nonneg_left hR2 (by norm_num))) (by norm_num)
      _ ≤ ((228000 : ℝ) / 1000) ^ 2 := by norm_num
  have hU_sq : ∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤
      ((R_cap + 1 : Nat) : ℚ) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hDr_ge1 : (1 : ℚ) ≤ (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hsplit : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) =
        (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) + 1 / (2 : ℚ) ^ FP_P + 1 / (D (a + r) : ℚ) := by
      field_simp [hDr_Q.ne', h2P_pos.ne']
    rw [hsplit]
    have h1 := hrem_rat r hr
    have h2 : 1 / (2 : ℚ) ^ FP_P ≤ 1 := (div_le_one h2P_pos).mpr (one_le_pow₀ (by norm_num))
    have h3 : 1 / (D (a + r) : ℚ) ≤ 1 := (div_le_one hDr_Q).mpr hDr_ge1
    have h4 : (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 + 2 ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
      rcases hR_cap with rfl | rfl <;> norm_num
    linarith only [h1, h2, h3, h4]
  have hq128 : ∀ r < q, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
      fpQ128 rem (D (a + r)) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < ((R_cap + 1 : Nat) : Int) * (2 : Int) ^ 64 := by
    intro r hr rem hrem_p hrem_le
    have hDr_pos := hD_pos r hr
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hDr_pos
    have hrem_div : (rem : ℚ) / (D (a + r) : ℚ) ≤ (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hrem_le) hDr_Q.le).trans (hrem_rat r hr)
    have hdiv_lt : (rem : ℚ) / (D (a + r) : ℚ) < ((R_cap + 1 : Nat) : ℚ) ^ 2 - 1 := by
      have h4 : (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 < ((R_cap + 1 : Nat) : ℚ) ^ 2 - 1 := by
        rcases hR_cap with rfl | rfl <;> norm_num
      exact hrem_div.trans_lt h4
    have hmul : (rem * (2 : Int) ^ 128) / D (a + r) < (((R_cap + 1 : Nat) : Int) ^ 2 - 1) * (2 : Int) ^ 128 := by
      have hdiv_le : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) * (D (a + r) : ℚ) ≤ (rem : ℚ) * (2 : ℚ) ^ 128 := by
        have hI := Int.ediv_mul_le (rem * (2 : Int) ^ 128) hDr_pos.ne'
        have hQ := Int.cast_le (R := ℚ).mpr hI
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hQ
      have hq_lt : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) <
          ((((R_cap + 1 : Nat) : ℚ) ^ 2 - 1) * (2 : ℚ) ^ 128) := by
        have hstep : (((rem * (2 : Int) ^ 128) / D (a + r) : Int) : ℚ) ≤ ((rem : ℚ) / (D (a + r) : ℚ)) * (2 : ℚ) ^ 128 := by
          have hle := (le_div_iff₀ hDr_Q).mpr hdiv_le
          have heq : (rem : ℚ) * (2 : ℚ) ^ 128 / (D (a + r) : ℚ) = ((rem : ℚ) / (D (a + r) : ℚ)) * (2 : ℚ) ^ 128 := by ring
          linarith only [hle, heq]
        exact hstep.trans_lt (mul_lt_mul_of_pos_right hdiv_lt (by positivity))
      exact_mod_cast hq_lt
    have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
      Int.ediv_nonneg (mul_nonneg hrem_p.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_pos.le
    have hq_nat : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat < ((R_cap + 1) ^ 2 - 1) * 2 ^ 128 := by
      have hcast : (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) <
          ((((R_cap + 1) ^ 2 - 1) * 2 ^ 128 : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hnn]
        have h1 : 1 ≤ (R_cap + 1) ^ 2 := Nat.one_le_pow 2 (R_cap + 1) (Nat.succ_pos _)
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
        exact hmul
      exact Int.ofNat_lt.mp hcast
    have hq128_lt_sq : fpQ128 rem (D (a + r)) < ((R_cap + 1) * 2 ^ 64 - 1) ^ 2 := by
      unfold fpQ128
      have hstep : ((R_cap + 1) ^ 2 - 1) * 2 ^ 128 + 1 ≤ ((R_cap + 1) * 2 ^ 64 - 1) ^ 2 := by
        rcases hR_cap with rfl | rfl <;> decide
      omega
    have hq256 : fpQ128 rem (D (a + r)) < 2 ^ 256 := by
      have h1 : ((R_cap + 1) * 2 ^ 64 - 1) ^ 2 < 2 ^ 256 := by rcases hR_cap with rfl | rfl <;> decide
      exact hq128_lt_sq.trans h1
    have hrad : fpRad64 rem (D (a + r)) < ((R_cap + 1 : Nat) : Int) * (2 : Int) ^ 64 := by
      unfold fpRad64
      have hsq : Nat.sqrt (fpQ128 rem (D (a + r))) < (R_cap + 1) * 2 ^ 64 - 1 := by
        rw [Nat.sqrt_lt']; simpa only [sq] using hq128_lt_sq
      have hpos : 1 ≤ (R_cap + 1) * 2 ^ 64 := by rcases hR_cap with rfl | rfl <;> decide
      have hnat : Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < (R_cap + 1) * 2 ^ 64 := by omega
      exact_mod_cast hnat
    exact ⟨hq256, hrad⟩
  exact ⟨hRtop_pos, hRtop_1002, habound, hU_sq, hq128⟩

private theorem block96_tail_try_ok {MU : Nat → Nat → Int} {D : Nat → Int} {a q r : Nat}
    {x : Nat → Int} {rem : Int} {R_cap : Nat} {B_sj : Int}
    (hr : r < q) (_hq96 : q ≤ 96) (hR_cap : R_cap = 227 ∨ R_cap = 73)
    (_hB_sj_nn : 0 ≤ B_sj) (hB_sj_le : B_sj ≤ 4500000000000000000)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 5548)
    (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 5549)
    (hrem_p : 0 < rem) (hrem_le : rem ≤ fpRem0 (D a))
    (hrad_lt : fpRad64 rem (D (a + r)) < ((R_cap + 1 : Nat) : Int) * (2 : Int) ^ 64)
    (hx_fit : ∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62)
    (hprod_fit : ∀ t, r < t → t < q → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hpart_fit : ∀ m, r + 1 ≤ m → m ≤ q →
      |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hsj_le : |fpSj MU a r q x| ≤ B_sj * (2 : Int) ^ FP_P) :
    (∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62) ∧
    (∀ t, r < t → t < q → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ m, r + 1 ≤ m → m ≤ q →
      |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r q x)| < 2 ^ 127 - 2 ^ 125 ∧
    (-(2 ^ 62 : Int) ≤ fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < 2 ^ 62) ∧
    (∀ xr : Int, fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ≤ xr →
      xr ≤ fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) →
      TryArithBounds (fpSj MU a r q x) xr (D (a + r)) rem) := by
  have hP_split : (2 : Int) ^ FP_P = (2 : Int) ^ 64 * (2 : Int) ^ (FP_P - 64) := by
    rw [← pow_add, show 64 + (FP_P - 64) = FP_P by decide]
  have h2sh_pos : (0 : Int) < (2 : Int) ^ (FP_P - 64) := pow_pos (by decide) _
  have h264_pos : (0 : Int) < (2 : Int) ^ 64 := by decide
  have hsj64_le : |fpSj64 FP_P (fpSj MU a r q x)| ≤ B_sj * (2 : Int) ^ 64 + 1 := by
    unfold fpSj64
    have hmul : |fpSj MU a r q x| ≤ (B_sj * (2 : Int) ^ 64) * (2 : Int) ^ (FP_P - 64) := by
      rw [mul_assoc, ← hP_split]; exact hsj_le
    have hab := abs_le.mp hmul
    have hhi : fpSj MU a r q x / (2 : Int) ^ (FP_P - 64) ≤ B_sj * (2 : Int) ^ 64 := by
      have := Int.ediv_le_ediv h2sh_pos hab.2
      rwa [Int.mul_ediv_cancel _ h2sh_pos.ne'] at this
    have hlo : -(B_sj * (2 : Int) ^ 64 + 1) ≤ fpSj MU a r q x / (2 : Int) ^ (FP_P - 64) := by
      have h1 : (-(B_sj * (2 : Int) ^ 64)) * (2 : Int) ^ (FP_P - 64) ≤ fpSj MU a r q x := by
        simpa [neg_mul] using hab.1
      have h2 := Int.ediv_le_ediv h2sh_pos h1
      rw [Int.mul_ediv_cancel _ h2sh_pos.ne'] at h2
      omega
    exact abs_le.mpr ⟨hlo, by omega⟩
  have hsj64_lt : |fpSj64 FP_P (fpSj MU a r q x)| < 2 ^ 127 - 2 ^ 125 := by
    have hbound : B_sj * (2 : Int) ^ 64 + 1 < 2 ^ 127 - 2 ^ 125 := by
      have h1 : (4500000000000000000 : Int) * (2 : Int) ^ 64 + 1 < 2 ^ 127 - 2 ^ 125 := by decide
      have h2 : B_sj * (2 : Int) ^ 64 ≤ 4500000000000000000 * (2 : Int) ^ 64 :=
        mul_le_mul_of_nonneg_right hB_sj_le h264_pos.le
      omega
    exact lt_of_le_of_lt hsj64_le hbound
  have hiv_bnd : -(2 ^ 62 - 1 : Int) ≤ fpLo FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHi FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < 2 ^ 62 := by
    have hRc228 : ((R_cap + 1 : Nat) : Int) ≤ 228 := by rcases hR_cap with rfl | rfl <;> decide
    have hrad_228 : fpRad64 rem (D (a + r)) < 228 * (2 : Int) ^ 64 :=
      lt_of_lt_of_le hrad_lt (mul_le_mul_of_nonneg_right hRc228 h264_pos.le)
    have htot : (B_sj + 230) * (2 : Int) ^ 64 < (2 ^ 62 - 2 : Int) * (2 : Int) ^ 64 := by
      have h1 : B_sj + 230 < 2 ^ 62 - 2 := by omega
      exact mul_lt_mul_of_pos_right h1 h264_pos
    have h2_64 : (2 : Int) ≤ (2 : Int) ^ 64 := by decide
    have hab64 := abs_le.mp hsj64_le
    unfold fpLo fpHi
    constructor
    · have hlo_num : (-(2 ^ 62 - 1 : Int)) * (2 : Int) ^ 64 ≤
          -fpSj64 FP_P (fpSj MU a r q x) - fpRad64 rem (D (a + r)) - 1 := by
        linarith only [hab64.2, hrad_228, htot, h2_64]
      have h := Int.ediv_le_ediv h264_pos hlo_num
      rwa [Int.mul_ediv_cancel _ h264_pos.ne'] at h
    · have hhi_num : -fpSj64 FP_P (fpSj MU a r q x) + fpRad64 rem (D (a + r)) <
          (2 ^ 62 - 1 : Int) * (2 : Int) ^ 64 := by
        linarith only [hab64.1, hrad_228, htot, h2_64]
      have h := (Int.ediv_lt_iff_lt_mul h264_pos).mpr hhi_num
      omega
  refine ⟨hx_fit, hprod_fit, hpart_fit, hsj64_lt, ⟨by linarith only [hiv_bnd.1], hiv_bnd.2⟩, fun xr hxr1 hxr2 => ?_⟩
  have hxr_abs : |xr| < (2 : Int) ^ 62 := abs_lt.mpr ⟨by linarith only [hiv_bnd.1, hxr1], by linarith only [hiv_bnd.2, hxr2]⟩
  have hsj_lt4158 : |fpSj MU a r q x| < (2 : Int) ^ 4158 := by
    have hB_lt : B_sj < (2 : Int) ^ 62 := by omega
    calc |fpSj MU a r q x| ≤ B_sj * (2 : Int) ^ FP_P := hsj_le
      _ < (2 : Int) ^ 62 * (2 : Int) ^ 4096 := mul_lt_mul_of_pos_right hB_lt (pow_pos (by decide) 4096)
      _ = (2 : Int) ^ 4158 := by rw [← pow_add]
  have hu_lt : |fpSj MU a r q x + xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 4159 := by
    have h1 : |xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 4158 := by
      rw [abs_mul, abs_of_pos (pow_pos (by decide : (0 : Int) < 2) FP_P)]
      calc |xr| * (2 : Int) ^ FP_P < (2 : Int) ^ 62 * (2 : Int) ^ 4096 :=
            mul_lt_mul_of_pos_right hxr_abs (pow_pos (by decide) 4096)
        _ = (2 : Int) ^ 4158 := by rw [← pow_add]
    have hsum : (2 : Int) ^ 4158 + (2 : Int) ^ 4158 = (2 : Int) ^ 4159 := by rw [← two_mul, ← pow_succ']
    exact (abs_add_le _ _).trans_lt ((add_lt_add hsj_lt4158 h1).trans_eq hsum)
  have hu2_lt : ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P <
      (2 : Int) ^ 4222 := by
    have hsq_lt : (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) <
        (2 : Int) ^ 8318 := by
      have hpow : ((2 : Int) ^ 4159) * ((2 : Int) ^ 4159) = (2 : Int) ^ 8318 := by rw [← pow_add]
      rw [← hpow]; exact mul_self_lt_of_abs_lt hu_lt
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
      have hpow : (2 : Int) ^ 4222 * (2 : Int) ^ FP_P = (2 : Int) ^ 8318 := by
        rw [← pow_add, show 4222 + FP_P = 8318 by decide]
      rw [hpow]; exact hsq_lt)
  have hterm_lt : fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 5674 := by
    unfold fpTerm
    have hDr_pos := hD_pos r hr
    have hDr_lt := hD_up_I r hr
    have hnn : 0 ≤ ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P :=
      Int.ediv_nonneg (mul_self_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
    have hprod_lt : (((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P) *
        D (a + r) < (2 : Int) ^ 9770 := by
      calc _ < (2 : Int) ^ 4222 * (2 : Int) ^ 5548 := mul_lt_mul'' hu2_lt hDr_lt hnn hDr_pos.le
        _ = (2 : Int) ^ 9770 := by rw [← pow_add]
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
      have hpow : (2 : Int) ^ 5674 * (2 : Int) ^ FP_P = (2 : Int) ^ 9770 := by
        rw [← pow_add, show 5674 + FP_P = 9770 by decide]
      rw [hpow]; exact hprod_lt)
  have hterm_nn : 0 ≤ fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr := fpTerm_nonneg (hD_pos r hr)
  have htb : fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ (64 * FP_L_W - 1) :=
    lt_trans hterm_lt (int_pow2_lt (by decide))
  have hrb : rem < (2 : Int) ^ (64 * FP_L_W - 1) :=
    lt_trans (lt_of_le_of_lt hrem_le hrem0_lt) (int_pow2_lt (by decide))
  exact {
    hu_bnd := lt_trans hu_lt (int_pow2_lt (by decide))
    hu2_bnd := lt_trans hu2_lt (int_pow2_lt (by decide))
    hterm_bnd := htb
    hrem_lo := by linarith only [hrem_p, htb]
    hrem_hi := by linarith only [hrb, hterm_nn]
  }

-- =====================================================================
-- 5. Exact 20-Line Dual Suffix & Shift Bound via `dual_perturbation_identity`
-- =====================================================================

private theorem fwdSub_congr_prefix (L : Nat → Nat → ℝ) {u v : Nat → ℝ} {i : Nat}
    (h : ∀ j < i, u j = v j) : ∀ j < i, fwdSub L u j = fwdSub L v j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rw [fwdSub, fwdSub, h j hj]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have hlj : l.val < j := Finset.mem_range.mp l.property
    rw [ih l.val hlj (by omega)]

private theorem dual_suffix_and_sj_bounds {MU : Nat → Nat → Int} {a q s : Nat} {z : Nat → Int} {R_cap : Nat}
    (hq2 : 2 ≤ q) (hq96 : q ≤ 96) (hsq : s ≤ q)
    (hR_cap : (q ≤ 37 ∧ R_cap = 227) ∨ (37 < q ∧ R_cap = 73))
    (hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P)
    (hw : ∀ u, s ≤ u → u < q →
      |(z u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℝ)) :
    (∀ u, s ≤ u → u < q → (z u).natAbs ≤ 4500) ∧
    (0 < s → |(fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ)| ≤ (4500 : ℝ) * (2 : ℝ) ^ FP_P) := by
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hP_big : (96 : ℝ) * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 1 := by
    have hq_le : (q : ℝ) ≤ 96 := by exact_mod_cast hq96
    have hR_le : (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 229 := by
      rcases hR_cap with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have hP_ge : (2 : ℝ) ^ 30 ≤ (P2I : ℝ) := by
      have hI : (2 : Int) ^ 30 ≤ P2I := by rw [hP2I_eq]; exact pow_le_pow_right₀ (by decide) (by decide)
      exact_mod_cast hI
    have heq : (96 : ℝ) * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) =
        ((96 : ℝ) * (q : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1)) / (P2I : ℝ) := by ring
    rw [heq, div_le_one h2P_pos]
    have h1 : (96 : ℝ) * (q : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 96 * 96 * 229 := by nlinarith
    have h2 : (96 : ℝ) * 96 * 229 ≤ (2 : ℝ) ^ 30 := by norm_num
    linarith only [h1, h2, hP_ge]
  have hres0 : ∀ i < q, ∀ l < i,
      |(fpDualLInv MU a i l : ℝ) / (P2I : ℝ) + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i,
          ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))| ≤
      (q : ℝ) / (P2I : ℝ) := fun i hi l hl => by
    rw [← hP_castR]; exact fpDualLInv_residual_q hi hl
  rw [hP_castR] at hmu hw
  let m : Nat := q - s
  let L_hat : Nat → Nat → ℝ := fun i j => if j < i then (fpDualLInv MU a i j : ℝ) / (P2I : ℝ) else 0
  let L : Nat → Nat → ℝ := fun i j => if j < i then (MU (a + i) (a + j) : ℝ) / (P2I : ℝ) else 0
  let u_vec : Nat → ℝ := fun i => (z (q - 1 - i) : ℝ)
  have hL_le : ∀ i < q, ∀ j < i, |L i j| ≤ 502 / 1000 := fun i hi j hj => by
    simp only [L, hj, ite_true, abs_div, abs_of_pos h2P_pos]
    rw [div_le_iff₀ h2P_pos]; simpa only [Int.cast_abs] using hmu i hi j hj
  have hres : ∀ i < q, ∀ l < i,
      |L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l| ≤ (q : ℝ) / (P2I : ℝ) := fun i hi l hl => by
    have heq : L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l =
        (fpDualLInv MU a i l : ℝ) / (P2I : ℝ) + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i, ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) := by
      simp only [L_hat, L, hl, ite_true]
      congr 1; refine Finset.sum_congr rfl fun t ht => ?_
      have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
      simp only [h2, show l < t by omega, ite_true]
    rw [heq]; exact hres0 i hi l hl
  have hsj_eq_sum : ∀ i < q,
      (fpSj (fpDualMUQ q MU a) 0 (q - 1 - i) q z : ℝ) / (P2I : ℝ) =
      ∑ j ∈ Finset.range i, L_hat i j * u_vec j := fun i hi => by
    unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_bij (fun t _ => q - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
    · intro t1 ht1 t2 ht2 h; rw [Finset.mem_Ico] at ht1 ht2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Ico] at ht
      simp only [L_hat, u_vec, fpDualMUQ, zero_add, show q - 1 - t < i by omega, ite_true,
        show q - 1 - (q - 1 - i) = i by omega, show q - 1 - (q - 1 - t) = t by omega, Int.cast_mul]
      ring
  have hfwd_le : ∀ i < m, |fwdSub L u_vec i| ≤ ((R_cap + 1 : Nat) : ℝ) + 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro him
      have hiq : i < q := by omega
      have hpid := dual_perturbation_identity L_hat L u_vec i
      have hwap : |u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j| ≤ ((R_cap + 1 : Nat) : ℝ) := by
        rw [← hsj_eq_sum i hiq]; exact hw (q - 1 - i) (by omega) (by omega)
      have herr : |∑ l ∈ Finset.range i,
          (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u_vec l| ≤ 1 := by
        calc _ ≤ ∑ l ∈ Finset.range i,
              |L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l| * |fwdSub L u_vec l| := by
              exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
          _ ≤ ∑ _l ∈ Finset.range i, (((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hli := Finset.mem_range.mp hl
              exact mul_le_mul (hres i hiq l hli) (ih l hli (by omega)) (abs_nonneg _) (by positivity)
          _ = (i : ℝ) * (((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 96 * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) := by
              have hi96 : (i : ℝ) ≤ 96 := by exact_mod_cast (by omega : i ≤ 96)
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi96 (by positivity)
          _ ≤ 1 := hP_big
      have hdiff : |fwdSub L u_vec i| ≤ |u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j| +
          |(u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j) - fwdSub L u_vec i| := by
        have hrew : fwdSub L u_vec i = (u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j) +
            (-((u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j) - fwdSub L u_vec i)) := by ring
        conv_lhs => rw [hrew]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      rw [hpid] at hdiff; linarith only [hdiff, hwap, herr]
  have hsum_L_le : ∀ i < q, i ≤ m →
      |∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l| ≤
        (502 / 1000 : ℝ) * (i : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) := fun i hiq him => by
    calc _ ≤ ∑ l ∈ Finset.range i, |L i l| * |fwdSub L u_vec l| := by
          exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
      _ ≤ ∑ _l ∈ Finset.range i, ((502 / 1000 : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hli := Finset.mem_range.mp hl
          exact mul_le_mul (hL_le i hiq l hli) (hfwd_le l (by omega)) (abs_nonneg _) (by norm_num)
      _ = (i : ℝ) * ((502 / 1000 : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (502 / 1000 : ℝ) * (i : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) := by ring
  have hcap_4500 : ∀ i : Nat, i ≤ q - 1 →
      (((R_cap + 1 : Nat) : ℝ) + 1) + (502 / 1000 : ℝ) * (i : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 4500 := fun i hi => by
    rcases hR_cap with ⟨hq37, rfl⟩ | ⟨_, rfl⟩
    · have hi36 : (i : ℝ) ≤ 36 := by exact_mod_cast (by omega : i ≤ 36)
      norm_num; nlinarith only [hi36]
    · have hi95 : (i : ℝ) ≤ 95 := by exact_mod_cast (by omega : i ≤ 95)
      norm_num; nlinarith only [hi95]
  constructor
  · intro u hu1 hu2
    set i := q - 1 - u
    have him : i < m := by omega
    have hu_eq : u_vec i = fwdSub L u_vec i + ∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l :=
      (fwdSub_spec L u_vec i).symm
    have habs : |u_vec i| ≤ 4500 := by
      rw [hu_eq]
      exact (abs_add_le _ _).trans ((add_le_add (hfwd_le i him) (hsum_L_le i (by omega) (by omega))).trans (hcap_4500 i (by omega)))
    have hzu : |(z u : ℝ)| ≤ 4500 := by simpa only [u_vec, show q - 1 - i = u by omega] using habs
    have hI : ((z u).natAbs : ℝ) ≤ (4500 : Nat) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; simpa using hzu
    exact Nat.cast_le.mp hI
  · intro hs_pos
    set i := q - 1 - (s - 1)
    have him : i = m := by omega
    have hiq : i < q := by omega
    let u' : Nat → ℝ := fun j => if j < i then u_vec j else 0
    have hfwd' : ∀ j < i, fwdSub L u' j = fwdSub L u_vec j :=
      fwdSub_congr_prefix L (fun j hj => by simp [u', hj])
    have hfwd_i : fwdSub L u' i = -(∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l) := by
      rw [fwdSub, Finset.sum_attach (Finset.range i) (fun l => L i l * fwdSub L u' l)]
      simp only [u', lt_irrefl, ite_false, zero_sub]
      congr 1; refine Finset.sum_congr rfl fun l hl => by rw [hfwd' l (Finset.mem_range.mp hl)]
    have hpid := dual_perturbation_identity L_hat L u' i
    have hsum_u' : u' i + ∑ j ∈ Finset.range i, L_hat i j * u' j =
        (fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ) / (P2I : ℝ) := by
      have h1 : q - 1 - i = s - 1 := by omega
      rw [← h1, hsj_eq_sum i hiq]
      simp only [u', lt_irrefl, ite_false, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    rw [hsum_u', hfwd_i] at hpid
    have herr' : |∑ l ∈ Finset.range i,
        (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u' l| ≤ 1 := by
      calc _ ≤ ∑ l ∈ Finset.range i,
            |L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l| * |fwdSub L u' l| := by
            exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
        _ ≤ ∑ _l ∈ Finset.range i, (((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hli := Finset.mem_range.mp hl
            rw [hfwd' l hli]
            exact mul_le_mul (hres i hiq l hli) (hfwd_le l (by omega)) (abs_nonneg _) (by positivity)
        _ = (i : ℝ) * (((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 96 * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) := by
            have hi96 : (i : ℝ) ≤ 96 := by exact_mod_cast (by omega : i ≤ 96)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi96 (by positivity)
        _ ≤ 1 := hP_big
    have hdiv_le : |(fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ) / (P2I : ℝ)| ≤ 4500 := by
      have heq : (fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ) / (P2I : ℝ) =
          -(∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l) +
          ∑ l ∈ Finset.range i, (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u' l := by
        linarith only [hpid]
      rw [heq]
      have htri := abs_add_le (-(∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l))
        (∑ l ∈ Finset.range i, (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u' l)
      rw [abs_neg] at htri
      have hL := hsum_L_le i hiq (by omega)
      have hcap := hcap_4500 i (by omega)
      have hRnn : (0 : ℝ) ≤ ((R_cap + 1 : Nat) : ℝ) := Nat.cast_nonneg _
      linarith only [htri, hL, herr', hcap, hRnn]
    rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at hdiv_le
    rwa [hP_castR]

-- =====================================================================
-- 6. Runtime-`q` Primal & Dual `FPEnumArithOk`, `DualSetupArithOk`, & Precision
-- =====================================================================

private theorem fpRho_e0_eq {MU : Nat → Nat → Int} {D : Nat → Int} {a q : Nat} (hq1 : 1 ≤ q) :
    fpRho FP_P MU D a q (fun t => if t = 0 then 1 else 0) = D a := by
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have h2P_ne : (2 : Int) ^ FP_P ≠ 0 := (pow_pos (by decide : (0 : Int) < 2) FP_P).ne'
  unfold fpRho fpTailRho
  rw [Nat.Ico_zero_eq_range, Finset.sum_eq_single 0]
  · have hsj0 : fpSj MU a 0 q e0 = 0 := by
      unfold fpSj
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      simp only [e0, show t ≠ 0 by omega, ite_false, zero_mul]
    simp only [Nat.add_zero, hsj0, fpTerm, e0, ite_true, one_mul, zero_add]
    rw [Int.mul_ediv_cancel_left _ h2P_ne, Int.mul_ediv_cancel_left _ h2P_ne]
  · intro r _ hne
    have hsjr : fpSj MU a r q e0 = 0 := by
      unfold fpSj
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      simp only [e0, show t ≠ 0 by omega, ite_false, zero_mul]
    simp [fpTerm, hsjr, e0, hne]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem rowSqQ_le_of_rowMax {k : Nat} {R : Fin k → Fin k → Int} {M : Nat}
    (hkN : k ≤ 1024) {r : Nat} (hr : r < k) (hm : rowMax k (fromFinRow k R) r ≤ M) :
    rowSqQ R r hr ≤ (1024 : ℚ) * (M : ℚ) ^ 2 := by
  rw [rowSqQ_eq_sum]
  have hsum : ∑ c : Fin k, (R ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, (M : ℚ) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : (fromFinRow k R r c.val).natAbs ≤ M := (natAbs_le_rowMax c.isLt).trans hm
    simp only [fromFinRow, hr, c.isLt, and_self, dite_true] at h1
    have h2 : |(R ⟨r, hr⟩ c : ℚ)| ≤ (M : ℚ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkQ : (k : ℚ) ≤ 1024 := by exact_mod_cast hkN
  exact hsum.trans (mul_le_mul_of_nonneg_right hkQ (by positivity))

private theorem gsRatio_to_gsSqQ_le {k i j R_cap : Nat} {R : Fin k → Fin k → Int}
    (hi : i < k) (hj : j < k) (hdet : (Matrix.of R).det ≠ 0) (hRpos : 0 < R_cap)
    (hg : (1 / ((R_cap : ℝ) ^ 2)) ≤ gsSqR R j / gsSqR R i) :
    gsSqQ R i hi ≤ (R_cap : ℚ) ^ 2 * gsSqQ R j hj := by
  have hgR : (((1 : ℚ) / (R_cap : ℚ) ^ 2 : ℚ) : ℝ) ≤ ((gsSqQ R j hj / gsSqQ R i hi : ℚ) : ℝ) := by
    rw [gsSqR_eq R hj, gsSqR_eq R hi] at hg
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast] using hg
  have hgQ : (1 : ℚ) / (R_cap : ℚ) ^ 2 ≤ gsSqQ R j hj / gsSqQ R i hi := Rat.cast_le.mp hgR
  have hgi := (bStar_props R hdet i hi).2.1
  have hR_posQ : (0 : ℚ) < (R_cap : ℚ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hR_posQ hgi] at hgQ
  linarith only [hgQ]

private theorem mkPrimalEnumArith1024 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) :
    FPEnumArithOk MU D a (a + q) (fun _ => 228000) ∧
    fpRTop FP_P D a q ≤ (1002 / 1000 : ℝ) * (D a : ℝ) ∧
    1000 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ (x : Nat → Int), fpRho FP_P MU D a q x < fpRem0 (D a) →
      (∀ t < q, |(x t : ℚ)| < (2 : ℚ) ^ 62) ∧ ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 64) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq96 : q ≤ 96 := hqK
  have hsub : a + q - a = q := by omega
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hDa_lo : (2 : ℚ) ^ 3650 < (D a : ℚ) := (hb.2.2.2.2.2 a (by omega)).2.1
  have hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 5548 := fun j hj =>
    (hb.2.2.2.2.2 (a + j) (by omega)).2.2.trans (q_pow2_lt (by decide : 5096 < 5548))
  have hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 5548 := fun j hj => int_lt_pow2_of_rat_lt (hD_up j hj)
  let R_cap : Nat := if q ≤ 37 then 227 else 73
  have hR_cap : R_cap = 227 ∨ R_cap = 73 := by dsimp only [R_cap]; split_ifs <;> simp
  have hgs_ratioQ : ∀ j (hj : j < q), gsSqQ R a (by omega) ≤ (R_cap : ℚ) ^ 2 * gsSqQ R (a + j) (by omega) := fun j hj => by
    refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by rcases hR_cap with h | h <;> omega) ?_
    have hg := hgslo j hj
    dsimp only [R_cap]; unfold gsLoBound at hg
    split_ifs at hg ⊢ <;> simpa only [Nat.cast_ofNat] using hg
  have hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 := fun j hj => by
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hD_pos j hj
    rw [div_le_iff₀ hDj_Q]
    have h0 := (hb.2.2.2.2.1 a (by omega)).2
    have hj_lo := (hb.2.2.2.2.1 (a + j) (by omega)).1
    have h0' : (D a : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P := by
      have := mul_le_mul_of_nonneg_right h0 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hj' : (9999999 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + j) : ℚ) := by
      have := mul_le_mul_of_nonneg_right hj_lo h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hgs := hgs_ratioQ j hj
    have hcoef : (10000001 / 10000000 : ℚ) ≤ (1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ) := by norm_num
    have hmul : (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) ≤
        ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * ((R_cap : ℚ) ^ 2 * gsSqQ R (a + j) (by omega)) :=
      mul_le_mul hcoef hgs (bStar_props R inv.hdet a (by omega)).2.1.le (by positivity)
    calc (D a : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P := h0'
      _ ≤ ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * ((R_cap : ℚ) ^ 2 * gsSqQ R (a + j) (by omega)) * (2 : ℚ) ^ FP_P :=
          mul_le_mul_of_nonneg_right hmul h2P_pos.le
      _ = (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 * ((9999999 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P) := by ring
      _ ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 * (D (a + j) : ℚ) :=
          mul_le_mul_of_nonneg_left hj' (by positivity)
  have hrt := block96_rtop_and_q128 (R_cap := R_cap) (by omega) hq96 hR_cap hD_pos hDa_lo hD_up hratio
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 5549 := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h2 : (D a : ℚ) < (2 : ℚ) ^ 5548 := by simpa only [Nat.add_zero] using hD_up 0 (by omega)
    have h3 : (1001 / 1000 : ℚ) * (D a : ℚ) + 1 < (2 : ℚ) ^ 5549 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 5548 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 5548 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 5548)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
      have h2' := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1001 / 1000)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 5548 + (1 / 2 : ℚ) * (2 : ℚ) ^ 5548 < 2 * (2 : ℚ) ^ 5548 := by
        rw [← add_mul]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (5549 : Nat) = 1 + 5548 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    exact int_lt_pow2_of_rat_lt (h1.trans_lt h3)
  have hsuf_bnd : ∀ (s : Nat) (x : Nat → Int), s ≤ q → fpTailRho FP_P MU D a s q x < fpRem0 (D a) →
      (∀ t, s ≤ t → t < q → |(x t : ℚ)| < (2 : ℚ) ^ 62) ∧
      (∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 64) ∧
      ((502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ 4500000000000000000 ∨ s = 0) := by
    intro s x hsq htail
    have hu_suf : ∀ u, s ≤ u → u < q → |(x u : ℚ) + (fpSj MU a u q x : ℚ) / (2 : ℚ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℚ) := fun u hu1 hu2 => by
      have hDu_pos := hD_pos u hu2
      have hDu_Q : (0 : ℚ) < (D (a + u) : ℚ) := by exact_mod_cast hDu_pos
      have hterm_le : fpTerm FP_P (D (a + u)) (fpSj MU a u q x) (x u) ≤ fpTailRho FP_P MU D a s q x :=
        Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      have hterm_lt : (fpTerm FP_P (D (a + u)) (fpSj MU a u q x) (x u) : ℚ) < (fpRem0 (D a) : ℚ) := by
        exact_mod_cast lt_of_le_of_lt hterm_le htail
      have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj MU a u q x) (xr := x u) hDu_pos).1
      set P2 : ℚ := (2 : ℚ) ^ FP_P
      have h1 : ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2) ^ 2 * ((D (a + u) : ℚ) / P2) <
          ((fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1) / P2 := by
        have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
        have hsp : ((fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1) / P2 =
            (fpRem0 (D a) : ℚ) / P2 + ((D (a + u) : ℚ) / P2 + 1) / P2 := by ring
        linarith only [htb, hlt, hsp]
      have h2 : ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2) ^ 2 * (D (a + u) : ℚ) <
          (fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1 := by
        have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
        rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
      have hsq' : |(x u : ℚ) + (fpSj MU a u q x : ℚ) / P2| ^ 2 ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
        rw [sq_abs]; exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (hrt.2.2.2.1 u hu2)
      nlinarith only [hsq', abs_nonneg ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2),
        show (0 : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) by positivity]
    let q' := q - s
    let x' : Nat → Int := fun i => x (s + i)
    let m' : Nat → Nat → ℚ := fun t i => (MU (a + (s + t)) (a + (s + i)) : ℚ) / (2 : ℚ) ^ FP_P
    have htri := fp_tri_x_bound (q := q') (x := x') (m := m') (U := ((R_cap + 1 : Nat) : ℚ)) (by positivity)
      (fun t i hti htq => fp_mu_abs_le inv (by omega) (by omega))
      (fun i hi => by
        have hu := hu_suf (s + i) (by omega) (by omega)
        have hsum_eq : (fpSj MU a (s + i) q x : ℚ) / (2 : ℚ) ^ FP_P =
            ∑ t ∈ Finset.Ico (i + 1) q', (x' t : ℚ) * m' t i := by
          unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_bij (fun u _ => u - s) ?_ ?_ ?_ ?_
          · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
          · intro u1 hu1 u2 hu2 heq; rw [Finset.mem_Ico] at hu1 hu2; omega
          · intro t ht; rw [Finset.mem_Ico] at ht
            exact ⟨s + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; rw [Finset.mem_Ico] at hu
            simp only [x', m', show s + (u - s) = u by omega, Int.cast_mul, mul_div_assoc]
        simpa only [x', hsum_eq] using hu)
    have hsum_eq' : ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| = ∑ i ∈ Finset.Ico 0 q', |(x' i : ℚ)| := by
      refine Finset.sum_bij (fun u _ => u - s) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
      · intro u1 hu1 u2 hu2 heq; rw [Finset.mem_Ico] at hu1 hu2; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨s + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; rw [Finset.mem_Ico] at hu; simp only [x', show s + (u - s) = u by omega]
    have hgeom := htri.2 0 (Nat.zero_le _)
    rw [Nat.sub_zero, ← hsum_eq'] at hgeom
    refine ⟨fun t ht1 ht2 => ?_, ?_, ?_⟩
    · have h1 := htri.1 (t - s) (by omega)
      simp only [x', show s + (t - s) = t by omega] at h1
      by_cases hq37 : q ≤ 37
      · have hRc : R_cap = 227 := by dsimp only [R_cap]; rw [ite_eq_left hq37]
        rw [hRc] at h1
        have h2 := pow_1502_36_le (r := q' - 1 - (t - s)) (by omega)
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt (by norm_num)
      · have hRc : R_cap = 73 := by dsimp only [R_cap]; rw [ite_eq_right hq37]
        rw [hRc] at h1
        have h2 := pow_1502_95_le (r := q' - 1 - (t - s)) (by omega)
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt (by norm_num)
    · by_cases hq37 : q ≤ 37
      · have hRc : R_cap = 227 := by dsimp only [R_cap]; rw [ite_eq_left hq37]
        rw [hRc] at hgeom
        have h2 : (1502 / 1000 : ℚ) ^ q' ≤ (1502 / 1000 : ℚ) * 2292000 := by
          cases hq' : q' with
          | zero => norm_num
          | succ m => rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_1502_36_le (by omega)) (by norm_num)
        exact hgeom.trans (by linarith only [h2])
      · have hRc : R_cap = 73 := by dsimp only [R_cap]; rw [ite_eq_right hq37]
        rw [hRc] at hgeom
        have h2 : (1502 / 1000 : ℚ) ^ q' ≤ (1502 / 1000 : ℚ) * 60770000000000000 := by
          cases hq' : q' with
          | zero => norm_num
          | succ m => rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_1502_95_le (by omega)) (by norm_num)
        exact hgeom.trans (by linarith only [h2])
    · by_cases hs0 : s = 0
      · exact Or.inr hs0
      · left
        have hmul : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤
            ((R_cap + 1 : Nat) : ℚ) * ((1502 / 1000 : ℚ) ^ q' - 1) := by
          have h := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℚ) ≤ 502 / 1000)
          rwa [mul_div_cancel₀ _ (by norm_num : (502 / 1000 : ℚ) ≠ 0)] at h
        by_cases hq37 : q ≤ 37
        · have hRc : R_cap = 227 := by dsimp only [R_cap]; rw [ite_eq_left hq37]
          rw [hRc] at hmul
          have h2 := pow_1502_36_le (r := q') (by omega)
          linarith only [hmul, h2]
        · have hRc : R_cap = 73 := by dsimp only [R_cap]; rw [ite_eq_right hq37]
          rw [hRc] at hmul
          have h2 := pow_1502_95_le (r := q') (by omega)
          linarith only [hmul, h2]
  have h1000_rem0 : 1000 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    calc 1000 * fpRem0 (D a) < 1024 * (2 : Int) ^ 5549 := by
          have hpos : 0 < fpRem0 (D a) := lt_trans (hD_pos 0 (by omega)) (fpRem0_gt (hD_pos 0 (by omega)))
          exact lt_trans (by linarith only [hpos]) (mul_lt_mul_of_pos_left hrem0_lt (by decide))
      _ = (2 : Int) ^ 5559 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  refine ⟨{
    hq_pos := by omega
    hq_le := by unfold FP_MAX_Q at hqK ⊢; omega
    hmax_lt := by decide
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLW4 := by decide
    hLW_lt := by decide
    hD_pos := fun r hr => hD_pos r (by omega)
    hDa_mul1001_lt := by
      have h1 : D a < (2 : Int) ^ 5548 := by simpa only [Nat.add_zero] using hD_up_I 0 (by omega)
      have h0 : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
      calc 1001 * D a < 1024 * D a := by linarith only [h0]
        _ < 1024 * (2 : Int) ^ 5548 := mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 : Int) ^ 5558 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_sh128_lt := by
      calc fpRem0 (D a) * (2 : Int) ^ 128 < (2 : Int) ^ 5549 * (2 : Int) ^ 128 :=
            mul_lt_mul_of_pos_right hrem0_lt (pow_pos (by decide) 128)
        _ = (2 : Int) ^ 5677 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hRtop_pos := by rw [hsub]; exact hrt.1
    haBound_ok := fun r hr => by rw [hsub]; exact hrt.2.2.1 r (by omega)
    hq128_lt := fun r hr rem hrem_p hrem_le => by
      have hq := hrt.2.2.2.2 r (by omega) rem hrem_p hrem_le
      have hrad_124 : fpRad64 rem (D (a + r)) < (2 : Int) ^ 124 := by
        have hRc : ((R_cap + 1 : Nat) : Int) * (2 : Int) ^ 64 < (2 : Int) ^ 124 := by
          rcases hR_cap with h | h <;> rw [h] <;> decide
        exact hq.2.trans hRc
      exact ⟨hq.1, hrad_124⟩
    htail_ok := fun r hr x rem hrem_p hrem_eq => by
      rw [hsub] at hrem_eq ⊢
      have htail_nn : 0 ≤ fpTailRho FP_P MU D a (r + 1) q x :=
        Finset.sum_nonneg fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)
      have hrem_le_rem0 : rem ≤ fpRem0 (D a) := by linarith only [hrem_eq, htail_nn]
      have htail_lt : fpTailRho FP_P MU D a (r + 1) q x < fpRem0 (D a) := by linarith only [hrem_p, hrem_eq]
      have hs := hsuf_bnd (r + 1) x (by omega) htail_lt
      have hsj_Q : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ 4500000000000000000 :=
        hs.2.2.resolve_right (by omega)
      have hmu_le : ∀ u, r < u → u < q → |(MU (a + u) (a + r) : ℚ)| ≤ (502 / 1000 : ℚ) * (2 : ℚ) ^ FP_P := fun u hu1 hu2 => by
        have h1 := fp_mu_abs_le inv (show a + u < k by omega) (show a + r < a + u by omega)
        rwa [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      have hmu_le1 : ∀ u, r < u → u < q → |(MU (a + u) (a + r) : ℚ)| ≤ (2 : ℚ) ^ FP_P := fun u hu1 hu2 =>
        (hmu_le u hu1 hu2).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (502 / 1000 : ℚ) ≤ 1) h2P_pos.le)
      have hsj_le : |fpSj MU a r q x| ≤ 4500000000000000000 * (2 : Int) ^ FP_P := by
        have hQ : |(fpSj MU a r q x : ℚ)| ≤ 4500000000000000000 * (2 : ℚ) ^ FP_P := by
          unfold fpSj; push_cast
          calc |∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * (MU (a + t) (a + r) : ℚ)|
              ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => abs_mul _ _))
            _ ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * ((502 / 1000 : ℚ) * (2 : ℚ) ^ FP_P) :=
                Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
                  (hmu_le t (by have := (Finset.mem_Ico.mp ht).1; omega) (Finset.mem_Ico.mp ht).2) (abs_nonneg _)
            _ = ((502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (2 : ℚ) ^ FP_P := by
                rw [← Finset.sum_mul]; ring
            _ ≤ 4500000000000000000 * (2 : ℚ) ^ FP_P := mul_le_mul_of_nonneg_right hsj_Q h2P_pos.le
        exact_mod_cast hQ
      have hx_fit : ∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62 := fun t ht1 ht2 => by
        have hab := abs_lt.mp (int_abs_lt_pow2_of_rat_lt (hs.1 t (by omega) ht2))
        exact ⟨hab.1.le, hab.2⟩
      have hprod_fit : ∀ t, r < t → t < q → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1) := fun t ht1 ht2 => by
        have hQ : |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
          calc |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)|
              ≤ (2 : ℚ) ^ 62 * (2 : ℚ) ^ FP_P := mul_le_mul (hs.1 t (by omega) ht2).le (hmu_le1 t ht1 ht2) (abs_nonneg _) (by positivity)
            _ = (2 : ℚ) ^ 4158 := by rw [← pow_add]; rfl
            _ < (2 : ℚ) ^ (64 * FP_L_W - 1) := q_pow2_lt (by decide)
        have h2 : ((|x t| * |MU (a + t) (a + r)| : Int) : ℚ) < (((2 : Int) ^ (64 * FP_L_W - 1) : Int) : ℚ) := by
          rwa [Int.cast_mul, Int.cast_abs, Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
        exact Int.cast_lt.mp h2
      have hpart_fit : ∀ m, r + 1 ≤ m → m ≤ q →
          |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1) := fun m hm1 hm2 => by
        have hQ : |((∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r) : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
          rw [Int.cast_sum]
          calc |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MU (a + u) (a + r) : Int) : ℚ)|
              ≤ ∑ u ∈ Finset.Ico (r + 1) m, |(x u : ℚ)| * |(MU (a + u) (a + r) : ℚ)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ => by rw [Int.cast_mul, abs_mul]))
            _ ≤ ∑ _u ∈ Finset.Ico (r + 1) m, (2 : ℚ) ^ 4158 := by
                refine Finset.sum_le_sum fun u hu => ?_
                have hu1 := (Finset.mem_Ico.mp hu).1; have hu2 := (Finset.mem_Ico.mp hu).2
                calc |(x u : ℚ)| * |(MU (a + u) (a + r) : ℚ)|
                    ≤ (2 : ℚ) ^ 62 * (2 : ℚ) ^ FP_P :=
                      mul_le_mul (hs.1 u (by omega) (by omega)).le (hmu_le1 u (by omega) (by omega)) (abs_nonneg _) (by positivity)
                  _ = (2 : ℚ) ^ 4158 := by rw [← pow_add]; rfl
            _ = ((Finset.Ico (r + 1) m).card : ℚ) * (2 : ℚ) ^ 4158 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 4158 :=
                mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : m - (r + 1) ≤ 2 ^ 7)) (by positivity)
            _ = (2 : ℚ) ^ 4165 := by rw [← pow_add]
            _ < (2 : ℚ) ^ (64 * FP_L_W - 1) := q_pow2_lt (by decide)
        exact int_abs_lt_pow2_of_rat_lt hQ
      exact block96_tail_try_ok (R_cap := R_cap) (B_sj := 4500000000000000000) (by omega) hq96 hR_cap
        (by decide) le_rfl hD_pos hD_up_I hrem0_lt hrem_p hrem_le_rem0
        (hrt.2.2.2.2 r (by omega) rem hrem_p hrem_le_rem0).2
        hx_fit hprod_fit hpart_fit hsj_le
  }, hrt.2.1, h1000_rem0, fun x hrho => by
    have htail : fpTailRho FP_P MU D a 0 q x < fpRem0 (D a) := by simpa [fpRho] using hrho
    have hs := hsuf_bnd 0 x (Nat.zero_le q) htail
    exact ⟨fun t ht => hs.1 t (Nat.zero_le t) ht, by simpa only [Nat.Ico_zero_eq_range] using hs.2.1⟩⟩

private theorem mkDualSetupOnly1024 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    DualSetupArithOk MU D a q ∧
    (∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P) ∧
    (∀ i < q, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 57 * (2 : Int) ^ FP_P) ∧
    fpDualDQ q D a 0 = (2 : Int) ^ FP_P ∧
    (∀ r < q, 0 < fpDualDQ q D a r ∧
      (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 5548 ∧
      (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤
        (1000001 / 999999 : ℚ) * ((if q ≤ 37 then 227 else 73 : Nat) : ℚ) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq96 : q ≤ 96 := hqK
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_R : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hmu_I : ∀ i < q, ∀ j < i, |MU (a + i) (a + j)| ≤ (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := fp_mu_abs_le inv (show a + i < k by omega) (show a + j < a + i by omega)
    have h2 : |(MU (a + i) (a + j) : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      exact h1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (502 / 1000 : ℚ) ≤ 1) h2P_pos.le)
    have h3 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (((2 : Int) ^ FP_P : Int) : ℚ) := by
      rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
    exact Int.cast_le.mp h3
  have hmu_R : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P := fun i hi j hj => by
    have h1 := fp_mu_abs_le inv (show a + i < k by omega) (show a + j < a + i by omega)
    have h2 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (502 / 1000 : ℚ) * (P2I : ℚ) := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      rwa [Int.cast_abs, ← hP_castQ]
    rw [hP_castR]
    have h' := Rat.cast_le (K := ℝ).mpr h2
    rwa [Rat.cast_intCast, Int.cast_abs, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
  have hPq_R : (1000 * q : ℝ) ≤ (2 : ℝ) ^ FP_P := by
    rw [hP_castR]
    have hI : (1000 * (q : Int)) ≤ P2I := by
      rw [hP2I_eq]
      exact (by omega : (1000 * (q : Int)) ≤ (2 : Int) ^ 20).trans (pow_le_pow_right₀ (by decide) (by decide))
    have hR := Int.cast_le (R := ℝ).mpr hI
    rwa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR
  have hLinv_R := fpDualLInv_abs_le_q hmu_R hPq_R
  have hLinv_le : ∀ i < q, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 57 * (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := hLinv_R i hi j hj
    rw [hP_castR] at h1
    have hsub_lt : (301 / 200 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 57 := by
      have h301 := pow_301_200_95_lt_R (r := i - j) (by omega)
      linarith only [h301]
    have h2 : ((301 / 200 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) < (2 : ℝ) ^ 57 * (P2I : ℝ) :=
      mul_lt_mul_of_pos_right hsub_lt h2P_R
    have h3 : ((|fpDualLInv MU a i j| : Int) : ℝ) < (((2 : Int) ^ 57 * P2I : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact h1.trans_lt h2
    rw [← hP2I_eq]; exact Int.cast_lt.mp h3
  have hDD0 : fpDualDQ q D a 0 = (2 : Int) ^ FP_P := by
    unfold fpDualDQ
    have hpos := hD_pos (q - 1) (by omega)
    rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']
  let R_cap : Nat := if q ≤ 37 then 227 else 73
  have hR_cap : R_cap = 227 ∨ R_cap = 73 := by dsimp only [R_cap]; split_ifs <;> simp
  have hR_cap_q : (q ≤ 37 ∧ R_cap = 227) ∨ (37 < q ∧ R_cap = 73) := by
    by_cases h : q ≤ 37
    · exact Or.inl ⟨h, by dsimp only [R_cap]; rw [ite_eq_left h]⟩
    · exact Or.inr ⟨by omega, by dsimp only [R_cap]; rw [ite_eq_right h]⟩
  have hDD_lo_hi : ∀ r < q, 0 < fpDualDQ q D a r ∧
      (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 5548 ∧
      (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 := fun r hr => by
    set j := q - 1 - r
    have hj : j < q := by omega
    have hDj_pos := hD_pos j hj
    have hDlast_pos := hD_pos (q - 1) (by omega)
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hDj_pos
    have hDlast_Q : (0 : ℚ) < (D (a + (q - 1)) : ℚ) := by exact_mod_cast hDlast_pos
    have hgs_rat : gsSqQ R (a + j) (by omega) ≤ (R_cap : ℚ) ^ 2 * gsSqQ R (a + (q - 1)) (by omega) := by
      refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by rcases hR_cap with h | h <;> omega) ?_
      have hg := hgslo r hr
      dsimp only [R_cap]; unfold gsLoBound at hg
      split_ifs at hg ⊢ <;> simpa only [j, Nat.cast_ofNat] using hg
    have hrat_D : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) ≤ (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 := by
      rw [div_le_iff₀ hDlast_Q]
      have h1 := (hb.2.2.2.2.1 (a + j) (by omega)).2
      have h2 := (hb.2.2.2.2.1 (a + (q - 1)) (by omega)).1
      have h1' : (D (a + j) : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := by
        have := mul_le_mul_of_nonneg_right h1 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      have h2' : (9999999 / 10000000 : ℚ) * gsSqQ R (a + (q - 1)) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + (q - 1)) : ℚ) := by
        have := mul_le_mul_of_nonneg_right h2 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      calc (D (a + j) : ℚ)
          ≤ (10000001 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := h1'
        _ ≤ (10000001 / 10000000 : ℚ) * ((R_cap : ℚ) ^ 2 * gsSqQ R (a + (q - 1)) (by omega)) * (2 : ℚ) ^ FP_P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs_rat (by norm_num)) h2P_pos.le
        _ = (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 * ((9999999 / 10000000 : ℚ) * gsSqQ R (a + (q - 1)) (by omega) * (2 : ℚ) ^ FP_P) := by ring
        _ ≤ (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 * (D (a + (q - 1)) : ℚ) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
    have hD_div_up : (D (a + (q - 1)) : ℚ) / (D (a + j) : ℚ) < (2 : ℚ) ^ 1452 := by
      rw [div_lt_iff₀ hDj_Q]
      have h1 := (hb.2.2.2.2.2 (a + (q - 1)) (by omega)).2.2
      have h2 := (hb.2.2.2.2.2 (a + j) (by omega)).2.1
      calc (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 5096 := h1
        _ ≤ (2 : ℚ) ^ 5102 := q_pow2_le (by decide)
        _ = (2 : ℚ) ^ 1452 * (2 : ℚ) ^ 3650 := by rw [← pow_add]
        _ < (2 : ℚ) ^ 1452 * (D (a + j) : ℚ) := mul_lt_mul_of_pos_left h2 (by positivity)
    have hdd_eq : fpDualDQ q D a r = (D (a + (q - 1)) * (2 : Int) ^ FP_P) / D (a + j) := rfl
    have hdd_le : (fpDualDQ q D a r : ℚ) ≤ (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
      rw [hdd_eq, le_div_iff₀ hDj_Q]
      have hI := Int.ediv_mul_le (D (a + (q - 1)) * (2 : Int) ^ FP_P) hDj_pos.ne'
      have hQ := Int.cast_le (R := ℚ).mpr hI
      rwa [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hQ
    have hdd_ge : (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) - 1 < (fpDualDQ q D a r : ℚ) := by
      rw [hdd_eq, sub_lt_iff_lt_add, div_lt_iff₀ hDj_Q]
      have hlt := Int.lt_ediv_add_one_mul_self (D (a + (q - 1)) * (2 : Int) ^ FP_P) hDj_pos
      have hQ := Int.cast_lt (R := ℚ).mpr hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, Int.cast_add, Int.cast_one] at hQ
      exact hQ
    have hdd_up : (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 5548 := by
      calc (fpDualDQ q D a r : ℚ)
          ≤ ((D (a + (q - 1)) : ℚ) / (D (a + j) : ℚ)) * (2 : ℚ) ^ FP_P := by rwa [div_mul_eq_mul_div]
        _ < (2 : ℚ) ^ 1452 * (2 : ℚ) ^ 4096 := mul_lt_mul_of_pos_right hD_div_up h2P_pos
        _ = (2 : ℚ) ^ 5548 := by rw [← pow_add]
    have hdd_lo : (2 : ℚ) ^ 4076 < (fpDualDQ q D a r : ℚ) := by
      have h1 : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 19 :=
        hrat_D.trans_lt (by rcases hR_cap with h | h <;> rw [h] <;> norm_num)
      have h2 : (2 : ℚ) ^ 4077 < (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
        rw [lt_div_iff₀ hDj_Q]
        have h3 := mul_lt_mul_of_pos_left h1 hDlast_Q
        rw [mul_div_cancel₀ _ hDlast_Q.ne'] at h3
        have h4 : (2 : ℚ) ^ 4077 * (D (a + j) : ℚ) < (2 : ℚ) ^ 4077 * ((2 : ℚ) ^ 19 * (D (a + (q - 1)) : ℚ)) :=
          mul_lt_mul_of_pos_left (by linarith only [h3]) (by positivity)
        have h5 : (2 : ℚ) ^ 4077 * ((2 : ℚ) ^ 19 * (D (a + (q - 1)) : ℚ)) = (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 4096 := by
          rw [← mul_assoc, ← pow_add, mul_comm]
        exact h4.trans_eq h5
      have h6 : (2 : ℚ) ^ 4076 + 1 ≤ (2 : ℚ) ^ 4077 := by
        rw [show (4077 : Nat) = 1 + 4076 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
      exact (lt_sub_iff_add_lt.mpr (h6.trans_lt h2)).trans hdd_ge
    have hdd_pos : 0 < fpDualDQ q D a r := Int.cast_pos.mp (lt_trans (by positivity) hdd_lo)
    have hdd_rat : (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 := by
      have hdd_Q : (0 : ℚ) < (fpDualDQ q D a r : ℚ) := by exact_mod_cast hdd_pos
      rw [div_le_iff₀ hdd_Q, hDD0]
      have h1_tiny : (1 : ℚ) ≤ (1 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have h1 : (10000000 : ℚ) ≤ (2 : ℚ) ^ 4076 :=
          (by norm_num : (10000000 : ℚ) ≤ (2 : ℚ) ^ 24).trans (q_pow2_le (by decide))
        have hquot_gt : (10000000 : ℚ) < (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) :=
          h1.trans_lt (hdd_lo.trans_le hdd_le)
        linarith only [hquot_gt]
      have hdd_lo2 : (9999999 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤ (fpDualDQ q D a r : ℚ) := by
        linarith only [hdd_ge, h1_tiny]
      have hinv_rat : (2 : ℚ) ^ FP_P ≤ (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 *
          ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have hstep := mul_le_mul_of_nonneg_right hrat_D (div_nonneg (mul_nonneg hDlast_Q.le h2P_pos.le) hDj_Q.le)
        have hcancel : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) =
            (2 : ℚ) ^ FP_P := by field_simp [hDj_Q.ne', hDlast_Q.ne']
        rwa [hcancel] at hstep
      have hcoef : (10000001 / 9999999 : ℚ) ≤ (1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ) := by norm_num
      have hmul : (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤
          (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 * (fpDualDQ q D a r : ℚ) := by
        calc _ ≤ ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * (R_cap : ℚ) ^ 2 *
                ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
          _ = (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 *
                ((9999999 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ))) := by ring
          _ ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 * (fpDualDQ q D a r : ℚ) :=
              mul_le_mul_of_nonneg_left hdd_lo2 (by positivity)
      rw [Int.cast_pow, Int.cast_ofNat]
      exact hinv_rat.trans hmul
    exact ⟨hdd_pos, hdd_up, hdd_rat⟩
  have hFP_P_eq : FP_P = 4096 := rfl
  have hprod_div_le : ∀ i < q, ∀ j < i, ∀ t, j < t → t < i →
      |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 4153 := fun i hi j hj t ht1 ht2 => by
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    have h1 := hLinv_le i hi t ht2
    have h2 := hmu_I t (by omega) j ht1
    have hmul : |fpDualLInv MU a i t * MU (a + t) (a + j)| < (2 : Int) ^ 4153 * (2 : Int) ^ FP_P := by
      rw [abs_mul]
      calc |fpDualLInv MU a i t| * |MU (a + t) (a + j)|
          ≤ |fpDualLInv MU a i t| * (2 : Int) ^ FP_P := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ < (2 : Int) ^ 57 * (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := mul_lt_mul_of_pos_right h1 hdiv_pos
        _ = (2 : Int) ^ 4153 * (2 : Int) ^ FP_P := by rw [← pow_add, show 57 + FP_P = 4153 by decide]
    have hab := abs_lt.mp hmul
    have hhi : (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P < (2 : Int) ^ 4153 :=
      (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr hab.2
    have hlo : -((2 : Int) ^ 4153) ≤ (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P := by
      have hge : (-((2 : Int) ^ 4153)) * (2 : Int) ^ FP_P ≤ fpDualLInv MU a i t * MU (a + t) (a + j) := by
        rw [neg_mul]; exact hab.1.le
      have hd := Int.ediv_le_ediv hdiv_pos hge
      rwa [Int.mul_ediv_cancel _ hdiv_pos.ne'] at hd
    exact abs_le.mpr ⟨hlo, hhi.le⟩
  have hds_ok : DualSetupArithOk MU D a q := {
    hq2 := hq2
    hqK := hqK
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLmu_lt := by decide
    hPW_lt := by decide
    hLW_lt := by decide
    hMult_lt := by decide
    hConst_lt := by decide
    hK_lt := by decide
    hD_pos := hD_pos
    hD_last_sh := by
      have h1 : D (a + (q - 1)) < (2 : Int) ^ 5096 := int_lt_pow2_of_rat_lt (hb.2.2.2.2.2 (a + (q - 1)) (by omega)).2.2
      rw [hFP_P_eq]
      calc D (a + (q - 1)) * (2 : Int) ^ 4096 < (2 : Int) ^ 5096 * (2 : Int) ^ 4096 :=
            mul_lt_mul_of_pos_right h1 (pow_pos (by decide) 4096)
        _ = (2 : Int) ^ 9192 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hDualD_fit := fun r hr => lt_trans (int_lt_pow2_of_rat_lt (hDD_lo_hi r hr).2.1) (int_pow2_lt (by decide))
    hLInv_fit_MU := fun i hi j hj =>
      lt_trans (hLinv_le i hi j hj) (by
        calc (2 : Int) ^ 57 * (2 : Int) ^ FP_P = (2 : Int) ^ 4153 := by rw [← pow_add, show 57 + FP_P = 4153 by decide]
          _ < (2 : Int) ^ (64 * FP_L_MU - 1) := int_pow2_lt (by decide))
    hProd_fit := fun i hi j hj t ht1 ht2 =>
      (hprod_div_le i hi j hj t ht1 ht2).trans_lt (int_pow2_lt (by decide))
    hAcc_fit := fun i hi j hj m hm1 hm2 => by
      calc |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P|
          ≤ |MU (a + i) (a + j)| + ∑ t ∈ Finset.Ico (j + 1) m, |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ (2 : Int) ^ FP_P + ∑ _t ∈ Finset.Ico (j + 1) m, (2 : Int) ^ 4153 :=
            add_le_add (hmu_I i hi j hj) (Finset.sum_le_sum fun t ht =>
              hprod_div_le i hi j hj t (Finset.mem_Ico.mp ht).1 (by have := (Finset.mem_Ico.mp ht).2; omega))
        _ ≤ (2 : Int) ^ 4153 + 96 * (2 : Int) ^ 4153 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hFP_P_eq]
            exact add_le_add (pow_le_pow_right₀ (by decide) (by decide))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m - (j + 1) ≤ 96 by omega)) (by positivity))
        _ = 97 * (2 : Int) ^ 4153 := by generalize (2 : Int) ^ 4153 = v; ring
        _ < (2 : Int) ^ 7 * (2 : Int) ^ 4153 := mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 4153)
        _ = (2 : Int) ^ 4160 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  }
  exact ⟨hds_ok, hmu_R, hLinv_le, hDD0, hDD_lo_hi⟩

private theorem mkDualEnumOfOpaque {q R_cap : Nat} {DMU : Nat → Nat → Int} {DD : Nat → Int}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (hR_cap : R_cap = 227 ∨ R_cap = 73)
    (hDD_pos : ∀ j < q, 0 < DD j)
    (hDD_up : ∀ j < q, (DD j : ℚ) < (2 : ℚ) ^ 5548)
    (hDD_rat : ∀ j < q, (DD 0 : ℚ) / (DD j : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2)
    (hDD0_lo : (2 : ℚ) ^ 3650 < (DD 0 : ℚ))
    (hDMU_abs : ∀ t r, r < t → t < q → |DMU t r| < (2 : Int) ^ 57 * (2 : Int) ^ FP_P)
    (hdsuf_fn : ∀ (s : Nat) (z : Nat → Int), s ≤ q →
      (∀ u, s ≤ u → u < q → |(z u : ℝ) + (fpSj DMU 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℝ)) →
      (∀ u, s ≤ u → u < q → (z u).natAbs ≤ 4500) ∧
      (0 < s → |(fpSj DMU 0 (s - 1) q z : ℝ)| ≤ 4500 * (2 : ℝ) ^ FP_P)) :
    FPEnumArithOk DMU DD 0 q (fun _ => 228000) ∧
    fpRTop FP_P DD 0 q ≤ (1002 / 1000 : ℝ) * (DD 0 : ℝ) ∧
    1000 * fpRem0 (DD 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ z : Nat → Int, fpRho FP_P DMU DD 0 q z < fpRem0 (DD 0) →
      ∀ t < q, (z t).natAbs ≤ 4500) := by
  have hFP_P_eq : FP_P = 4096 := rfl
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq96 : q ≤ 96 := hqK
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hDD_up_I : ∀ j < q, DD j < (2 : Int) ^ 5548 := fun j hj => int_lt_pow2_of_rat_lt (hDD_up j hj)
  have hrt := block96_rtop_and_q128 (D := DD) (a := 0) (q := q) (R_cap := R_cap) (by omega) hq96 hR_cap
    (fun j hj => by simpa only [zero_add] using hDD_pos j hj) hDD0_lo
    (fun j hj => by simpa only [zero_add] using hDD_up j hj)
    (fun j hj => by simpa only [zero_add] using hDD_rat j hj)
  have hrem0_lt : fpRem0 (DD 0) < (2 : Int) ^ 5549 := by
    have h1 : (fpRem0 (DD 0) : ℚ) ≤ (1001 / 1000 : ℚ) * (DD 0 : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * DD 0) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * DD 0 : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * DD 0) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h2 : (DD 0 : ℚ) < (2 : ℚ) ^ 5548 := hDD_up 0 (by omega)
    have h3 : (1001 / 1000 : ℚ) * (DD 0 : ℚ) + 1 < (2 : ℚ) ^ 5549 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 5548 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 5548 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 5548)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
      have h2' := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1001 / 1000)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 5548 + (1 / 2 : ℚ) * (2 : ℚ) ^ 5548 < 2 * (2 : ℚ) ^ 5548 := by
        rw [← add_mul]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (5549 : Nat) = 1 + 5548 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    exact int_lt_pow2_of_rat_lt (h1.trans_lt h3)
  have h1000_rem0 : 1000 * fpRem0 (DD 0) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    calc 1000 * fpRem0 (DD 0) < 1024 * (2 : Int) ^ 5549 := by
          have hpos : 0 < fpRem0 (DD 0) := lt_trans (hDD_pos 0 (by omega)) (fpRem0_gt (hDD_pos 0 (by omega)))
          exact lt_trans (by linarith only [hpos]) (mul_lt_mul_of_pos_left hrem0_lt (by decide))
      _ = (2 : Int) ^ 5559 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  have hsuf_w : ∀ (s : Nat) (z : Nat → Int), s ≤ q →
      fpTailRho FP_P DMU DD 0 s q z < fpRem0 (DD 0) →
      ∀ u, s ≤ u → u < q →
        |(z u : ℝ) + (fpSj DMU 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℝ) := fun s z hsq htail u hu1 hu2 => by
    have hDu_pos := hDD_pos u hu2
    have hDu_Q : (0 : ℚ) < (DD u : ℚ) := by exact_mod_cast hDu_pos
    have hterm_le : fpTerm FP_P (DD u) (fpSj DMU 0 u q z) (z u) ≤ fpTailRho FP_P DMU DD 0 s q z := by
      unfold fpTailRho
      have h := Finset.single_le_sum (s := Finset.Ico s q)
        (f := fun j => fpTerm FP_P (DD (0 + j)) (fpSj DMU 0 j q z) (z j))
        (fun j hj => fpTerm_nonneg (by simpa only [zero_add] using hDD_pos j (Finset.mem_Ico.mp hj).2))
        (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      simpa only [zero_add] using h
    have hterm_lt : (fpTerm FP_P (DD u) (fpSj DMU 0 u q z) (z u) : ℚ) < (fpRem0 (DD 0) : ℚ) := by
      exact_mod_cast lt_of_le_of_lt hterm_le htail
    have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj DMU 0 u q z) (xr := z u) hDu_pos).1
    set P2 : ℚ := (2 : ℚ) ^ FP_P
    have h1 : ((z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2) ^ 2 * ((DD u : ℚ) / P2) <
        ((fpRem0 (DD 0) : ℚ) + (DD u : ℚ) / P2 + 1) / P2 := by
      have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
      have hsp : ((fpRem0 (DD 0) : ℚ) + (DD u : ℚ) / P2 + 1) / P2 =
          (fpRem0 (DD 0) : ℚ) / P2 + ((DD u : ℚ) / P2 + 1) / P2 := by ring
      linarith only [htb, hlt, hsp]
    have h2 : ((z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2) ^ 2 * (DD u : ℚ) <
        (fpRem0 (DD 0) : ℚ) + (DD u : ℚ) / P2 + 1 := by
      have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
      rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
    have hsq' : |(z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2| ^ 2 ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
      rw [sq_abs]
      exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (by simpa only [zero_add] using hrt.2.2.2.1 u hu2)
    have hQ : |(z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2| ≤ ((R_cap + 1 : Nat) : ℚ) := by
      nlinarith only [hsq', abs_nonneg ((z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2),
        show (0 : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) by positivity]
    have hR := Rat.cast_le (K := ℝ).mpr hQ
    simpa only [P2, Rat.cast_abs, Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P,
      Rat.cast_natCast] using hR
  refine ⟨{
    hq_pos := by omega
    hq_le := by unfold FP_MAX_Q at hqK ⊢; omega
    hmax_lt := by decide
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLW4 := by decide
    hLW_lt := by decide
    hD_pos := fun r hr => by simpa only [zero_add] using hDD_pos r (by omega)
    hDa_mul1001_lt := by
      have h1 : DD 0 < (2 : Int) ^ 5548 := hDD_up_I 0 (by omega)
      have h0 : 0 < DD 0 := hDD_pos 0 (by omega)
      calc 1001 * DD 0 < 1024 * DD 0 := by linarith only [h0]
        _ < 1024 * (2 : Int) ^ 5548 := mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 : Int) ^ 5558 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_sh128_lt := by
      calc fpRem0 (DD 0) * (2 : Int) ^ 128 < (2 : Int) ^ 5549 * (2 : Int) ^ 128 :=
            mul_lt_mul_of_pos_right hrem0_lt (pow_pos (by decide) 128)
        _ = (2 : Int) ^ 5677 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hRtop_pos := by simpa only [Nat.sub_zero] using hrt.1
    haBound_ok := fun r hr => by simpa only [Nat.sub_zero, Nat.cast_ofNat] using hrt.2.2.1 r (by omega)
    hq128_lt := fun r hr rem hrem_p hrem_le => by
      have hq := hrt.2.2.2.2 r (by omega) rem hrem_p hrem_le
      have hrad_124 : fpRad64 rem (DD (0 + r)) < (2 : Int) ^ 124 := by
        have hRc : ((R_cap + 1 : Nat) : Int) * (2 : Int) ^ 64 < (2 : Int) ^ 124 := by
          rcases hR_cap with h | h <;> rw [h] <;> decide
        exact hq.2.trans hRc
      exact ⟨hq.1, hrad_124⟩
    htail_ok := fun r hr z rem hrem_p hrem_eq => by
      simp only [Nat.sub_zero] at hrem_eq ⊢
      have htail_nn : 0 ≤ fpTailRho FP_P DMU DD 0 (r + 1) q z :=
        Finset.sum_nonneg fun j hj => fpTerm_nonneg (by simpa only [zero_add] using hDD_pos j (Finset.mem_Ico.mp hj).2)
      have hrem_le_rem0 : rem ≤ fpRem0 (DD 0) := by linarith only [hrem_eq, htail_nn]
      have htail_lt : fpTailRho FP_P DMU DD 0 (r + 1) q z < fpRem0 (DD 0) := by
        linarith only [hrem_p, hrem_eq]
      have hdsuf := hdsuf_fn (r + 1) z (by omega) (hsuf_w (r + 1) z (by omega) htail_lt)
      have hz_abs : ∀ t, r < t → t < q → |z t| ≤ 4500 := fun t ht1 ht2 => by
        have h1 := hdsuf.1 t (by omega) ht2
        rw [← Int.natCast_natAbs]; exact_mod_cast h1
      have hprod_fit : ∀ t, r < t → t < q → |z t| * |DMU t r| < 2 ^ (64 * FP_L_W - 1) := fun t ht1 ht2 => by
        calc |z t| * |DMU t r|
            ≤ 4500 * ((2 : Int) ^ 57 * (2 : Int) ^ FP_P) :=
              mul_le_mul (hz_abs t ht1 ht2) (hDMU_abs t r ht1 ht2).le (abs_nonneg _) (by decide)
          _ < (2 : Int) ^ 13 * ((2 : Int) ^ 57 * (2 : Int) ^ FP_P) :=
              mul_lt_mul_of_pos_right (by decide) (by positivity)
          _ = (2 : Int) ^ 4166 := by rw [hFP_P_eq, ← mul_assoc, ← pow_add, ← pow_add]
          _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
      have hpart_fit : ∀ m, r + 1 ≤ m → m ≤ q →
          |∑ u ∈ Finset.Ico (r + 1) m, z u * DMU u r| < 2 ^ (64 * FP_L_W - 1) := fun m hm1 hm2 => by
        calc |∑ u ∈ Finset.Ico (r + 1) m, z u * DMU u r|
            ≤ ∑ u ∈ Finset.Ico (r + 1) m, |z u| * |DMU u r| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ => abs_mul _ _))
          _ ≤ ∑ _u ∈ Finset.Ico (r + 1) m, (2 : Int) ^ 4166 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hu1 := (Finset.mem_Ico.mp hu).1; have hu2 := (Finset.mem_Ico.mp hu).2
              calc |z u| * |DMU u r|
                  ≤ 4500 * ((2 : Int) ^ 57 * (2 : Int) ^ FP_P) :=
                    mul_le_mul (hz_abs u (by omega) (by omega)) (hDMU_abs u r (by omega) (by omega)).le (abs_nonneg _) (by decide)
                _ ≤ (2 : Int) ^ 13 * ((2 : Int) ^ 57 * (2 : Int) ^ FP_P) :=
                    mul_le_mul_of_nonneg_right (by decide) (by positivity)
                _ = (2 : Int) ^ 4166 := by rw [hFP_P_eq, ← mul_assoc, ← pow_add, ← pow_add]
          _ = ((Finset.Ico (r + 1) m).card : Int) * (2 : Int) ^ 4166 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : Int) ^ 7 * (2 : Int) ^ 4166 :=
              mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : m - (r + 1) ≤ 2 ^ 7)) (by positivity)
          _ = (2 : Int) ^ 4173 := by rw [← pow_add]
          _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
      have hsj_le : |fpSj DMU 0 r q z| ≤ 4500 * (2 : Int) ^ FP_P := by
        have hR := hdsuf.2 (by omega)
        simp only [Nat.add_sub_cancel] at hR
        rw [hP_castR] at hR
        have hI : ((|fpSj DMU 0 r q z| : Int) : ℝ) ≤ (((4500 : Int) * P2I : Int) : ℝ) := by
          simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat] using hR
        rw [← hP2I_eq]; exact Int.cast_le.mp hI
      exact block96_tail_try_ok (MU := DMU) (D := DD) (a := 0) (q := q) (r := r)
        (R_cap := R_cap) (B_sj := 4500) (by omega) hq96 hR_cap (by decide) (by decide)
        (fun j hj => by simpa only [zero_add] using hDD_pos j hj)
        (fun j hj => by simpa only [zero_add] using hDD_up_I j hj) hrem0_lt hrem_p hrem_le_rem0
        (hrt.2.2.2.2 r (by omega) rem hrem_p hrem_le_rem0).2
        (fun t ht1 ht2 => by have h := abs_le.mp (hz_abs t ht1 ht2); exact ⟨by omega, by omega⟩)
        (fun t ht1 ht2 => by simpa only [zero_add] using hprod_fit t ht1 ht2)
        (fun m hm1 hm2 => by simpa only [zero_add] using hpart_fit m hm1 hm2)
        hsj_le
  }, hrt.2.1, h1000_rem0, fun z hrho => by
    have htail : fpTailRho FP_P DMU DD 0 0 q z < fpRem0 (DD 0) := by simpa [fpRho] using hrho
    have hdsuf := hdsuf_fn 0 z (Nat.zero_le q) (hsuf_w 0 z (Nat.zero_le q) htail)
    exact fun t ht => hdsuf.1 t (Nat.zero_le t) ht⟩

private theorem mkDualSetupAndEnumArith1024 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    DualSetupArithOk MU D a q ∧
    FPEnumArithOk (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q (fun _ => 228000) ∧
    fpRTop FP_P (fpDualDQ q D a) 0 q ≤ (1002 / 1000 : ℝ) * (fpDualDQ q D a 0 : ℝ) ∧
    1000 * fpRem0 (fpDualDQ q D a 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    1000 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ z : Nat → Int, fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z < fpRem0 (fpDualDQ q D a 0) →
      ∀ t < q, (z t).natAbs ≤ 4500) := by
  have hFP_P_eq : FP_P = 4096 := rfl
  obtain ⟨hds_ok, hmu_R, hLinv_le, hDD0, hDD_lo_hi⟩ :=
    mkDualSetupOnly1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
  let R_cap : Nat := if q ≤ 37 then 227 else 73
  have hR_cap : R_cap = 227 ∨ R_cap = 73 := by dsimp only [R_cap]; split_ifs <;> simp
  have hR_cap_q : (q ≤ 37 ∧ R_cap = 227) ∨ (37 < q ∧ R_cap = 73) := by
    by_cases h : q ≤ 37
    · exact Or.inl ⟨h, by dsimp only [R_cap]; rw [ite_eq_left h]⟩
    · exact Or.inr ⟨by omega, by dsimp only [R_cap]; rw [ite_eq_right h]⟩
  have hDD0_lo : (2 : ℚ) ^ 3650 < (fpDualDQ q D a 0 : ℚ) := by
    rw [hDD0, Int.cast_pow, Int.cast_ofNat]; exact q_pow2_lt (by decide)
  have h1000_dd0 : 1000 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) := by
    rw [hDD0, hFP_P_eq]
    calc 1000 * (2 : Int) ^ 4096 < (2 : Int) ^ 10 * (2 : Int) ^ 4096 := mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 4096)
      _ = (2 : Int) ^ 4106 := by rw [← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  have he := mkDualEnumOfOpaque (DMU := fpDualMUQ q MU a) (DD := fpDualDQ q D a) (R_cap := R_cap)
    hq2 hqK hR_cap (fun j hj => (hDD_lo_hi j hj).1) (fun j hj => (hDD_lo_hi j hj).2.1)
    (fun j hj => (hDD_lo_hi j hj).2.2) hDD0_lo
    (fun t r ht1 ht2 => by unfold fpDualMUQ; exact hLinv_le (q - 1 - r) (by omega) (q - 1 - t) (by omega))
    (fun s z hsq hw => dual_suffix_and_sj_bounds hq2 hqK hsq hR_cap_q hmu_R hw)
  exact ⟨hds_ok, he.1, he.2.1, he.2.2.1, h1000_dd0, he.2.2.2⟩

private theorem primal_hprec1024 {k : Nat} (hkN : k ≤ 1024) :
    let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
    let du : ℝ := 4 * (((2 : ℚ) ^ 64 : ℚ) : ℝ) * eps8
    let rat : ℝ := (((2 : ℚ) ^ 999 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ)
    (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
      (1 + eps8) * rat * du ^ 2 +
      (2 * (((2 : ℚ) ^ 999 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ))) ≤
      (1 / 20000 : ℝ) := by
  intro eps8 du rat
  let eps8Q : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P
  let duQ : ℚ := 4 * (2 : ℚ) ^ 64 * eps8Q
  let ratQ : ℚ := (2 : ℚ) ^ 999 / (1 / (2 : ℚ) ^ 445)
  have hP_val : FP_P = 4096 := rfl
  have hQ96 : FP_MAX_Q = 96 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 1444 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 1024 := by
    dsimp only [eps8Q]; rw [hP_val]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 3072 := by
      calc (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 1024 := pow_le_pow_right₀ (by norm_num) hkN
        _ = ((2 : ℚ) ^ 3) ^ 1024 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
        _ = (2 : ℚ) ^ 3072 := by rw [← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (8 : ℚ) ^ k * (2 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 3072 * (2 : ℚ) ^ 1024 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 1 * (2 : ℚ) ^ 4096 := by rw [one_mul, ← pow_add]
  have heps_1 : eps8Q ≤ 1 := heps_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hdu_nn : 0 ≤ duQ := by positivity
  have hdu_le : duQ ≤ 1 / (2 : ℚ) ^ 958 := by
    dsimp only [duQ]
    calc 4 * (2 : ℚ) ^ 64 * eps8Q
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 64 * (1 / (2 : ℚ) ^ 1024) := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num]
          exact mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 66 / (2 : ℚ) ^ 1024 := by rw [← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 958 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : eps8Q ≤ 1 / (2 : ℚ) ^ 30 :=
    heps_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ
        ≤ 2 * 2 * (2 : ℚ) ^ 722 * (1 / (2 : ℚ) ^ 958) := by
          apply mul_le_mul _ hdu_le hdu_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 724 / (2 : ℚ) ^ 958 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 234 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + eps8Q) * ratQ * duQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + eps8Q) * (2 : ℚ) ^ 1444 * duQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 1444 * (1 / (2 : ℚ) ^ 958) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hdu_nn hdu_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 1445 / (2 : ℚ) ^ 1916 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 1444 = (2 : ℚ) ^ 1445 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 471 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445)) ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hP_val]
    have hden : (2 : ℚ) ^ 4096 * (1 / (2 : ℚ) ^ 445) = (2 : ℚ) ^ 3651 := by
      rw [show (4096 : Nat) = 3651 + 445 by decide, pow_add, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
    rw [hden]
    have hnum : 2 * (2 : ℚ) ^ 999 + 1 ≤ (2 : ℚ) ^ 1001 := by
      have h2a : (2 : ℚ) * (2 : ℚ) ^ 999 = (2 : ℚ) ^ 1000 := by rw [← pow_succ']
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1000 := one_le_pow₀ (by norm_num)
      rw [h2a, show (1001 : Nat) = 1 + 1000 by decide, pow_add, pow_one, two_mul]
      exact add_le_add le_rfl h1
    calc (2 * (2 : ℚ) ^ 999 + 1) / (2 : ℚ) ^ 3651
        ≤ (2 : ℚ) ^ 1001 / (2 : ℚ) ^ 3651 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 2650 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (FP_MAX_Q : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445))) ≤ (1 / 20000 : ℚ) := by
    rw [hQ96]
    have hsum : eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ + (1 + eps8Q) * ratQ * duQ ^ 2 +
        (2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445)) ≤ 4 / (2 : ℚ) ^ 30 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (96 : ℚ) * _ ≤ (96 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 20000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 722 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 1444 = ((2 : ℚ) ^ 722) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, rat_cast_pow2]
  have hdu_R : (duQ : ℝ) = du := by
    dsimp only [duQ, du]; rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hdu2_R : (((duQ ^ 2 : ℚ) : ℝ)) = du ^ 2 := by rw [Rat.cast_pow, hdu_R]
  have hterm2_R : (((2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ : ℚ) : ℝ)) =
      2 * (1 + eps8) * Real.sqrt rat * du := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        heps_R, hdu_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + eps8Q) * ratQ * duQ ^ 2 : ℚ) : ℝ)) = (1 + eps8) * rat * du ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, heps_R, hrat_R, hdu2_R]
  have hterm4_R : ((((2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445)) : ℚ) : ℝ)) =
      (2 * (((2 : ℚ) ^ 999 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_mul, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 20000 : ℚ) : ℝ)) = (1 / 20000 : ℝ) := by norm_num
  have hlhs_R : ((((FP_MAX_Q : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445))) : ℚ) : ℝ)) =
      (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
        (1 + eps8) * rat * du ^ 2 +
        (2 * (((2 : ℚ) ^ 999 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ))) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        heps_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

private theorem dual_hprec1024 {k : Nat} (hkN : k ≤ 1024) :
    let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
    let epsD : ℝ := 3 * eps8 + (51529 : ℝ) / (2 : ℝ) ^ FP_P
    let rat : ℝ := (((2 : ℚ) ^ 999 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ)
    let C_d : ℝ := (2 : ℝ) ^ 82 * eps8
    (FP_MAX_Q : ℝ) * (epsD +
      2 * (1 + epsD) * Real.sqrt rat * C_d +
      (1 + epsD) * rat * C_d ^ 2 +
      (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) ≤ (1 / 20000 : ℝ) := by
  intro eps8 epsD rat C_d
  let eps8Q : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P
  let epsDQ : ℚ := 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P
  let ratQ : ℚ := (2 : ℚ) ^ 999 / (1 / (2 : ℚ) ^ 445)
  let C_dQ : ℚ := (2 : ℚ) ^ 82 * eps8Q
  have hP_val : FP_P = 4096 := rfl
  have hQ96 : FP_MAX_Q = 96 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 1444 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 1024 := by
    dsimp only [eps8Q]; rw [hP_val]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 3072 := by
      calc (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 1024 := pow_le_pow_right₀ (by norm_num) hkN
        _ = ((2 : ℚ) ^ 3) ^ 1024 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
        _ = (2 : ℚ) ^ 3072 := by rw [← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (8 : ℚ) ^ k * (2 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 3072 * (2 : ℚ) ^ 1024 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 1 * (2 : ℚ) ^ 4096 := by rw [one_mul, ← pow_add]
  have h51_le : (51529 : ℚ) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 1024 := by
    rw [hP_val, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (51529 : ℚ) * (2 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 16 * (2 : ℚ) ^ 1024 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1040 := by rw [← pow_add]
      _ ≤ 1 * (2 : ℚ) ^ 4096 := by rw [one_mul]; exact q_pow2_le (by decide)
  have hepsD_le : epsDQ ≤ 1 / (2 : ℚ) ^ 1022 := by
    dsimp only [epsDQ]
    have h1 : 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 1024 := by
      have h3 : 3 * eps8Q ≤ 3 / (2 : ℚ) ^ 1024 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left heps_le (by norm_num : (0 : ℚ) ≤ 3)
      calc 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P
          ≤ 3 / (2 : ℚ) ^ 1024 + 1 / (2 : ℚ) ^ 1024 := add_le_add h3 h51_le
        _ = 4 / (2 : ℚ) ^ 1024 := by rw [← add_div]; norm_num
    have h2 : (4 : ℚ) / (2 : ℚ) ^ 1024 = 1 / (2 : ℚ) ^ 1022 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
    exact h1.trans_eq h2
  have hepsD_1 : epsDQ ≤ 1 := hepsD_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hCd_nn : 0 ≤ C_dQ := by positivity
  have hCd_le : C_dQ ≤ 1 / (2 : ℚ) ^ 942 := by
    dsimp only [C_dQ]
    calc (2 : ℚ) ^ 82 * eps8Q ≤ (2 : ℚ) ^ 82 * (1 / (2 : ℚ) ^ 1024) := mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 82 / (2 : ℚ) ^ 1024 := by rw [mul_one_div]
      _ = 1 / (2 : ℚ) ^ 942 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : epsDQ ≤ 1 / (2 : ℚ) ^ 30 :=
    hepsD_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ
        ≤ 2 * 2 * (2 : ℚ) ^ 722 * (1 / (2 : ℚ) ^ 942) := by
          apply mul_le_mul _ hCd_le hCd_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 724 / (2 : ℚ) ^ 942 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 218 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + epsDQ) * ratQ * C_dQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + epsDQ) * (2 : ℚ) ^ 1444 * C_dQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 1444 * (1 / (2 : ℚ) ^ 942) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hCd_nn hCd_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 1445 / (2 : ℚ) ^ 1884 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 1444 = (2 : ℚ) ^ 1445 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 439 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ, hP_val]
    have hnum : (51529 : ℚ) * (2 * (2 : ℚ) ^ 1444 + 1) ≤ (2 : ℚ) ^ 1462 := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1445 := one_le_pow₀ (by norm_num)
      have h2 : 2 * (2 : ℚ) ^ 1444 + 1 ≤ (2 : ℚ) ^ 1446 := by
        have h2a : (2 : ℚ) * (2 : ℚ) ^ 1444 = (2 : ℚ) ^ 1445 := by rw [← pow_succ']
        rw [h2a, show (1446 : Nat) = 1 + 1445 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl h1
      calc (51529 : ℚ) * (2 * (2 : ℚ) ^ 1444 + 1)
          ≤ (2 : ℚ) ^ 16 * (2 : ℚ) ^ 1446 := mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 1462 := by rw [← pow_add]
    calc (51529 : ℚ) * (2 * (2 : ℚ) ^ 1444 + 1) / (2 : ℚ) ^ 4096
        ≤ (2 : ℚ) ^ 1462 / (2 : ℚ) ^ 4096 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 2634 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (FP_MAX_Q : ℚ) * (epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ +
      (1 + epsDQ) * ratQ * C_dQ ^ 2 +
      (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P) ≤ (1 / 20000 : ℚ) := by
    rw [hQ96]
    have hsum : epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ +
        (1 + epsDQ) * ratQ * C_dQ ^ 2 +
        (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 30 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (96 : ℚ) * _ ≤ (96 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 20000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 722 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 1444 = ((2 : ℚ) ^ 722) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, rat_cast_pow2]
  have hepsD_R : (epsDQ : ℝ) = epsD := by
    dsimp only [epsDQ, epsD]; rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, heps_R, Rat.cast_div, Rat.cast_ofNat, rat_cast_pow2]
  have hCd_R : (C_dQ : ℝ) = C_d := by
    dsimp only [C_dQ, C_d]; rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hCd2_R : (((C_dQ ^ 2 : ℚ) : ℝ)) = C_d ^ 2 := by rw [Rat.cast_pow, hCd_R]
  have hterm2_R : (((2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ : ℚ) : ℝ)) =
      2 * (1 + epsD) * Real.sqrt rat * C_d := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        hepsD_R, hCd_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + epsDQ) * ratQ * C_dQ ^ 2 : ℚ) : ℝ)) = (1 + epsD) * rat * C_d ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, hepsD_R, hrat_R, hCd2_R]
  have hterm4_R : ((((51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) =
      (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_one, hrat_R, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 20000 : ℚ) : ℝ)) = (1 / 20000 : ℝ) := by norm_num
  have hlhs_R : ((((FP_MAX_Q : ℚ) * (epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ +
      (1 + epsDQ) * ratQ * C_dQ ^ 2 +
      (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P) : ℚ) : ℝ)) =
      (FP_MAX_Q : ℝ) * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
        (1 + epsD) * rat * C_d ^ 2 + (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        hepsD_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

-- =====================================================================
-- 7. Factored `SDCtrlArith` Helpers & Final Instance (`mkSDCtrlArith1024`)
-- =====================================================================

def sdFuel1 : Nat := 56162304
def sdFuel3 : Nat := 168486912
def sdPhiP  : Nat := 2 ^ 570
def sdMinitD : Nat := 2 ^ 505

private theorem sd_primal_euclid1024 {k a q : Nat} {B0 R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a)
    (hnz_bx : ∃ t < q, bestX t ≠ 0)
    (hmin_bx : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → fpRho FP_P MU D a q bestX ≤ fpRho FP_P MU D a q y) :
    (∀ t < q, (bestX t).natAbs < 2 ^ 62) ∧
    primalPhi k a q bestX (fromFinRow k R) ≤ sdPhiP ∧
    (∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ sdPhiP) ∧
    (1 - (1 / 20000 : ℝ)) * (fpProjQForm R a q haq bestX : ℝ) ≤ (fpRho FP_P MU D a q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q haq y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 20000 : ℝ)) * (fpProjQForm R a q haq y : ℝ)) := by
  have hq96 : q ≤ 96 := hqK
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hpe := mkPrimalEnumArith1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have he0_nz : ∃ t < q, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
  have hrho_lt : fpRho FP_P MU D a q bestX < fpRem0 (D a) := by
    have h1 := hmin_bx e0 he0_nz
    have h2 : fpRho FP_P MU D a q e0 = D a := fpRho_e0_eq (by omega)
    have h3 : D a < fpRem0 (D a) := fpRem0_gt (hb.2.2.2.2.2 a (by omega)).1
    linarith only [h1, h2, h3]
  have hbx_bnd := hpe.2.2.2 bestX hrho_lt
  have hbx_lt : ∀ t < q, (bestX t).natAbs < 2 ^ 62 := fun t ht => by
    have h1 := hbx_bnd.1 t ht
    have h2 : ((bestX t).natAbs : ℚ) < ((2 ^ 62 : Nat) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact h1
    exact Nat.cast_lt.mp h2
  have hbx_sum_nat : ∑ t ∈ Finset.range q, (bestX t).natAbs ≤ 2 ^ 64 := by
    have h1 : ((∑ t ∈ Finset.range q, (bestX t).natAbs : Nat) : ℚ) ≤ ((2 ^ 64 : Nat) : ℚ) := by
      push_cast
      have hcongr : ∑ t ∈ Finset.range q, ((bestX t).natAbs : ℚ) = ∑ t ∈ Finset.range q, |(bestX t : ℚ)| :=
        Finset.sum_congr rfl fun t _ => by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [hcongr]; exact hbx_bnd.2
    exact Nat.cast_le.mp h1
  have hphiP : primalPhi k a q bestX (fromFinRow k R) ≤ sdPhiP := by
    unfold primalPhi sdPhiP
    calc ∑ t ∈ Finset.range q, (bestX t).natAbs * rowMax k (fromFinRow k R) (a + t)
        ≤ ∑ t ∈ Finset.range q, (bestX t).natAbs * 2 ^ 505 :=
          Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega))
      _ = (∑ t ∈ Finset.range q, (bestX t).natAbs) * 2 ^ 505 := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ 64 * 2 ^ 505 := Nat.mul_le_mul_right _ hbx_sum_nat
      _ = 2 ^ 569 := by rw [← pow_add]
      _ ≤ 2 ^ 570 := Nat.pow_le_pow_right (by decide) (by decide)
  have hrm_le : ∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ sdPhiP := fun t ht =>
    (hb.2.2.2.1 (a + t) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hrel_bx := (primal_fpRho_rel_bounds_q haq hqK inv hb.1 hb.2.1 (by positivity) hnz_bx hbx_bnd.2 (by positivity)
    (primal_hprec1024 hkN)).1
  refine ⟨hbx_lt, hphiP, hrm_le, hrel_bx, fun y hy_nz hy_le => ?_⟩
  have hy_leQ : fpProjQForm R a q haq y ≤ gsSqQ R a (by omega) := Rat.cast_le.mp hy_le
  let R_cap : Nat := if q ≤ 37 then 227 else 73
  have hR_cap : R_cap = 227 ∨ R_cap = 73 := by dsimp only [R_cap]; split_ifs <;> simp
  have hy_u : ∀ r < q, |(y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
      (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0)| ≤
      ((R_cap + 1 : Nat) : ℚ) := fun r hr => by
    have hterm : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
        fpProjQForm R a q haq y := by
      unfold fpProjQForm
      have h := Finset.single_le_sum (s := Finset.range q)
        (f := fun j => if hj : j < q then gsSqQ R (a + j) (by omega) *
          ((y j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) q,
            if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + j) (by omega) (by omega) else 0) ^ 2 else 0)
        (fun j _ => by
          by_cases hj : j < q
          · simp only [hj, dite_true]; exact mul_nonneg (bStar_props R inv.hdet (a + j) (by omega)).2.1.le (sq_nonneg _)
          · simp only [hj, dite_false]; exact le_rfl)
        (Finset.mem_range.mpr hr)
      simpa only [hr, dite_true] using h
    have hgs_pos := (bStar_props R inv.hdet (a + r) (by omega)).2.1
    have hrat : gsSqQ R a (by omega) ≤ (R_cap : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := by
      refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by rcases hR_cap with h | h <;> omega) ?_
      have hg := hgslo r hr
      dsimp only [R_cap]; unfold gsLoBound at hg
      split_ifs at hg ⊢ <;> simpa using hg
    have hRc_sq : (R_cap : ℚ) ^ 2 ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
      rcases hR_cap with h | h <;> rw [h] <;> norm_num
    have hsq_le : ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
        ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
      have hmul : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
          gsSqQ R (a + r) (by omega) * ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
        calc _ ≤ gsSqQ R a (by omega) := hterm.trans hy_leQ
          _ ≤ (R_cap : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := hrat
          _ ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := mul_le_mul_of_nonneg_right hRc_sq hgs_pos.le
          _ = gsSqQ R (a + r) (by omega) * ((R_cap + 1 : Nat) : ℚ) ^ 2 := mul_comm _ _
      exact le_of_mul_le_mul_left hmul hgs_pos
    have hcongr : ∑ t ∈ Finset.Ico (r + 1) q,
          (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
        ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hmem := Finset.mem_Ico.mp ht
      simp only [hmem.2, show r < t by omega, and_self, dite_true]
    rw [hcongr]; rw [← sq_abs] at hsq_le
    nlinarith only [hsq_le, abs_nonneg ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
      if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0),
      show (0 : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) by positivity]
  let mY : Nat → Nat → ℚ := fun t r =>
    if h : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
  have htri := fp_tri_x_bound (q := q) (x := y) (m := mY) (U := ((R_cap + 1 : Nat) : ℚ)) (by positivity)
    (fun t r hrt htq => by
      simp only [mY, htq, hrt, and_self, dite_true]
      exact (inv.hmu (a + t) (a + r) (by omega) (by omega)).trans (by norm_num))
    hy_u
  have hsumY : ∑ t ∈ Finset.range q, |(y t : ℚ)| ≤ (2 : ℚ) ^ 64 := by
    have hgeom := htri.2 0 (Nat.zero_le q)
    rw [Nat.sub_zero, Nat.Ico_zero_eq_range] at hgeom
    by_cases hq37 : q ≤ 37
    · have hRc : R_cap = 227 := by dsimp only [R_cap]; rw [ite_eq_left hq37]
      rw [hRc] at hgeom
      have h2 : (1502 / 1000 : ℚ) ^ q ≤ (1502 / 1000 : ℚ) * 2292000 := by
        rw [show q = (q - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_1502_36_le (by omega)) (by norm_num)
      exact hgeom.trans (by linarith only [h2])
    · have hRc : R_cap = 73 := by dsimp only [R_cap]; rw [ite_eq_right hq37]
      rw [hRc] at hgeom
      have h2 : (1502 / 1000 : ℚ) ^ q ≤ (1502 / 1000 : ℚ) * 60770000000000000 := by
        rw [show q = (q - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_1502_95_le (by omega)) (by norm_num)
      exact hgeom.trans (by linarith only [h2])
  exact (primal_fpRho_rel_bounds_q haq hqK inv hb.1 hb.2.1 (by positivity) hy_nz hsumY (by positivity)
    (primal_hprec1024 hkN)).2

private theorem sd_dual_euclid1024 {k a q : Nat} {B0 R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    (hnz_bx : ∃ t < q, bestX t ≠ 0)
    (hmin_bx : ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX ≤
        fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z) :
    (∀ t < q, (bestX t).natAbs ≤ 4500) ∧
    (1 - (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
      ∑ c : Fin k, dualVecOfU R a q haq (fun t => (bestX (q - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2)) := by
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hds := mkDualSetupAndEnumArith1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have he0_nz : ∃ t < q, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
  have hDD0_pos : 0 < fpDualDQ q D a 0 := by
    unfold fpDualDQ
    have hpos := (hb.2.2.2.2.2 (a + (q - 1)) (by omega)).1
    rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']; positivity
  have hrho_lt : fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX < fpRem0 (fpDualDQ q D a 0) := by
    have h1 := hmin_bx e0 he0_nz
    have h2 : fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q e0 = fpDualDQ q D a 0 := fpRho_e0_eq (by omega)
    have h3 : fpDualDQ q D a 0 < fpRem0 (fpDualDQ q D a 0) := fpRem0_gt hDD0_pos
    linarith only [h1, h2, h3]
  have hbx_le := hds.2.2.2.2.2 bestX hrho_lt
  have hgslo_227 : ∀ j < q, (1 / 227 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := fun j hj => by
    have h := hgslo j hj
    have hge : (1 / 227 ^ 2 : ℝ) ≤ gsLoBound q := by unfold gsLoBound; split_ifs <;> norm_num
    exact hge.trans h
  have hgs_eq : gsSq (rowToCol R) (a + (q - 1)) = (gsSqQ R (a + (q - 1)) (by omega) : ℝ) :=
    gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)
  have hrel_bx := (dual_fpRho_rel_bounds_q hq2 hqK haq inv hb.1 hb.2.1 (by positivity) hgslo_227 hnz_bx
    (dual_hprec1024 hkN)).1
  rw [hgs_eq] at hrel_bx
  exact ⟨hbx_le, hrel_bx, fun z hz_nz _ => by
    have h := (dual_fpRho_rel_bounds_q hq2 hqK haq inv hb.1 hb.2.1 (by positivity) hgslo_227 hz_nz
      (dual_hprec1024 hkN)).2
    rwa [hgs_eq] at h⟩

private theorem sd_fuel1_1024 {k : Nat} {B0 R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    {m : Nat} (hm : m ≤ k) :
    (993 : Int) ^ sdFuel1 * bD (gramMat R) m < (1000 : Int) ^ sdFuel1 := by
  have ha_leM : fpParams1024.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 554 :=
    (pow_50_37_le_pow2_N (by omega)).trans (q_pow2_le (by decide))
  have hbD_Q := bD_le_pow_init_of_lll (by omega) hdet0 hlat hrows0 (one_le_pow₀ (by norm_num)) ha_leM inv m hm
  have hbD_le : bD (gramMat R) m ≤ (2 : Int) ^ 567296 := by
    have h1 : (bD (gramMat R) m : ℚ) ≤ (2 : ℚ) ^ 567296 :=
      hbD_Q.trans (by rw [← pow_mul]; exact q_pow2_le (by omega))
    exact_mod_cast h1
  have hstep : (2 : Int) * (993 : Int) ^ 99 < (1000 : Int) ^ 99 := by exact_mod_cast pow_half_993_99
  have hpow := pow_lt_pow_left₀ hstep (by positivity) (by decide : 567296 ≠ 0)
  have hL : (993 : Int) ^ sdFuel1 * (2 : Int) ^ 567296 = ((2 : Int) * (993 : Int) ^ 99) ^ 567296 := by
    unfold sdFuel1; rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (1000 : Int) ^ sdFuel1 = ((1000 : Int) ^ 99) ^ 567296 := by unfold sdFuel1; rw [← pow_mul]
  have hmul : (993 : Int) ^ sdFuel1 * bD (gramMat R) m ≤ (993 : Int) ^ sdFuel1 * (2 : Int) ^ 567296 :=
    mul_le_mul_of_nonneg_left hbD_le (by positivity)
  exact (hmul.trans_eq hL).trans_lt (hpow.trans_eq hR.symm)

private theorem sd_fuel3_1024 {k : Nat} {B0 R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    {b1 b2 b3 : Nat} (hb1 : b1 ≤ k) (hb2 : b2 ≤ k) (hb3 : b3 ≤ k) :
    (993 : Int) ^ sdFuel3 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) < (1000 : Int) ^ sdFuel3 := by
  have ha_leM : fpParams1024.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 554 :=
    (pow_50_37_le_pow2_N (by omega)).trans (q_pow2_le (by decide))
  have hle : ∀ m ≤ k, bD (gramMat R) m ≤ (2 : Int) ^ 567296 := fun m hm => by
    have h1 : (bD (gramMat R) m : ℚ) ≤ (2 : ℚ) ^ 567296 :=
      (bD_le_pow_init_of_lll (by omega) hdet0 hlat hrows0 (one_le_pow₀ (by norm_num)) ha_leM inv m hm).trans
        (by rw [← pow_mul]; exact q_pow2_le (by omega))
    exact_mod_cast h1
  have hpos : ∀ m ≤ k, 0 ≤ bD (gramMat R) m := fun m hm => (bD_gram_pos R inv.hdet hm).le
  have hprod_le : bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3 ≤ (2 : Int) ^ (3 * 567296) := by
    calc bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3
        ≤ (2 : Int) ^ 567296 * (2 : Int) ^ 567296 * (2 : Int) ^ 567296 :=
          mul_le_mul (mul_le_mul (hle b1 hb1) (hle b2 hb2) (hpos b2 hb2) (by positivity))
            (hle b3 hb3) (hpos b3 hb3) (by positivity)
      _ = (2 : Int) ^ (3 * 567296) := by rw [← pow_add, ← pow_add]
  have hstep : (2 : Int) * (993 : Int) ^ 99 < (1000 : Int) ^ 99 := by exact_mod_cast pow_half_993_99
  have hpow := pow_lt_pow_left₀ hstep (by positivity) (by decide : 3 * 567296 ≠ 0)
  have hL : (993 : Int) ^ sdFuel3 * (2 : Int) ^ (3 * 567296) = ((2 : Int) * (993 : Int) ^ 99) ^ (3 * 567296) := by
    unfold sdFuel3; rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (1000 : Int) ^ sdFuel3 = ((1000 : Int) ^ 99) ^ (3 * 567296) := by unfold sdFuel3; rw [← pow_mul]
  have hmul : (993 : Int) ^ sdFuel3 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) ≤
      (993 : Int) ^ sdFuel3 * (2 : Int) ^ (3 * 567296) :=
    mul_le_mul_of_nonneg_left hprod_le (by positivity)
  exact (hmul.trans_eq hL).trans_lt (hpow.trans_eq hR.symm)

private theorem sd_post_primal_lll1024 {k a q : Nat} {B0 R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (_hq2 : 2 ≤ q) (_hqK : q ≤ FP_MAX_Q) (_haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hblk : SameRowBlockSpan a q R R')
    (hrm' : ∀ t < q, rowMax k (fromFinRow k R') (a + t) ≤ sdPhiP) :
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.M_sq_0) ∧
    (fpParams1024.d_swap_num : Int) ^ (83 * (1160 * (k * (k - 1) / 2))) * lllPhi (gramMat R') <
      (fpParams1024.d_swap_den : Int) ^ (83 * (1160 * (k * (k - 1) / 2))) := by
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.1.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact inv.hdet (sq_eq_zero_iff.mp h)
  have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.M_sq_0 := fun r hr => by
    by_cases hin : a ≤ r ∧ r < a + q
    · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 570 := by
        have h := hrm' (r - a) (by omega); rwa [show a + (r - a) = r by omega] at h
      have h1 := rowSqQ_le_of_rowMax hkN hr hrm
      calc rowSqQ R' r hr ≤ (1024 : ℚ) * ((2 ^ 570 : Nat) : ℚ) ^ 2 := h1
        _ = (2 : ℚ) ^ 1150 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (1024 : ℚ) = (2 : ℚ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 1160 := q_pow2_le (by decide)
    · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hlt : r < a
        · rw [hblk.1.fixLeft ⟨r, hr⟩ hlt]
        · rw [hblk.1.fixRight ⟨r, hr⟩ (by dsimp; omega)]
      rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
  exact ⟨hrows', hadamard_lllPhi_bound1024 R' hdetR' hk2 hrows'⟩

private theorem sd_post_dual_lll1024 {k a q : Nat} {B0 R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (_hq2 : 2 ≤ q) (_hqK : q ≤ FP_MAX_Q) (_haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hblk : SameRowBlockSpan a q R R')
    (hbm' : blockMax k a q (fromFinRow k R') ≤ 3 ^ 13 * 4500 * sdMinitD) :
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.M_sq_0) ∧
    (fpParams1024.d_swap_num : Int) ^ (83 * (1160 * (k * (k - 1) / 2))) * lllPhi (gramMat R') <
      (fpParams1024.d_swap_den : Int) ^ (83 * (1160 * (k * (k - 1) / 2))) := by
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.1.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact inv.hdet (sq_eq_zero_iff.mp h)
  have hbm_le : blockMax k a q (fromFinRow k R') ≤ 2 ^ 570 := by
    calc blockMax k a q (fromFinRow k R') ≤ 3 ^ 13 * 4500 * 2 ^ 505 := hbm'
      _ ≤ 2 ^ 33 * 2 ^ 505 := Nat.mul_le_mul_right _ (by decide : 3 ^ 13 * 4500 ≤ 2 ^ 33)
      _ = 2 ^ 538 := by rw [← pow_add]
      _ ≤ 2 ^ 570 := Nat.pow_le_pow_right (by decide) (by decide)
  have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.M_sq_0 := fun r hr => by
    by_cases hin : a ≤ r ∧ r < a + q
    · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 570 := by
        have h1 := rowMax_le_blockMax (k := k) (a := a) (q := q) (t := r - a) (B := fromFinRow k R') (by omega)
        rw [show a + (r - a) = r by omega] at h1
        exact h1.trans hbm_le
      have h2 := rowSqQ_le_of_rowMax hkN hr hrm
      calc rowSqQ R' r hr ≤ (1024 : ℚ) * ((2 ^ 570 : Nat) : ℚ) ^ 2 := h2
        _ = (2 : ℚ) ^ 1150 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (1024 : ℚ) = (2 : ℚ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 1160 := q_pow2_le (by decide)
    · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hlt : r < a
        · rw [hblk.1.fixLeft ⟨r, hr⟩ hlt]
        · rw [hblk.1.fixRight ⟨r, hr⟩ (by dsimp; omega)]
      rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
  exact ⟨hrows', hadamard_lllPhi_bound1024 R' hdetR' hk2 hrows'⟩

theorem mkSDCtrlArith1024 {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) :
    SDCtrlArith fpParams1024 B0
      (83 * (1160 * (k * (k - 1) / 2))) 62 13 sdPhiP 4500 sdMinitD
      sdFuel1 sdFuel3 nodeCapLLL30 nodeCapLLL37 where
  hk2 := hk2
  hLB_pos := by decide
  hLB_le_W := by decide
  hLB_lt := by decide
  hLmu_lt := by decide
  hLW_lt := by decide
  hLW_pos := by decide
  hMult_lt := by decide
  hConst_lt := by decide
  hBuP_lt := by decide
  hPhiP_fit := by
    have he : 64 * FP_L_B - 1 = 639 := by decide
    unfold sdPhiP
    rw [he, Nat.cast_pow, Nat.cast_ofNat]; exact int_pow2_lt (by decide)
  hUD_lt := by decide
  hUD_Bu := by decide
  hPhiD_fit := by
    have he : 64 * FP_L_B - 1 = 639 := by decide
    unfold sdMinitD
    have hnat : 3 ^ 13 * 4500 * 2 ^ 505 < 2 ^ 639 := by
      have h1 : 3 ^ 13 * 4500 * 2 ^ 505 < 2 ^ 33 * 2 ^ 505 :=
        Nat.mul_lt_mul_of_pos_right (by decide : 3 ^ 13 * 4500 < 2 ^ 33) (Nat.pow_pos (by decide))
      rw [← pow_add] at h1
      exact Nat.lt_trans h1 (nat_pow2_lt (by decide))
    rw [he]
    have h := Int.ofNat_lt.mpr hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  hd_swap_993 := by unfold fpParams1024; decide
  hd_swap_9916 := by unfold fpParams1024; decide
  halpha_50_37 := by unfold fpParams1024; norm_num
  hdet0 := hdet0
  hD_err := fun R MU D hlat inv r hr => by
    have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
    have hD_pos := (hb.2.2.2.2.2 r hr).1
    have hD_hi := int_lt_pow2_of_rat_lt (hb.2.2.2.2.2 r hr).2.2
    have h1000 : 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) := by
      calc 1000 * D r < 1024 * (2 : Int) ^ 5096 :=
            lt_trans (by linarith only [hD_pos]) (mul_lt_mul_of_pos_left hD_hi (by decide))
        _ = (2 : Int) ^ 5106 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    have herr := hb.2.2.2.2.1 r hr
    have hlo : (9999999 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P := by
      have h' := Rat.cast_le (K := ℝ).mpr herr.1
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, rat_cast_pow2 FP_P] using h'
    have hhi : (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr herr.2
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, rat_cast_pow2 FP_P] using h'
    exact ⟨hD_pos, h1000, hlo, hhi⟩
  hprimal_enum := fun R MU D a q hq2 hqK haq hlat inv hgslo => by
    have hpe := mkPrimalEnumArith1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
    exact ⟨⟨fun _ => 228000, hpe.1⟩, hpe.2.1, hpe.2.2.1⟩
  hprimal_euclid := fun R MU D bestX a q haq hq2 hqK hlat inv hgslo hnz_bx hmin_bx =>
    sd_primal_euclid1024 hk2 hkN haq hq2 hqK hdet0 hrows0 hlat inv hgslo hnz_bx hmin_bx
  hpost_primal_lll := fun R R' MU D a q hq2 hqK haq hlat inv hblk hrm' =>
    sd_post_primal_lll1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hblk hrm'
  hdual_setup := fun R MU D a q hq2 hqK haq hlat inv hgslo => by
    have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
    have hds := mkDualSetupAndEnumArith1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
    have hbm : blockMax k a q (fromFinRow k R) ≤ sdMinitD := by
      unfold blockMax sdMinitD
      exact Finset.sup_le fun t ht => hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega)
    exact ⟨hds.1, ⟨fun _ => 228000, hds.2.1⟩, hds.2.2.1, hds.2.2.2.1, hds.2.2.2.2.1, hbm⟩
  hdual_euclid := fun R MU D bestX a q haq hq2 hqK hlat inv hgslo hnz_bx hmin_bx =>
    sd_dual_euclid1024 hk2 hkN haq hq2 hqK hdet0 hrows0 hlat inv hgslo hnz_bx hmin_bx
  hpost_dual_lll := fun R R' MU D a q hq2 hqK haq hlat inv hblk hbm' =>
    sd_post_dual_lll1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hblk hbm'
  hlll_prof30 := fun q gsRatio hq2 hq30 _ hlll =>
    ⟨⟨chernoffSpecC13_30.toProfile (by omega) hq30 hlll, le_rfl,
      by dsimp [ChernoffSpec.toProfile, chernoffSpecC13_30]; norm_num,
      by dsimp [ChernoffSpec.toProfile, chernoffSpecC13_30, c13FZ, c13RNum, c13Rows]; norm_num⟩,
     gsLoBound_le_of_lll37 (by omega) hlll⟩
  hlll_prof37 := fun q gsRatio hq2 hq37 _ hlll =>
    ⟨⟨chernoffSpecC13_37.toProfile (by omega) hq37 hlll, le_rfl,
      by dsimp [ChernoffSpec.toProfile, chernoffSpecC13_37]; norm_num,
      by dsimp [ChernoffSpec.toProfile, chernoffSpecC13_37, c13FZ, c13RNum, c13Rows]; norm_num⟩,
     gsLoBound_le_of_lll37 hq37 hlll⟩
  hfuel1 := fun R MU D hlat inv m hm => sd_fuel1_1024 hk2 hkN hdet0 hrows0 hlat inv hm
  hfuel3 := fun R MU D hlat inv b1 b2 b3 hb1 hb2 hb3 => sd_fuel3_1024 hk2 hkN hdet0 hrows0 hlat inv hb1 hb2 hb3

end HermiteSVP.Gen
