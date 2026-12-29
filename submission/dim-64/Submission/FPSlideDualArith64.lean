import Submission.FPSlideDualMathBridge

/-!
# Concrete `dim-64` Fixed-Point `FP-SlideDual-64` Arithmetic & `SDCtrlArith` (`FPSlideDualArith64`)

Instantiates all track-level numeric bounds for `dim-64` (`FP_N = 64`, `FP_MAX_Q = 64`,
`FP_DUAL_Q = 40`, `BETA_LVL1 = 20`, `BETA_LVL2 = 40`, `BETA_MAX = 64`, `FP_P_WORDS = 6`,
`FP_P = 384`, `FP_L_B = 2`, `FP_L_BTMP = 5`, `FP_L_MU = 7`, `FP_L_W = 14`,
`FP_DELTA = 1973/2000`, `alpha = 34/25`, `M_sq_0 = 2^204`, `S1 = 2^106`):
1. `fpParams64 : FPParams` (`d_swap = 19731/20000`, `e_half = 52`),
2. Tight `c = 7` pure-LLL per-size `ChernoffProfile` certificates (`nodeCapLLLAt`, `q = 2..25`)
   verified via pure `Nat` integer `decide` checks,
3. `hadamard_lllPhi_bound64`, `lll_bounds64`, `sdFuel1_64 = 23552`, `sdFuel3_L1 = 65573`,
   `sdFuel3_L2 = 22080` (all under the `9867/10000` drop),
4. Runtime-`q` primal (`2 ≤ q ≤ 64`, `1 / 100000000` precision) & dual (`2 ≤ q ≤ 40`, `1 / 1000000` precision)
   `FPEnum128ArithOk`, `DualSetupArithOk`, and relative precision bridges,
5. Complete `mkSDCtrlArith64 : SDCtrlArith fpParams64 B0 ...`.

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
-- 1. Elementary Power Bounds & Concrete `dim-64` LLL Parameters (`fpParams64`)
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

private theorem pow_10_64 : (10 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 213 := by
  have h16 : (10 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 53 * (11103 / 10000) := by norm_num
  have h64 : (10 : ℚ) ^ 64 ≤ ((2 : ℚ) ^ 53 * (11103 / 10000)) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  have hmul : ((2 : ℚ) ^ 53 * (11103 / 10000)) ^ 4 ≤ (2 : ℚ) ^ 213 := by
    rw [mul_pow, ← pow_mul, show 53 * 4 = 212 by decide, show (213 : Nat) = 212 + 1 by decide, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  exact h64.trans hmul

private theorem pow_34_25_le_pow2_63 {r : Nat} (hr : r ≤ 63) : (34 / 25 : ℚ) ^ r ≤ (2 : ℚ) ^ 28 := by
  have h16 : (34 / 25 : ℚ) ^ 16 ≤ 13745 / 100 := by norm_num
  have h15 : (34 / 25 : ℚ) ^ 15 ≤ 10107 / 100 := by norm_num
  have h63 : (34 / 25 : ℚ) ^ 63 ≤ (2 : ℚ) ^ 28 := by
    rw [show (63 : Nat) = 16 * 3 + 15 by decide, pow_add, pow_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h16 3) h15 (by positivity) (by positivity)).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h63

private theorem pow_1502_31_le : ∀ {r : Nat}, r ≤ 31 → (1502 / 1000 : ℚ) ^ r ≤ 300000 := by
  intro r hr
  have h10 : (1502 / 1000 : ℚ) ^ 10 ≤ 5845 / 100 := by norm_num
  have h31 : (1502 / 1000 : ℚ) ^ 31 ≤ 300000 := by
    rw [show (31 : Nat) = 10 * 3 + 1 by decide, pow_add, pow_mul, pow_one]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h10 3) (by positivity)).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h31

private theorem pow_1502_63_le : ∀ {r : Nat}, r ≤ 63 → (1502 / 1000 : ℚ) ^ r ≤ 143000000000 := by
  intro r hr
  have h16 : (1502 / 1000 : ℚ) ^ 16 ≤ 67105 / 100 := by norm_num
  have h15 : (1502 / 1000 : ℚ) ^ 15 ≤ 44678 / 100 := by norm_num
  have h63 : (1502 / 1000 : ℚ) ^ 63 ≤ 143000000000 := by
    rw [show (63 : Nat) = 16 * 3 + 15 by decide, pow_add, pow_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h16 3) h15 (by positivity) (by positivity)).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h63

private theorem pow_301_200_63_lt_R {r : Nat} (hr : r ≤ 63) : (301 / 200 : ℝ) ^ r < (2 : ℝ) ^ 38 := by
  have hQ : (301 / 200 : ℚ) ^ r < (2 : ℚ) ^ 38 := by
    have h16 : (301 / 200 : ℚ) ^ 16 ≤ 693 := by norm_num
    have h15 : (301 / 200 : ℚ) ^ 15 ≤ 461 := by norm_num
    have h63 : (301 / 200 : ℚ) ^ 63 < (2 : ℚ) ^ 38 := by
      rw [show (63 : Nat) = 16 * 3 + 15 by decide, pow_add, pow_mul]
      exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h16 3) h15 (by positivity) (by positivity)).trans_lt (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num) hr).trans_lt h63
  have h' := Rat.cast_lt (K := ℝ).mpr hQ
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h'

private theorem pow_half_19731_52 : 2 * 19731 ^ 52 < 20000 ^ 52 := by
  have h13 : (19731 / 20000 : ℚ) ^ 13 ≤ 83862 / 100000 := by norm_num
  have h52 : (2 : ℚ) * (19731 / 20000 : ℚ) ^ 52 < 1 := by
    rw [show (52 : Nat) = 13 * 4 by decide, pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h13 4) (by norm_num)).trans_lt (by norm_num)
  rw [div_pow] at h52
  have hden : (0 : ℚ) < (20000 : ℚ) ^ 52 := by positivity
  have h5 : (2 : ℚ) * (19731 : ℚ) ^ 52 < (20000 : ℚ) ^ 52 := by
    rwa [mul_div_assoc', div_lt_one hden] at h52
  exact_mod_cast h5

def fpParams64 : FPParams where
  alpha := 34 / 25
  M_sq_0 := (2 : ℚ) ^ 204
  S1_nat := 2 ^ 106
  d_swap_num := 19731
  d_swap_den := 20000
  e_half := 52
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
    change (1 + (64 : ℚ)) * (2 : ℚ) ^ 204 ≤ ((2 ^ 106 : Nat) : ℚ) ^ 2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (1 + (64 : ℚ)) * (2 : ℚ) ^ 204
        ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 204 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 211 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 212 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 106) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (8 : ℚ) ^ 64 * 1000000 ≤ (2 : ℚ) ^ 384
    calc (8 : ℚ) ^ 64 * 1000000
        = ((2 : ℚ) ^ 3) ^ 64 * 1000000 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
      _ = (2 : ℚ) ^ 192 * 1000000 := by rw [← pow_mul]
      _ ≤ (2 : ℚ) ^ 192 * (2 : ℚ) ^ 20 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 212 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 384 := q_pow2_le (by decide)
  hP_unred := by
    change 7000 * (10 : ℚ) ^ 64 * ((2 ^ 106 : Nat) : ℚ) ≤ (2 : ℚ) ^ 384
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 7000 * (10 : ℚ) ^ 64 * (2 : ℚ) ^ 106
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 213 * (2 : ℚ) ^ 106 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_10_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 332 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 384 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_19731_52
  hS1_fit_B := by
    have he : 64 * FP_L_B - 1 = 127 := by decide
    change ((2 ^ 106 : Nat) : Int) < (2 : Int) ^ (64 * FP_L_B - 1)
    rw [he, Nat.cast_pow, Nat.cast_ofNat]
    exact int_pow2_lt (by decide)
  hGram_fit_sum := by
    have hnat : 64 * (2 ^ 106) ^ 2 < 2 ^ 319 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 64 := rfl
    have he : 64 * (2 * FP_L_B + 1) - 1 = 319 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hGram_fit_shift := by
    have hnat : 64 * (2 ^ 106) ^ 2 < 2 ^ 511 := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 64 := rfl
    have he : 64 * (FP_L_W - FP_P_WORDS) - 1 = 511 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hChol_R_fit := by
    change (4 * (64 : ℚ) + 2) * ((2 ^ 106 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (64 : ℚ) + 2) * ((2 : ℚ) ^ 106) ^ 2 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 212 * (2 : ℚ) ^ 384 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 605 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 106 : Nat) : ℚ) < (2 : ℚ) ^ 319
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 106
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 106 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 169 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 106 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 319
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (48 / 25 : ℚ) ^ 64 * ((2 : ℚ) ^ 106) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 212 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 276 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 106 : Nat) : ℚ) * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 106 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 106 * (2 : ℚ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 553 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (48 / 25 : ℚ) ^ 64 * ((2 ^ 106 : Nat) : ℚ) * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (48 / 25 : ℚ) ^ 64 * (2 : ℚ) ^ 106 * (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 61 * (2 : ℚ) ^ 106 * (2 : ℚ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_64 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 554 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 447
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (64 : ℚ) + 2) * ((2 ^ 106 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 384 * (2000 : ℚ) < (2 : ℚ) ^ 895
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (64 : ℚ) + 2) * ((2 : ℚ) ^ 106) ^ 2 * (2 : ℚ) ^ 384 * (2000 : ℚ)
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 212 * (2 : ℚ) ^ 384 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 616 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)

-- =====================================================================
-- 2. Tight `c = 7` Pure-LLL `ChernoffSpec` Table (Pure `Nat` `decide`!)
-- =====================================================================

def nodeCapLLLAt : Nat → Nat
  |  2 => 2201
  |  3 => 3350
  |  4 => 4661
  |  5 => 6398
  |  6 => 9137
  |  7 => 14243
  |  8 => 25383
  |  9 => 53604
  | 10 => 136116
  | 11 => 413758
  | 12 => 1489206
  | 13 => 6292668
  | 14 => 31081406
  | 15 => 179151913
  | 16 => 1204428148
  | 17 => 9443259956
  | 18 => 86344372565
  | 19 => 920698584781
  | 20 => 11448978853528
  | 21 => 166029656493168
  | 22 => 2807843741533315
  | 23 => 55377136623417662
  | 24 => 1273668604624667406
  | 25 => 34162721413823877703
  | _  => 2201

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

private structure ThetaRow7 where
  isLarge : Bool
  u : Nat
  pNum : Nat
  tNum : Nat
  qNum : Nat
  rNum : Nat

private def c7Rows : List ThetaRow7 := [
  ⟨true ,  0,  700000,   57020,       0,   10019⟩,
  ⟨true ,  1,  514705,   36133,       0,   10119⟩,
  ⟨true ,  2,  378460,   25746,       0,   10466⟩,
  ⟨false,  3,    3546,   24258,   10626,   11258⟩,
  ⟨false,  4,    4823,   33341,   12391,   12594⟩,
  ⟨false,  5,    6559,   51189,   14451,   14494⟩,
  ⟨false,  6,    8921,   90568,   16852,   16858⟩,
  ⟨false,  7,   12133,  189517,   19653,   19654⟩,
  ⟨false,  8,   16000,  428666,   22919,   22920⟩,
  ⟨false,  9,   16000,  428666,   26728,   26729⟩,
  ⟨false, 10,   16000,  428666,   31169,   31170⟩,
  ⟨false, 11,   16000,  428666,   36349,   36350⟩,
  ⟨false, 12,   16000,  428666,   42390,   42391⟩,
  ⟨false, 13,   16000,  428666,   49435,   49436⟩,
  ⟨false, 14,   16000,  428666,   57650,   57651⟩,
  ⟨false, 15,   16000,  428666,   67231,   67232⟩,
  ⟨false, 16,   16000,  428666,   78404,   78405⟩,
  ⟨false, 17,   16000,  428666,   91434,   91435⟩,
  ⟨false, 18,   16000,  428666,  106630,  106631⟩,
  ⟨false, 19,   16000,  428666,  124350,  124351⟩,
  ⟨false, 20,   16000,  428666,  145016,  145017⟩,
  ⟨false, 21,   16000,  428666,  169116,  169117⟩,
  ⟨false, 22,   16000,  428666,  197222,  197223⟩,
  ⟨false, 23,   16000,  428666,  229998,  229999⟩,
  ⟨false, 24,   16000,  428666,  268222,  268223⟩
]

private def c7RNum (u : Nat) : Nat := (c7Rows.getD u ⟨true, 0, 1, 20000, 0, 10019⟩).rNum
private def c7FZ (u : Nat) : Rat := (c7RNum u : Rat) / 10000
private def c7FP (u : Nat) : Rat := (c7FZ u - 1) / 2

private def checkTaylorNat (p D Tnum : Nat) : Bool :=
  decide (10000 < Tnum) &&
  decide (Tnum * 120 * (4 * D) ^ 5 ≤
    10000 * (120 * (4 * D) ^ 5 + 120 * p * (4 * D) ^ 4 + 60 * p ^ 2 * (4 * D) ^ 3 +
      20 * p ^ 3 * (4 * D) ^ 2 + 5 * p ^ 4 * (4 * D) + p ^ 5))

private def checkRow7Nat (u : Nat) : Bool :=
  let row := c7Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
  if row.u != u then false
  else if row.isLarge then
    decide (10000 ≤ row.rNum) &&
    decide (row.pNum * 34 ^ u ≤ 7 * 100000 * 25 ^ u) &&
    checkTaylorNat row.pNum 100000 row.tNum &&
    decide (2 * 10000 ^ 5 ≤ (row.rNum - 10000) * (row.tNum ^ 4 - 10000 ^ 4))
  else
    decide (10000 ≤ row.rNum) &&
    decide (3141593 * 10000 ^ 2 * 34 ^ u ≤ row.qNum ^ 2 * 7 * 1000000 * 25 ^ u) &&
    decide (row.pNum * 7 * 10000 * 25 ^ u ≤ 98696 * 1000 * 34 ^ u) &&
    checkTaylorNat row.pNum 1000 row.tNum &&
    decide (row.qNum * (row.tNum ^ 4 + 10000 ^ 4) ≤ row.rNum * (row.tNum ^ 4 - 10000 ^ 4))

private theorem c7_rows_ok : (List.range 25).all checkRow7Nat = true := by decide

private theorem c7_rNum_ge : ∀ u, 10000 ≤ c7RNum u := by
  intro u
  by_cases hu : u < 25
  · have hchk := List.all_eq_true.mp c7_rows_ok u (List.mem_range.mpr hu)
    unfold checkRow7Nat at hchk
    set row := c7Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
    have hlen : u < c7Rows.length := by simpa [c7Rows] using hu
    have hreq : c7RNum u = row.rNum := by
      unfold c7RNum; dsimp only [row]
      rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
    rw [hreq]
    by_cases hne : row.u != u
    · simp [hne] at hchk
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hlg : row.isLarge <;> simp only [hlg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      · exact hchk.1.1.1.1
      · exact hchk.1.1.1
  · have hlen : c7Rows.length ≤ u := by simp [c7Rows]; omega
    unfold c7RNum; rw [List.getD_eq_default _ _ hlen]; decide

private theorem c7_fZ_ge1 (u : Nat) : (1 : Rat) ≤ c7FZ u := by
  unfold c7FZ
  have h : (10000 : Rat) ≤ (c7RNum u : Rat) := by exact_mod_cast c7_rNum_ge u
  linarith

private theorem sqrt_pi_div_c_34_25_le {c q : Rat} (hc : 0 < c) (hq : 0 ≤ q) (u : Nat)
    (hsq : (3141593 / 1000000 : Rat) * (34 : Rat) ^ u ≤ q ^ 2 * c * (25 : Rat) ^ u) :
    Real.sqrt (Real.pi / (c : ℝ) * (((34 : ℝ) / 25) ^ u)) ≤ (q : ℝ) := by
  have hpi : Real.pi ≤ ((3141593 / 1000000 : Rat) : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hsqR : ((3141593 / 1000000 : Rat) : ℝ) * (34 : ℝ) ^ u ≤
      (q : ℝ) ^ 2 * (c : ℝ) * (25 : ℝ) ^ u := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr hsq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using hc'
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h25 : (0 : ℝ) < (25 : ℝ) ^ u := by positivity
  have hdiv : Real.pi / (c : ℝ) * (((34 : ℝ) / 25) ^ u) ≤ (q : ℝ) ^ 2 := by
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (mul_pos hcR h25)]
    have h1 : Real.pi * (34 : ℝ) ^ u ≤ ((3141593 / 1000000 : Rat) : ℝ) * (34 : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right hpi (by positivity)
    linarith
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hqR)

private theorem c7_theta3_le {u : Nat} (hu : u < 25) :
    theta3 ((7 : ℝ) * (((25 : ℝ) / 34) ^ u)) ≤ (c7FZ u : ℝ) := by
  have hchk := List.all_eq_true.mp c7_rows_ok u (List.mem_range.mpr hu)
  unfold checkRow7Nat checkTaylorNat at hchk
  set row := c7Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
  have hlen : u < c7Rows.length := by simpa [c7Rows] using hu
  have hreq : c7RNum u = row.rNum := by
    unfold c7RNum; dsimp only [row]
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
  have hfz : (c7FZ u : ℝ) = (row.rNum : ℝ) / 10000 := by unfold c7FZ; rw [hreq]; push_cast; rfl
  rw [hfz]
  have ha : 0 < (7 : ℝ) * (((25 : ℝ) / 34) ^ u) := by positivity
  by_cases hne : row.u != u
  · simp [hne] at hchk
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hlg : row.isLarge
    · -- Small branch (`isLarge = false`): dual Poisson bound
      simp only [hlg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨_, hsqN⟩, hyN⟩, ⟨hTgt, hTtay⟩⟩, hdualN⟩ := hchk
      have hsqQ : (3141593 / 1000000 : Rat) * (34 : Rat) ^ u ≤
          ((row.qNum : Rat) / 10000) ^ 2 * 7 * (25 : Rat) ^ u := by
        have hR : (3141593 : Rat) * 10000 ^ 2 * (34 : Rat) ^ u ≤
            (row.qNum : Rat) ^ 2 * 7 * 1000000 * (25 : Rat) ^ u := by exact_mod_cast hsqN
        rw [div_pow]; linarith only [hR]
      have hpi_eq : Real.pi / ((7 : ℝ) * (((25 : ℝ) / 34) ^ u)) =
          Real.pi / (7 : ℝ) * (((34 : ℝ) / 25) ^ u) := by rw [div_pow, div_pow]; field_simp
      have hsqrt_le : Real.sqrt (Real.pi / ((7 : ℝ) * (((25 : ℝ) / 34) ^ u))) ≤ (row.qNum : ℝ) / 10000 := by
        rw [hpi_eq]
        have h := sqrt_pi_div_c_34_25_le (c := 7) (q := (row.qNum : Rat) / 10000) (by norm_num) (by positivity) u hsqQ
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
      have hpi_sq_gt : (98696 / 10000 : ℝ) ≤ Real.pi ^ 2 := by
        have hlo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; linarith
        calc (98696 / 10000 : ℝ) ≤ (3141592 / 1000000 : ℝ) ^ 2 := by norm_num
          _ ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hlo.le 2
      have hy_le : (row.pNum : ℝ) / 1000 ≤ Real.pi ^ 2 / ((7 : ℝ) * (((25 : ℝ) / 34) ^ u)) := by
        have hR : (row.pNum : ℝ) * 7 * 10000 * (25 : ℝ) ^ u ≤ 98696 * 1000 * (34 : ℝ) ^ u := by exact_mod_cast hyN
        rw [le_div_iff₀ ha, div_pow]
        have h1 : (row.pNum : ℝ) / 1000 * (7 * ((25 : ℝ) ^ u / (34 : ℝ) ^ u)) ≤ 98696 / 10000 := by
          rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (34 : ℝ) ^ u)]
          linarith only [hR]
        exact h1.trans hpi_sq_gt
      set E : ℝ := ((row.tNum : ℝ) / 10000) ^ 4
      have hTgtR : (1 : ℝ) < (row.tNum : ℝ) / 10000 := by
        have : (10000 : ℝ) < (row.tNum : ℝ) := by exact_mod_cast hTgt
        linarith
      have hE_gt1 : 1 < E := one_lt_pow₀ hTgtR (by decide)
      have hexp : E ≤ Real.exp (Real.pi ^ 2 / ((7 : ℝ) * (((25 : ℝ) / 34) ^ u))) :=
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
      have hloR : (row.pNum : ℝ) / 100000 ≤ (7 : ℝ) * (((25 : ℝ) / 34) ^ u) := by
        have hR : (row.pNum : ℝ) * (34 : ℝ) ^ u ≤ 7 * 100000 * (25 : ℝ) ^ u := by exact_mod_cast hloN
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (34 : ℝ) ^ u)]
        linarith only [hR]
      set E : ℝ := ((row.tNum : ℝ) / 10000) ^ 4
      have hTgtR : (1 : ℝ) < (row.tNum : ℝ) / 10000 := by
        have : (10000 : ℝ) < (row.tNum : ℝ) := by exact_mod_cast hTgt
        linarith
      have hE_gt1 : 1 < E := one_lt_pow₀ hTgtR (by decide)
      have hexp : E ≤ Real.exp ((7 : ℝ) * (((25 : ℝ) / 34) ^ u)) :=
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

/-- Pure-`Nat` scaled ceiling upper bound for `chernoffH c7FZ` (`scale = 10000`). -/
private def c7HNat : Nat → Nat
  | 0 => 10000
  | 1 => 10000
  | u + 2 => 10000 + (c7RNum (u + 1) * c7HNat (u + 1) + 9999) / 10000

/-- Pure-`Nat` scaled ceiling upper bound for `chernoffS c7FZ c7FP` (`scale = 10000`). -/
private def c7SNat : Nat → Nat
  | 0 => 10000
  | u + 1 => 10000 + c7SNat u + ((c7RNum (u + 1) - 10000) * c7HNat (u + 1) + 19999) / 20000

private theorem chernoffH_le_c7HNat : ∀ u, chernoffH c7FZ u ≤ (c7HNat u : Rat) / 10000
  | 0 => by simp [chernoffH, c7HNat]
  | 1 => by simp [chernoffH, c7HNat]
  | u + 2 => by
    simp only [chernoffH, c7HNat]
    have ih := chernoffH_le_c7HNat (u + 1)
    have hfz : c7FZ (u + 1) = (c7RNum (u + 1) : Rat) / 10000 := rfl
    have hmul : c7FZ (u + 1) * chernoffH c7FZ (u + 1) ≤
        ((c7RNum (u + 1) * c7HNat (u + 1) : Nat) : Rat) / 100000000 := by
      rw [hfz, Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : Rat) ≤ (c7RNum (u + 1) : Rat) / 10000)
      linarith only [this]
    have hceil : (c7RNum (u + 1) * c7HNat (u + 1) : Nat) ≤
        ((c7RNum (u + 1) * c7HNat (u + 1) + 9999) / 10000) * 10000 := by omega
    have hceilQ : ((c7RNum (u + 1) * c7HNat (u + 1) : Nat) : Rat) / 100000000 ≤
        (((c7RNum (u + 1) * c7HNat (u + 1) + 9999) / 10000 : Nat) : Rat) / 10000 := by
      have h' : ((c7RNum (u + 1) * c7HNat (u + 1) : Nat) : Rat) ≤
          (((c7RNum (u + 1) * c7HNat (u + 1) + 9999) / 10000 : Nat) : Rat) * 10000 := by exact_mod_cast hceil
      linarith only [h']
    push_cast; linarith only [hmul, hceilQ]

private theorem chernoffS_le_c7SNat : ∀ u, chernoffS c7FZ c7FP u ≤ (c7SNat u : Rat) / 10000
  | 0 => by simp [chernoffS, c7SNat]
  | u + 1 => by
    simp only [chernoffS, c7SNat]
    have ihS := chernoffS_le_c7SNat u
    have ihH := chernoffH_le_c7HNat (u + 1)
    have hr := c7_rNum_ge (u + 1)
    have hfp : c7FP (u + 1) = ((c7RNum (u + 1) - 10000 : Nat) : Rat) / 20000 := by
      unfold c7FP c7FZ; rw [Nat.cast_sub hr]; push_cast; ring
    have hmul : c7FP (u + 1) * chernoffH c7FZ (u + 1) ≤
        (((c7RNum (u + 1) - 10000) * c7HNat (u + 1) : Nat) : Rat) / 200000000 := by
      rw [hfp, Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left ihH (by positivity : (0 : Rat) ≤ ((c7RNum (u + 1) - 10000 : Nat) : Rat) / 20000)
      linarith only [this]
    have hceil : ((c7RNum (u + 1) - 10000) * c7HNat (u + 1) : Nat) ≤
        (((c7RNum (u + 1) - 10000) * c7HNat (u + 1) + 19999) / 20000) * 20000 := by omega
    have hceilQ : (((c7RNum (u + 1) - 10000) * c7HNat (u + 1) : Nat) : Rat) / 200000000 ≤
        ((((c7RNum (u + 1) - 10000) * c7HNat (u + 1) + 19999) / 20000 : Nat) : Rat) / 10000 := by
      have h' : (((c7RNum (u + 1) - 10000) * c7HNat (u + 1) : Nat) : Rat) ≤
          ((((c7RNum (u + 1) - 10000) * c7HNat (u + 1) + 19999) / 20000 : Nat) : Rat) * 20000 := by exact_mod_cast hceil
      linarith only [h']
    push_cast; linarith only [ihS, hmul, hceilQ]

private theorem exp_7_le_1097 : Real.exp (7 : ℝ) ≤ (1097 : ℝ) := by
  have h1 : Real.exp ((7 : Rat) : ℝ) ≤ (expUpperRat 6 4 7 : ℝ) :=
    exp_le_expUpperRat (by norm_num) 6 4 (by decide) (by norm_num)
  have h2 : expUpperRat 6 4 7 ≤ (1097 : Rat) := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2R : (expUpperRat 6 4 7 : ℝ) ≤ (1097 : ℝ) := by exact_mod_cast h2
  simpa using h1.trans h2R

private theorem nodeCapLLLAt_step_all :
    (List.range 23).all (fun i => decide (nodeCapLLLAt (i + 2) ≤ nodeCapLLLAt (i + 3))) = true := by decide

theorem nodeCapLLLAt_mono {q₁ q₂ : Nat} (hq1 : 2 ≤ q₁) (hle : q₁ ≤ q₂) (hq2 : q₂ ≤ 25) :
    nodeCapLLLAt q₁ ≤ nodeCapLLLAt q₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : q₁ ≤ m := hm
    have hstep := List.all_eq_true.mp nodeCapLLLAt_step_all (m - 2) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, show m - 2 + 2 = m by omega, show m - 2 + 3 = m + 1 by omega] at hstep
    exact (ih (by omega)).trans hstep

private theorem c7_S_all_nat :
    (List.range 24).all (fun i => decide (1097 * c7SNat (i + 1) ≤ nodeCapLLLAt (i + 2) * 10000)) = true := by decide

private theorem c7_S_nat {q : Nat} (hq2 : 2 ≤ q) (hq25 : q ≤ 25) :
    1097 * c7SNat (q - 1) ≤ nodeCapLLLAt q * 10000 := by
  have h := List.all_eq_true.mp c7_S_all_nat (q - 2) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show q - 2 + 1 = q - 1 by omega, show q - 2 + 2 = q by omega] at h
  exact h

private theorem chernoffS_c7_nn (u : Nat) : (0 : ℝ) ≤ (chernoffS c7FZ c7FP u : ℝ) := by
  have h : (1 : ℝ) ≤ chernoffSR (fun k => (c7FZ k : ℝ)) (fun k => (c7FP k : ℝ)) u :=
    chernoffSR_ge_one _ _ (fun j => by have := c7_fZ_ge1 j; have h' := Rat.cast_le (K := ℝ).mpr this; simp at h'; linarith)
      (fun j => by unfold c7FP; have := c7_fZ_ge1 j; have h' := Rat.cast_le (K := ℝ).mpr this; simp at h' ⊢; linarith) u
  rw [chernoffSR_of_rat] at h; linarith

private noncomputable def mkChernoffProfileC7 {q : Nat} {gsRatio : Nat → ℝ}
    (hq2 : 2 ≤ q) (hq25 : q ≤ 25)
    (hlll : ∀ u < q, ((25 : ℝ) / 34) ^ u ≤ gsRatio u) : ChernoffProfile q gsRatio where
  c := 7
  hc_pos := by norm_num
  fZ := fun u => (c7FZ u : ℝ)
  fP := fun u => (c7FP u : ℝ)
  hfZ_nn := fun u => by exact_mod_cast le_trans zero_le_one (c7_fZ_ge1 u)
  hfP_nn := fun u => by
    have h : (0 : Rat) ≤ c7FP u := by unfold c7FP; linarith [c7_fZ_ge1 u]
    exact_mod_cast h
  hfZ := fun u hu => by
    have ha : 0 < (7 : ℝ) * (((25 : ℝ) / 34) ^ u) := by positivity
    have hle : (7 : ℝ) * (((25 : ℝ) / 34) ^ u) ≤ (7 : ℝ) * gsRatio u :=
      mul_le_mul_of_nonneg_left (hlll u hu) (by norm_num)
    exact (theta3_antitone ha hle).trans (c7_theta3_le (by omega))
  hfP := fun u hu => by
    have ha : 0 < (7 : ℝ) * (((25 : ℝ) / 34) ^ u) := by positivity
    have hle : (7 : ℝ) * (((25 : ℝ) / 34) ^ u) ≤ (7 : ℝ) * gsRatio u :=
      mul_le_mul_of_nonneg_left (hlll u hu) (by norm_num)
    have h1 := (theta3_antitone ha hle).trans (c7_theta3_le (by omega))
    have h2 : (c7FP u : ℝ) = ((c7FZ u : ℝ) - 1) / 2 := by unfold c7FP; push_cast; rfl
    rw [h2]; linarith
  nodeUB := nodeCapLLLAt q
  hnodeUB := by
    rw [chernoffSR_of_rat]
    have h1 : Real.exp (7 : ℝ) * (chernoffS c7FZ c7FP (q - 1) : ℝ) ≤
        (1097 : ℝ) * (chernoffS c7FZ c7FP (q - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right exp_7_le_1097 (chernoffS_c7_nn (q - 1))
    have hS : (chernoffS c7FZ c7FP (q - 1) : ℝ) ≤ (c7SNat (q - 1) : ℝ) / 10000 := by
      have h' := Rat.cast_le (K := ℝ).mpr (chernoffS_le_c7SNat (q - 1))
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h'
    have hN : (1097 : ℝ) * (c7SNat (q - 1) : ℝ) ≤ (nodeCapLLLAt q : ℝ) * 10000 := by
      exact_mod_cast c7_S_nat hq2 hq25
    have h2 : (1097 : ℝ) * (chernoffS c7FZ c7FP (q - 1) : ℝ) ≤ (nodeCapLLLAt q : ℝ) := by linarith only [hS, hN]
    exact h1.trans h2

private theorem gsLoBound_le_of_lll25 {q : Nat} {gsRatio : Nat → ℝ}
    (hq25 : q ≤ 25) (hlll : ∀ j < q, ((25 : ℝ) / 34) ^ j ≤ gsRatio j) :
    ∀ j < q, gsLoBound q ≤ gsRatio j := fun j hj => by
  unfold gsLoBound; rw [ite_eq_left (by omega : q ≤ 32)]
  have h1 : (1 / 107 ^ 2 : ℝ) ≤ ((25 : ℝ) / 34) ^ 24 := by
    have hnat : (34 : Nat) ^ 24 ≤ 107 ^ 2 * 25 ^ 24 := by decide
    have hR : (34 : ℝ) ^ 24 ≤ (107 : ℝ) ^ 2 * (25 : ℝ) ^ 24 := by exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 : ((25 : ℝ) / 34) ^ 24 ≤ ((25 : ℝ) / 34) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (h1.trans h2).trans (hlll j hj)

-- =====================================================================
-- 3. Universal Hadamard Potential & LLL GS/Row Bounds (`dim-64`)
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

theorem hadamard_lllPhi_bound64 {k : Nat} (R : Fin k → Fin k → Int)
    (hdet : (Matrix.of R).det ≠ 0) (hk2 : 2 ≤ k)
    (hrows : ∀ r (hr : r < k), rowSqQ R r hr ≤ fpParams64.M_sq_0) :
    (fpParams64.d_swap_num : Int) ^ (fpParams64.e_half * (204 * (k * (k - 1) / 2))) * lllPhi (gramMat R) <
      (fpParams64.d_swap_den : Int) ^ (fpParams64.e_half * (204 * (k * (k - 1) / 2))) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat R) m : ℚ) ≤ ((2 : ℚ) ^ 204) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ R hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ R j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 204 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props R hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum R hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ R j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ R l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props R hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ R j.val (by omega) ≤ rowSqQ R j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat R) : ℚ) ≤ (2 : ℚ) ^ (204 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat R) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 204) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos R hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat R) ≤ (2 : Int) ^ (204 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 204 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (fpParams64.d_swap_num : Int) ^ fpParams64.e_half <
      (fpParams64.d_swap_den : Int) ^ fpParams64.e_half := by exact_mod_cast fpParams64.hpow_half
  have hpow_lt : ((2 : Int) * (fpParams64.d_swap_num : Int) ^ fpParams64.e_half) ^ E <
      ((fpParams64.d_swap_den : Int) ^ fpParams64.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (fpParams64.d_swap_num : Int) ^ (fpParams64.e_half * E) * (2 : Int) ^ E =
      ((2 : Int) * (fpParams64.d_swap_num : Int) ^ fpParams64.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (fpParams64.d_swap_den : Int) ^ (fpParams64.e_half * E) =
      ((fpParams64.d_swap_den : Int) ^ fpParams64.e_half) ^ E := by rw [← pow_mul]
  have hmul : (fpParams64.d_swap_num : Int) ^ (fpParams64.e_half * E) * lllPhi (gramMat R) ≤
      (fpParams64.d_swap_num : Int) ^ (fpParams64.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  rw [hL] at hmul; rw [hR]
  exact lt_of_le_of_lt hmul hpow_lt

private theorem lll_bounds64 {k : Nat} {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk1 : 1 ≤ k) (hkN : k ≤ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha) :
    (∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 98) ∧
    (∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 28 ≤ gsSqQ R r hr) ∧
    (∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 106) ∧
    (∀ r < k, rowMax k (fromFinRow k R) r ≤ 2 ^ 53) ∧
    (∀ r (hr : r < k), (9999999 / 10000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * gsSqQ R r hr) ∧
    (∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 355 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 483) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hlll := lll_gsSqQ_and_rowSqQ_le_init (by omega) hdet0 hlat hrows0 (by positivity) inv
  have ha_pow : fpParams64.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 28 := pow_34_25_le_pow2_63 (by omega)
  have hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 98 := fun r hr =>
    (hlll.2.1 r hr).trans ((mul_le_mul_of_nonneg_right ha_pow (by positivity)).trans_eq (by rw [← pow_add]))
  have hm_gs : ∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 28 ≤ gsSqQ R r hr := fun r hr => by
    have hlow := fp_gsSqQ_lower inv hr
    have hpow : fpParams64.alpha ^ r ≤ (2 : ℚ) ^ 28 := pow_34_25_le_pow2_63 (by omega)
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℚ) ≤ fpParams64.alpha ^ r * gsSqQ R r hr := hlow
      _ ≤ (2 : ℚ) ^ 28 * gsSqQ R r hr := mul_le_mul_of_nonneg_right hpow hgs_pos.le
      _ = gsSqQ R r hr * (2 : ℚ) ^ 28 := mul_comm _ _
  have hrow_le : ∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 106 := fun r hr => by
    have h1 := hlll.2.2 r hr
    have hk_le : (1 + (k : ℚ)) ≤ (2 : ℚ) ^ 7 := by
      have : (k : ℚ) ≤ 64 := by exact_mod_cast hkN
      linarith [show (65 : ℚ) ≤ (2 : ℚ) ^ 7 by norm_num]
    calc rowSqQ R r hr ≤ (1 + (k : ℚ)) * (fpParams64.alpha ^ (k - 1) * (2 : ℚ) ^ 70) := h1
      _ ≤ (2 : ℚ) ^ 7 * ((2 : ℚ) ^ 28 * (2 : ℚ) ^ 70) :=
          mul_le_mul hk_le (mul_le_mul_of_nonneg_right ha_pow (by positivity))
            (mul_nonneg (pow_nonneg (by unfold fpParams64; norm_num) _) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 105 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 106 := q_pow2_le (by decide)
  have hrmax : ∀ r (hr : r < k), rowMax k (fromFinRow k R) r ≤ 2 ^ 53 := fun r hr => by
    unfold rowMax
    refine Finset.sup_le fun c hc => ?_
    have hck := Finset.mem_range.mp hc
    simp only [fromFinRow, hr, hck, and_self, dite_true]
    have hsq : (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 ≤ rowSqQ R r hr := by
      rw [rowSqQ_eq_sum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (R ⟨r, hr⟩ j : ℚ)) (Finset.mem_univ (⟨c, hck⟩ : Fin k))
    have hle : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 ≤ ((2 ^ 53 : Nat) : ℚ) ^ 2 := by
      have h1 : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 = (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
      rw [h1]
      have hrhs : (2 : ℚ) ^ 106 = ((2 ^ 53 : Nat) : ℚ) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      exact (hsq.trans (hrow_le r hr)).trans_eq hrhs
    have hq : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ≤ ((2 ^ 53 : Nat) : ℚ) := by
      nlinarith only [hle, show (0 : ℚ) ≤ ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) by positivity,
                      show (0 : ℚ) ≤ ((2 ^ 53 : Nat) : ℚ) by positivity]
    exact Nat.cast_le.mp hq
  have hD_err : ∀ r (hr : r < k), (9999999 / 10000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * gsSqQ R r hr := fun r hr => by
    have he := inv.hD_err r hr
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    have h8 : (8 : ℚ) ^ r / (2 : ℚ) ^ FP_P ≤ 1 / 10000000 := by
      rw [div_le_div_iff₀ h2P_pos (by norm_num)]
      calc (8 : ℚ) ^ r * 10000000 ≤ (8 : ℚ) ^ 64 * (2 : ℚ) ^ 24 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num) (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 216 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 384 := q_pow2_le (by decide)
        _ = 1 * (2 : ℚ) ^ FP_P := by rw [one_mul]; rfl
    have hab := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right h8 hgs_pos.le))
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  have hD_rng : ∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 355 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 483 := fun r hr => by
    have hpos := (fp_D_pos inv hr).2
    have hlo1 := (hD_err r hr).1
    have hhi1 := (hD_err r hr).2
    have hlo : (2 : ℚ) ^ 355 < (D r : ℚ) := by
      have h1 : (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 28) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P :=
        (mul_le_mul_of_nonneg_left (hm_gs r hr) (by norm_num)).trans hlo1
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (2 : ℚ) ^ 355 < (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 28) * (2 : ℚ) ^ FP_P := by
        change (2 : ℚ) ^ 355 < (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 28) * (2 : ℚ) ^ 384
        rw [show (384 : Nat) = 28 + 1 + 355 by decide, pow_add, pow_add, pow_one]
        have ha_pos : (0 : ℚ) < (2 : ℚ) ^ 28 := by positivity
        have hlo_pos : (0 : ℚ) < (2 : ℚ) ^ 355 := by positivity
        have hcancel : (1 / (2 : ℚ) ^ 28) * ((2 : ℚ) ^ 28 * 2 * (2 : ℚ) ^ 355) = 2 * (2 : ℚ) ^ 355 := by
          field_simp [ha_pos.ne']
        rw [mul_assoc, hcancel]
        calc (2 : ℚ) ^ 355 = 1 * (2 : ℚ) ^ 355 := (one_mul _).symm
          _ < ((9999999 / 10000000 : ℚ) * 2) * (2 : ℚ) ^ 355 :=
              mul_lt_mul_of_pos_right (by norm_num) hlo_pos
          _ = (9999999 / 10000000 : ℚ) * (2 * (2 : ℚ) ^ 355) := mul_assoc _ _ _
      exact h3.trans_le h2
    have hhi : (D r : ℚ) < (2 : ℚ) ^ 483 := by
      have h1 : (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 98 :=
        hhi1.trans (mul_le_mul_of_nonneg_left (hM_gs r hr) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 98 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 483 := by
        change (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 98 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 483
        rw [show (483 : Nat) = 1 + 98 + 384 by decide, pow_add, pow_add, pow_one]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ 98 * (2 : ℚ) ^ 384 := by positivity
        calc (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 98 * (2 : ℚ) ^ 384
            = (10000001 / 10000000 : ℚ) * ((2 : ℚ) ^ 98 * (2 : ℚ) ^ 384) := mul_assoc _ _ _
          _ < 2 * ((2 : ℚ) ^ 98 * (2 : ℚ) ^ 384) := mul_lt_mul_of_pos_right (by norm_num) hpos
          _ = 2 * (2 : ℚ) ^ 98 * (2 : ℚ) ^ 384 := (mul_assoc _ _ _).symm
      exact h2.trans_lt h3
    exact ⟨hpos, hlo, hhi⟩
  exact ⟨hM_gs, hm_gs, hrow_le, hrmax, hD_err, hD_rng⟩

-- =====================================================================
-- 4. Unified Runtime-`q` (`2 ≤ q ≤ 64`) `fpRTop`, Ratio, & `Try128ArithBounds`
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

private theorem block64_rtop_and_ratio {D : Nat → Int} {a q : Nat} {R_cap : Nat}
    (hq1 : 1 ≤ q) (hq64 : q ≤ 64) (hR_cap : R_cap = 107 ∨ R_cap = 60)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hDa_lo : (2 : ℚ) ^ 355 < (D a : ℚ))
    (hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 513)
    (hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2) :
    0 < fpRTop FP_P D a q ∧
    fpRTop FP_P D a q ≤ (1001002 / 1000000 : ℝ) * (D a : ℝ) ∧
    (∀ r < q, fpRem0 (D a) < (2 : Int) ^ 14 * D (a + r)) ∧
    (∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have hrem0_tight_Q : (fpRem0 (D a) : ℚ) ≤ (1001001 / 1000000 : ℚ) * (D a : ℚ) := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h10k : (1000000 : ℚ) < (D a : ℚ) :=
      (lt_of_lt_of_le (by norm_num : (1000000 : ℚ) < (2 : ℚ) ^ 20) (q_pow2_le (by decide : 20 ≤ 355))).trans hDa_lo
    linarith only [h1, h10k]
  have hrem0_Q : (fpRem0 (D a) : ℚ) ≤ (10011 / 10000 : ℚ) * (D a : ℚ) := by
    have hDaQ : (0 : ℚ) < (D a : ℚ) := by exact_mod_cast hDa_pos
    linarith only [hrem0_tight_Q, hDaQ]
  have hRtop_pos : 0 < fpRTop FP_P D a q := by
    generalize FP_P = P; exact mk_fpRTop_pos hq1 hD_pos
  have hRtop_le : fpRTop FP_P D a q ≤ (1001002 / 1000000 : ℝ) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have hsum_le : ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 136 : ℚ) : ℝ) := by
      have hterm : ∀ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 130 : ℚ) : ℝ) := fun j hj => by
        unfold fpDelta
        have hdivQ : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P + 1 ≤ (2 : ℚ) ^ 130 := by
          have hdiv : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 129 := by
            rw [div_lt_iff₀ h2P_pos]
            have hpow : (2 : ℚ) ^ 129 * (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 513 := by
              change (2 : ℚ) ^ 129 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 513; rw [← pow_add]
            rw [hpow]; exact hD_up j (Finset.mem_range.mp hj)
          have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 129 := one_le_pow₀ (by norm_num)
          have h130 : (2 : ℚ) ^ 129 + (2 : ℚ) ^ 129 = (2 : ℚ) ^ 130 := by rw [← two_mul, ← pow_succ']
          rw [← h130]; exact add_le_add hdiv.le h1
        have h' := Rat.cast_le (K := ℝ).mpr hdivQ
        rwa [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P, Rat.cast_one] at h'
      have hq64_Q : (q : ℚ) * (2 : ℚ) ^ 130 ≤ (2 : ℚ) ^ 136 := by
        have hqQ : (q : ℚ) ≤ (2 : ℚ) ^ 6 := by exact_mod_cast (show q ≤ 2 ^ 6 by omega)
        calc (q : ℚ) * (2 : ℚ) ^ 130 ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 130 :=
              mul_le_mul_of_nonneg_right hqQ (by positivity)
          _ = (2 : ℚ) ^ 136 := by rw [← pow_add]
      calc ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
          ≤ ∑ _j ∈ Finset.range q, (((2 : ℚ) ^ 130 : ℚ) : ℝ) := Finset.sum_le_sum hterm
        _ = (q : ℝ) * (((2 : ℚ) ^ 130 : ℚ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((2 : ℚ) ^ 136 : ℚ) : ℝ) := by
            have h' := Rat.cast_le (K := ℝ).mpr hq64_Q
            rwa [Rat.cast_mul, Rat.cast_natCast] at h'
    have hrem0_R : (fpRem0 (D a) : ℝ) ≤ (1001001 / 1000000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hrem0_tight_Q
      rwa [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
    have hpad_Q : (2 : ℚ) ^ 136 ≤ (1 / 1000000 : ℚ) * (D a : ℚ) := by
      have h1 : (2 : ℚ) ^ 136 * 1000000 ≤ (2 : ℚ) ^ 355 :=
        calc (2 : ℚ) ^ 136 * 1000000 ≤ (2 : ℚ) ^ 136 * (2 : ℚ) ^ 20 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = (2 : ℚ) ^ 156 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 355 := q_pow2_le (by decide)
      have h2 : (2 : ℚ) ^ 136 * 1000000 < (D a : ℚ) := h1.trans_lt hDa_lo
      have h3 := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1 / 1000000)
      have hl : (1 / 1000000 : ℚ) * ((2 : ℚ) ^ 136 * 1000000) = (2 : ℚ) ^ 136 := by
        rw [mul_comm ((2 : ℚ) ^ 136), ← mul_assoc, show (1 / 1000000 : ℚ) * 1000000 = 1 by norm_num, one_mul]
      rw [hl] at h3; exact h3.le
    have hpad_R : (((2 : ℚ) ^ 136 : ℚ) : ℝ) ≤ (1 / 1000000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hpad_Q
      rwa [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h'
    calc (fpRem0 (D a) : ℝ) + ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
        ≤ (1001001 / 1000000 : ℝ) * (D a : ℝ) + (1 / 1000000 : ℝ) * (D a : ℝ) :=
          add_le_add hrem0_R (hsum_le.trans hpad_R)
      _ = (1001002 / 1000000 : ℝ) * (D a : ℝ) := by ring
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
  have hrem0_ratio : ∀ r < q, fpRem0 (D a) < (2 : Int) ^ 14 * D (a + r) := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hlt14 : (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 < (2 : ℚ) ^ 14 := by
      rcases hR_cap with rfl | rfl <;> norm_num
    have hdiv : (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) < (2 : ℚ) ^ 14 := (hrem_rat r hr).trans_lt hlt14
    have hQ : (fpRem0 (D a) : ℚ) < (2 : ℚ) ^ 14 * (D (a + r) : ℚ) := (div_lt_iff₀ hDr_Q).mp hdiv
    exact_mod_cast hQ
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
  exact ⟨hRtop_pos, hRtop_le, hrem0_ratio, hU_sq⟩

private theorem block64_tail_try_ok {MU : Nat → Nat → Int} {D : Nat → Int} {a q r : Nat}
    {x : Nat → Int} {rem : Int} {B_sj : Int}
    (hr : r < q)
    (_hB_sj_nn : 0 ≤ B_sj) (hB_sj_le : B_sj ≤ (2 : Int) ^ 45)
    (hD_ge : ∀ j < q, (2 : Int) ^ 64 ≤ D (a + j))
    (hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 513)
    (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 514)
    (hrem0_ratio : fpRem0 (D a) < (2 : Int) ^ 14 * D (a + r))
    (hrem_p : 0 < rem) (hrem_le : rem ≤ fpRem0 (D a))
    (hx_fit : ∀ t, r < t → t < q → -(2 ^ 125 : Int) ≤ x t ∧ x t < 2 ^ 125)
    (hsum_prod_fit : ∀ t, r < t → t < q →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hsj_le : |fpSj MU a r q x| ≤ B_sj * (2 : Int) ^ FP_P) :
    (∀ t, r < t → t < q → -(2 ^ 125 : Int) ≤ x t ∧ x t < 2 ^ 125) ∧
    (∀ t, r < t → t < q →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r q x)| < 2 ^ 189 ∧
    (-(2 ^ 125 : Int) ≤ fpLoFast FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHiFast FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < 2 ^ 125) ∧
    (∀ xr : Int, fpLoFast FP_P (D (a + r)) rem (fpSj MU a r q x) ≤ xr →
      xr ≤ fpHiFast FP_P (D (a + r)) rem (fpSj MU a r q x) →
      Try128ArithBounds (fpSj MU a r q x) xr (D (a + r)) rem) := by
  have hP_split : (2 : Int) ^ FP_P = (2 : Int) ^ 64 * (2 : Int) ^ (FP_P - 64) := by
    rw [← pow_add, show 64 + (FP_P - 64) = FP_P by decide]
  have h2sh_pos : (0 : Int) < (2 : Int) ^ (FP_P - 64) := pow_pos (by decide) _
  have h264_pos : (0 : Int) < (2 : Int) ^ 64 := by decide
  have hDr_pos : 0 < D (a + r) := by have := hD_ge r hr; omega
  have hrad_lt : fpRad64Fast rem (D (a + r)) < (2 : Int) ^ 73 :=
    (fpFast_range_bounds (hD_ge r hr) hrem_p (lt_of_le_of_lt hrem_le hrem0_ratio)).2.2.2.2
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
  have hsj64_lt : |fpSj64 FP_P (fpSj MU a r q x)| < 2 ^ 189 := by
    have hbound : B_sj * (2 : Int) ^ 64 + 1 < 2 ^ 189 := by
      have h1 : ((2 : Int) ^ 45) * (2 : Int) ^ 64 + 1 < 2 ^ 189 := by decide
      have h2 : B_sj * (2 : Int) ^ 64 ≤ ((2 : Int) ^ 45) * (2 : Int) ^ 64 :=
        mul_le_mul_of_nonneg_right hB_sj_le h264_pos.le
      omega
    exact lt_of_le_of_lt hsj64_le hbound
  have hiv_bnd : -(2 ^ 46 - 1 : Int) ≤ fpLoFast FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHiFast FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < 2 ^ 46 := by
    have hrad_512 : fpRad64Fast rem (D (a + r)) < 512 * (2 : Int) ^ 64 := by
      simpa only [show (512 : Int) * (2 : Int) ^ 64 = (2 : Int) ^ 73 by decide] using hrad_lt
    have htot : (B_sj + 514) * (2 : Int) ^ 64 < (2 ^ 46 - 2 : Int) * (2 : Int) ^ 64 := by
      have h1 : B_sj + 514 < 2 ^ 46 - 2 := by omega
      exact mul_lt_mul_of_pos_right h1 h264_pos
    have h2_64 : (2 : Int) ≤ (2 : Int) ^ 64 := by decide
    have hab64 := abs_le.mp hsj64_le
    unfold fpLoFast fpHiFast
    constructor
    · have hlo_num : (-(2 ^ 46 - 1 : Int)) * (2 : Int) ^ 64 ≤
          -fpSj64 FP_P (fpSj MU a r q x) - fpRad64Fast rem (D (a + r)) - 1 := by
        linarith only [hab64.2, hrad_512, htot, h2_64]
      have h := Int.ediv_le_ediv h264_pos hlo_num
      rwa [Int.mul_ediv_cancel _ h264_pos.ne'] at h
    · have hhi_num : -fpSj64 FP_P (fpSj MU a r q x) + fpRad64Fast rem (D (a + r)) <
          (2 ^ 46 - 1 : Int) * (2 : Int) ^ 64 := by
        linarith only [hab64.1, hrad_512, htot, h2_64]
      have h := (Int.ediv_lt_iff_lt_mul h264_pos).mpr hhi_num
      omega
  refine ⟨hx_fit, hsum_prod_fit, hsj64_lt,
    ⟨by have : (2 : Int) ^ 46 ≤ (2 : Int) ^ 125 := by decide
        omega,
     by have : (2 : Int) ^ 46 ≤ (2 : Int) ^ 125 := by decide
        omega⟩, fun xr hxr1 hxr2 => ?_⟩
  have hxr_abs : |xr| < (2 : Int) ^ 46 := abs_lt.mpr ⟨by linarith only [hiv_bnd.1, hxr1], by linarith only [hiv_bnd.2, hxr2]⟩
  have hsj_lt430 : |fpSj MU a r q x| < (2 : Int) ^ 430 := by
    have hB_lt : B_sj < (2 : Int) ^ 46 := by omega
    calc |fpSj MU a r q x| ≤ B_sj * (2 : Int) ^ FP_P := hsj_le
      _ < (2 : Int) ^ 46 * (2 : Int) ^ 384 := mul_lt_mul_of_pos_right hB_lt (pow_pos (by decide) 384)
      _ = (2 : Int) ^ 430 := by rw [← pow_add]
  have hu_lt : |fpSj MU a r q x + xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 431 := by
    have h1 : |xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 430 := by
      rw [abs_mul, abs_of_pos (pow_pos (by decide : (0 : Int) < 2) FP_P)]
      calc |xr| * (2 : Int) ^ FP_P < (2 : Int) ^ 46 * (2 : Int) ^ 384 :=
            mul_lt_mul_of_pos_right hxr_abs (pow_pos (by decide) 384)
        _ = (2 : Int) ^ 430 := by rw [← pow_add]
    have hsum : (2 : Int) ^ 430 + (2 : Int) ^ 430 = (2 : Int) ^ 431 := by rw [← two_mul, ← pow_succ']
    exact (abs_add_le _ _).trans_lt ((add_lt_add hsj_lt430 h1).trans_eq hsum)
  have hu2_lt : ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P <
      (2 : Int) ^ 478 := by
    have hsq_lt : (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) <
        (2 : Int) ^ 862 := by
      have hpow : ((2 : Int) ^ 431) * ((2 : Int) ^ 431) = (2 : Int) ^ 862 := by rw [← pow_add]
      rw [← hpow]; exact mul_self_lt_of_abs_lt hu_lt
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
      have hpow : (2 : Int) ^ 478 * (2 : Int) ^ FP_P = (2 : Int) ^ 862 := by
        rw [← pow_add, show 478 + FP_P = 862 by decide]
      rw [hpow]; exact hsq_lt)
  have hterm_lt : fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 607 := by
    unfold fpTerm
    have hDr_lt := hD_up_I r hr
    have hnn : 0 ≤ ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P :=
      Int.ediv_nonneg (mul_self_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
    have hprod_lt : (((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P) *
        D (a + r) < (2 : Int) ^ 991 := by
      calc _ < (2 : Int) ^ 478 * (2 : Int) ^ 513 := mul_lt_mul'' hu2_lt hDr_lt hnn hDr_pos.le
        _ = (2 : Int) ^ 991 := by rw [← pow_add]
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
      have hpow : (2 : Int) ^ 607 * (2 : Int) ^ FP_P = (2 : Int) ^ 991 := by
        rw [← pow_add, show 607 + FP_P = 991 by decide]
      rw [hpow]; exact hprod_lt)
  have hterm_nn : 0 ≤ fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr := fpTerm_nonneg hDr_pos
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
-- 5. Exact Dual Suffix & Shift Bound via `dual_perturbation_identity`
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
    (hq2 : 2 ≤ q) (hq64 : q ≤ 64) (hsq : s ≤ q)
    (hR_cap : (q ≤ 32 ∧ R_cap = 107) ∨ (32 < q ∧ R_cap = 60))
    (hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P)
    (hw : ∀ u, s ≤ u → u < q →
      |(z u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℝ)) :
    (∀ u, s ≤ u → u < q → (z u).natAbs ≤ 4500) ∧
    (0 < s → |(fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ)| ≤ (4500 : ℝ) * (2 : ℝ) ^ FP_P) := by
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hP_big : (64 : ℝ) * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 1 := by
    have hq_le : (q : ℝ) ≤ 64 := by exact_mod_cast hq64
    have hR_le : (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 109 := by
      rcases hR_cap with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have hP_ge : (2 : ℝ) ^ 30 ≤ (P2I : ℝ) := by
      have hI : (2 : Int) ^ 30 ≤ P2I := by rw [hP2I_eq]; exact pow_le_pow_right₀ (by decide) (by decide)
      exact_mod_cast hI
    have heq : (64 : ℝ) * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) =
        ((64 : ℝ) * (q : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1)) / (P2I : ℝ) := by ring
    rw [heq, div_le_one h2P_pos]
    have h1 : (64 : ℝ) * (q : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 64 * 64 * 109 := by nlinarith
    have h2 : (64 : ℝ) * 64 * 109 ≤ (2 : ℝ) ^ 30 := by norm_num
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
          _ ≤ 64 * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) := by
              have hi64 : (i : ℝ) ≤ 64 := by exact_mod_cast (by omega : i ≤ 64)
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi64 (by positivity)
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
    rcases hR_cap with ⟨hq32, rfl⟩ | ⟨_, rfl⟩
    · have hi31 : (i : ℝ) ≤ 31 := by exact_mod_cast (by omega : i ≤ 31)
      norm_num; nlinarith only [hi31]
    · have hi63 : (i : ℝ) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
      norm_num; nlinarith only [hi63]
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
        _ ≤ 64 * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) := by
            have hi64 : (i : ℝ) ≤ 64 := by exact_mod_cast (by omega : i ≤ 64)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi64 (by positivity)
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
    (hkN : k ≤ 64) {r : Nat} (hr : r < k) (hm : rowMax k (fromFinRow k R) r ≤ M) :
    rowSqQ R r hr ≤ (64 : ℚ) * (M : ℚ) ^ 2 := by
  rw [rowSqQ_eq_sum]
  have hsum : ∑ c : Fin k, (R ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, (M : ℚ) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : (fromFinRow k R r c.val).natAbs ≤ M := (natAbs_le_rowMax c.isLt).trans hm
    simp only [fromFinRow, hr, c.isLt, and_self, dite_true] at h1
    have h2 : |(R ⟨r, hr⟩ c : ℚ)| ≤ (M : ℚ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkQ : (k : ℚ) ≤ 64 := by exact_mod_cast hkN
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

private theorem mkPrimalEnumArith64 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 64) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) :
    FPEnum128ArithOk MU D a (a + q) ∧
    fpRTop FP_P D a q ≤ (1001002 / 1000000 : ℝ) * (D a : ℝ) ∧
    2147483648 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ (x : Nat → Int), fpRho FP_P MU D a q x < fpRem0 (D a) →
      (∀ t < q, |(x t : ℚ)| < (2 : ℚ) ^ 44) ∧ ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 45) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq64 : q ≤ 64 := le_trans hqK (by decide)
  have hsub : a + q - a = q := by omega
  have hb := lll_bounds64 (by omega) hkN hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hD_ge : ∀ j < q, (2 : Int) ^ 64 ≤ D (a + j) := fun j hj => by
    have hlo := (hb.2.2.2.2.2 (a + j) (by omega)).2.1
    have h64 : ((2 : Int) ^ 64 : ℚ) < (D (a + j) : ℚ) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using (q_pow2_lt (by decide : 64 < 355)).trans hlo
    exact (Int.cast_lt.mp h64).le
  have hDa_lo : (2 : ℚ) ^ 355 < (D a : ℚ) := (hb.2.2.2.2.2 a (by omega)).2.1
  have hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 513 := fun j hj =>
    (hb.2.2.2.2.2 (a + j) (by omega)).2.2.trans (q_pow2_lt (by decide : 483 < 513))
  have hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 513 := fun j hj => int_lt_pow2_of_rat_lt (hD_up j hj)
  let R_cap : Nat := if q ≤ 32 then 107 else 60
  have hR_cap : R_cap = 107 ∨ R_cap = 60 := by dsimp only [R_cap]; split_ifs <;> simp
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
  have hrt := block64_rtop_and_ratio (R_cap := R_cap) (by omega) hq64 hR_cap hD_pos hDa_lo hD_up hratio
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 514 := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h2 : (D a : ℚ) < (2 : ℚ) ^ 513 := by simpa only [Nat.add_zero] using hD_up 0 (by omega)
    have h3 : (1001 / 1000 : ℚ) * (D a : ℚ) + 1 < (2 : ℚ) ^ 514 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 513 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 513 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 513)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
      have h2' := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1001 / 1000)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 513 + (1 / 2 : ℚ) * (2 : ℚ) ^ 513 < 2 * (2 : ℚ) ^ 513 := by
        rw [← add_mul]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (514 : Nat) = 1 + 513 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    exact int_lt_pow2_of_rat_lt (h1.trans_lt h3)
  have hsuf_bnd : ∀ (s : Nat) (x : Nat → Int), s ≤ q → fpTailRho FP_P MU D a s q x < fpRem0 (D a) →
      (∀ t, s ≤ t → t < q → |(x t : ℚ)| < (2 : ℚ) ^ 44) ∧
      (∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 45) ∧
      ((502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 45 ∨ s = 0) := by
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
        rw [sq_abs]; exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (hrt.2.2.2 u hu2)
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
      by_cases hq32 : q ≤ 32
      · have hRc : R_cap = 107 := by dsimp only [R_cap]; rw [ite_eq_left hq32]
        rw [hRc] at h1
        have h2 := pow_1502_31_le (r := q' - 1 - (t - s)) (by omega)
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt (by norm_num)
      · have hRc : R_cap = 60 := by dsimp only [R_cap]; rw [ite_eq_right hq32]
        rw [hRc] at h1
        have h2 := pow_1502_63_le (r := q' - 1 - (t - s)) (by omega)
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt (by norm_num)
    · by_cases hq32 : q ≤ 32
      · have hRc : R_cap = 107 := by dsimp only [R_cap]; rw [ite_eq_left hq32]
        rw [hRc] at hgeom
        have h2 : (1502 / 1000 : ℚ) ^ q' ≤ (1502 / 1000 : ℚ) * 300000 := by
          cases hq' : q' with
          | zero => norm_num
          | succ m => rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_1502_31_le (by omega)) (by norm_num)
        exact hgeom.trans (by linarith only [h2])
      · have hRc : R_cap = 60 := by dsimp only [R_cap]; rw [ite_eq_right hq32]
        rw [hRc] at hgeom
        have h2 : (1502 / 1000 : ℚ) ^ q' ≤ (1502 / 1000 : ℚ) * 143000000000 := by
          cases hq' : q' with
          | zero => norm_num
          | succ m => rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_1502_63_le (by omega)) (by norm_num)
        exact hgeom.trans (by linarith only [h2])
    · by_cases hs0 : s = 0
      · exact Or.inr hs0
      · left
        have hmul : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤
            ((R_cap + 1 : Nat) : ℚ) * ((1502 / 1000 : ℚ) ^ q' - 1) := by
          have h := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℚ) ≤ 502 / 1000)
          rwa [mul_div_cancel₀ _ (by norm_num : (502 / 1000 : ℚ) ≠ 0)] at h
        by_cases hq32 : q ≤ 32
        · have hRc : R_cap = 107 := by dsimp only [R_cap]; rw [ite_eq_left hq32]
          rw [hRc] at hmul
          have h2 := pow_1502_31_le (r := q') (by omega)
          linarith only [hmul, h2]
        · have hRc : R_cap = 60 := by dsimp only [R_cap]; rw [ite_eq_right hq32]
          rw [hRc] at hmul
          have h2 := pow_1502_63_le (r := q') (by omega)
          linarith only [hmul, h2]
  have h1000_rem0 : 2147483648 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    calc 2147483648 * fpRem0 (D a) < 2147483648 * (2 : Int) ^ 514 :=
          mul_lt_mul_of_pos_left hrem0_lt (by decide)
      _ = (2 : Int) ^ 545 := by rw [show (2147483648 : Int) = (2 : Int) ^ 31 by decide, ← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  refine ⟨{
    hq_pos := by omega
    hq_le := by omega
    hD_ge := fun r hr => hD_ge r (by omega)
    hD_lt := fun r hr => lt_trans (hD_up_I r (by omega)) (int_pow2_lt (by decide))
    hDa_mul1001_lt := by
      have h1 : D a < (2 : Int) ^ 513 := by simpa only [Nat.add_zero] using hD_up_I 0 (by omega)
      have h0 : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
      calc 1001 * D a < 1024 * D a := by linarith only [h0]
        _ < 1024 * (2 : Int) ^ 513 := mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 : Int) ^ 523 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_ratio := fun r hr => hrt.2.2.1 r (by omega)
    htail_ok := fun r hr x rem hrem_p hrem_eq => by
      rw [hsub] at hrem_eq ⊢
      have htail_nn : 0 ≤ fpTailRho FP_P MU D a (r + 1) q x :=
        Finset.sum_nonneg fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)
      have hrem_le_rem0 : rem ≤ fpRem0 (D a) := by linarith only [hrem_eq, htail_nn]
      have htail_lt : fpTailRho FP_P MU D a (r + 1) q x < fpRem0 (D a) := by linarith only [hrem_p, hrem_eq]
      have hs := hsuf_bnd (r + 1) x (by omega) htail_lt
      have hsj_Q : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 45 :=
        hs.2.2.resolve_right (by omega)
      have hmu_le : ∀ u, r < u → u < q → |(MU (a + u) (a + r) : ℚ)| ≤ (502 / 1000 : ℚ) * (2 : ℚ) ^ FP_P := fun u hu1 hu2 => by
        have h1 := fp_mu_abs_le inv (show a + u < k by omega) (show a + r < a + u by omega)
        rwa [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      have hmu_le1 : ∀ u, r < u → u < q → |(MU (a + u) (a + r) : ℚ)| ≤ (2 : ℚ) ^ FP_P := fun u hu1 hu2 =>
        (hmu_le u hu1 hu2).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (502 / 1000 : ℚ) ≤ 1) h2P_pos.le)
      have hsj_le : |fpSj MU a r q x| ≤ (2 : Int) ^ 45 * (2 : Int) ^ FP_P := by
        have hQ : |(fpSj MU a r q x : ℚ)| ≤ (2 : ℚ) ^ 45 * (2 : ℚ) ^ FP_P := by
          unfold fpSj; push_cast
          calc |∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * (MU (a + t) (a + r) : ℚ)|
              ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => abs_mul _ _))
            _ ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * ((502 / 1000 : ℚ) * (2 : ℚ) ^ FP_P) :=
                Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
                  (hmu_le t (by have := (Finset.mem_Ico.mp ht).1; omega) (Finset.mem_Ico.mp ht).2) (abs_nonneg _)
            _ = ((502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (2 : ℚ) ^ FP_P := by
                rw [← Finset.sum_mul]; ring
            _ ≤ (2 : ℚ) ^ 45 * (2 : ℚ) ^ FP_P := mul_le_mul_of_nonneg_right hsj_Q h2P_pos.le
        exact_mod_cast hQ
      have hx_fit : ∀ t, r < t → t < q → -(2 ^ 125 : Int) ≤ x t ∧ x t < 2 ^ 125 := fun t ht1 ht2 => by
        have hlt := int_abs_lt_pow2_of_rat_lt (hs.1 t (by omega) ht2)
        have h44 : (2 : Int) ^ 44 ≤ (2 : Int) ^ 125 := by decide
        have hab := abs_lt.mp (lt_of_lt_of_le hlt h44)
        exact ⟨hab.1.le, hab.2⟩
      have hterm_le428 : ∀ u, r < u → u < q → |(x u : ℚ)| * |(MU (a + u) (a + r) : ℚ)| ≤ (2 : ℚ) ^ 428 := fun u hu1 hu2 => by
        calc |(x u : ℚ)| * |(MU (a + u) (a + r) : ℚ)|
            ≤ (2 : ℚ) ^ 44 * (2 : ℚ) ^ FP_P := mul_le_mul (hs.1 u (by omega) hu2).le (hmu_le1 u hu1 hu2) (abs_nonneg _) (by positivity)
          _ = (2 : ℚ) ^ 428 := by rw [← pow_add]; rfl
      have hsum_prod_fit : ∀ t, r < t → t < q →
          |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
            |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1) := fun t ht1 ht2 => by
        have hQ : |((∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) : Int) : ℚ)| +
            |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
          have hsumQ : |((∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) : Int) : ℚ)| ≤ (2 : ℚ) ^ 434 := by
            rw [Int.cast_sum]
            calc |∑ u ∈ Finset.Ico (r + 1) t, ((x u * MU (a + u) (a + r) : Int) : ℚ)|
                ≤ ∑ u ∈ Finset.Ico (r + 1) t, |(x u : ℚ)| * |(MU (a + u) (a + r) : ℚ)| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ => by rw [Int.cast_mul, abs_mul]))
              _ ≤ ∑ _u ∈ Finset.Ico (r + 1) t, (2 : ℚ) ^ 428 :=
                  Finset.sum_le_sum fun u hu => hterm_le428 u (by have := (Finset.mem_Ico.mp hu).1; omega) (by have := (Finset.mem_Ico.mp hu).2; omega)
              _ = ((Finset.Ico (r + 1) t).card : ℚ) * (2 : ℚ) ^ 428 := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 428 :=
                  mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : t - (r + 1) ≤ 2 ^ 6)) (by positivity)
              _ = (2 : ℚ) ^ 434 := by rw [← pow_add]
          have htQ : |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| ≤ (2 : ℚ) ^ 434 :=
            (hterm_le428 t ht1 ht2).trans (q_pow2_le (by decide))
          have hadd : (2 : ℚ) ^ 434 + (2 : ℚ) ^ 434 = (2 : ℚ) ^ 435 := by rw [← two_mul, ← pow_succ']
          exact ((add_le_add hsumQ htQ).trans_eq hadd).trans_lt (q_pow2_lt (by decide))
        have hI : (((|∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| + |x t| * |MU (a + t) (a + r)| : Int) : ℚ)) <
            (((2 : Int) ^ (64 * FP_L_W - 1) : Int) : ℚ) := by
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hQ
        exact Int.cast_lt.mp hI
      exact block64_tail_try_ok (B_sj := (2 : Int) ^ 45) (by omega)
        (by decide) le_rfl hD_ge hD_up_I hrem0_lt (hrt.2.2.1 r (by omega)) hrem_p hrem_le_rem0
        hx_fit hsum_prod_fit hsj_le
  }, hrt.2.1, h1000_rem0, fun x hrho => by
    have htail : fpTailRho FP_P MU D a 0 q x < fpRem0 (D a) := by simpa [fpRho] using hrho
    have hs := hsuf_bnd 0 x (Nat.zero_le q) htail
    exact ⟨fun t ht => hs.1 t (Nat.zero_le t) ht, by simpa only [Nat.Ico_zero_eq_range] using hs.2.1⟩⟩

private theorem mkDualSetupOnly64 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 64) (hq2 : 2 ≤ q) (hqK : q ≤ FP_DUAL_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    DualSetupArithOk MU D a q ∧
    (∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P) ∧
    (∀ i < q, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 38 * (2 : Int) ^ FP_P) ∧
    fpDualDQ q D a 0 = (2 : Int) ^ FP_P ∧
    (∀ r < q, 0 < fpDualDQ q D a r ∧
      (2 : Int) ^ 64 ≤ fpDualDQ q D a r ∧
      (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 513 ∧
      (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤
        (1000001 / 999999 : ℚ) * ((if q ≤ 32 then 107 else 60 : Nat) : ℚ) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq64 : q ≤ 64 := le_trans hqK (by decide)
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_R : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hb := lll_bounds64 (by omega) hkN hdet0 hrows0 hlat inv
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
  have hLinv_le : ∀ i < q, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 38 * (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := hLinv_R i hi j hj
    rw [hP_castR] at h1
    have hsub_lt : (301 / 200 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 38 := by
      have h301 := pow_301_200_63_lt_R (r := i - j) (by omega)
      linarith only [h301]
    have h2 : ((301 / 200 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) < (2 : ℝ) ^ 38 * (P2I : ℝ) :=
      mul_lt_mul_of_pos_right hsub_lt h2P_R
    have h3 : ((|fpDualLInv MU a i j| : Int) : ℝ) < (((2 : Int) ^ 38 * P2I : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact h1.trans_lt h2
    rw [← hP2I_eq]; exact Int.cast_lt.mp h3
  have hDD0 : fpDualDQ q D a 0 = (2 : Int) ^ FP_P := by
    unfold fpDualDQ
    have hpos := hD_pos (q - 1) (by omega)
    rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']
  let R_cap : Nat := if q ≤ 32 then 107 else 60
  have hR_cap : R_cap = 107 ∨ R_cap = 60 := by dsimp only [R_cap]; split_ifs <;> simp
  have hDD_lo_hi : ∀ r < q, 0 < fpDualDQ q D a r ∧
      (2 : Int) ^ 64 ≤ fpDualDQ q D a r ∧
      (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 513 ∧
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
    have hD_div_up : (D (a + (q - 1)) : ℚ) / (D (a + j) : ℚ) < (2 : ℚ) ^ 129 := by
      rw [div_lt_iff₀ hDj_Q]
      have h1 := (hb.2.2.2.2.2 (a + (q - 1)) (by omega)).2.2
      have h2 := (hb.2.2.2.2.2 (a + j) (by omega)).2.1
      calc (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 483 := h1
        _ ≤ (2 : ℚ) ^ 484 := q_pow2_le (by decide)
        _ = (2 : ℚ) ^ 129 * (2 : ℚ) ^ 355 := by rw [← pow_add]
        _ < (2 : ℚ) ^ 129 * (D (a + j) : ℚ) := mul_lt_mul_of_pos_left h2 (by positivity)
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
    have hdd_up : (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 513 := by
      calc (fpDualDQ q D a r : ℚ)
          ≤ ((D (a + (q - 1)) : ℚ) / (D (a + j) : ℚ)) * (2 : ℚ) ^ FP_P := by rwa [div_mul_eq_mul_div]
        _ < (2 : ℚ) ^ 129 * (2 : ℚ) ^ 384 := mul_lt_mul_of_pos_right hD_div_up h2P_pos
        _ = (2 : ℚ) ^ 513 := by rw [← pow_add]
    have hdd_lo : (2 : ℚ) ^ 364 < (fpDualDQ q D a r : ℚ) := by
      have h1 : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 19 :=
        hrat_D.trans_lt (by rcases hR_cap with h | h <;> rw [h] <;> norm_num)
      have h2 : (2 : ℚ) ^ 365 < (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
        rw [lt_div_iff₀ hDj_Q]
        have h3 := mul_lt_mul_of_pos_left h1 hDlast_Q
        rw [mul_div_cancel₀ _ hDlast_Q.ne'] at h3
        have h4 : (2 : ℚ) ^ 365 * (D (a + j) : ℚ) < (2 : ℚ) ^ 365 * ((2 : ℚ) ^ 19 * (D (a + (q - 1)) : ℚ)) :=
          mul_lt_mul_of_pos_left (by linarith only [h3]) (by positivity)
        have h5 : (2 : ℚ) ^ 365 * ((2 : ℚ) ^ 19 * (D (a + (q - 1)) : ℚ)) = (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 384 := by
          rw [← mul_assoc, ← pow_add, mul_comm]
        exact h4.trans_eq h5
      have h6 : (2 : ℚ) ^ 364 + 1 ≤ (2 : ℚ) ^ 365 := by
        rw [show (365 : Nat) = 1 + 364 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
      exact (lt_sub_iff_add_lt.mpr (h6.trans_lt h2)).trans hdd_ge
    have hdd_pos : 0 < fpDualDQ q D a r := Int.cast_pos.mp (lt_trans (by positivity) hdd_lo)
    have hdd_ge64 : (2 : Int) ^ 64 ≤ fpDualDQ q D a r := by
      have h64 : ((2 : Int) ^ 64 : ℚ) < (fpDualDQ q D a r : ℚ) := by
        simpa only [Int.cast_pow, Int.cast_ofNat] using (q_pow2_lt (by decide : 64 < 364)).trans hdd_lo
      exact (Int.cast_lt.mp h64).le
    have hdd_rat : (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 := by
      have hdd_Q : (0 : ℚ) < (fpDualDQ q D a r : ℚ) := by exact_mod_cast hdd_pos
      rw [div_le_iff₀ hdd_Q, hDD0]
      have h1_tiny : (1 : ℚ) ≤ (1 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have h1 : (10000000 : ℚ) ≤ (2 : ℚ) ^ 364 :=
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
    exact ⟨hdd_pos, hdd_ge64, hdd_up, hdd_rat⟩
  have hFP_P_eq : FP_P = 384 := rfl
  have hprod_div_le : ∀ i < q, ∀ j < i, ∀ t, j < t → t < i →
      |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 422 := fun i hi j hj t ht1 ht2 => by
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    have h1 := hLinv_le i hi t ht2
    have h2 := hmu_I t (by omega) j ht1
    have hmul : |fpDualLInv MU a i t * MU (a + t) (a + j)| < (2 : Int) ^ 422 * (2 : Int) ^ FP_P := by
      rw [abs_mul]
      calc |fpDualLInv MU a i t| * |MU (a + t) (a + j)|
          ≤ |fpDualLInv MU a i t| * (2 : Int) ^ FP_P := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ < (2 : Int) ^ 38 * (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := mul_lt_mul_of_pos_right h1 hdiv_pos
        _ = (2 : Int) ^ 422 * (2 : Int) ^ FP_P := by rw [← pow_add, show 38 + FP_P = 422 by decide]
    have hab := abs_lt.mp hmul
    have hhi : (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P < (2 : Int) ^ 422 :=
      (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr hab.2
    have hlo : -((2 : Int) ^ 422) ≤ (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P := by
      have hge : (-((2 : Int) ^ 422)) * (2 : Int) ^ FP_P ≤ fpDualLInv MU a i t * MU (a + t) (a + j) := by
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
      have h1 : D (a + (q - 1)) < (2 : Int) ^ 483 := int_lt_pow2_of_rat_lt (hb.2.2.2.2.2 (a + (q - 1)) (by omega)).2.2
      rw [hFP_P_eq]
      calc D (a + (q - 1)) * (2 : Int) ^ 384 < (2 : Int) ^ 483 * (2 : Int) ^ 384 :=
            mul_lt_mul_of_pos_right h1 (pow_pos (by decide) 384)
        _ = (2 : Int) ^ 867 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hDualD_fit := fun r hr => lt_trans (int_lt_pow2_of_rat_lt (hDD_lo_hi r hr).2.2.1) (int_pow2_lt (by decide))
    hLInv_fit_MU := fun i hi j hj =>
      lt_trans (hLinv_le i hi j hj) (by
        calc (2 : Int) ^ 38 * (2 : Int) ^ FP_P = (2 : Int) ^ 422 := by rw [← pow_add, show 38 + FP_P = 422 by decide]
          _ < (2 : Int) ^ (64 * FP_L_MU - 1) := int_pow2_lt (by decide))
    hProd_fit := fun i hi j hj t ht1 ht2 =>
      (hprod_div_le i hi j hj t ht1 ht2).trans_lt (int_pow2_lt (by decide))
    hAcc_fit := fun i hi j hj m hm1 hm2 => by
      calc |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P|
          ≤ |MU (a + i) (a + j)| + ∑ t ∈ Finset.Ico (j + 1) m, |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ (2 : Int) ^ FP_P + ∑ _t ∈ Finset.Ico (j + 1) m, (2 : Int) ^ 422 :=
            add_le_add (hmu_I i hi j hj) (Finset.sum_le_sum fun t ht =>
              hprod_div_le i hi j hj t (Finset.mem_Ico.mp ht).1 (by have := (Finset.mem_Ico.mp ht).2; omega))
        _ ≤ (2 : Int) ^ 422 + 64 * (2 : Int) ^ 422 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hFP_P_eq]
            exact add_le_add (pow_le_pow_right₀ (by decide) (by decide))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m - (j + 1) ≤ 64 by omega)) (by positivity))
        _ = 65 * (2 : Int) ^ 422 := by generalize (2 : Int) ^ 422 = v; ring
        _ < (2 : Int) ^ 7 * (2 : Int) ^ 422 := mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 422)
        _ = (2 : Int) ^ 429 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  }
  exact ⟨hds_ok, hmu_R, hLinv_le, hDD0, hDD_lo_hi⟩

private theorem mkDualEnumOfOpaque {q R_cap : Nat} {DMU : Nat → Nat → Int} {DD : Nat → Int}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_DUAL_Q) (hR_cap : R_cap = 107 ∨ R_cap = 60)
    (hDD_pos : ∀ j < q, 0 < DD j)
    (hDD_ge : ∀ j < q, (2 : Int) ^ 64 ≤ DD j)
    (hDD_up : ∀ j < q, (DD j : ℚ) < (2 : ℚ) ^ 513)
    (hDD_rat : ∀ j < q, (DD 0 : ℚ) / (DD j : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2)
    (hDD0_lo : (2 : ℚ) ^ 355 < (DD 0 : ℚ))
    (hDMU_abs : ∀ t r, r < t → t < q → |DMU t r| < (2 : Int) ^ 38 * (2 : Int) ^ FP_P)
    (hdsuf_fn : ∀ (s : Nat) (z : Nat → Int), s ≤ q →
      (∀ u, s ≤ u → u < q → |(z u : ℝ) + (fpSj DMU 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℝ)) →
      (∀ u, s ≤ u → u < q → (z u).natAbs ≤ 4500) ∧
      (0 < s → |(fpSj DMU 0 (s - 1) q z : ℝ)| ≤ 4500 * (2 : ℝ) ^ FP_P)) :
    FPEnum128ArithOk DMU DD 0 q ∧
    fpRTop FP_P DD 0 q ≤ (1001002 / 1000000 : ℝ) * (DD 0 : ℝ) ∧
    2147483648 * fpRem0 (DD 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ z : Nat → Int, fpRho FP_P DMU DD 0 q z < fpRem0 (DD 0) →
      ∀ t < q, (z t).natAbs ≤ 4500) := by
  have hFP_P_eq : FP_P = 384 := rfl
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq64 : q ≤ 64 := le_trans hqK (by decide)
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hDD_up_I : ∀ j < q, DD j < (2 : Int) ^ 513 := fun j hj => int_lt_pow2_of_rat_lt (hDD_up j hj)
  have hrt := block64_rtop_and_ratio (D := DD) (a := 0) (q := q) (R_cap := R_cap) (by omega) hq64 hR_cap
    (fun j hj => by simpa only [zero_add] using hDD_pos j hj) hDD0_lo
    (fun j hj => by simpa only [zero_add] using hDD_up j hj)
    (fun j hj => by simpa only [zero_add] using hDD_rat j hj)
  have hrem0_lt : fpRem0 (DD 0) < (2 : Int) ^ 514 := by
    have h1 : (fpRem0 (DD 0) : ℚ) ≤ (1001 / 1000 : ℚ) * (DD 0 : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * DD 0) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * DD 0 : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * DD 0) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h2 : (DD 0 : ℚ) < (2 : ℚ) ^ 513 := hDD_up 0 (by omega)
    have h3 : (1001 / 1000 : ℚ) * (DD 0 : ℚ) + 1 < (2 : ℚ) ^ 514 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 513 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 513 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 513)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
      have h2' := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1001 / 1000)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 513 + (1 / 2 : ℚ) * (2 : ℚ) ^ 513 < 2 * (2 : ℚ) ^ 513 := by
        rw [← add_mul]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (514 : Nat) = 1 + 513 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    exact int_lt_pow2_of_rat_lt (h1.trans_lt h3)
  have h1000_rem0 : 2147483648 * fpRem0 (DD 0) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    calc 2147483648 * fpRem0 (DD 0) < 2147483648 * (2 : Int) ^ 514 :=
          mul_lt_mul_of_pos_left hrem0_lt (by decide)
      _ = (2 : Int) ^ 545 := by rw [show (2147483648 : Int) = (2 : Int) ^ 31 by decide, ← pow_add]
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
      exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (by simpa only [zero_add] using hrt.2.2.2 u hu2)
    have hQ : |(z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2| ≤ ((R_cap + 1 : Nat) : ℚ) := by
      nlinarith only [hsq', abs_nonneg ((z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2),
        show (0 : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) by positivity]
    have hR := Rat.cast_le (K := ℝ).mpr hQ
    simpa only [P2, Rat.cast_abs, Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P,
      Rat.cast_natCast] using hR
  refine ⟨{
    hq_pos := by omega
    hq_le := by unfold FP_DUAL_Q at hqK; unfold FP_MAX_Q; omega
    hD_ge := fun r hr => by simpa only [zero_add] using hDD_ge r (by omega)
    hD_lt := fun r hr => by simpa only [zero_add] using lt_trans (hDD_up_I r (by omega)) (int_pow2_lt (by decide))
    hDa_mul1001_lt := by
      have h1 : DD 0 < (2 : Int) ^ 513 := hDD_up_I 0 (by omega)
      have h0 : 0 < DD 0 := hDD_pos 0 (by omega)
      calc 1001 * DD 0 < 1024 * DD 0 := by linarith only [h0]
        _ < 1024 * (2 : Int) ^ 513 := mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 : Int) ^ 523 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_ratio := fun r hr => hrt.2.2.1 r (by omega)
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
      have hterm_le435 : ∀ u, r < u → u < q → |z u| * |DMU u r| ≤ (2 : Int) ^ 435 := fun u hu1 hu2 => by
        calc |z u| * |DMU u r|
            ≤ 4500 * ((2 : Int) ^ 38 * (2 : Int) ^ FP_P) :=
              mul_le_mul (hz_abs u hu1 hu2) (hDMU_abs u r hu1 hu2).le (abs_nonneg _) (by decide)
          _ ≤ (2 : Int) ^ 13 * ((2 : Int) ^ 38 * (2 : Int) ^ FP_P) :=
              mul_le_mul_of_nonneg_right (by decide) (by positivity)
          _ = (2 : Int) ^ 435 := by rw [hFP_P_eq, ← mul_assoc, ← pow_add, ← pow_add]
      have hsum_prod_fit : ∀ t, r < t → t < q →
          |∑ u ∈ Finset.Ico (r + 1) t, z u * DMU u r| +
            |z t| * |DMU t r| < 2 ^ (64 * FP_L_W - 1) := fun t ht1 ht2 => by
        have hsum : |∑ u ∈ Finset.Ico (r + 1) t, z u * DMU u r| ≤ (2 : Int) ^ 441 := by
          calc |∑ u ∈ Finset.Ico (r + 1) t, z u * DMU u r|
              ≤ ∑ u ∈ Finset.Ico (r + 1) t, |z u| * |DMU u r| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ => abs_mul _ _))
            _ ≤ ∑ _u ∈ Finset.Ico (r + 1) t, (2 : Int) ^ 435 :=
                Finset.sum_le_sum fun u hu => hterm_le435 u (by have := (Finset.mem_Ico.mp hu).1; omega) (by have := (Finset.mem_Ico.mp hu).2; omega)
            _ = ((Finset.Ico (r + 1) t).card : Int) * (2 : Int) ^ 435 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 : Int) ^ 6 * (2 : Int) ^ 435 :=
                mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : t - (r + 1) ≤ 2 ^ 6)) (by positivity)
            _ = (2 : Int) ^ 441 := by rw [← pow_add]
        have ht_le : |z t| * |DMU t r| ≤ (2 : Int) ^ 441 :=
          (hterm_le435 t ht1 ht2).trans (pow_le_pow_right₀ (by decide) (by decide))
        have hadd : (2 : Int) ^ 441 + (2 : Int) ^ 441 = (2 : Int) ^ 442 := by rw [← two_mul, ← pow_succ']
        exact ((add_le_add hsum ht_le).trans_eq hadd).trans_lt (int_pow2_lt (by decide))
      have hsj_le : |fpSj DMU 0 r q z| ≤ 4500 * (2 : Int) ^ FP_P := by
        have hR := hdsuf.2 (by omega)
        simp only [Nat.add_sub_cancel] at hR
        rw [hP_castR] at hR
        have hI : ((|fpSj DMU 0 r q z| : Int) : ℝ) ≤ (((4500 : Int) * P2I : Int) : ℝ) := by
          simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat] using hR
        rw [← hP2I_eq]; exact Int.cast_le.mp hI
      exact block64_tail_try_ok (MU := DMU) (D := DD) (a := 0) (q := q) (r := r)
        (B_sj := 4500) (by omega) (by decide) (by decide)
        (fun j hj => by simpa only [zero_add] using hDD_ge j hj)
        (fun j hj => by simpa only [zero_add] using hDD_up_I j hj) hrem0_lt
        (hrt.2.2.1 r (by omega)) hrem_p hrem_le_rem0
        (fun t ht1 ht2 => by
          have h := abs_le.mp (hz_abs t ht1 ht2)
          have h4500 : (4500 : Int) < (2 : Int) ^ 125 := by decide
          exact ⟨by linarith, by linarith⟩)
        (fun t ht1 ht2 => by simpa only [zero_add] using hsum_prod_fit t ht1 ht2)
        hsj_le
  }, hrt.2.1, h1000_rem0, fun z hrho => by
    have htail : fpTailRho FP_P DMU DD 0 0 q z < fpRem0 (DD 0) := by simpa [fpRho] using hrho
    have hdsuf := hdsuf_fn 0 z (Nat.zero_le q) (hsuf_w 0 z (Nat.zero_le q) htail)
    exact fun t ht => hdsuf.1 t (Nat.zero_le t) ht⟩

private theorem mkDualSetupAndEnumArith64 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 64) (hq2 : 2 ≤ q) (hqK : q ≤ FP_DUAL_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    DualSetupArithOk MU D a q ∧
    FPEnum128ArithOk (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q ∧
    fpRTop FP_P (fpDualDQ q D a) 0 q ≤ (1001002 / 1000000 : ℝ) * (fpDualDQ q D a 0 : ℝ) ∧
    2147483648 * fpRem0 (fpDualDQ q D a 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    2147483648 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ z : Nat → Int, fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z < fpRem0 (fpDualDQ q D a 0) →
      ∀ t < q, (z t).natAbs ≤ 4500) := by
  have hFP_P_eq : FP_P = 384 := rfl
  obtain ⟨hds_ok, hmu_R, hLinv_le, hDD0, hDD_lo_hi⟩ :=
    mkDualSetupOnly64 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
  let R_cap : Nat := if q ≤ 32 then 107 else 60
  have hR_cap : R_cap = 107 ∨ R_cap = 60 := by dsimp only [R_cap]; split_ifs <;> simp
  have hR_cap_q : (q ≤ 32 ∧ R_cap = 107) ∨ (32 < q ∧ R_cap = 60) := by
    by_cases h : q ≤ 32
    · exact Or.inl ⟨h, by dsimp only [R_cap]; rw [ite_eq_left h]⟩
    · exact Or.inr ⟨by omega, by dsimp only [R_cap]; rw [ite_eq_right h]⟩
  have hDD0_lo : (2 : ℚ) ^ 355 < (fpDualDQ q D a 0 : ℚ) := by
    rw [hDD0, Int.cast_pow, Int.cast_ofNat]; exact q_pow2_lt (by decide)
  have h1000_dd0 : 2147483648 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) := by
    rw [hDD0, hFP_P_eq]
    calc 2147483648 * (2 : Int) ^ 384 = (2 : Int) ^ 31 * (2 : Int) ^ 384 := by rw [show (2147483648 : Int) = (2 : Int) ^ 31 by decide]
      _ = (2 : Int) ^ 415 := by rw [← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  have he := mkDualEnumOfOpaque (DMU := fpDualMUQ q MU a) (DD := fpDualDQ q D a) (R_cap := R_cap)
    hq2 hqK hR_cap (fun j hj => (hDD_lo_hi j hj).1) (fun j hj => (hDD_lo_hi j hj).2.1)
    (fun j hj => (hDD_lo_hi j hj).2.2.1) (fun j hj => (hDD_lo_hi j hj).2.2.2) hDD0_lo
    (fun t r ht1 ht2 => by unfold fpDualMUQ; exact hLinv_le (q - 1 - r) (by omega) (q - 1 - t) (by omega))
    (fun s z hsq hw => dual_suffix_and_sj_bounds hq2 (le_trans hqK (by decide)) hsq hR_cap_q hmu_R hw)
  exact ⟨hds_ok, he.1, he.2.1, he.2.2.1, h1000_dd0, he.2.2.2⟩

private theorem primal_hprec64 {k : Nat} (hkN : k ≤ 64) :
    let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
    let du : ℝ := 4 * (((2 : ℚ) ^ 45 : ℚ) : ℝ) * eps8
    let rat : ℝ := (((2 : ℚ) ^ 98 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ)
    (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
      (1 + eps8) * rat * du ^ 2 +
      (2 * (((2 : ℚ) ^ 98 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ))) ≤
      (1 / 100000000 : ℝ) := by
  intro eps8 du rat
  let eps8Q : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P
  let duQ : ℚ := 4 * (2 : ℚ) ^ 45 * eps8Q
  let ratQ : ℚ := (2 : ℚ) ^ 98 / (1 / (2 : ℚ) ^ 28)
  have hP_val : FP_P = 384 := rfl
  have hQ64 : FP_MAX_Q = 64 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 126 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 192 := by
    dsimp only [eps8Q]; rw [hP_val]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 192 := by
      calc (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 64 := pow_le_pow_right₀ (by norm_num) hkN
        _ = ((2 : ℚ) ^ 3) ^ 64 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
        _ = (2 : ℚ) ^ 192 := by rw [← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (8 : ℚ) ^ k * (2 : ℚ) ^ 192 ≤ (2 : ℚ) ^ 192 * (2 : ℚ) ^ 192 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 1 * (2 : ℚ) ^ 384 := by rw [one_mul, ← pow_add]
  have heps_1 : eps8Q ≤ 1 := heps_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hdu_nn : 0 ≤ duQ := by positivity
  have hdu_le : duQ ≤ 1 / (2 : ℚ) ^ 145 := by
    dsimp only [duQ]
    calc 4 * (2 : ℚ) ^ 45 * eps8Q
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 45 * (1 / (2 : ℚ) ^ 192) := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num]
          exact mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 47 / (2 : ℚ) ^ 192 := by rw [← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 145 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : eps8Q ≤ 1 / (2 : ℚ) ^ 40 :=
    heps_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ ≤ 1 / (2 : ℚ) ^ 40 := by
    calc 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ
        ≤ 2 * 2 * (2 : ℚ) ^ 63 * (1 / (2 : ℚ) ^ 145) := by
          apply mul_le_mul _ hdu_le hdu_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 65 / (2 : ℚ) ^ 145 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 80 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 40 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + eps8Q) * ratQ * duQ ^ 2 ≤ 1 / (2 : ℚ) ^ 40 := by
    rw [hratQ]
    calc (1 + eps8Q) * (2 : ℚ) ^ 126 * duQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 126 * (1 / (2 : ℚ) ^ 145) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hdu_nn hdu_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 127 / (2 : ℚ) ^ 290 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 126 = (2 : ℚ) ^ 127 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 163 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 40 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28)) ≤ 1 / (2 : ℚ) ^ 40 := by
    rw [hP_val]
    have hden : (2 : ℚ) ^ 384 * (1 / (2 : ℚ) ^ 28) = (2 : ℚ) ^ 356 := by
      rw [show (384 : Nat) = 356 + 28 by decide, pow_add, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
    rw [hden]
    have hnum : 2 * (2 : ℚ) ^ 98 + 1 ≤ (2 : ℚ) ^ 100 := by
      have h2a : (2 : ℚ) * (2 : ℚ) ^ 98 = (2 : ℚ) ^ 99 := by rw [← pow_succ']
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 99 := one_le_pow₀ (by norm_num)
      rw [h2a, show (100 : Nat) = 1 + 99 by decide, pow_add, pow_one, two_mul]
      exact add_le_add le_rfl h1
    calc (2 * (2 : ℚ) ^ 98 + 1) / (2 : ℚ) ^ 356
        ≤ (2 : ℚ) ^ 100 / (2 : ℚ) ^ 356 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 256 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 40 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (FP_MAX_Q : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28))) ≤ (1 / 100000000 : ℚ) := by
    rw [hQ64]
    have hsum : eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ + (1 + eps8Q) * ratQ * duQ ^ 2 +
        (2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28)) ≤ 4 / (2 : ℚ) ^ 40 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (64 : ℚ) * _ ≤ (64 : ℚ) * (4 / (2 : ℚ) ^ 40) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 100000000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 63 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 126 = ((2 : ℚ) ^ 63) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, rat_cast_pow2]
  have hdu_R : (duQ : ℝ) = du := by
    dsimp only [duQ, du]; rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hdu2_R : (((duQ ^ 2 : ℚ) : ℝ)) = du ^ 2 := by rw [Rat.cast_pow, hdu_R]
  have hterm2_R : (((2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ : ℚ) : ℝ)) =
      2 * (1 + eps8) * Real.sqrt rat * du := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        heps_R, hdu_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + eps8Q) * ratQ * duQ ^ 2 : ℚ) : ℝ)) = (1 + eps8) * rat * du ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, heps_R, hrat_R, hdu2_R]
  have hterm4_R : ((((2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28)) : ℚ) : ℝ)) =
      (2 * (((2 : ℚ) ^ 98 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_mul, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 100000000 : ℚ) : ℝ)) = (1 / 100000000 : ℝ) := by norm_num
  have hlhs_R : ((((FP_MAX_Q : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 63 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 98 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 28))) : ℚ) : ℝ)) =
      (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
        (1 + eps8) * rat * du ^ 2 +
        (2 * (((2 : ℚ) ^ 98 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ))) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        heps_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

private theorem dual_hprec64 {k : Nat} (hkN : k ≤ 64) :
    let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
    let epsD : ℝ := 3 * eps8 + (51529 : ℝ) / (2 : ℝ) ^ FP_P
    let rat : ℝ := (((2 : ℚ) ^ 98 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 28 : ℚ) : ℝ)
    let C_d : ℝ := (2 : ℝ) ^ 86 * eps8
    (FP_MAX_Q : ℝ) * (epsD +
      2 * (1 + epsD) * Real.sqrt rat * C_d +
      (1 + epsD) * rat * C_d ^ 2 +
      (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) ≤ (1 / 1000000 : ℝ) := by
  intro eps8 epsD rat C_d
  let eps8Q : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P
  let epsDQ : ℚ := 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P
  let ratQ : ℚ := (2 : ℚ) ^ 98 / (1 / (2 : ℚ) ^ 28)
  let C_dQ : ℚ := (2 : ℚ) ^ 86 * eps8Q
  have hP_val : FP_P = 384 := rfl
  have hQ64 : FP_MAX_Q = 64 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 126 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 192 := by
    dsimp only [eps8Q]; rw [hP_val]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 192 := by
      calc (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 64 := pow_le_pow_right₀ (by norm_num) hkN
        _ = ((2 : ℚ) ^ 3) ^ 64 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
        _ = (2 : ℚ) ^ 192 := by rw [← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (8 : ℚ) ^ k * (2 : ℚ) ^ 192 ≤ (2 : ℚ) ^ 192 * (2 : ℚ) ^ 192 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 1 * (2 : ℚ) ^ 384 := by rw [one_mul, ← pow_add]
  have h51_le : (51529 : ℚ) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 192 := by
    rw [hP_val, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (51529 : ℚ) * (2 : ℚ) ^ 192 ≤ (2 : ℚ) ^ 16 * (2 : ℚ) ^ 192 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 208 := by rw [← pow_add]
      _ ≤ 1 * (2 : ℚ) ^ 384 := by rw [one_mul]; exact q_pow2_le (by decide)
  have hepsD_le : epsDQ ≤ 1 / (2 : ℚ) ^ 190 := by
    dsimp only [epsDQ]
    have h1 : 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 192 := by
      have h3 : 3 * eps8Q ≤ 3 / (2 : ℚ) ^ 192 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left heps_le (by norm_num : (0 : ℚ) ≤ 3)
      calc 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P
          ≤ 3 / (2 : ℚ) ^ 192 + 1 / (2 : ℚ) ^ 192 := add_le_add h3 h51_le
        _ = 4 / (2 : ℚ) ^ 192 := by rw [← add_div]; norm_num
    have h2 : (4 : ℚ) / (2 : ℚ) ^ 192 = 1 / (2 : ℚ) ^ 190 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
    exact h1.trans_eq h2
  have hepsD_1 : epsDQ ≤ 1 := hepsD_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hCd_nn : 0 ≤ C_dQ := by positivity
  have hCd_le : C_dQ ≤ 1 / (2 : ℚ) ^ 106 := by
    dsimp only [C_dQ]
    calc (2 : ℚ) ^ 86 * eps8Q ≤ (2 : ℚ) ^ 86 * (1 / (2 : ℚ) ^ 192) := mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 86 / (2 : ℚ) ^ 192 := by rw [mul_one_div]
      _ = 1 / (2 : ℚ) ^ 106 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : epsDQ ≤ 1 / (2 : ℚ) ^ 30 :=
    hepsD_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + epsDQ) * (2 : ℚ) ^ 63 * C_dQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + epsDQ) * (2 : ℚ) ^ 63 * C_dQ
        ≤ 2 * 2 * (2 : ℚ) ^ 63 * (1 / (2 : ℚ) ^ 106) := by
          apply mul_le_mul _ hCd_le hCd_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 65 / (2 : ℚ) ^ 106 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 41 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + epsDQ) * ratQ * C_dQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + epsDQ) * (2 : ℚ) ^ 126 * C_dQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 126 * (1 / (2 : ℚ) ^ 106) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hCd_nn hCd_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 127 / (2 : ℚ) ^ 212 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 126 = (2 : ℚ) ^ 127 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 85 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ, hP_val]
    have hnum : (51529 : ℚ) * (2 * (2 : ℚ) ^ 126 + 1) ≤ (2 : ℚ) ^ 144 := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 127 := one_le_pow₀ (by norm_num)
      have h2 : 2 * (2 : ℚ) ^ 126 + 1 ≤ (2 : ℚ) ^ 128 := by
        have h2a : (2 : ℚ) * (2 : ℚ) ^ 126 = (2 : ℚ) ^ 127 := by rw [← pow_succ']
        rw [h2a, show (128 : Nat) = 1 + 127 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl h1
      calc (51529 : ℚ) * (2 * (2 : ℚ) ^ 126 + 1)
          ≤ (2 : ℚ) ^ 16 * (2 : ℚ) ^ 128 := mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 144 := by rw [← pow_add]
    calc (51529 : ℚ) * (2 * (2 : ℚ) ^ 126 + 1) / (2 : ℚ) ^ 384
        ≤ (2 : ℚ) ^ 144 / (2 : ℚ) ^ 384 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 240 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (FP_MAX_Q : ℚ) * (epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 63 * C_dQ +
      (1 + epsDQ) * ratQ * C_dQ ^ 2 +
      (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P) ≤ (1 / 1000000 : ℚ) := by
    rw [hQ64]
    have hsum : epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 63 * C_dQ +
        (1 + epsDQ) * ratQ * C_dQ ^ 2 +
        (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 30 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (64 : ℚ) * _ ≤ (64 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 1000000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 63 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 126 = ((2 : ℚ) ^ 63) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, rat_cast_pow2]
  have hepsD_R : (epsDQ : ℝ) = epsD := by
    dsimp only [epsDQ, epsD]; rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, heps_R, Rat.cast_div, Rat.cast_ofNat, rat_cast_pow2]
  have hCd_R : (C_dQ : ℝ) = C_d := by
    dsimp only [C_dQ, C_d]; rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hCd2_R : (((C_dQ ^ 2 : ℚ) : ℝ)) = C_d ^ 2 := by rw [Rat.cast_pow, hCd_R]
  have hterm2_R : (((2 * (1 + epsDQ) * (2 : ℚ) ^ 63 * C_dQ : ℚ) : ℝ)) =
      2 * (1 + epsD) * Real.sqrt rat * C_d := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        hepsD_R, hCd_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + epsDQ) * ratQ * C_dQ ^ 2 : ℚ) : ℝ)) = (1 + epsD) * rat * C_d ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, hepsD_R, hrat_R, hCd2_R]
  have hterm4_R : ((((51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) =
      (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_one, hrat_R, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 1000000 : ℚ) : ℝ)) = (1 / 1000000 : ℝ) := by norm_num
  have hlhs_R : ((((FP_MAX_Q : ℚ) * (epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 63 * C_dQ +
      (1 + epsDQ) * ratQ * C_dQ ^ 2 +
      (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P) : ℚ) : ℝ)) =
      (FP_MAX_Q : ℝ) * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
        (1 + epsD) * rat * C_d ^ 2 + (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        hepsD_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

-- =====================================================================
-- 7. Factored `SDCtrlArith` Helpers & Final Instance (`mkSDCtrlArith64`)
-- =====================================================================

def sdFuel1_64 : Nat := 23552
def sdFuel3_L1 : Nat := 65573
def sdFuel3_L2 : Nat := 22080
def sdPhiP  : Nat := 2 ^ 98
def sdMinitD : Nat := 2 ^ 53

private theorem sd_primal_euclid64 {k a q : Nat} {B0 R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 64) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a)
    (hnz_bx : ∃ t < q, bestX t ≠ 0)
    (hmin_bx : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → fpRho FP_P MU D a q bestX ≤ fpRho FP_P MU D a q y) :
    (∀ t < q, (bestX t).natAbs < 2 ^ 44) ∧
    primalPhi k a q bestX (fromFinRow k R) ≤ sdPhiP ∧
    (∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ sdPhiP) ∧
    (1 - (1 / 100000000 : ℝ)) * (fpProjQForm R a q haq bestX : ℝ) ≤ (fpRho FP_P MU D a q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q haq y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 100000000 : ℝ)) * (fpProjQForm R a q haq y : ℝ)) := by
  have hb := lll_bounds64 (by omega) hkN hdet0 hrows0 hlat inv
  have hpe := mkPrimalEnumArith64 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have he0_nz : ∃ t < q, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
  have hrho_lt : fpRho FP_P MU D a q bestX < fpRem0 (D a) := by
    have h1 := hmin_bx e0 he0_nz
    have h2 : fpRho FP_P MU D a q e0 = D a := fpRho_e0_eq (by omega)
    have h3 : D a < fpRem0 (D a) := fpRem0_gt (hb.2.2.2.2.2 a (by omega)).1
    linarith only [h1, h2, h3]
  have hbx_bnd := hpe.2.2.2 bestX hrho_lt
  have hbx_lt : ∀ t < q, (bestX t).natAbs < 2 ^ 44 := fun t ht => by
    have h1 := hbx_bnd.1 t ht
    have h2 : ((bestX t).natAbs : ℚ) < ((2 ^ 44 : Nat) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact h1
    exact Nat.cast_lt.mp h2
  have hbx_sum_nat : ∑ t ∈ Finset.range q, (bestX t).natAbs ≤ 2 ^ 45 := by
    have h1 : ((∑ t ∈ Finset.range q, (bestX t).natAbs : Nat) : ℚ) ≤ ((2 ^ 45 : Nat) : ℚ) := by
      push_cast
      have hcongr : ∑ t ∈ Finset.range q, ((bestX t).natAbs : ℚ) = ∑ t ∈ Finset.range q, |(bestX t : ℚ)| :=
        Finset.sum_congr rfl fun t _ => by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [hcongr]; exact hbx_bnd.2
    exact Nat.cast_le.mp h1
  have hphiP : primalPhi k a q bestX (fromFinRow k R) ≤ sdPhiP := by
    unfold primalPhi sdPhiP
    calc ∑ t ∈ Finset.range q, (bestX t).natAbs * rowMax k (fromFinRow k R) (a + t)
        ≤ ∑ t ∈ Finset.range q, (bestX t).natAbs * 2 ^ 53 :=
          Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega))
      _ = (∑ t ∈ Finset.range q, (bestX t).natAbs) * 2 ^ 53 := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ 45 * 2 ^ 53 := Nat.mul_le_mul_right _ hbx_sum_nat
      _ = 2 ^ 98 := by rw [← pow_add]
  have hrm_le : ∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ sdPhiP := fun t ht =>
    (hb.2.2.2.1 (a + t) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hrel_bx := (primal_fpRho_rel_bounds_q haq hqK inv hb.1 hb.2.1 (by positivity) hnz_bx hbx_bnd.2 (by positivity)
    (primal_hprec64 hkN)).1
  refine ⟨hbx_lt, hphiP, hrm_le, hrel_bx, fun y hy_nz hy_le => ?_⟩
  have hy_leQ : fpProjQForm R a q haq y ≤ gsSqQ R a (by omega) := Rat.cast_le.mp hy_le
  let R_cap : Nat := if q ≤ 32 then 107 else 60
  have hR_cap : R_cap = 107 ∨ R_cap = 60 := by dsimp only [R_cap]; split_ifs <;> simp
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
  have hsumY : ∑ t ∈ Finset.range q, |(y t : ℚ)| ≤ (2 : ℚ) ^ 45 := by
    have hgeom := htri.2 0 (Nat.zero_le q)
    rw [Nat.sub_zero, Nat.Ico_zero_eq_range] at hgeom
    by_cases hq32 : q ≤ 32
    · have hRc : R_cap = 107 := by dsimp only [R_cap]; rw [ite_eq_left hq32]
      rw [hRc] at hgeom
      have h2 : (1502 / 1000 : ℚ) ^ q ≤ (1502 / 1000 : ℚ) * 300000 := by
        rw [show q = (q - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_1502_31_le (by omega)) (by norm_num)
      exact hgeom.trans (by linarith only [h2])
    · have hRc : R_cap = 60 := by dsimp only [R_cap]; rw [ite_eq_right hq32]
      rw [hRc] at hgeom
      have h2 : (1502 / 1000 : ℚ) ^ q ≤ (1502 / 1000 : ℚ) * 143000000000 := by
        rw [show q = (q - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_1502_63_le (by omega)) (by norm_num)
      exact hgeom.trans (by linarith only [h2])
  exact (primal_fpRho_rel_bounds_q haq hqK inv hb.1 hb.2.1 (by positivity) hy_nz hsumY (by positivity)
    (primal_hprec64 hkN)).2

private theorem sd_dual_euclid64 {k a q : Nat} {B0 R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 64) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_DUAL_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    (hnz_bx : ∃ t < q, bestX t ≠ 0)
    (hmin_bx : ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX ≤
        fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z) :
    (∀ t < q, (bestX t).natAbs ≤ 4500) ∧
    (1 - (1 / 1000000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
      ∑ c : Fin k, dualVecOfU R a q haq (fun t => (bestX (q - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 1000000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2)) := by
  have hb := lll_bounds64 (by omega) hkN hdet0 hrows0 hlat inv
  have hds := mkDualSetupAndEnumArith64 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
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
  have hqM : q ≤ FP_MAX_Q := le_trans hqK (by decide)
  have hrel_bx := (dual_fpRho_rel_bounds_q hq2 hqM haq inv hb.1 hb.2.1 (by positivity) hgslo_227 hnz_bx
    (dual_hprec64 hkN)).1
  rw [hgs_eq] at hrel_bx
  exact ⟨hbx_le, hrel_bx, fun z hz_nz _ => by
    have h := (dual_fpRho_rel_bounds_q hq2 hqM haq inv hb.1 hb.2.1 (by positivity) hgslo_227 hz_nz
      (dual_hprec64 hkN)).2
    rwa [hgs_eq] at h⟩

private theorem m_mul_sub_le_1024 {k m : Nat} (hkN : k ≤ 64) (hm : m ≤ k) : m * (k - m) ≤ 1024 := by
  have h1 : 4 * (m * (k - m)) ≤ k * k := by
    have hsq : (0 : Int) ≤ ((k : Int) - 2 * (m : Int)) ^ 2 := sq_nonneg _
    have hI : 4 * ((m : Int) * ((k : Int) - (m : Int))) ≤ (k : Int) * (k : Int) := by nlinarith only [hsq]
    have hcast : ((k - m : Nat) : Int) = (k : Int) - (m : Int) := Int.ofNat_sub hm
    rw [← hcast] at hI; exact_mod_cast hI
  have h2 : k * k ≤ 64 * 64 := Nat.mul_le_mul hkN hkN
  omega

private theorem pow_9867_23_mul_34_25_lt_one :
    (9867 / 10000 : ℚ) ^ 23 * (34 / 25 : ℚ) < 1 := by
  have h11 : (9867 / 10000 : ℚ) ^ 11 ≤ 86306 / 100000 := by norm_num
  have h12 : (9867 / 10000 : ℚ) ^ 12 ≤ 85158 / 100000 := by norm_num
  have h23 : (9867 / 10000 : ℚ) ^ 23 ≤ (86306 / 100000 : ℚ) * (85158 / 100000 : ℚ) := by
    rw [show (23 : Nat) = 11 + 12 by decide, pow_add]
    exact mul_le_mul h11 h12 (by positivity) (by positivity)
  calc (9867 / 10000 : ℚ) ^ 23 * (34 / 25 : ℚ)
      ≤ ((86306 / 100000 : ℚ) * (85158 / 100000 : ℚ)) * (34 / 25 : ℚ) :=
        mul_le_mul_of_nonneg_right h23 (by positivity)
    _ < 1 := by norm_num

private theorem sd_fuel1_64 {k : Nat} {B0 R_init R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk64 : k ≤ 64) (hlatInit : SameRowLat R_init B0) (hlatR : SameRowLat R B0)
    (inv : FPCholeskyInv R_init MU D k FP_P fpParams64.alpha)
    {m : Nat} (hm : m ≤ k) :
    (9867 : Int) ^ sdFuel1_64 * bD (gramMat R_init) m < (10000 : Int) ^ sdFuel1_64 * bD (gramMat R) m := by
  have hlat_RR0 : SameRowLat R R_init := sameRowLat_trans hlatR (sameRowLat_symm hlatInit)
  have hdetR : (Matrix.of R).det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hlat_RR0
    intro h0; rw [h0, zero_pow (by decide)] at h; exact inv.hdet (sq_eq_zero_iff.mp h.symm)
  have hbR_pos : (0 : ℚ) < (bD (gramMat R) m : ℚ) := by exact_mod_cast bD_gram_pos R hdetR hm
  have hrel := bD_rel_bound_of_lll hlat_RR0 inv m hm
  have hexp : m * (k - m) ≤ 1024 := m_mul_sub_le_1024 hk64 hm
  have hαle : fpParams64.alpha ≤ (34 / 25 : ℚ) := by unfold fpParams64; norm_num
  have h34_le : fpParams64.alpha ^ (m * (k - m)) ≤ (34 / 25 : ℚ) ^ 1024 := by
    have h1 : fpParams64.alpha ^ (m * (k - m)) ≤ (34 / 25 : ℚ) ^ (m * (k - m)) :=
      pow_le_pow_left₀ (by linarith [inv.halpha_ge]) hαle (m * (k - m))
    have h2 : (34 / 25 : ℚ) ^ (m * (k - m)) ≤ (34 / 25 : ℚ) ^ 1024 :=
      pow_le_pow_right₀ (by norm_num) hexp
    exact h1.trans h2
  have hprod_lt1 : (9867 / 10000 : ℚ) ^ sdFuel1_64 * (34 / 25 : ℚ) ^ 1024 < 1 := by
    unfold sdFuel1_64
    rw [show (23552 : Nat) = 23 * 1024 by decide, pow_mul, ← mul_pow]
    exact pow_lt_one₀ (by positivity) pow_9867_23_mul_34_25_lt_one (by decide)
  have hQ : (9867 / 10000 : ℚ) ^ sdFuel1_64 * (bD (gramMat R_init) m : ℚ) < (bD (gramMat R) m : ℚ) := by
    calc (9867 / 10000 : ℚ) ^ sdFuel1_64 * (bD (gramMat R_init) m : ℚ)
        ≤ (9867 / 10000 : ℚ) ^ sdFuel1_64 * (fpParams64.alpha ^ (m * (k - m)) * (bD (gramMat R) m : ℚ)) :=
          mul_le_mul_of_nonneg_left hrel (by positivity)
      _ ≤ (9867 / 10000 : ℚ) ^ sdFuel1_64 * ((34 / 25 : ℚ) ^ 1024 * (bD (gramMat R) m : ℚ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h34_le hbR_pos.le) (by positivity)
      _ = ((9867 / 10000 : ℚ) ^ sdFuel1_64 * (34 / 25 : ℚ) ^ 1024) * (bD (gramMat R) m : ℚ) := by ring
      _ < 1 * (bD (gramMat R) m : ℚ) := mul_lt_mul_of_pos_right hprod_lt1 hbR_pos
      _ = (bD (gramMat R) m : ℚ) := one_mul _
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℚ) < (10000 : ℚ) ^ sdFuel1_64),
      mul_comm (bD (gramMat R) m : ℚ)] at hQ
  exact_mod_cast hQ

private theorem sd_fuel3_64_of_cap {k E_max fuel : Nat} {B0 R_init R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hE_pos : 0 < E_max) (hfuel : fuel = 23 * E_max)
    (hlatInit : SameRowLat R_init B0) (hlatR : SameRowLat R B0)
    (inv : FPCholeskyInv R_init MU D k FP_P fpParams64.alpha)
    {b1 b2 b3 : Nat} (hb1 : b1 ≤ k) (hb2 : b2 ≤ k) (hb3 : b3 ≤ k)
    (hexp : b1 * (k - b1) + b2 * (k - b2) + b3 * (k - b3) ≤ E_max) :
    (9867 : Int) ^ fuel * (bD (gramMat R_init) b1 * bD (gramMat R_init) b2 * bD (gramMat R_init) b3) <
      (10000 : Int) ^ fuel * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) := by
  have hlat_RR0 : SameRowLat R R_init := sameRowLat_trans hlatR (sameRowLat_symm hlatInit)
  have hdetR : (Matrix.of R).det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hlat_RR0
    intro h0; rw [h0, zero_pow (by decide)] at h; exact inv.hdet (sq_eq_zero_iff.mp h.symm)
  have hrel1 := bD_rel_bound_of_lll hlat_RR0 inv b1 hb1
  have hrel2 := bD_rel_bound_of_lll hlat_RR0 inv b2 hb2
  have hrel3 := bD_rel_bound_of_lll hlat_RR0 inv b3 hb3
  have hposQ : ∀ m ≤ k, (0 : ℚ) ≤ (bD (gramMat R) m : ℚ) := fun m hm => by
    exact_mod_cast (bD_gram_pos R hdetR hm).le
  have hposI : ∀ m ≤ k, (0 : ℚ) ≤ (bD (gramMat R_init) m : ℚ) := fun m hm => by
    exact_mod_cast (bD_gram_pos R_init inv.hdet hm).le
  have ha0 : (0 : ℚ) ≤ fpParams64.alpha := by linarith [inv.halpha_ge]
  have hmul12 : (bD (gramMat R_init) b1 : ℚ) * (bD (gramMat R_init) b2 : ℚ) ≤
      (fpParams64.alpha ^ (b1 * (k - b1)) * (bD (gramMat R) b1 : ℚ)) *
        (fpParams64.alpha ^ (b2 * (k - b2)) * (bD (gramMat R) b2 : ℚ)) :=
    mul_le_mul hrel1 hrel2 (hposI b2 hb2) (mul_nonneg (pow_nonneg ha0 _) (hposQ b1 hb1))
  have hmul123 : ((bD (gramMat R_init) b1 : ℚ) * (bD (gramMat R_init) b2 : ℚ)) * (bD (gramMat R_init) b3 : ℚ) ≤
      ((fpParams64.alpha ^ (b1 * (k - b1)) * (bD (gramMat R) b1 : ℚ)) *
        (fpParams64.alpha ^ (b2 * (k - b2)) * (bD (gramMat R) b2 : ℚ))) *
        (fpParams64.alpha ^ (b3 * (k - b3)) * (bD (gramMat R) b3 : ℚ)) :=
    mul_le_mul hmul12 hrel3 (hposI b3 hb3)
      (mul_nonneg (mul_nonneg (pow_nonneg ha0 _) (hposQ b1 hb1)) (mul_nonneg (pow_nonneg ha0 _) (hposQ b2 hb2)))
  have hαle : fpParams64.alpha ≤ (34 / 25 : ℚ) := by unfold fpParams64; norm_num
  have hαpow_sum : fpParams64.alpha ^ (b1 * (k - b1)) * fpParams64.alpha ^ (b2 * (k - b2)) *
      fpParams64.alpha ^ (b3 * (k - b3)) ≤ (34 / 25 : ℚ) ^ E_max := by
    rw [← pow_add, ← pow_add]
    have h1 : fpParams64.alpha ^ (b1 * (k - b1) + b2 * (k - b2) + b3 * (k - b3)) ≤
        (34 / 25 : ℚ) ^ (b1 * (k - b1) + b2 * (k - b2) + b3 * (k - b3)) :=
      pow_le_pow_left₀ (le_trans (by norm_num) inv.halpha_ge) hαle _
    have h2 : (34 / 25 : ℚ) ^ (b1 * (k - b1) + b2 * (k - b2) + b3 * (k - b3)) ≤ (34 / 25 : ℚ) ^ E_max :=
      pow_le_pow_right₀ (by norm_num) hexp
    exact h1.trans h2
  have hprod_nonneg : (0 : ℚ) ≤ (bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ) :=
    mul_nonneg (mul_nonneg (hposQ b1 hb1) (hposQ b2 hb2)) (hposQ b3 hb3)
  have hprod_le : (bD (gramMat R_init) b1 : ℚ) * (bD (gramMat R_init) b2 : ℚ) * (bD (gramMat R_init) b3 : ℚ) ≤
      (34 / 25 : ℚ) ^ E_max * ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ)) := by
    calc (bD (gramMat R_init) b1 : ℚ) * (bD (gramMat R_init) b2 : ℚ) * (bD (gramMat R_init) b3 : ℚ)
        = ((bD (gramMat R_init) b1 : ℚ) * (bD (gramMat R_init) b2 : ℚ)) * (bD (gramMat R_init) b3 : ℚ) := rfl
      _ ≤ ((fpParams64.alpha ^ (b1 * (k - b1)) * (bD (gramMat R) b1 : ℚ)) *
            (fpParams64.alpha ^ (b2 * (k - b2)) * (bD (gramMat R) b2 : ℚ))) *
            (fpParams64.alpha ^ (b3 * (k - b3)) * (bD (gramMat R) b3 : ℚ)) := hmul123
      _ = (fpParams64.alpha ^ (b1 * (k - b1)) * fpParams64.alpha ^ (b2 * (k - b2)) *
            fpParams64.alpha ^ (b3 * (k - b3))) *
            ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ)) := by ring
      _ ≤ (34 / 25 : ℚ) ^ E_max * ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ)) :=
          mul_le_mul_of_nonneg_right hαpow_sum hprod_nonneg
  have hbR_pos : (0 : ℚ) < (bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ) := by
    have h1 : (0 : ℚ) < (bD (gramMat R) b1 : ℚ) := by exact_mod_cast bD_gram_pos R hdetR hb1
    have h2 : (0 : ℚ) < (bD (gramMat R) b2 : ℚ) := by exact_mod_cast bD_gram_pos R hdetR hb2
    have h3 : (0 : ℚ) < (bD (gramMat R) b3 : ℚ) := by exact_mod_cast bD_gram_pos R hdetR hb3
    exact mul_pos (mul_pos h1 h2) h3
  have hprod_lt1 : (9867 / 10000 : ℚ) ^ fuel * (34 / 25 : ℚ) ^ E_max < 1 := by
    rw [hfuel, pow_mul, ← mul_pow]
    exact pow_lt_one₀ (by positivity) pow_9867_23_mul_34_25_lt_one (by omega)
  have hQ : (9867 / 10000 : ℚ) ^ fuel *
      ((bD (gramMat R_init) b1 : ℚ) * (bD (gramMat R_init) b2 : ℚ) * (bD (gramMat R_init) b3 : ℚ)) <
      ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ)) := by
    calc (9867 / 10000 : ℚ) ^ fuel *
          ((bD (gramMat R_init) b1 : ℚ) * (bD (gramMat R_init) b2 : ℚ) * (bD (gramMat R_init) b3 : ℚ))
        ≤ (9867 / 10000 : ℚ) ^ fuel *
            ((34 / 25 : ℚ) ^ E_max * ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ))) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = ((9867 / 10000 : ℚ) ^ fuel * (34 / 25 : ℚ) ^ E_max) *
            ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ)) := by ring
      _ < 1 * ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ)) :=
          mul_lt_mul_of_pos_right hprod_lt1 hbR_pos
      _ = ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ)) := one_mul _
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℚ) < (10000 : ℚ) ^ fuel),
      mul_comm ((bD (gramMat R) b1 : ℚ) * (bD (gramMat R) b2 : ℚ) * (bD (gramMat R) b3 : ℚ))] at hQ
  exact_mod_cast hQ

private theorem sd_post_primal_lll64 {k a q : Nat} {B0 R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 64) (_hq2 : 2 ≤ q) (_hqK : q ≤ FP_MAX_Q) (_haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha)
    (hblk : SameRowBlockSpan a q R R')
    (hrm' : ∀ t < q, rowMax k (fromFinRow k R') (a + t) ≤ sdPhiP) :
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams64.M_sq_0) ∧
    (fpParams64.d_swap_num : Int) ^ (52 * (204 * (k * (k - 1) / 2))) * lllPhi (gramMat R') <
      (fpParams64.d_swap_den : Int) ^ (52 * (204 * (k * (k - 1) / 2))) := by
  have hb := lll_bounds64 (by omega) hkN hdet0 hrows0 hlat inv
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.1.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact inv.hdet (sq_eq_zero_iff.mp h)
  have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams64.M_sq_0 := fun r hr => by
    by_cases hin : a ≤ r ∧ r < a + q
    · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 98 := by
        have h := hrm' (r - a) (by omega); rwa [show a + (r - a) = r by omega] at h
      have h1 := rowSqQ_le_of_rowMax hkN hr hrm
      calc rowSqQ R' r hr ≤ (64 : ℚ) * ((2 ^ 98 : Nat) : ℚ) ^ 2 := h1
        _ = (2 : ℚ) ^ 202 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (64 : ℚ) = (2 : ℚ) ^ 6 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 204 := q_pow2_le (by decide)
    · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hlt : r < a
        · rw [hblk.1.fixLeft ⟨r, hr⟩ hlt]
        · rw [hblk.1.fixRight ⟨r, hr⟩ (by dsimp; omega)]
      rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
  exact ⟨hrows', hadamard_lllPhi_bound64 R' hdetR' hk2 hrows'⟩

private theorem sd_post_dual_lll64 {k a q : Nat} {B0 R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 64) (_hq2 : 2 ≤ q) (_hqK : q ≤ FP_DUAL_Q) (_haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams64.alpha)
    (hblk : SameRowBlockSpan a q R R')
    (hbm' : blockMax k a q (fromFinRow k R') ≤ 3 ^ 13 * 4500 * sdMinitD) :
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams64.M_sq_0) ∧
    (fpParams64.d_swap_num : Int) ^ (52 * (204 * (k * (k - 1) / 2))) * lllPhi (gramMat R') <
      (fpParams64.d_swap_den : Int) ^ (52 * (204 * (k * (k - 1) / 2))) := by
  have hb := lll_bounds64 (by omega) hkN hdet0 hrows0 hlat inv
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.1.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact inv.hdet (sq_eq_zero_iff.mp h)
  have hbm_le : blockMax k a q (fromFinRow k R') ≤ 2 ^ 86 := by
    calc blockMax k a q (fromFinRow k R') ≤ 3 ^ 13 * 4500 * 2 ^ 53 := hbm'
      _ ≤ 2 ^ 33 * 2 ^ 53 := Nat.mul_le_mul_right _ (by decide : 3 ^ 13 * 4500 ≤ 2 ^ 33)
      _ = 2 ^ 86 := by rw [← pow_add]
  have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams64.M_sq_0 := fun r hr => by
    by_cases hin : a ≤ r ∧ r < a + q
    · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 86 := by
        have h1 := rowMax_le_blockMax (k := k) (a := a) (q := q) (t := r - a) (B := fromFinRow k R') (by omega)
        rw [show a + (r - a) = r by omega] at h1
        exact h1.trans hbm_le
      have h2 := rowSqQ_le_of_rowMax hkN hr hrm
      calc rowSqQ R' r hr ≤ (64 : ℚ) * ((2 ^ 86 : Nat) : ℚ) ^ 2 := h2
        _ = (2 : ℚ) ^ 178 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (64 : ℚ) = (2 : ℚ) ^ 6 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 204 := q_pow2_le (by decide)
    · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hlt : r < a
        · rw [hblk.1.fixLeft ⟨r, hr⟩ hlt]
        · rw [hblk.1.fixRight ⟨r, hr⟩ (by dsimp; omega)]
      rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
  exact ⟨hrows', hadamard_lllPhi_bound64 R' hdetR' hk2 hrows'⟩

theorem mkSDCtrlArith64 {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk2 : 2 ≤ k) (hk64 : k ≤ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70) :
    SDCtrlArith fpParams64 B0
      (52 * (204 * (k * (k - 1) / 2))) 44 13 sdPhiP 4500 sdMinitD
      sdFuel1_64 sdFuel3_L1 sdFuel3_L2 nodeCapLLLAt where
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
    have he : 64 * FP_L_B - 1 = 127 := by decide
    unfold sdPhiP
    rw [he, Nat.cast_pow, Nat.cast_ofNat]; exact int_pow2_lt (by decide)
  hUD_lt := by decide
  hUD_Bu := by decide
  hPhiD_fit := by
    have he : 64 * FP_L_B - 1 = 127 := by decide
    unfold sdMinitD
    have hnat : 3 ^ 13 * 4500 * 2 ^ 53 < 2 ^ 127 := by
      have h1 : 3 ^ 13 * 4500 * 2 ^ 53 < 2 ^ 33 * 2 ^ 53 :=
        Nat.mul_lt_mul_of_pos_right (by decide : 3 ^ 13 * 4500 < 2 ^ 33) (Nat.pow_pos (by decide))
      rw [← pow_add] at h1
      exact Nat.lt_trans h1 (nat_pow2_lt (by decide))
    rw [he]
    have h := Int.ofNat_lt.mpr hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  hd_swap_9867 := by unfold fpParams64; decide
  hd_swap_19731 := by unfold fpParams64; decide
  halpha_34_25 := by unfold fpParams64; norm_num
  hdet0 := hdet0
  hD_err := fun R MU D hlat inv r hr => by
    have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
    have hD_pos := (hb.2.2.2.2.2 r hr).1
    have hD_hi := int_lt_pow2_of_rat_lt (hb.2.2.2.2.2 r hr).2.2
    have h1000 : 2147483648 * D r < (2 : Int) ^ (64 * FP_L_W - 1) := by
      calc 2147483648 * D r < 2147483648 * (2 : Int) ^ 483 :=
            mul_lt_mul_of_pos_left hD_hi (by decide)
        _ = (2 : Int) ^ 514 := by rw [show (2147483648 : Int) = (2 : Int) ^ 31 by decide, ← pow_add]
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
    have hpe := mkPrimalEnumArith64 hk2 hk64 hq2 hqK haq hdet0 hrows0 hlat inv hgslo
    exact ⟨hpe.1, hpe.2.1, hpe.2.2.1⟩
  hprimal_euclid := fun R MU D bestX a q haq hq2 hqK hlat inv hgslo hnz_bx hmin_bx =>
    sd_primal_euclid64 hk2 hk64 haq hq2 hqK hdet0 hrows0 hlat inv hgslo hnz_bx hmin_bx
  hpost_primal_lll := fun R R' MU D a q hq2 hqK haq hlat inv hblk hrm' =>
    sd_post_primal_lll64 hk2 hk64 hq2 hqK haq hdet0 hrows0 hlat inv hblk hrm'
  hdual_setup := fun R MU D a q hq2 hqK haq hlat inv hgslo => by
    have hb := lll_bounds64 (by omega) hk64 hdet0 hrows0 hlat inv
    have hds := mkDualSetupAndEnumArith64 hk2 hk64 hq2 hqK haq hdet0 hrows0 hlat inv hgslo
    have hbm : blockMax k a q (fromFinRow k R) ≤ sdMinitD := by
      unfold blockMax sdMinitD
      exact Finset.sup_le fun t ht => hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega)
    exact ⟨hds.1, hds.2.1, hds.2.2.1, hds.2.2.2.1, hds.2.2.2.2.1, hbm⟩
  hdual_euclid := fun R MU D bestX a q haq hq2 hqK hlat inv hgslo hnz_bx hmin_bx =>
    sd_dual_euclid64 hk2 hk64 haq hq2 hqK hdet0 hrows0 hlat inv hgslo hnz_bx hmin_bx
  hpost_dual_lll := fun R R' MU D a q hq2 hqK haq hlat inv hblk hbm' =>
    sd_post_dual_lll64 hk2 hk64 hq2 hqK haq hdet0 hrows0 hlat inv hblk hbm'
  hlll_prof := fun q gsRatio hq2 hq25 _ hlll =>
    ⟨⟨mkChernoffProfileC7 hq2 hq25 hlll, le_rfl,
      by dsimp [mkChernoffProfileC7]; norm_num,
      by dsimp [mkChernoffProfileC7, c7FZ, c7RNum, c7Rows]; norm_num⟩,
     gsLoBound_le_of_lll25 hq25 hlll⟩
  hlll_mono := fun _ _ h1 hle h2 => nodeCapLLLAt_mono h1 hle h2
  hfuel1 := fun R_init R MU D hlatInit hlatR inv m hm => sd_fuel1_64 hk64 hlatInit hlatR inv hm
  hfuel3L1 := fun R_init R MU D hlatInit hlatR inv b1 b2 b3 hb1 hb2 hb3 hexp =>
    sd_fuel3_64_of_cap (E_max := 2851) (fuel := sdFuel3_L1) (by decide) rfl hlatInit hlatR inv hb1 hb2 hb3 hexp
  hfuel3L2 := fun R_init R MU D hlatInit hlatR inv b1 b2 b3 hb1 hb2 hb3 hexp =>
    sd_fuel3_64_of_cap (E_max := 960) (fuel := sdFuel3_L2) (by decide) rfl hlatInit hlatR inv hb1 hb2 hb3 hexp

end HermiteSVP.Gen
