import Submission.FPSlideDualMathBridge

/-!
# Concrete `dim-1024` Fixed-Point `FP-SlideDual-114` Arithmetic & `SDCtrlArith` (`FPSlideDualArith1024`)

Instantiates all track-level numeric bounds for `dim-1024` (`FP_N = 1024`, `FP_MAX_Q = 114`,
`DBKZ_K = 114`, `SD_TOURS1 = 8800`, `SD_TOURS2 = 250`, `FP_P = 2688`, `FP_L_B = 10`,
`FP_L_BTMP = 34`, `FP_L_MU = 44`, `FP_L_W = 94`, `FP_DELTA = 1900/2000`, `alpha = 287/200`,
`M_sq_0 = 2^1260`, `S1 = 2^636`):
1. `fpParams1024 : FPParams` (`d_swap = 9501/10000`, `e_half = 14`),
2. Shared `c = 13` pure-LLL `ChernoffProfile` certificates (`nodeCapLLL21 = 9.45e16`, `nodeCapLLL22 = 2.06e18`)
   verified via pure `Nat` integer `decide` checks,
3. `hadamard_lllPhi_bound1024`, `lll_bounds1024`, `hfuel1_1024` (`56162304`), `hfuel3_1024` (`168486912`),
4. Runtime-`q` (`2 ≤ q ≤ 114`) primal & dual `FPEnum128ArithOk`, `DualSetupArithOk`, and exact
   forward-substitution dual suffix + shift bounds (`|z u| ≤ 7200`, `|fpSj| ≤ 7200 * 2^P`) via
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

private theorem pow_453_250_64 : (453 / 250 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 55 := by
  have h16 : (453 / 250 : ℚ) ^ 16 ≤ 13684 := by norm_num
  have h64 : (453 / 250 : ℚ) ^ 64 ≤ (13684 : ℚ) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  exact h64.trans (by norm_num)

private theorem pow_453_250_N : (453 / 250 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 880 := by
  rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) pow_453_250_64 16).trans_eq (by rw [← pow_mul])

private theorem pow_163_50_64 : (163 / 50 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 110 * (568 / 1000) := by
  have h16 : (163 / 50 : ℚ) ^ 16 ≤ 164710000 := by norm_num
  have h64 : (163 / 50 : ℚ) ^ 64 ≤ (164710000 : ℚ) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  exact h64.trans (by norm_num)

private theorem pow_163_50_N_mul100 : 100 * (163 / 50 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 1760 := by
  rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
  have h1 := pow_le_pow_left₀ (by positivity) pow_163_50_64 16
  rw [mul_pow, ← pow_mul (2 : ℚ) 110 16] at h1
  have h568_4 : (568 / 1000 : ℚ) ^ 4 ≤ 105 / 1000 := by norm_num
  have h568_16 : (568 / 1000 : ℚ) ^ 16 ≤ (105 / 1000 : ℚ) ^ 4 := by
    rw [show (16 : Nat) = 4 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h568_4 4
  have h100 : (100 : ℚ) * (568 / 1000 : ℚ) ^ 16 ≤ 1 :=
    (mul_le_mul_of_nonneg_left h568_16 (by positivity)).trans (by norm_num)
  calc 100 * ((163 / 50 : ℚ) ^ 64) ^ 16
      ≤ 100 * ((2 : ℚ) ^ 1760 * (568 / 1000 : ℚ) ^ 16) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 : ℚ) ^ 1760 * (100 * (568 / 1000 : ℚ) ^ 16) := by ring
    _ ≤ (2 : ℚ) ^ 1760 * 1 := mul_le_mul_of_nonneg_left h100 (by positivity)
    _ = (2 : ℚ) ^ 1760 := mul_one _

private theorem pow_163_50_N_mul100_tight : 100 * (163 / 50 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 1754 := by
  rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
  have h1 := pow_le_pow_left₀ (by positivity) pow_163_50_64 16
  rw [mul_pow, ← pow_mul (2 : ℚ) 110 16] at h1
  have h568_4 : (568 / 1000 : ℚ) ^ 4 ≤ 105 / 1000 := by norm_num
  have h568_16 : (568 / 1000 : ℚ) ^ 16 ≤ (105 / 1000 : ℚ) ^ 4 := by
    rw [show (16 : Nat) = 4 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h568_4 4
  have h100 : (100 : ℚ) * (568 / 1000 : ℚ) ^ 16 ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_left h568_16 (by positivity)).trans (by norm_num)
  calc 100 * ((163 / 50 : ℚ) ^ 64) ^ 16
      ≤ 100 * ((2 : ℚ) ^ 1760 * (568 / 1000 : ℚ) ^ 16) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 : ℚ) ^ 1760 * (100 * (568 / 1000 : ℚ) ^ 16) := by ring
    _ ≤ (2 : ℚ) ^ 1760 * (1 / 64) := mul_le_mul_of_nonneg_left h100 (by positivity)
    _ = (2 : ℚ) ^ 1754 := by
        rw [show (1760 : Nat) = 1754 + 6 by decide, pow_add, mul_assoc]; norm_num

private theorem pow_163_50_N : (163 / 50 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 1760 := by
  have h := pow_163_50_N_mul100
  have hnn : (0 : ℚ) ≤ (163 / 50 : ℚ) ^ 1024 := by positivity
  have h1 : (1 : ℚ) * (163 / 50 : ℚ) ^ 1024 ≤ 100 * (163 / 50 : ℚ) ^ 1024 :=
    mul_le_mul_of_nonneg_right (by norm_num) hnn
  rw [one_mul] at h1
  exact h1.trans h

private theorem pow_98_25_128 : (98 / 25 : ℚ) ^ 128 ≤ (2 : ℚ) ^ 253 := by
  have h16 : (98 / 25 : ℚ) ^ 16 ≤ 3110000000 := by norm_num
  have h128 : (98 / 25 : ℚ) ^ 128 ≤ (3110000000 : ℚ) ^ 8 := by
    rw [show (128 : Nat) = 16 * 8 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 8
  exact h128.trans (by norm_num)

private theorem pow_98_25_N : (98 / 25 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 2024 := by
  rw [show (1024 : Nat) = 128 * 8 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) pow_98_25_128 8).trans_eq (by rw [← pow_mul])

private theorem pow_287_200_le_pow2_N {r : Nat} (hr : r ≤ 1024) : (287 / 200 : ℚ) ^ r ≤ (2 : ℚ) ^ 534 := by
  have h16 : (287 / 200 : ℚ) ^ 16 ≤ 324 := by norm_num
  have h128 : (287 / 200 : ℚ) ^ 128 ≤ (2 : ℚ) ^ 67 * (83 / 100) := by
    rw [show (128 : Nat) = 16 * 8 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h16 8).trans (by norm_num)
  have hN : (287 / 200 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 534 := by
    rw [show (1024 : Nat) = 128 * 8 by decide, pow_mul]
    have h1 := pow_le_pow_left₀ (by positivity) h128 8
    have h2 : ((2 : ℚ) ^ 67 * (83 / 100)) ^ 8 ≤ (2 : ℚ) ^ 534 := by
      rw [mul_pow, ← pow_mul, show 67 * 8 = 534 + 2 by decide, pow_add, mul_assoc]
      have h83 : (2 : ℚ) ^ 2 * (83 / 100 : ℚ) ^ 8 ≤ 1 := by
        have h4 : (83 / 100 : ℚ) ^ 4 ≤ 48 / 100 := by norm_num
        have h8' : (83 / 100 : ℚ) ^ 8 ≤ (48 / 100 : ℚ) ^ 2 := by
          rw [show (8 : Nat) = 4 * 2 by decide, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h4 2
        exact (mul_le_mul_of_nonneg_left h8' (by positivity)).trans (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h83 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 534)
    exact h1.trans h2
  exact (pow_le_pow_right₀ (by norm_num) hr).trans hN

private theorem pow_287_200_le_pow2_768 {r : Nat} (hr : r ≤ 768) : (287 / 200 : ℚ) ^ r ≤ (2 : ℚ) ^ 401 := by
  have h16 : (287 / 200 : ℚ) ^ 16 ≤ 324 := by norm_num
  have h128 : (287 / 200 : ℚ) ^ 128 ≤ (2 : ℚ) ^ 67 * (83 / 100) := by
    rw [show (128 : Nat) = 16 * 8 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h16 8).trans (by norm_num)
  have h768 : (287 / 200 : ℚ) ^ 768 ≤ (2 : ℚ) ^ 401 := by
    rw [show (768 : Nat) = 128 * 6 by decide, pow_mul]
    have h1 := pow_le_pow_left₀ (by positivity) h128 6
    have h2 : ((2 : ℚ) ^ 67 * (83 / 100)) ^ 6 ≤ (2 : ℚ) ^ 401 := by
      rw [mul_pow, ← pow_mul, show 67 * 6 = 401 + 1 by decide, pow_add, pow_one, mul_assoc]
      have h83 : (2 : ℚ) * (83 / 100 : ℚ) ^ 6 ≤ 1 := by norm_num
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h83 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 401)
    exact h1.trans h2
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h768

private theorem pow_1502_159_le : ∀ {r : Nat}, r ≤ 159 → (1502 / 1000 : ℚ) ^ r ≤ 13000000000000000000000000000 := by
  intro r hr
  have h14 : (1502 / 1000 : ℚ) ^ 14 ≤ 29781 / 100 := by norm_num
  have h159 : (1502 / 1000 : ℚ) ^ 159 ≤ 13000000000000000000000000000 := by
    rw [show (159 : Nat) = 14 * 11 + 5 by decide, pow_add, pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h14 11) (by positivity)).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h159

private theorem pow_1502_147_le : ∀ {r : Nat}, r ≤ 147 → (1502 / 1000 : ℚ) ^ r ≤ 100000000000000000000000000 := by
  intro r hr
  have h14 : (1502 / 1000 : ℚ) ^ 14 ≤ 29781 / 100 := by norm_num
  have h147 : (1502 / 1000 : ℚ) ^ 147 ≤ 100000000000000000000000000 := by
    rw [show (147 : Nat) = 14 * 10 + 7 by decide, pow_add, pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h14 10) (by positivity)).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h147

private theorem pow_1503_1000_159_lt_R {r : Nat} (hr : r ≤ 159) : (1503 / 1000 : ℝ) ^ r < (2 : ℝ) ^ 94 := by
  have hQ : (1503 / 1000 : ℚ) ^ r < (2 : ℚ) ^ 94 := by
    have h14 : (1503 / 1000 : ℚ) ^ 14 ≤ 301 := by norm_num
    have h159 : (1503 / 1000 : ℚ) ^ 159 < (2 : ℚ) ^ 94 := by
      rw [show (159 : Nat) = 14 * 11 + 5 by decide, pow_add, pow_mul]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h14 11) (by positivity)).trans_lt (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num) hr).trans_lt h159
  have h' := Rat.cast_lt (K := ℝ).mpr hQ
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h'

private theorem pow_half_9501_14 : 2 * 9501 ^ 14 < 10000 ^ 14 := by decide

private theorem pow_half_954_59 : 16 * 954 ^ 59 < 1000 ^ 59 := by decide

def fpParams1024 : FPParams where
  alpha := 287 / 200
  M_sq_0 := (2 : ℚ) ^ 1236
  S1_nat := 2 ^ 624
  C_gap := (2 : ℚ) ^ 77
  S_gap := (2 : ℚ) ^ 39
  d_swap_num := 9501
  d_swap_den := 10000
  e_half := 14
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
  hC_gap_ge := one_le_pow₀ (by norm_num)
  hS_gap_ge := one_le_pow₀ (by norm_num)
  hC_le_S_sq := by rw [← pow_mul]; exact q_pow2_le (by decide)
  hM_S1 := by
    change (1 + (1024 : ℚ)) * (2 : ℚ) ^ 1236 ≤ ((2 ^ 624 : Nat) : ℚ) ^ 2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (1 + (1024 : ℚ)) * (2 : ℚ) ^ 1236
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 1236 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1247 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1248 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 624) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (2 : ℚ) ^ 77 * (163 / 50 : ℚ) ^ 1024 * 100000000 ≤ (2 : ℚ) ^ 2944
    calc (2 : ℚ) ^ 77 * (163 / 50 : ℚ) ^ 1024 * 100000000
        ≤ (2 : ℚ) ^ 77 * (2 : ℚ) ^ 1760 * (2 : ℚ) ^ 27 :=
          mul_le_mul (mul_le_mul_of_nonneg_left pow_163_50_N (by positivity)) (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1864 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 2944 := q_pow2_le (by decide)
  hP_unred := by
    change (2 : ℚ) ^ 77 * 900000 * (98 / 25 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * ((2 ^ 624 : Nat) : ℚ)) ≤ (2 : ℚ) ^ 2944
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (2 : ℚ) ^ 77 * 900000 * (98 / 25 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * (2 : ℚ) ^ 624)
        ≤ (2 : ℚ) ^ 77 * (2 : ℚ) ^ 20 * (2 : ℚ) ^ 2024 * ((2 : ℚ) ^ 39 * (2 : ℚ) ^ 624) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) pow_98_25_N (by positivity) (by positivity))
            (by positivity)
      _ = (2 : ℚ) ^ 2784 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 2944 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_9501_14
  hS1_fit_B := by
    have he : 64 * FP_L_B - 1 = 639 := by decide
    change ((2 ^ 624 : Nat) : Int) < (2 : Int) ^ (64 * FP_L_B - 1)
    rw [he, Nat.cast_pow, Nat.cast_ofNat]
    exact int_pow2_lt (by decide)
  hGram_fit_sum := by
    have hnat : 1024 * (2 ^ 624) ^ 2 < 2 ^ 1343 := by
      rw [show (1024 : Nat) = 2 ^ 10 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 1024 := rfl
    have he : 64 * (2 * FP_L_B + 1) - 1 = 1343 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hGram_fit_shift := by
    have hnat : 1024 * (2 ^ 624) ^ 2 < 2 ^ 3071 := by
      rw [show (1024 : Nat) = 2 ^ 10 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 1024 := rfl
    have he : 64 * (FP_L_W - FP_P_WORDS) - 1 = 3071 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hChol_R_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 624 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2944 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 624) ^ 2 * (2 : ℚ) ^ 2944
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 1248 * (2 : ℚ) ^ 2944 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4205 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (453 / 250 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * ((2 ^ 624 : Nat) : ℚ)) < (2 : ℚ) ^ 2175
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (453 / 250 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * (2 : ℚ) ^ 624)
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 880 * (2 : ℚ) ^ 663 := by
          rw [← pow_add]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_453_250_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1545 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2175 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (453 / 250 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * ((2 ^ 624 : Nat) : ℚ)) * ((2 ^ 624 : Nat) : ℚ) < (2 : ℚ) ^ 2175
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 7 * (453 / 250 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * (2 : ℚ) ^ 624) * (2 : ℚ) ^ 624
        ≤ 7 * (2 : ℚ) ^ 880 * ((2 : ℚ) ^ 39 * (2 : ℚ) ^ 624) * (2 : ℚ) ^ 624 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left pow_453_250_N (by norm_num)) (by positivity)) (by positivity)
      _ = 7 * (2 : ℚ) ^ 2167 := by rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3 * (2 : ℚ) ^ 2167 := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 2170 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 2175 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (453 / 250 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * ((2 ^ 624 : Nat) : ℚ)) * (2 : ℚ) ^ 2944 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (453 / 250 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * (2 : ℚ) ^ 624) * (2 : ℚ) ^ 2944
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 880 * (2 : ℚ) ^ 663 * (2 : ℚ) ^ 2944 := by
          rw [← pow_add]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (by norm_num) pow_453_250_N (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4489 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (453 / 250 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * ((2 ^ 624 : Nat) : ℚ)) * (2 : ℚ) ^ 2944 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (453 / 250 : ℚ) ^ 1024 * ((2 : ℚ) ^ 39 * (2 : ℚ) ^ 624) * (2 : ℚ) ^ 2944
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 880 * (2 : ℚ) ^ 663 * (2 : ℚ) ^ 2944 := by
          rw [← pow_add]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (by norm_num) pow_453_250_N (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4490 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 2944 < (2 : ℚ) ^ 3071
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 624 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2944 * (2000 : ℚ) < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 624) ^ 2 * (2 : ℚ) ^ 2944 * (2000 : ℚ)
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 1248 * (2 : ℚ) ^ 2944 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 4216 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)

-- =====================================================================
-- 2. Shared `c = 17/2` Sharp Reverse Minkowski (`ExactD2`) Pure-LLL `RMChernoffProfile`
--    (`alpha = 287/200`, `u = 0..22`, `usePair u = (1 ≤ u ≤ 5)`)
-- =====================================================================

def nodeCapLLL21 : Nat := 32570000000000000
def nodeCapLLL22 : Nat := 878100000000000000
def nodeCapLLL23 : Nat := 28370000000000000000

private theorem sqrt_pi_div_c_287_200_le {c q : Rat} (hc : 0 < c) (hq : 0 ≤ q) (u : Nat)
    (hsq : (3141593 / 1000000 : Rat) * (287 : Rat) ^ u ≤ q ^ 2 * c * (200 : Rat) ^ u) :
    Real.sqrt (Real.pi / (c : ℝ) * (((287 : ℝ) / 200) ^ u)) ≤ (q : ℝ) := by
  have hpi : Real.pi ≤ ((3141593 / 1000000 : Rat) : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hsqR : ((3141593 / 1000000 : Rat) : ℝ) * (287 : ℝ) ^ u ≤
      (q : ℝ) ^ 2 * (c : ℝ) * (200 : ℝ) ^ u := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr hsq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using hc'
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h200 : (0 : ℝ) < (200 : ℝ) ^ u := by positivity
  have hdiv : Real.pi / (c : ℝ) * (((287 : ℝ) / 200) ^ u) ≤ (q : ℝ) ^ 2 := by
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (mul_pos hcR h200)]
    have h1 : Real.pi * (287 : ℝ) ^ u ≤ ((3141593 / 1000000 : Rat) : ℝ) * (287 : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right hpi (by positivity)
    linarith
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hqR)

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

private theorem taylor5_nat_bridge_100k {p D Tnum : Nat} (hD : 0 < D)
    (hT : Tnum * 120 * (4 * D) ^ 5 ≤
      100000 * (120 * (4 * D) ^ 5 + 120 * p * (4 * D) ^ 4 + 60 * p ^ 2 * (4 * D) ^ 3 +
        20 * p ^ 3 * (4 * D) ^ 2 + 5 * p ^ 4 * (4 * D) + p ^ 5)) :
    ((Tnum : ℝ) / 100000) ^ 4 ≤ Real.exp ((p : ℝ) / (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hTR : (Tnum : ℝ) / 100000 ≤
      1 + ((p : ℝ) / (D : ℝ) / 4) + ((p : ℝ) / (D : ℝ) / 4) ^ 2 / 2 +
        ((p : ℝ) / (D : ℝ) / 4) ^ 3 / 6 + ((p : ℝ) / (D : ℝ) / 4) ^ 4 / 24 +
        ((p : ℝ) / (D : ℝ) / 4) ^ 5 / 120 := by
    have hR : (Tnum : ℝ) * 120 * (4 * (D : ℝ)) ^ 5 ≤
        100000 * (120 * (4 * (D : ℝ)) ^ 5 + 120 * (p : ℝ) * (4 * (D : ℝ)) ^ 4 +
          60 * (p : ℝ) ^ 2 * (4 * (D : ℝ)) ^ 3 + 20 * (p : ℝ) ^ 3 * (4 * (D : ℝ)) ^ 2 +
          5 * (p : ℝ) ^ 4 * (4 * (D : ℝ)) + (p : ℝ) ^ 5) := by exact_mod_cast hT
    have hden : (0 : ℝ) < 100000 * (120 * (4 * (D : ℝ)) ^ 5) := by positivity
    have hdiv := div_le_div_of_nonneg_right hR hden.le
    have hL : (Tnum : ℝ) * 120 * (4 * (D : ℝ)) ^ 5 / (100000 * (120 * (4 * (D : ℝ)) ^ 5)) = (Tnum : ℝ) / 100000 := by
      field_simp [hDR.ne']
    have hR2 : 100000 * (120 * (4 * (D : ℝ)) ^ 5 + 120 * (p : ℝ) * (4 * (D : ℝ)) ^ 4 +
          60 * (p : ℝ) ^ 2 * (4 * (D : ℝ)) ^ 3 + 20 * (p : ℝ) ^ 3 * (4 * (D : ℝ)) ^ 2 +
          5 * (p : ℝ) ^ 4 * (4 * (D : ℝ)) + (p : ℝ) ^ 5) / (100000 * (120 * (4 * (D : ℝ)) ^ 5)) =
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

private def rmZRows : List ThetaRow13 := [
  ⟨true ,  0,  850000,  819280,        0,   100045⟩,
  ⟨true ,  1,  592334,  437818,        0,   100545⟩,
  ⟨false,  2,    2391,  181795,    87241,   103228⟩,
  ⟨true ,  3,  287649,  205241,        0,   111274⟩,
  ⟨true ,  4,  200452,  165056,        0,   127013⟩,
  ⟨false,  5,    7065,  579316,   149967,   150234⟩,
  ⟨false,  6,   10138, 1205066,   179648,   179666⟩,
  ⟨false,  7,   14549, 3186950,   215203,   215204⟩,
  ⟨false,  8,   16000, 4286666,   257795,   257796⟩,
  ⟨false,  9,   16000, 4286666,   308816,   308817⟩,
  ⟨false, 10,   16000, 4286666,   369935,   369936⟩,
  ⟨false, 11,   16000, 4286666,   443151,   443152⟩,
  ⟨false, 12,   16000, 4286666,   530857,   530858⟩,
  ⟨false, 13,   16000, 4286666,   635921,   635922⟩,
  ⟨false, 14,   16000, 4286666,   761779,   761780⟩,
  ⟨false, 15,   16000, 4286666,   912546,   912547⟩,
  ⟨false, 16,   16000, 4286666,  1093153,  1093154⟩,
  ⟨false, 17,   16000, 4286666,  1309504,  1309505⟩,
  ⟨false, 18,   16000, 4286666,  1568674,  1568675⟩,
  ⟨false, 19,   16000, 4286666,  1879138,  1879140⟩,
  ⟨false, 20,   16000, 4286666,  2251047,  2251049⟩,
  ⟨false, 21,   16000, 4286666,  2696563,  2696565⟩,
  ⟨false, 22,   16000, 4286666,  3230253,  3230255⟩
]

private def rmPRows : List ThetaRow13 := [
  ⟨true ,  0,  709563,  583658,        0,   100173⟩,
  ⟨true ,  1,  494468,  343641,        0,   101435⟩,
  ⟨true ,  2,  344577,  236592,        0,   106384⟩,
  ⟨true ,  3,  240123,  182260,        0,   118138⟩,
  ⟨true ,  4,  167333,  151941,        0,   137776⟩,
  ⟨false,  5,    8463,  812065,   164139,   164215⟩,
  ⟨false,  6,   12145, 1900220,   196624,   196628⟩,
  ⟨false,  7,   16000, 4286666,   235539,   235540⟩,
  ⟨false,  8,   16000, 4286666,   282155,   282156⟩,
  ⟨false,  9,   16000, 4286666,   337998,   337999⟩,
  ⟨false, 10,   16000, 4286666,   404892,   404893⟩,
  ⟨false, 11,   16000, 4286666,   485026,   485027⟩,
  ⟨false, 12,   16000, 4286666,   581020,   581021⟩,
  ⟨false, 13,   16000, 4286666,   696013,   696014⟩,
  ⟨false, 14,   16000, 4286666,   833764,   833765⟩,
  ⟨false, 15,   16000, 4286666,   998778,   998779⟩,
  ⟨false, 16,   16000, 4286666,  1196451,  1196452⟩,
  ⟨false, 17,   16000, 4286666,  1433246,  1433247⟩,
  ⟨false, 18,   16000, 4286666,  1716907,  1716909⟩,
  ⟨false, 19,   16000, 4286666,  2056708,  2056710⟩,
  ⟨false, 20,   16000, 4286666,  2463761,  2463763⟩,
  ⟨false, 21,   16000, 4286666,  2951376,  2951378⟩,
  ⟨false, 22,   16000, 4286666,  3535497,  3535500⟩
]

private def rmZRNum (u : Nat) : Nat := (rmZRows.getD u ⟨true, 0, 1, 200000, 0, 100001⟩).rNum
private def rmPRNum (u : Nat) : Nat := (rmPRows.getD u ⟨true, 0, 1, 200000, 0, 100001⟩).rNum
private def rmFZ (u : Nat) : Rat := (rmZRNum u : Rat) / 100000
private def rmFP (u : Nat) : Rat := (rmFZ u - 1) / 2
private def rmGP (u : Nat) : Rat := (rmPRNum u : Rat) / 100000
private def rmFPair (u : Nat) : Rat := (rmGP u) ^ 2
private def rmUsePair (u : Nat) : Bool := decide (1 ≤ u ∧ u ≤ 5)

private def checkTaylorNat100k (p D Tnum : Nat) : Bool :=
  decide (100000 < Tnum) &&
  decide (Tnum * 120 * (4 * D) ^ 5 ≤
    100000 * (120 * (4 * D) ^ 5 + 120 * p * (4 * D) ^ 4 + 60 * p ^ 2 * (4 * D) ^ 3 +
      20 * p ^ 3 * (4 * D) ^ 2 + 5 * p ^ 4 * (4 * D) + p ^ 5))

private def checkRowCNat (rows : List ThetaRow13) (cNum cDen u : Nat) : Bool :=
  let row := rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
  if row.u != u then false
  else if row.isLarge then
    decide (100000 ≤ row.rNum) &&
    decide (row.pNum * cDen * 287 ^ u ≤ cNum * 100000 * 200 ^ u) &&
    checkTaylorNat100k row.pNum 100000 row.tNum &&
    decide (2 * 100000 ^ 5 * row.tNum ^ 8 ≤ (row.rNum - 100000) * (row.tNum ^ 12 - 100000 ^ 12))
  else
    decide (100000 ≤ row.rNum) &&
    decide (3141593 * 100000 ^ 2 * cDen * 287 ^ u ≤ row.qNum ^ 2 * cNum * 1000000 * 200 ^ u) &&
    decide (row.pNum * cNum * 10000 * 200 ^ u ≤ 98696 * 1000 * cDen * 287 ^ u) &&
    checkTaylorNat100k row.pNum 1000 row.tNum &&
    decide (row.qNum * (row.tNum ^ 12 - 100000 ^ 12 + 2 * row.tNum ^ 8 * 100000 ^ 4) ≤
      row.rNum * (row.tNum ^ 12 - 100000 ^ 12))

private theorem rmZ_rows_ok : (List.range 23).all (checkRowCNat rmZRows 17 2) = true := by decide
private theorem rmP_rows_ok : (List.range 23).all (checkRowCNat rmPRows 709563 100000) = true := by decide

private theorem row_rNum_ge_of_ok {rows : List ThetaRow13} {cNum cDen : Nat}
    (hlen23 : rows.length = 23)
    (hok : (List.range 23).all (checkRowCNat rows cNum cDen) = true) :
    ∀ u, 100000 ≤ (rows.getD u ⟨true, 0, 1, 200000, 0, 100001⟩).rNum := by
  intro u
  by_cases hu : u < 23
  · have hchk := List.all_eq_true.mp hok u (List.mem_range.mpr hu)
    unfold checkRowCNat at hchk
    set row := rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
    have hlen : u < rows.length := by omega
    have hreq : (rows.getD u ⟨true, 0, 1, 200000, 0, 100001⟩).rNum = row.rNum := by
      dsimp only [row]; rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
    rw [hreq]
    by_cases hne : row.u != u
    · simp [hne] at hchk
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hlg : row.isLarge <;> simp only [hlg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      · exact hchk.1.1.1.1
      · exact hchk.1.1.1
  · have hlen : rows.length ≤ u := by omega
    rw [List.getD_eq_default _ _ hlen]; decide

private theorem rmZ_rNum_ge : ∀ u, 100000 ≤ rmZRNum u :=
  row_rNum_ge_of_ok (by decide) rmZ_rows_ok

private theorem rmP_rNum_ge : ∀ u, 100000 ≤ rmPRNum u :=
  row_rNum_ge_of_ok (by decide) rmP_rows_ok

private theorem rmFZ_ge1 (u : Nat) : (1 : Rat) ≤ rmFZ u := by
  unfold rmFZ; have h : (100000 : Rat) ≤ (rmZRNum u : Rat) := by exact_mod_cast rmZ_rNum_ge u
  linarith

private theorem rmGP_ge1 (u : Nat) : (1 : Rat) ≤ rmGP u := by
  unfold rmGP; have h : (100000 : Rat) ≤ (rmPRNum u : Rat) := by exact_mod_cast rmP_rNum_ge u
  linarith

private theorem theta3_le_of_checkRowC {rows : List ThetaRow13} {cNum cDen : Nat}
    (hcNum : 0 < cNum) (hcDen : 0 < cDen) (hlen23 : rows.length = 23)
    (hok : (List.range 23).all (checkRowCNat rows cNum cDen) = true)
    {u : Nat} (hu : u < 23) :
    theta3 (((cNum : ℝ) / (cDen : ℝ)) * (((200 : ℝ) / 287) ^ u)) ≤
      (((rows.getD u ⟨true, 0, 1, 200000, 0, 100001⟩).rNum : ℝ) / 100000) := by
  have hchk := List.all_eq_true.mp hok u (List.mem_range.mpr hu)
  unfold checkRowCNat checkTaylorNat100k at hchk
  set row := rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
  have hlen : u < rows.length := by omega
  have hreq : (rows.getD u ⟨true, 0, 1, 200000, 0, 100001⟩).rNum = row.rNum := by
    dsimp only [row]; rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
  rw [hreq]
  have hcNumR : (0 : ℝ) < (cNum : ℝ) := Nat.cast_pos.mpr hcNum
  have hcDenR : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
  have ha : 0 < ((cNum : ℝ) / (cDen : ℝ)) * (((200 : ℝ) / 287) ^ u) := by positivity
  by_cases hne : row.u != u
  · simp [hne] at hchk
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hlg : row.isLarge
    · simp only [hlg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨_, hsqN⟩, hyN⟩, ⟨hTgt, hTtay⟩⟩, hdualN⟩ := hchk
      have hcQ : (0 : Rat) < (cNum : Rat) / (cDen : Rat) := div_pos (Nat.cast_pos.mpr hcNum) (Nat.cast_pos.mpr hcDen)
      have hsqQ : (3141593 / 1000000 : Rat) * (287 : Rat) ^ u ≤
          ((row.qNum : Rat) / 100000) ^ 2 * ((cNum : Rat) / (cDen : Rat)) * (200 : Rat) ^ u := by
        have hR : (3141593 : Rat) * 100000 ^ 2 * (cDen : Rat) * (287 : Rat) ^ u ≤
            (row.qNum : Rat) ^ 2 * (cNum : Rat) * 1000000 * (200 : Rat) ^ u := by exact_mod_cast hsqN
        have hden : (0 : Rat) < 100000 ^ 2 * 1000000 * (cDen : Rat) := by positivity
        rw [div_pow]
        have hdiv := div_le_div_of_nonneg_right hR hden.le
        have hL : (3141593 : Rat) * 100000 ^ 2 * (cDen : Rat) * (287 : Rat) ^ u / (100000 ^ 2 * 1000000 * (cDen : Rat)) =
            (3141593 / 1000000 : Rat) * (287 : Rat) ^ u := by field_simp [(Nat.cast_pos.mpr hcDen).ne']
        have hR2 : (row.qNum : Rat) ^ 2 * (cNum : Rat) * 1000000 * (200 : Rat) ^ u / (100000 ^ 2 * 1000000 * (cDen : Rat)) =
            (row.qNum : Rat) ^ 2 / 100000 ^ 2 * ((cNum : Rat) / (cDen : Rat)) * (200 : Rat) ^ u := by
          field_simp [(Nat.cast_pos.mpr hcDen).ne']
        rwa [hL, hR2] at hdiv
      have hpi_eq : Real.pi / (((cNum : ℝ) / (cDen : ℝ)) * (((200 : ℝ) / 287) ^ u)) =
          Real.pi / (((cNum : Rat) / (cDen : Rat) : Rat) : ℝ) * (((287 : ℝ) / 200) ^ u) := by
        push_cast; rw [div_pow, div_pow]; field_simp [hcNumR.ne', hcDenR.ne']
      have hsqrt_le : Real.sqrt (Real.pi / (((cNum : ℝ) / (cDen : ℝ)) * (((200 : ℝ) / 287) ^ u))) ≤ (row.qNum : ℝ) / 100000 := by
        rw [hpi_eq]
        have h := sqrt_pi_div_c_287_200_le (c := (cNum : Rat) / (cDen : Rat)) (q := (row.qNum : Rat) / 100000) hcQ (by positivity) u hsqQ
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
      have hpi_sq_gt : (98696 / 10000 : ℝ) ≤ Real.pi ^ 2 := by
        have hlo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; linarith
        calc (98696 / 10000 : ℝ) ≤ (3141592 / 1000000 : ℝ) ^ 2 := by norm_num
          _ ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hlo.le 2
      have hy_le : (row.pNum : ℝ) / 1000 ≤ Real.pi ^ 2 / (((cNum : ℝ) / (cDen : ℝ)) * (((200 : ℝ) / 287) ^ u)) := by
        have hR : (row.pNum : ℝ) * (cNum : ℝ) * 10000 * (200 : ℝ) ^ u ≤ 98696 * 1000 * (cDen : ℝ) * (287 : ℝ) ^ u := by exact_mod_cast hyN
        rw [le_div_iff₀ ha, div_pow]
        have h1 : (row.pNum : ℝ) / 1000 * ((cNum : ℝ) / (cDen : ℝ) * ((200 : ℝ) ^ u / (287 : ℝ) ^ u)) ≤ 98696 / 10000 := by
          have hden : (0 : ℝ) < 1000 * 10000 * (cDen : ℝ) * (287 : ℝ) ^ u := by positivity
          have hdiv := div_le_div_of_nonneg_right hR hden.le
          have hL : (row.pNum : ℝ) * (cNum : ℝ) * 10000 * (200 : ℝ) ^ u / (1000 * 10000 * (cDen : ℝ) * (287 : ℝ) ^ u) =
              (row.pNum : ℝ) / 1000 * ((cNum : ℝ) / (cDen : ℝ) * ((200 : ℝ) ^ u / (287 : ℝ) ^ u)) := by
            field_simp [hcDenR.ne']
          have hR2 : 98696 * 1000 * (cDen : ℝ) * (287 : ℝ) ^ u / (1000 * 10000 * (cDen : ℝ) * (287 : ℝ) ^ u) =
              98696 / 10000 := by field_simp [hcDenR.ne']
          rwa [hL, hR2] at hdiv
        exact h1.trans hpi_sq_gt
      set E : ℝ := ((row.tNum : ℝ) / 100000) ^ 4
      have hTgtR : (1 : ℝ) < (row.tNum : ℝ) / 100000 := by
        have : (100000 : ℝ) < (row.tNum : ℝ) := by exact_mod_cast hTgt
        linarith
      have hE_gt1 : 1 < E := one_lt_pow₀ hTgtR (by decide)
      have hexp : E ≤ Real.exp (Real.pi ^ 2 / (((cNum : ℝ) / (cDen : ℝ)) * (((200 : ℝ) / 287) ^ u))) :=
        (taylor5_nat_bridge_100k (by decide : 0 < 1000) hTtay).trans (Real.exp_le_exp.mpr hy_le)
      have hE_sub : (0 : ℝ) < (row.tNum : ℝ) ^ 12 - 100000 ^ 12 := by
        have : (100000 : ℝ) ^ 12 < (row.tNum : ℝ) ^ 12 := pow_lt_pow_left₀ (by exact_mod_cast hTgt) (by norm_num) (by decide)
        linarith
      have hdualR : ((row.qNum : ℝ) / 100000) * (1 + 2 * E ^ 2 / (E ^ 3 - 1)) ≤ (row.rNum : ℝ) / 100000 := by
        have h1 : 100000 ^ 12 ≤ row.tNum ^ 12 := Nat.pow_le_pow_left (by omega) 12
        have hR : (row.qNum : ℝ) * ((row.tNum : ℝ) ^ 12 - 100000 ^ 12 + 2 * (row.tNum : ℝ) ^ 8 * 100000 ^ 4) ≤
            (row.rNum : ℝ) * ((row.tNum : ℝ) ^ 12 - 100000 ^ 12) := by
          have hcast : ((row.qNum * (row.tNum ^ 12 - 100000 ^ 12 + 2 * row.tNum ^ 8 * 100000 ^ 4) : Nat) : ℝ) ≤
              ((row.rNum * (row.tNum ^ 12 - 100000 ^ 12) : Nat) : ℝ) := by exact_mod_cast hdualN
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
              Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow] at hcast
          simpa using hcast
        have hE_eq : 1 + 2 * E ^ 2 / (E ^ 3 - 1) =
            ((row.tNum : ℝ) ^ 12 - 100000 ^ 12 + 2 * (row.tNum : ℝ) ^ 8 * 100000 ^ 4) /
            ((row.tNum : ℝ) ^ 12 - 100000 ^ 12) := by
          dsimp only [E]
          have hE3' : (((row.tNum : ℝ) / 100000) ^ 4) ^ 3 - 1 ≠ 0 := by
            have : (1 : ℝ) < (((row.tNum : ℝ) / 100000) ^ 4) ^ 3 := one_lt_pow₀ hE_gt1 (by decide)
            linarith
          field_simp [hE_sub.ne', hE3']
        rw [hE_eq, mul_div_assoc', div_le_iff₀ hE_sub]
        linarith only [hR]
      exact (theta3_le_dual_of_exp_lower ha hsqrt_le hE_gt1 hexp).trans hdualR
    · simp only [hlg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hr100k, hloN⟩, ⟨hTgt, hTtay⟩⟩, hgeoN⟩ := hchk
      have hloR : (row.pNum : ℝ) / 100000 ≤ ((cNum : ℝ) / (cDen : ℝ)) * (((200 : ℝ) / 287) ^ u) := by
        have hR : (row.pNum : ℝ) * (cDen : ℝ) * (287 : ℝ) ^ u ≤ (cNum : ℝ) * 100000 * (200 : ℝ) ^ u := by exact_mod_cast hloN
        have hden : (0 : ℝ) < 100000 * (cDen : ℝ) * (287 : ℝ) ^ u := by positivity
        have hdiv := div_le_div_of_nonneg_right hR hden.le
        rw [div_pow]
        have hL : (row.pNum : ℝ) * (cDen : ℝ) * (287 : ℝ) ^ u / (100000 * (cDen : ℝ) * (287 : ℝ) ^ u) =
            (row.pNum : ℝ) / 100000 := by field_simp [hcDenR.ne']
        have hR2 : (cNum : ℝ) * 100000 * (200 : ℝ) ^ u / (100000 * (cDen : ℝ) * (287 : ℝ) ^ u) =
            (cNum : ℝ) / (cDen : ℝ) * ((200 : ℝ) ^ u / (287 : ℝ) ^ u) := by field_simp [hcDenR.ne']
        rwa [hL, hR2] at hdiv
      set E : ℝ := ((row.tNum : ℝ) / 100000) ^ 4
      have hTgtR : (1 : ℝ) < (row.tNum : ℝ) / 100000 := by
        have : (100000 : ℝ) < (row.tNum : ℝ) := by exact_mod_cast hTgt
        linarith
      have hE_gt1 : 1 < E := one_lt_pow₀ hTgtR (by decide)
      have hexp : E ≤ Real.exp (((cNum : ℝ) / (cDen : ℝ)) * (((200 : ℝ) / 287) ^ u)) :=
        (taylor5_nat_bridge_100k (by decide : 0 < 100000) hTtay).trans (Real.exp_le_exp.mpr hloR)
      have hE_sub : (0 : ℝ) < (row.tNum : ℝ) ^ 12 - 100000 ^ 12 := by
        have : (100000 : ℝ) ^ 12 < (row.tNum : ℝ) ^ 12 := pow_lt_pow_left₀ (by exact_mod_cast hTgt) (by norm_num) (by decide)
        linarith
      have hgeoR : 2 * E ^ 2 / (E ^ 3 - 1) ≤ (row.rNum : ℝ) / 100000 - 1 := by
        have h1 : 100000 ^ 12 ≤ row.tNum ^ 12 := Nat.pow_le_pow_left (by omega) 12
        have hR : 2 * (100000 : ℝ) ^ 5 * (row.tNum : ℝ) ^ 8 ≤ ((row.rNum : ℝ) - 100000) * ((row.tNum : ℝ) ^ 12 - 100000 ^ 12) := by
          have hcast : ((2 * 100000 ^ 5 * row.tNum ^ 8 : Nat) : ℝ) ≤
              (((row.rNum - 100000) * (row.tNum ^ 12 - 100000 ^ 12) : Nat) : ℝ) := by exact_mod_cast hgeoN
          simp only [Nat.cast_mul, Nat.cast_sub hr100k, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat] at hcast
          exact hcast
        have hE_eq : 2 * E ^ 2 / (E ^ 3 - 1) = (2 * (100000 : ℝ) ^ 4 * (row.tNum : ℝ) ^ 8) / ((row.tNum : ℝ) ^ 12 - 100000 ^ 12) := by
          dsimp only [E]
          have hE3' : (((row.tNum : ℝ) / 100000) ^ 4) ^ 3 - 1 ≠ 0 := by
            have : (1 : ℝ) < (((row.tNum : ℝ) / 100000) ^ 4) ^ 3 := one_lt_pow₀ hE_gt1 (by decide)
            linarith
          field_simp [hE_sub.ne', hE3']
        rw [hE_eq, div_le_iff₀ hE_sub]
        linarith only [hR]
      linarith [theta3_le_of_exp_lower ha hE_gt1 hexp]

private theorem rmZ_theta3_le {u : Nat} (hu : u < 23) :
    theta3 (((17 : ℝ) / 2) * (((200 : ℝ) / 287) ^ u)) ≤ (rmFZ u : ℝ) := by
  have h := theta3_le_of_checkRowC (rows := rmZRows) (cNum := 17) (cDen := 2) (by decide) (by decide) (by decide) rmZ_rows_ok hu
  have hfz : (rmFZ u : ℝ) = ((rmZRows.getD u ⟨true, 0, 1, 200000, 0, 100001⟩).rNum : ℝ) / 100000 := by
    unfold rmFZ rmZRNum; push_cast; rfl
  rw [hfz]; simpa using h

private theorem rmP_theta3_le {u : Nat} (hu : u < 23) :
    theta3 (((709563 : ℝ) / 100000) * (((200 : ℝ) / 287) ^ u)) ≤ (rmGP u : ℝ) := by
  have h := theta3_le_of_checkRowC (rows := rmPRows) (cNum := 709563) (cDen := 100000) (by decide) (by decide) (by decide) rmP_rows_ok hu
  have hgp : (rmGP u : ℝ) = ((rmPRows.getD u ⟨true, 0, 1, 200000, 0, 100001⟩).rNum : ℝ) / 100000 := by
    unfold rmGP rmPRNum; push_cast; rfl
  rw [hgp]; simpa using h

private def rmChernoffHQ (fZ fPair : Nat → Rat) (usePair : Nat → Bool) : Nat → Rat
  | 0 => 1
  | 1 => 1
  | 2 => 1 + fZ 1
  | u + 3 =>
      if usePair (u + 1) then
        1 + fZ (u + 2) + fPair (u + 1) * rmChernoffHQ fZ fPair usePair (u + 1)
      else
        1 + fZ (u + 2) * rmChernoffHQ fZ fPair usePair (u + 2)

private def rmChernoffSQ (fZ fP fPair : Nat → Rat) (usePair : Nat → Bool) : Nat → Rat
  | 0 => 1
  | u + 1 => 1 + rmChernoffSQ fZ fP fPair usePair u + fP (u + 1) * rmChernoffHQ fZ fPair usePair (u + 1)

private theorem rmChernoffHR_of_rat (fZ fPair : Nat → Rat) (usePair : Nat → Bool) :
    ∀ u, rmChernoffHR (fun k => (fZ k : ℝ)) (fun k => (fPair k : ℝ)) usePair u =
      (rmChernoffHQ fZ fPair usePair u : ℝ)
  | 0 => by simp [rmChernoffHR, rmChernoffHQ]
  | 1 => by simp [rmChernoffHR, rmChernoffHQ]
  | 2 => by simp [rmChernoffHR, rmChernoffHQ]
  | u + 3 => by
      simp only [rmChernoffHR, rmChernoffHQ]
      cases usePair (u + 1) <;> simp [rmChernoffHR_of_rat fZ fPair usePair]

private theorem rmChernoffSR_of_rat (fZ fP fPair : Nat → Rat) (usePair : Nat → Bool) :
    ∀ u, rmChernoffSR (fun k => (fZ k : ℝ)) (fun k => (fP k : ℝ)) (fun k => (fPair k : ℝ)) usePair u =
      (rmChernoffSQ fZ fP fPair usePair u : ℝ)
  | 0 => by simp [rmChernoffSR, rmChernoffSQ]
  | u + 1 => by
      simp only [rmChernoffSR, rmChernoffSQ]
      rw [rmChernoffSR_of_rat fZ fP fPair usePair u, rmChernoffHR_of_rat fZ fPair usePair (u + 1)]
      push_cast; rfl

private theorem rmChernoffHQ_nn (fZ fPair : Nat → Rat) (usePair : Nat → Bool)
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fPair u) :
    ∀ u, 0 ≤ rmChernoffHQ fZ fPair usePair u
  | 0 => by simp [rmChernoffHQ]
  | 1 => by simp [rmChernoffHQ]
  | 2 => by simp only [rmChernoffHQ]; linarith [hfZ 1]
  | u + 3 => by
      simp only [rmChernoffHQ]
      cases usePair (u + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := mul_nonneg (hfZ (u + 2)) (rmChernoffHQ_nn fZ fPair usePair hfZ hfP (u + 2))
        linarith
      · simp only [↓reduceIte]
        have := mul_nonneg (hfP (u + 1)) (rmChernoffHQ_nn fZ fPair usePair hfZ hfP (u + 1))
        linarith [hfZ (u + 2)]

private theorem rmChernoffSQ_mono (fZ fP fPair : Nat → Rat) (usePair : Nat → Bool)
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) (hfPair : ∀ u, 0 ≤ fPair u)
    {a b : Nat} (hab : a ≤ b) :
    rmChernoffSQ fZ fP fPair usePair a ≤ rmChernoffSQ fZ fP fPair usePair b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
      simp only [rmChernoffSQ]
      have := mul_nonneg (hfP (m + 1)) (rmChernoffHQ_nn fZ fPair usePair hfZ hfPair (m + 1))
      linarith

private def rmHNat : Nat → Nat
  | 0 => 100000
  | 1 => 100000
  | 2 => 100000 + rmZRNum 1
  | u + 3 =>
      if rmUsePair (u + 1) then
        let fpSq := (rmPRNum (u + 1) * rmPRNum (u + 1) + 99999) / 100000
        100000 + rmZRNum (u + 2) + (fpSq * rmHNat (u + 1) + 99999) / 100000
      else
        100000 + (rmZRNum (u + 2) * rmHNat (u + 2) + 99999) / 100000

private def rmSNat : Nat → Nat
  | 0 => 100000
  | u + 1 => 100000 + rmSNat u + ((rmZRNum (u + 1) - 100000) * rmHNat (u + 1) + 199999) / 200000

private theorem rmChernoffHQ_le_rmHNat : ∀ u, rmChernoffHQ rmFZ rmFPair rmUsePair u ≤ (rmHNat u : Rat) / 100000
  | 0 => by simp [rmChernoffHQ, rmHNat]
  | 1 => by simp [rmChernoffHQ, rmHNat]
  | 2 => by simp only [rmChernoffHQ, rmHNat, rmFZ]; push_cast; ring_nf; exact le_rfl
  | u + 3 => by
      simp only [rmChernoffHQ, rmHNat]
      cases hup : rmUsePair (u + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ih := rmChernoffHQ_le_rmHNat (u + 2)
        have hfz : rmFZ (u + 2) = (rmZRNum (u + 2) : Rat) / 100000 := rfl
        have hmul : rmFZ (u + 2) * rmChernoffHQ rmFZ rmFPair rmUsePair (u + 2) ≤
            ((rmZRNum (u + 2) * rmHNat (u + 2) : Nat) : Rat) / 10000000000 := by
          rw [hfz, Nat.cast_mul]
          have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : Rat) ≤ (rmZRNum (u + 2) : Rat) / 100000)
          linarith only [this]
        have hceil : (rmZRNum (u + 2) * rmHNat (u + 2) : Nat) ≤
            ((rmZRNum (u + 2) * rmHNat (u + 2) + 99999) / 100000) * 100000 := by omega
        have hceilQ : ((rmZRNum (u + 2) * rmHNat (u + 2) : Nat) : Rat) / 10000000000 ≤
            (((rmZRNum (u + 2) * rmHNat (u + 2) + 99999) / 100000 : Nat) : Rat) / 100000 := by
          have h' : ((rmZRNum (u + 2) * rmHNat (u + 2) : Nat) : Rat) ≤
              (((rmZRNum (u + 2) * rmHNat (u + 2) + 99999) / 100000 : Nat) : Rat) * 100000 := by exact_mod_cast hceil
          linarith only [h']
        push_cast; linarith only [hmul, hceilQ]
      · simp only [↓reduceIte]
        have ih := rmChernoffHQ_le_rmHNat (u + 1)
        set fpSq : Nat := (rmPRNum (u + 1) * rmPRNum (u + 1) + 99999) / 100000
        have hfp_le : rmFPair (u + 1) ≤ (fpSq : Rat) / 100000 := by
          unfold rmFPair rmGP
          have hceil : rmPRNum (u + 1) * rmPRNum (u + 1) ≤ fpSq * 100000 := by dsimp [fpSq]; omega
          have hceilQ : ((rmPRNum (u + 1) * rmPRNum (u + 1) : Nat) : Rat) ≤ (fpSq : Rat) * 100000 := by exact_mod_cast hceil
          rw [div_pow, sq, ← Nat.cast_mul]; linarith only [hceilQ]
        have hH_nn : 0 ≤ rmChernoffHQ rmFZ rmFPair rmUsePair (u + 1) :=
          rmChernoffHQ_nn rmFZ rmFPair rmUsePair (fun j => le_trans zero_le_one (rmFZ_ge1 j))
            (fun j => sq_nonneg _) (u + 1)
        have hmul : rmFPair (u + 1) * rmChernoffHQ rmFZ rmFPair rmUsePair (u + 1) ≤
            ((fpSq * rmHNat (u + 1) : Nat) : Rat) / 10000000000 := by
          have h1 := mul_le_mul_of_nonneg_right hfp_le hH_nn
          have h2 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : Rat) ≤ (fpSq : Rat) / 100000)
          rw [Nat.cast_mul]; linarith only [h1, h2]
        have hceil : fpSq * rmHNat (u + 1) ≤ ((fpSq * rmHNat (u + 1) + 99999) / 100000) * 100000 := by omega
        have hceilQ : ((fpSq * rmHNat (u + 1) : Nat) : Rat) / 10000000000 ≤
            (((fpSq * rmHNat (u + 1) + 99999) / 100000 : Nat) : Rat) / 100000 := by
          have h' : ((fpSq * rmHNat (u + 1) : Nat) : Rat) ≤
              (((fpSq * rmHNat (u + 1) + 99999) / 100000 : Nat) : Rat) * 100000 := by exact_mod_cast hceil
          linarith only [h']
        have hfz : rmFZ (u + 2) = (rmZRNum (u + 2) : Rat) / 100000 := rfl
        rw [hfz]; push_cast; linarith only [hmul, hceilQ]

private theorem rmChernoffSQ_le_rmSNat : ∀ u, rmChernoffSQ rmFZ rmFP rmFPair rmUsePair u ≤ (rmSNat u : Rat) / 100000
  | 0 => by simp [rmChernoffSQ, rmSNat]
  | u + 1 => by
      simp only [rmChernoffSQ, rmSNat]
      have ihS := rmChernoffSQ_le_rmSNat u
      have ihH := rmChernoffHQ_le_rmHNat (u + 1)
      have hr := rmZ_rNum_ge (u + 1)
      have hfp : rmFP (u + 1) = ((rmZRNum (u + 1) - 100000 : Nat) : Rat) / 200000 := by
        unfold rmFP rmFZ; rw [Nat.cast_sub hr]; push_cast; ring
      have hmul : rmFP (u + 1) * rmChernoffHQ rmFZ rmFPair rmUsePair (u + 1) ≤
          (((rmZRNum (u + 1) - 100000) * rmHNat (u + 1) : Nat) : Rat) / 20000000000 := by
        rw [hfp, Nat.cast_mul]
        have := mul_le_mul_of_nonneg_left ihH (by positivity : (0 : Rat) ≤ ((rmZRNum (u + 1) - 100000 : Nat) : Rat) / 200000)
        linarith only [this]
      have hceil : ((rmZRNum (u + 1) - 100000) * rmHNat (u + 1) : Nat) ≤
          (((rmZRNum (u + 1) - 100000) * rmHNat (u + 1) + 199999) / 200000) * 200000 := by omega
      have hceilQ : (((rmZRNum (u + 1) - 100000) * rmHNat (u + 1) : Nat) : Rat) / 20000000000 ≤
          ((((rmZRNum (u + 1) - 100000) * rmHNat (u + 1) + 199999) / 200000 : Nat) : Rat) / 100000 := by
        have h' : (((rmZRNum (u + 1) - 100000) * rmHNat (u + 1) : Nat) : Rat) ≤
            ((((rmZRNum (u + 1) - 100000) * rmHNat (u + 1) + 199999) / 200000 : Nat) : Rat) * 200000 := by exact_mod_cast hceil
        linarith only [h']
      push_cast; linarith only [ihS, hmul, hceilQ]

private theorem exp_17_2_le : Real.exp ((17 : ℝ) / 2) ≤ (491477 : ℝ) / 100 := by
  have h1 : Real.exp (((17 / 2 : Rat) : ℝ)) ≤ (expUpperRat 8 4 (17 / 2) : ℝ) :=
    exp_le_expUpperRat (by norm_num) 8 4 (by decide) (by norm_num)
  have h2 : expUpperRat 8 4 (17 / 2) ≤ (491477 / 100 : Rat) := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2R : (expUpperRat 8 4 (17 / 2) : ℝ) ≤ ((491477 / 100 : Rat) : ℝ) := by exact_mod_cast h2
  simpa using h1.trans h2R

private theorem rm_S20_nat : 491477 * rmSNat 20 ≤ nodeCapLLL21 * 10000000 := by decide
private theorem rm_S21_nat : 491477 * rmSNat 21 ≤ nodeCapLLL22 * 10000000 := by decide
private theorem rm_S22_nat : 491477 * rmSNat 22 ≤ nodeCapLLL23 * 10000000 := by decide

private theorem rmChernoffS_nn (u : Nat) : (0 : ℝ) ≤ (rmChernoffSQ rmFZ rmFP rmFPair rmUsePair u : ℝ) := by
  have h : (1 : ℝ) ≤ rmChernoffSR (fun k => (rmFZ k : ℝ)) (fun k => (rmFP k : ℝ)) (fun k => (rmFPair k : ℝ)) rmUsePair u :=
    rmChernoffSR_ge_one _ _ _ _
      (fun j => by have := rmFZ_ge1 j; have h' := Rat.cast_le (K := ℝ).mpr this; simp at h'; linarith)
      (fun j => by unfold rmFP; have := rmFZ_ge1 j; have h' := Rat.cast_le (K := ℝ).mpr this; simp at h' ⊢; linarith)
      (fun j => by unfold rmFPair; push_cast; positivity) u
  rw [rmChernoffSR_of_rat] at h; linarith

private noncomputable def mkRMChernoffProfilePureLLL {bLim q : Nat} {gsRatio : Nat → ℝ}
    (hbLim : bLim ≤ 23) (hq1 : 1 ≤ q) (hqLim : q ≤ bLim)
    (nodeUB : Nat) (hnode_nat : 491477 * rmSNat (bLim - 1) ≤ nodeUB * 10000000)
    (hlll : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) :
    RMChernoffProfile q gsRatio where
  c := 17 / 2
  hc_pos := by norm_num
  fZ := fun u => (rmFZ u : ℝ)
  fP := fun u => (rmFP u : ℝ)
  fPair := fun u => (rmFPair u : ℝ)
  usePair := rmUsePair
  hfZ_nn := fun u => by exact_mod_cast le_trans zero_le_one (rmFZ_ge1 u)
  hfP_nn := fun u => by exact_mod_cast (show (0 : Rat) ≤ rmFP u by unfold rmFP; linarith [rmFZ_ge1 u])
  hfPair_nn := fun u => by unfold rmFPair; push_cast; positivity
  hfZ := fun u hu => by
    have ha : 0 < ((17 : ℝ) / 2) * (((200 : ℝ) / 287) ^ u) := by positivity
    have hle : ((17 : ℝ) / 2) * (((200 : ℝ) / 287) ^ u) ≤ ((17 : ℝ) / 2) * gsRatio u :=
      mul_le_mul_of_nonneg_left (hlll u hu) (by norm_num)
    exact (theta3_antitone ha hle).trans (rmZ_theta3_le (by omega))
  hfP := fun u hu => by
    have ha : 0 < ((17 : ℝ) / 2) * (((200 : ℝ) / 287) ^ u) := by positivity
    have hle : ((17 : ℝ) / 2) * (((200 : ℝ) / 287) ^ u) ≤ ((17 : ℝ) / 2) * gsRatio u :=
      mul_le_mul_of_nonneg_left (hlll u hu) (by norm_num)
    have h1 := (theta3_antitone ha hle).trans (rmZ_theta3_le (by omega))
    have h2 : (rmFP u : ℝ) = ((rmFZ u : ℝ) - 1) / 2 := by unfold rmFP; push_cast; rfl
    rw [h2]; linarith
  hfPair := fun r hr _ => by
    have hsLo : (41739 / 50000 : ℝ) ≤ Real.sqrt ((200 : ℝ) / 287) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have ha_pair : 0 < ((709563 : ℝ) / 100000) * (((200 : ℝ) / 287) ^ r) := by positivity
    have hpow_nn : (0 : ℝ) ≤ ((200 : ℝ) / 287) ^ r := by positivity
    have hgm_ge : ((709563 : ℝ) / 100000) * (((200 : ℝ) / 287) ^ r) ≤
        ((17 : ℝ) / 2) * Real.sqrt (gsRatio r * gsRatio (r + 1)) := by
      have h1 : (((200 : ℝ) / 287) ^ r) ^ 2 * ((200 : ℝ) / 287) ≤ gsRatio r * gsRatio (r + 1) := by
        have h0 := hlll r (by omega)
        have h1' := hlll (r + 1) hr
        rw [pow_succ] at h1'
        have hm := mul_le_mul h0 h1' (by positivity) (le_trans hpow_nn h0)
        linarith only [hm, show ((200 : ℝ) / 287) ^ r * (((200 : ℝ) / 287) ^ r * ((200 : ℝ) / 287)) =
          (((200 : ℝ) / 287) ^ r) ^ 2 * ((200 : ℝ) / 287) by ring]
      have hsqrt : ((200 : ℝ) / 287) ^ r * Real.sqrt ((200 : ℝ) / 287) ≤
          Real.sqrt (gsRatio r * gsRatio (r + 1)) := by
        have hs := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpow_nn] at hs
        exact hs
      have hstep : (41739 / 50000 : ℝ) * (((200 : ℝ) / 287) ^ r) ≤ Real.sqrt (gsRatio r * gsRatio (r + 1)) := by
        nlinarith
      have hcoeff : ((17 : ℝ) / 2) * (41739 / 50000 : ℝ) = (709563 : ℝ) / 100000 := by norm_num
      nlinarith
    have hth_gm : theta3 (((17 : ℝ) / 2) * Real.sqrt (gsRatio r * gsRatio (r + 1))) ≤ (rmGP r : ℝ) :=
      (theta3_antitone ha_pair hgm_ge).trans (rmP_theta3_le (by omega))
    have hth_gm_sq : theta3 (((17 : ℝ) / 2) * Real.sqrt (gsRatio r * gsRatio (r + 1))) ^ 2 ≤ (rmFPair r : ℝ) := by
      unfold rmFPair; push_cast
      exact pow_le_pow_left₀ (le_trans zero_le_one (theta3_ge_one (lt_of_lt_of_le ha_pair hgm_ge))) hth_gm 2
    -- Since `(709563 / 100000) ≤ (17 / 2) * (945 / 1000)^2 < (17 / 2)`, the fallback product is strictly dominated!
    have h945_ge : ((709563 : ℝ) / 100000) * (((200 : ℝ) / 287) ^ r) ≤
        ((17 : ℝ) / 2) * ((945 / 1000 : ℝ) ^ 2 * gsRatio r) := by
      have h0 := hlll r (by omega)
      nlinarith
    have h1_ge : ((709563 : ℝ) / 100000) * (((200 : ℝ) / 287) ^ r) ≤ ((17 : ℝ) / 2) * gsRatio r := by
      have h0 := hlll r (by omega)
      nlinarith
    have hth_0 : theta3 (((17 : ℝ) / 2) * gsRatio r) ≤ (rmGP r : ℝ) :=
      (theta3_antitone ha_pair h1_ge).trans (rmP_theta3_le (by omega))
    have hth_945 : theta3 (((17 : ℝ) / 2) * ((945 / 1000 : ℝ) ^ 2 * gsRatio r)) ≤ (rmGP r : ℝ) :=
      (theta3_antitone ha_pair h945_ge).trans (rmP_theta3_le (by omega))
    have hth_prod : theta3 (((17 : ℝ) / 2) * gsRatio r) *
        theta3 (((17 : ℝ) / 2) * ((945 / 1000 : ℝ) ^ 2 * gsRatio r)) ≤ (rmFPair r : ℝ) := by
      have h_eq : (rmFPair r : ℝ) = (rmGP r : ℝ) * (rmGP r : ℝ) := by
        unfold rmFPair; push_cast; ring
      rw [h_eq]
      exact mul_le_mul hth_0 hth_945
        (le_trans zero_le_one (theta3_ge_one (lt_of_lt_of_le ha_pair h945_ge)))
        (by exact_mod_cast le_trans zero_le_one (rmGP_ge1 r))
    exact max_le hth_gm_sq hth_prod
  nodeUB := nodeUB
  hnodeUB := by
    rw [rmChernoffSR_of_rat]
    have hmono : rmChernoffSQ rmFZ rmFP rmFPair rmUsePair (q - 1) ≤
        rmChernoffSQ rmFZ rmFP rmFPair rmUsePair (bLim - 1) :=
      rmChernoffSQ_mono rmFZ rmFP rmFPair rmUsePair
        (fun u => le_trans zero_le_one (rmFZ_ge1 u))
        (fun u => by unfold rmFP; linarith [rmFZ_ge1 u])
        (fun u => sq_nonneg _) (by omega)
    have hmonoR : (rmChernoffSQ rmFZ rmFP rmFPair rmUsePair (q - 1) : ℝ) ≤
        (rmChernoffSQ rmFZ rmFP rmFPair rmUsePair (bLim - 1) : ℝ) := by exact_mod_cast hmono
    have h1 : Real.exp ((17 : ℝ) / 2) * (rmChernoffSQ rmFZ rmFP rmFPair rmUsePair (bLim - 1) : ℝ) ≤
        ((491477 : ℝ) / 100) * (rmChernoffSQ rmFZ rmFP rmFPair rmUsePair (bLim - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right exp_17_2_le (rmChernoffS_nn (bLim - 1))
    have hS : (rmChernoffSQ rmFZ rmFP rmFPair rmUsePair (bLim - 1) : ℝ) ≤ (rmSNat (bLim - 1) : ℝ) / 100000 := by
      have h' := Rat.cast_le (K := ℝ).mpr (rmChernoffSQ_le_rmSNat (bLim - 1))
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h'
    have hN : (491477 : ℝ) * (rmSNat (bLim - 1) : ℝ) ≤ (nodeUB : ℝ) * 10000000 := by exact_mod_cast hnode_nat
    have h2 : ((491477 : ℝ) / 100) * (rmChernoffSQ rmFZ rmFP rmFPair rmUsePair (bLim - 1) : ℝ) ≤ (nodeUB : ℝ) := by
      linarith only [hS, hN]
    exact (mul_le_mul_of_nonneg_left hmonoR (Real.exp_pos _).le).trans (h1.trans h2)

private theorem gsLoBound_le_of_lll23 {q : Nat} {gsRatio : Nat → ℝ}
    (hq23 : q ≤ 23) (hlll : ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) :
    ∀ j < q, gsLoBound q ≤ gsRatio j := fun j hj => by
  unfold gsLoBound
  have h1 : (1 / 122 ^ 2 : ℝ) ≤ ((200 : ℝ) / 287) ^ 22 := by
    have hnat : (287 : Nat) ^ 22 ≤ 122 ^ 2 * 200 ^ 22 := by decide
    have hR : (287 : ℝ) ^ 22 ≤ (122 : ℝ) ^ 2 * (200 : ℝ) ^ 22 := by exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 : ((200 : ℝ) / 287) ^ 22 ≤ ((200 : ℝ) / 287) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (h1.trans h2).trans (hlll j hj)

-- =====================================================================
-- 3. Universal Hadamard Potential & Gap-Aware LLL GS/Row Bounds (`dim-1024`)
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
    (hgs : ∀ r (hr : r < k), gsSqQ R r hr ≤ fpParams1024.M_sq_0) :
    (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * (1236 * (k * (k - 1) / 2))) * lllPhi (gramMat R) <
      (fpParams1024.d_swap_den : Int) ^ (fpParams1024.e_half * (1236 * (k * (k - 1) / 2))) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat R) m : ℚ) ≤ ((2 : ℚ) ^ 1236) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ R hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ R j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 1236 :=
      finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props R hdet j.val (by omega)).2.1.le)
        (fun j _ => hgs j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat R) : ℚ) ≤ (2 : ℚ) ^ (1236 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat R) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 1236) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos R hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat R) ≤ (2 : Int) ^ (1236 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 1236 * (k * (k - 1) / 2)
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

private theorem bD_k_le_init1024 {k : Nat} {R B0 : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) :
    (bD (gramMat R) k : ℚ) ≤ ((2 : ℚ) ^ 554) ^ k := by
  have hbD_k_eq : bD (gramMat R) k = bD (gramMat B0) k := by
    have hR : bD (gramMat R) k = (Matrix.of R).det ^ 2 := by
      have h1 : bD (gramMat R) k = (Matrix.of R * (Matrix.of R).transpose).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]; refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
    have hB : bD (gramMat B0) k = (Matrix.of B0).det ^ 2 := by
      have h1 : bD (gramMat B0) k = (Matrix.of B0 * (Matrix.of B0).transpose).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]; refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hR, hB, det_sq_eq_of_sameRowLat hlat]
  rw [hbD_k_eq, bD_eq_prod_gsSqQ B0 hdet0 le_rfl]
  calc ∏ j : Fin k, gsSqQ B0 j.val j.isLt
      ≤ ∏ _j : Fin k, (2 : ℚ) ^ 554 := by
        refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val j.isLt).2.1.le) (fun j _ => ?_)
        have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 j.isLt
        have hsum : 0 ≤ ∑ l : Fin j.val, gsMuQ B0 j.val l.val j.isLt (by omega) ^ 2 * gsSqQ B0 l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
        exact (by linarith : gsSqQ B0 j.val j.isLt ≤ rowSqQ B0 j.val j.isLt).trans (hrows0 j.val j.isLt)
    _ = ((2 : ℚ) ^ 554) ^ k := by simp

private theorem lll_bounds1024_gap {k lo hi : Nat} {Cg : ℚ}
    {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk1 : 1 ≤ k) (hkN : k ≤ 1024) (hhi_k : hi ≤ k) (hCg : Cg ≤ fpParams1024.C_gap)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0)
    (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht) :
    (∀ r (hr : r < hi), gsSqQ R r (by omega) ≤ (2 : ℚ) ^ 1172) ∧
    (∀ r (hr : r < hi), (1 : ℚ) / (2 : ℚ) ^ 618 ≤ gsSqQ R r (by omega)) ∧
    (∀ r (hr : r < hi), (9999999 / 10000000 : ℚ) * gsSqQ R r (by omega) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * gsSqQ R r (by omega)) ∧
    (∀ r < hi, 0 < D r ∧ (2 : ℚ) ^ 2325 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 4117) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hC_le : Cg ≤ (2 : ℚ) ^ 84 := hCg.trans (q_pow2_le (by decide))
  have hC_nn : 0 ≤ Cg := by linarith [inv.hC_ge]
  have ha0 : 0 ≤ fpParams1024.alpha := by linarith [inv.halpha_ge]
  have hlast := gsSqQ_last_le_of_sameRowLat (by omega : 0 < k) hdet0 hlat hrows0
  have hM_gs : ∀ r (hr : r < hi), gsSqQ R r (by omega) ≤ (2 : ℚ) ^ 1172 := fun r hr => by
    have hch := hchain r hr (k - 1) (by omega) (by omega)
    have ha_pow : fpParams1024.alpha ^ (k - 1 - r) ≤ (2 : ℚ) ^ 534 := pow_287_200_le_pow2_N (by omega)
    have hgs_last_nn := (bStar_props R inv.hdet (k - 1) (by omega)).2.1.le
    calc gsSqQ R r (by omega)
        ≤ Cg * fpParams1024.alpha ^ (k - 1 - r) * gsSqQ R (k - 1) (by omega) := hch
      _ ≤ (2 : ℚ) ^ 84 * (2 : ℚ) ^ 534 * (2 : ℚ) ^ 554 :=
          mul_le_mul (mul_le_mul hC_le ha_pow (pow_nonneg ha0 _) (by positivity)) hlast hgs_last_nn (by positivity)
      _ = (2 : ℚ) ^ 1172 := by rw [← pow_add, ← pow_add]
  have hm_gs : ∀ r (hr : r < hi), (1 : ℚ) / (2 : ℚ) ^ 618 ≤ gsSqQ R r (by omega) := fun r hr => by
    have hlow := fp_gsSqQ_lower_gap inv hr
    have hgf : gapFac lo r Cg ≤ (2 : ℚ) ^ 84 := (gapFac_le inv.hC_ge).trans hC_le
    have hpow : fpParams1024.alpha ^ r ≤ (2 : ℚ) ^ 534 := pow_287_200_le_pow2_N (by omega)
    have hgs_pos := (bStar_props R inv.hdet r (by omega)).2.1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℚ) ≤ gapFac lo r Cg * fpParams1024.alpha ^ r * gsSqQ R r (by omega) := hlow
      _ ≤ ((2 : ℚ) ^ 84 * (2 : ℚ) ^ 534) * gsSqQ R r (by omega) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hgf hpow (pow_nonneg ha0 _) (by positivity)) hgs_pos.le
      _ = gsSqQ R r (by omega) * (2 : ℚ) ^ 618 := by rw [← pow_add, mul_comm]
  have hD_err : ∀ r (hr : r < hi), (9999999 / 10000000 : ℚ) * gsSqQ R r (by omega) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * gsSqQ R r (by omega) := fun r hr => by
    have he := inv.hD_err r hr
    have hgs_pos := (bStar_props R inv.hdet r (by omega)).2.1
    have hgf : gapFac lo r Cg ≤ (2 : ℚ) ^ 84 := (gapFac_le inv.hC_ge).trans hC_le
    have h8 : gapFac lo r Cg * 100 * ((163 / 50 : ℚ) ^ r / (2 : ℚ) ^ FP_P) ≤ 1 / 10000000 := by
      rw [mul_div_assoc', div_le_div_iff₀ h2P_pos (by norm_num)]
      have hr13 : 100 * (163 / 50 : ℚ) ^ r ≤ (2 : ℚ) ^ 1760 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : r ≤ 1024)) (by norm_num)).trans pow_163_50_N_mul100
      calc gapFac lo r Cg * 100 * (163 / 50 : ℚ) ^ r * 10000000
          = gapFac lo r Cg * (100 * (163 / 50 : ℚ) ^ r) * 10000000 := by ring
        _ ≤ (2 : ℚ) ^ 84 * (2 : ℚ) ^ 1760 * (2 : ℚ) ^ 24 :=
            mul_le_mul (mul_le_mul hgf hr13 (by positivity) (by positivity)) (by norm_num) (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 1868 := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℚ) ^ 2944 := q_pow2_le (by decide)
        _ = 1 * (2 : ℚ) ^ FP_P := by rw [one_mul]; rfl
    have hab := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right h8 hgs_pos.le))
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  have hD_rng : ∀ r < hi, 0 < D r ∧ (2 : ℚ) ^ 2325 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 4117 := fun r hr => by
    have hpos := (fp_D_pos_gap inv hr).2
    have hlo1 := (hD_err r hr).1
    have hhi1 := (hD_err r hr).2
    have hlo : (2 : ℚ) ^ 2325 < (D r : ℚ) := by
      have h1 : (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 618) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P :=
        (mul_le_mul_of_nonneg_left (hm_gs r hr) (by norm_num)).trans hlo1
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (2 : ℚ) ^ 2325 < (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 618) * (2 : ℚ) ^ FP_P := by
        change (2 : ℚ) ^ 2325 < (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 618) * (2 : ℚ) ^ 2944
        rw [show (2944 : Nat) = 618 + 1 + 2325 by decide, pow_add, pow_add, pow_one]
        have ha_pos : (0 : ℚ) < (2 : ℚ) ^ 618 := by positivity
        have hlo_pos : (0 : ℚ) < (2 : ℚ) ^ 2325 := by positivity
        have hcancel : (1 / (2 : ℚ) ^ 618) * ((2 : ℚ) ^ 618 * 2 * (2 : ℚ) ^ 2325) = 2 * (2 : ℚ) ^ 2325 := by
          field_simp [ha_pos.ne']
        rw [mul_assoc, hcancel]
        calc (2 : ℚ) ^ 2325 = 1 * (2 : ℚ) ^ 2325 := (one_mul _).symm
          _ < ((9999999 / 10000000 : ℚ) * 2) * (2 : ℚ) ^ 2325 := mul_lt_mul_of_pos_right (by norm_num) hlo_pos
          _ = (9999999 / 10000000 : ℚ) * (2 * (2 : ℚ) ^ 2325) := mul_assoc _ _ _
      exact h3.trans_le h2
    have hhi : (D r : ℚ) < (2 : ℚ) ^ 4117 := by
      have h1 : (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 1172 :=
        hhi1.trans (mul_le_mul_of_nonneg_left (hM_gs r hr) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 1172 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 4117 := by
        change (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 1172 * (2 : ℚ) ^ 2944 < (2 : ℚ) ^ 4117
        rw [show (4117 : Nat) = 1 + 1172 + 2944 by decide, pow_add, pow_add, pow_one]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ 1172 * (2 : ℚ) ^ 2944 := by positivity
        calc (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 1172 * (2 : ℚ) ^ 2944
            = (10000001 / 10000000 : ℚ) * ((2 : ℚ) ^ 1172 * (2 : ℚ) ^ 2944) := mul_assoc _ _ _
          _ < 2 * ((2 : ℚ) ^ 1172 * (2 : ℚ) ^ 2944) := mul_lt_mul_of_pos_right (by norm_num) hpos
          _ = 2 * (2 : ℚ) ^ 1172 * (2 : ℚ) ^ 2944 := (mul_assoc _ _ _).symm
      exact h2.trans_lt h3
    exact ⟨hpos, hlo, hhi⟩
  exact ⟨hM_gs, hm_gs, hD_err, hD_rng⟩

private theorem bD_k_le_init554 {k : Nat} {B0 R : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) :
    (bD (gramMat R) k : ℚ) ≤ ((2 : ℚ) ^ 554) ^ k := by
  have hbD_k_eq : bD (gramMat R) k = bD (gramMat B0) k := by
    have hR : bD (gramMat R) k = (Matrix.of R).det ^ 2 := by
      have h1 : bD (gramMat R) k = (Matrix.of R * (Matrix.of R).transpose).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]; refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
    have hB : bD (gramMat B0) k = (Matrix.of B0).det ^ 2 := by
      have h1 : bD (gramMat B0) k = (Matrix.of B0 * (Matrix.of B0).transpose).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]; refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hR, hB, det_sq_eq_of_sameRowLat hlat]
  rw [hbD_k_eq, bD_eq_prod_gsSqQ B0 hdet0 le_rfl]
  calc ∏ j : Fin k, gsSqQ B0 j.val j.isLt
      ≤ ∏ _j : Fin k, (2 : ℚ) ^ 554 := by
        refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val j.isLt).2.1.le) (fun j _ => ?_)
        have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 j.isLt
        have hsum : 0 ≤ ∑ l : Fin j.val, gsMuQ B0 j.val l.val j.isLt (by omega) ^ 2 * gsSqQ B0 l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
        exact (by linarith : gsSqQ B0 j.val j.isLt ≤ rowSqQ B0 j.val j.isLt).trans (hrows0 j.val j.isLt)
    _ = ((2 : ℚ) ^ 554) ^ k := by simp

private theorem pow_287_200_le_pow2_757 {r : Nat} (hr : r ≤ 757) : (287 / 200 : ℚ) ^ r ≤ (2 : ℚ) ^ 395 := by
  have h16 : (287 / 200 : ℚ) ^ 16 ≤ 3236 / 10 := by norm_num
  have h128 : (287 / 200 : ℚ) ^ 128 ≤ (2 : ℚ) ^ 67 * (82 / 100) := by
    rw [show (128 : Nat) = 16 * 8 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h16 8).trans (by norm_num)
  have h117 : (287 / 200 : ℚ) ^ 117 ≤ (2 : ℚ) ^ 61 := by
    rw [show (117 : Nat) = 16 * 7 + 5 by decide, pow_add, pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h16 7) (by positivity)).trans (by norm_num)
  have h757 : (287 / 200 : ℚ) ^ 757 ≤ (2 : ℚ) ^ 395 := by
    rw [show (757 : Nat) = 128 * 5 + 117 by decide, pow_add, pow_mul]
    have h1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h128 5) h117 (by positivity) (by positivity)
    have h2 : ((2 : ℚ) ^ 67 * (82 / 100)) ^ 5 * (2 : ℚ) ^ 61 ≤ (2 : ℚ) ^ 395 := by
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, show 67 * 5 + 61 = 395 + 1 by decide, pow_add, pow_one, mul_assoc]
      have h82 : (2 : ℚ) * (82 / 100 : ℚ) ^ 5 ≤ 1 := by norm_num
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h82 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 395)
    exact h1.trans h2
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h757

private theorem gsSqQ_le_pow2_1026_gap1024 {k lo hi : Nat} {Cg : ℚ}
    {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024) (hhi_k : hi ≤ k) (hCg : Cg ≤ fpParams1024.C_gap)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0)
    (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (r : Nat) (hr : r < hi) :
    gsSqQ R r (by omega) ≤ (2 : ℚ) ^ 1026 := by
  have ha1 : (1 : ℚ) ≤ fpParams1024.alpha := inv.halpha_ge
  have ha0 : (0 : ℚ) ≤ fpParams1024.alpha := by linarith
  have hC_le : Cg ≤ (2 : ℚ) ^ 77 := hCg
  have hC0 : (0 : ℚ) ≤ Cg := by linarith [inv.hC_ge]
  have hgs_nn : ∀ j (hj : j < k), 0 ≤ gsSqQ R j hj := fun j hj => (bStar_props R inv.hdet j hj).2.1.le
  have ha1024 : fpParams1024.alpha ^ 1024 ≤ (2 : ℚ) ^ 534 := pow_287_200_le_pow2_N (by decide)
  by_cases h1 : 100 * (k - r) ≤ 74 * k
  · have hlast := gsSqQ_last_le_of_sameRowLat (by omega : 0 < k) hdet0 hlat hrows0
    have hch := hchain r hr (k - 1) (by omega) (by omega)
    have ha757 : fpParams1024.alpha ^ (k - 1 - r) ≤ (2 : ℚ) ^ 395 := pow_287_200_le_pow2_757 (by omega)
    calc gsSqQ R r (by omega)
        ≤ Cg * fpParams1024.alpha ^ (k - 1 - r) * gsSqQ R (k - 1) (by omega) := hch
      _ ≤ (2 : ℚ) ^ 77 * (2 : ℚ) ^ 395 * (2 : ℚ) ^ 554 :=
          mul_le_mul (mul_le_mul hC_le ha757 (pow_nonneg ha0 _) (by positivity)) hlast (hgs_nn (k - 1) (by omega)) (by positivity)
      _ = (2 : ℚ) ^ 1026 := by rw [← pow_add, ← pow_add]
  · have hkr_pos : 0 < k - r := by omega
    have hbDk : (bD (gramMat R) k : ℚ) ≤ ((2 : ℚ) ^ 554) ^ k := bD_k_le_init554 hdet0 hlat hrows0
    have hbDr : (1 : ℚ) ≤ (bD (gramMat R) r : ℚ) := by
      have hpos : 0 < bD (gramMat R) r := bD_gram_pos R inv.hdet (by omega)
      exact_mod_cast (show (1 : Int) ≤ bD (gramMat R) r by omega)
    let f : Nat → ℚ := fun j => if hj : j < k then gsSqQ R j hj else 1
    have hPlo : ∏ j ∈ Finset.range r, f j = (bD (gramMat R) r : ℚ) := by
      rw [bD_eq_prod_gsSqQ R inv.hdet (by omega), ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ => dite_eq_left (by omega)
    have hPfull : (∏ j ∈ Finset.range r, f j) * (∏ j ∈ Finset.Ico r k, f j) = (bD (gramMat R) k : ℚ) := by
      rw [Finset.prod_range_mul_prod_Ico f (by omega), bD_eq_prod_gsSqQ R inv.hdet le_rfl,
          ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun i _ => dite_eq_left i.isLt
    have hPhi_nn : 0 ≤ ∏ j ∈ Finset.Ico r k, f j :=
      Finset.prod_nonneg fun j _ => by dsimp only [f]; split_ifs with hj; exact hgs_nn j hj; exact zero_le_one
    have hPhi_le : ∏ j ∈ Finset.Ico r k, f j ≤ ((2 : ℚ) ^ 554) ^ k := by
      calc ∏ j ∈ Finset.Ico r k, f j
          = 1 * ∏ j ∈ Finset.Ico r k, f j := (one_mul _).symm
        _ ≤ (bD (gramMat R) r : ℚ) * ∏ j ∈ Finset.Ico r k, f j := mul_le_mul_of_nonneg_right hbDr hPhi_nn
        _ = (bD (gramMat R) k : ℚ) := by rw [← hPlo, hPfull]
        _ ≤ ((2 : ℚ) ^ 554) ^ k := hbDk
    have hprod_ge : (gsSqQ R r (by omega)) ^ (k - r) ≤
        Cg ^ (k - r) * fpParams1024.alpha ^ (∑ t ∈ Finset.range (k - r), t) * (∏ j ∈ Finset.Ico r k, f j) := by
      have h1 : ∏ _t ∈ Finset.range (k - r), gsSqQ R r (by omega) ≤
          ∏ t ∈ Finset.range (k - r), (Cg * fpParams1024.alpha ^ t * f (r + t)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => hgs_nn r (by omega)) fun t ht => ?_
        have hlt : r + t < k := by have := Finset.mem_range.mp ht; omega
        dsimp only [f]; rw [dite_eq_left hlt]
        have hrat := hchain r hr (r + t) (by omega) hlt
        rwa [show r + t - r = t by omega] at hrat
      rw [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum] at h1
      have hbij : ∏ t ∈ Finset.range (k - r), f (r + t) = ∏ j ∈ Finset.Ico r k, f j := by
        refine Finset.prod_bij (fun t _ => r + t) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_Ico]; have := Finset.mem_range.mp ht; omega
        · intro t1 _ t2 _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rwa [hbij] at h1
    have hsum_le : 2 * (∑ t ∈ Finset.range (k - r), t) ≤ (k - r) * (k - r) := by
      have h2 := Finset.sum_range_id_mul_two (k - r)
      have hsub : k - r - 1 ≤ k - r := by omega
      have hmul := Nat.mul_le_mul_left (k - r) hsub
      omega
    have hpow_le : (gsSqQ R r (by omega)) ^ (k - r) ≤
        ((2 : ℚ) ^ 77) ^ (k - r) * fpParams1024.alpha ^ (∑ t ∈ Finset.range (k - r), t) * ((2 : ℚ) ^ 554) ^ k :=
      hprod_ge.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 hC_le _) (pow_nonneg ha0 _))
        hPhi_le hPhi_nn (by positivity))
    have hratio : ∀ (p aM bM : Nat), 0 < p → p * (k - r) ≤ aM * 1024 → 2 * p * k ≤ bM * (k - r) →
        77 * (2 * p) + 534 * aM + 554 * bM ≤ 1026 * (2 * p) →
        gsSqQ R r (by omega) ≤ (2 : ℚ) ^ 1026 := by
      intro p aM bM hp haM hbM hsum_exp
      apply le_of_pow_le_pow_left₀ (show 2 * p * (k - r) ≠ 0 by positivity) (by positivity)
      rw [mul_comm (2 * p) (k - r), pow_mul]
      calc ((gsSqQ R r (by omega)) ^ (k - r)) ^ (2 * p)
          ≤ (((2 : ℚ) ^ 77) ^ (k - r) * fpParams1024.alpha ^ (∑ t ∈ Finset.range (k - r), t) * ((2 : ℚ) ^ 554) ^ k) ^ (2 * p) :=
            pow_le_pow_left₀ (pow_nonneg (hgs_nn r (by omega)) _) hpow_le (2 * p)
        _ = ((2 : ℚ) ^ 77) ^ ((k - r) * (2 * p)) * fpParams1024.alpha ^ ((∑ t ∈ Finset.range (k - r), t) * (2 * p)) * ((2 : ℚ) ^ 554) ^ (k * (2 * p)) := by
            rw [mul_pow, mul_pow, ← pow_mul ((2 : ℚ) ^ 77), ← pow_mul fpParams1024.alpha, ← pow_mul ((2 : ℚ) ^ 554)]
        _ ≤ ((2 : ℚ) ^ 77) ^ ((k - r) * (2 * p)) * (fpParams1024.alpha ^ 1024) ^ (aM * (k - r)) * ((2 : ℚ) ^ 554) ^ (bM * (k - r)) := by
            have ha_exp : (∑ t ∈ Finset.range (k - r), t) * (2 * p) ≤ 1024 * (aM * (k - r)) := by
              have h1 : (∑ t ∈ Finset.range (k - r), t) * (2 * p) = (2 * (∑ t ∈ Finset.range (k - r), t)) * p := by ring
              have h2 : (2 * (∑ t ∈ Finset.range (k - r), t)) * p ≤ ((k - r) * (k - r)) * p := Nat.mul_le_mul_right p hsum_le
              have h3 : ((k - r) * (k - r)) * p = (p * (k - r)) * (k - r) := by ring
              have h4 : (p * (k - r)) * (k - r) ≤ (aM * 1024) * (k - r) := Nat.mul_le_mul_right (k - r) haM
              linarith
            have ha_le : fpParams1024.alpha ^ ((∑ t ∈ Finset.range (k - r), t) * (2 * p)) ≤ (fpParams1024.alpha ^ 1024) ^ (aM * (k - r)) := by
              rw [← pow_mul]; exact pow_le_pow_right₀ ha1 ha_exp
            have hb_le : ((2 : ℚ) ^ 554) ^ (k * (2 * p)) ≤ ((2 : ℚ) ^ 554) ^ (bM * (k - r)) :=
              pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by linarith)
            exact mul_le_mul (mul_le_mul_of_nonneg_left ha_le (by positivity)) hb_le (by positivity) (by positivity)
        _ ≤ ((2 : ℚ) ^ 77) ^ ((k - r) * (2 * p)) * ((2 : ℚ) ^ 534) ^ (aM * (k - r)) * ((2 : ℚ) ^ 554) ^ (bM * (k - r)) := by
            have h1 := pow_le_pow_left₀ (pow_nonneg ha0 _) ha1024 (aM * (k - r))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        _ = (2 : ℚ) ^ ((77 * (2 * p) + 534 * aM + 554 * bM) * (k - r)) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1; ring
        _ ≤ (2 : ℚ) ^ ((1026 * (2 * p)) * (k - r)) := q_pow2_le (Nat.mul_le_mul_right (k - r) hsum_exp)
        _ = ((2 : ℚ) ^ 1026) ^ ((k - r) * (2 * p)) := by rw [← pow_mul]; congr 1; ring
    by_cases h75 : 100 * (k - r) ≤ 75 * k
    · exact hratio 148 111 400 (by decide) (by omega) (by omega) (by decide)
    · by_cases h78 : 100 * (k - r) ≤ 78 * k
      · exact hratio 150 117 400 (by decide) (by omega) (by omega) (by decide)
      · by_cases h85 : 100 * (k - r) ≤ 85 * k
        · exact hratio 156 133 400 (by decide) (by omega) (by omega) (by decide)
        · exact hratio 17 17 40 (by decide) (by omega) (by omega) (by decide)

private theorem rowMax_le_518_gap {k lo hi : Nat} {Cg : ℚ}
    {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024) (hhi_k : hi ≤ k) (hCg : Cg ≤ fpParams1024.C_gap)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0)
    (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (r : Nat) (hr : r < hi) :
    rowMax k (fromFinRow k R) r ≤ 2 ^ 518 := by
  have hgs : ∀ j (hj : j < hi), gsSqQ R j (by omega) ≤ (2 : ℚ) ^ 1026 :=
    fun j hj => gsSqQ_le_pow2_1026_gap1024 hk1 hk1024 hhi_k hCg hdet0 hrows0 hlat inv hchain j hj
  have hrow_le : rowSqQ R r (by omega) ≤ (2 : ℚ) ^ 1036 := by
    rw [rowSqQ_eq_gsSqQ_add_sum R inv.hdet (by omega)]
    have hsum : ∑ l : Fin r, gsMuQ R r l.val (by omega) (by omega) ^ 2 * gsSqQ R l.val (by omega) ≤
        (r : ℚ) * (2 : ℚ) ^ 1026 := by
      calc ∑ l : Fin r, gsMuQ R r l.val (by omega) (by omega) ^ 2 * gsSqQ R l.val (by omega)
          ≤ ∑ _l : Fin r, (1 : ℚ) * (2 : ℚ) ^ 1026 := by
            refine Finset.sum_le_sum fun l _ => ?_
            have hmu := inv.hmu r l.val hr l.isLt
            have hmu2 : gsMuQ R r l.val (by omega) (by omega) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (gsMuQ R r l.val (by omega) (by omega))]
            exact mul_le_mul hmu2 (hgs l.val (lt_trans l.isLt hr)) (bStar_props R inv.hdet l.val (by omega)).2.1.le (by norm_num)
        _ = (r : ℚ) * (2 : ℚ) ^ 1026 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    have hr1 : (1 + (r : ℚ)) ≤ (2 : ℚ) ^ 10 := by
      have : r + 1 ≤ 1024 := by omega
      have h' : ((r + 1 : Nat) : ℚ) ≤ 1024 := by exact_mod_cast this
      push_cast at h'; linarith
    calc gsSqQ R r (by omega) + ∑ l : Fin r, gsMuQ R r l.val (by omega) (by omega) ^ 2 * gsSqQ R l.val (by omega)
        ≤ (2 : ℚ) ^ 1026 + (r : ℚ) * (2 : ℚ) ^ 1026 := add_le_add (hgs r hr) hsum
      _ = (1 + (r : ℚ)) * (2 : ℚ) ^ 1026 := by ring
      _ ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 1026 := mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ = (2 : ℚ) ^ 1036 := by rw [← pow_add]
  unfold rowMax
  refine Finset.sup_le fun c hc => ?_
  have hck := Finset.mem_range.mp hc
  simp only [fromFinRow, show r < k by omega, hck, and_self, dite_true]
  have hsq : (R ⟨r, by omega⟩ ⟨c, hck⟩ : ℚ) ^ 2 ≤ rowSqQ R r (by omega) := by
    rw [rowSqQ_eq_sum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (R ⟨r, by omega⟩ j : ℚ)) (Finset.mem_univ (⟨c, hck⟩ : Fin k))
  have hle : ((R ⟨r, by omega⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 ≤ ((2 ^ 518 : Nat) : ℚ) ^ 2 := by
    have hnat : ((R ⟨r, by omega⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 = (R ⟨r, by omega⟩ ⟨c, hck⟩ : ℚ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    have hrhs : (2 : ℚ) ^ 1036 = ((2 ^ 518 : Nat) : ℚ) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [hnat, ← hrhs]; exact hsq.trans hrow_le
  have hq : ((R ⟨r, by omega⟩ ⟨c, hck⟩).natAbs : ℚ) ≤ ((2 ^ 518 : Nat) : ℚ) := by
    nlinarith only [hle, show (0 : ℚ) ≤ ((R ⟨r, by omega⟩ ⟨c, hck⟩).natAbs : ℚ) by positivity,
                    show (0 : ℚ) ≤ ((2 ^ 518 : Nat) : ℚ) by positivity]
  exact Nat.cast_le.mp hq

-- =====================================================================
-- 4. Unified Runtime-`q` (`2 ≤ q ≤ 144`) `fpRTop`, Ratio, & `Try128ArithBounds`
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

private theorem block104_rtop_and_ratio {D : Nat → Int} {a q : Nat}
    (hq1 : 1 ≤ q) (hq160 : q ≤ 160)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hDa_lo : (2 : ℚ) ^ 2325 < (D a : ℚ))
    (hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 4736)
    (hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2) :
    0 < fpRTop FP_P D a q ∧
    (∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))) ≤ (1 / 1000000 : ℝ) * (D a : ℝ) ∧
    (∀ r < q, fpRem0 (D a) < (2 : Int) ^ 14 * D (a + r)) ∧
    (∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤ ((123 : Nat) : ℚ) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have hrem0_Q : (fpRem0 (D a) : ℚ) ≤ (10011 / 10000 : ℚ) * (D a : ℚ) := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h10k : (10000 : ℚ) < (D a : ℚ) :=
      (lt_of_lt_of_le (by norm_num : (10000 : ℚ) < (2 : ℚ) ^ 14) (q_pow2_le (by decide : 14 ≤ 2325))).trans hDa_lo
    linarith only [h1, h10k]
  have hRtop_pos : 0 < fpRTop FP_P D a q := by
    generalize FP_P = P; exact mk_fpRTop_pos hq1 hD_pos
  have hdelta_le : (∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))) ≤ (1 / 1000000 : ℝ) * (D a : ℝ) := by
    have hsum_le : ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 1801 : ℚ) : ℝ) := by
      have hterm : ∀ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 1793 : ℚ) : ℝ) := fun j hj => by
        unfold fpDelta
        have hdivQ : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P + 1 ≤ (2 : ℚ) ^ 1793 := by
          have hdiv : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 1792 := by
            rw [div_lt_iff₀ h2P_pos]
            have hpow : (2 : ℚ) ^ 1792 * (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 4736 := by
              change (2 : ℚ) ^ 1792 * (2 : ℚ) ^ 2944 = (2 : ℚ) ^ 4736; rw [← pow_add]
            rw [hpow]; exact hD_up j (Finset.mem_range.mp hj)
          have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1792 := one_le_pow₀ (by norm_num)
          have h129 : (2 : ℚ) ^ 1792 + (2 : ℚ) ^ 1792 = (2 : ℚ) ^ 1793 := by rw [← two_mul, ← pow_succ']
          rw [← h129]; exact add_le_add hdiv.le h1
        have h' := Rat.cast_le (K := ℝ).mpr hdivQ
        rwa [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P, Rat.cast_one] at h'
      have hq160_Q : (q : ℚ) * (2 : ℚ) ^ 1793 ≤ (2 : ℚ) ^ 1801 := by
        have hqQ : (q : ℚ) ≤ (2 : ℚ) ^ 8 := by exact_mod_cast (show q ≤ 2 ^ 8 by omega)
        calc (q : ℚ) * (2 : ℚ) ^ 1793 ≤ (2 : ℚ) ^ 8 * (2 : ℚ) ^ 1793 :=
              mul_le_mul_of_nonneg_right hqQ (by positivity)
          _ = (2 : ℚ) ^ 1801 := by rw [← pow_add]
      calc ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
          ≤ ∑ _j ∈ Finset.range q, (((2 : ℚ) ^ 1793 : ℚ) : ℝ) := Finset.sum_le_sum hterm
        _ = (q : ℝ) * (((2 : ℚ) ^ 1793 : ℚ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((2 : ℚ) ^ 1801 : ℚ) : ℝ) := by
            have h' := Rat.cast_le (K := ℝ).mpr hq160_Q
            rwa [Rat.cast_mul, Rat.cast_natCast] at h'
    have hpad_Q : (2 : ℚ) ^ 1801 ≤ (1 / 1000000 : ℚ) * (D a : ℚ) := by
      have h1 : (2 : ℚ) ^ 1801 * 1000000 ≤ (2 : ℚ) ^ 2325 :=
        calc (2 : ℚ) ^ 1801 * 1000000 ≤ (2 : ℚ) ^ 1801 * (2 : ℚ) ^ 20 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = (2 : ℚ) ^ 1821 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 2325 := q_pow2_le (by decide)
      have h2 : (2 : ℚ) ^ 1801 * 1000000 < (D a : ℚ) := h1.trans_lt hDa_lo
      have h3 := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1 / 1000000)
      have hl : (1 / 1000000 : ℚ) * ((2 : ℚ) ^ 1801 * 1000000) = (2 : ℚ) ^ 1801 := by
        rw [mul_comm ((2 : ℚ) ^ 1801), ← mul_assoc, show (1 / 1000000 : ℚ) * 1000000 = 1 by norm_num, one_mul]
      rw [hl] at h3; exact h3.le
    have hpad_R : (((2 : ℚ) ^ 1801 : ℚ) : ℝ) ≤ (1 / 1000000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hpad_Q
      rwa [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h'
    exact hsum_le.trans hpad_R
  have hrem_rat : ∀ r < q, (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10012 / 10000 : ℚ) * (122 : ℚ) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    calc (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ)
        ≤ ((10011 / 10000 : ℚ) * (D a : ℚ)) / (D (a + r) : ℚ) := div_le_div_of_nonneg_right hrem0_Q hDr_Q.le
      _ = (10011 / 10000 : ℚ) * ((D a : ℚ) / (D (a + r) : ℚ)) := by ring
      _ ≤ (10011 / 10000 : ℚ) * ((1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hratio r hr) (by norm_num)
      _ ≤ (10012 / 10000 : ℚ) * (122 : ℚ) ^ 2 := by norm_num
  have hrem0_ratio : ∀ r < q, fpRem0 (D a) < (2 : Int) ^ 14 * D (a + r) := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hlt14 : (10012 / 10000 : ℚ) * (122 : ℚ) ^ 2 < (2 : ℚ) ^ 14 := by norm_num
    have hdiv : (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) < (2 : ℚ) ^ 14 := (hrem_rat r hr).trans_lt hlt14
    have hQ : (fpRem0 (D a) : ℚ) < (2 : ℚ) ^ 14 * (D (a + r) : ℚ) := (div_lt_iff₀ hDr_Q).mp hdiv
    exact_mod_cast hQ
  have hU_sq : ∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤
      ((123 : Nat) : ℚ) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hDr_ge1 : (1 : ℚ) ≤ (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hsplit : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) =
        (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) + 1 / (2 : ℚ) ^ FP_P + 1 / (D (a + r) : ℚ) := by
      field_simp [hDr_Q.ne', h2P_pos.ne']
    rw [hsplit]
    have h1 := hrem_rat r hr
    have h2 : 1 / (2 : ℚ) ^ FP_P ≤ 1 := (div_le_one h2P_pos).mpr (one_le_pow₀ (by norm_num))
    have h3 : 1 / (D (a + r) : ℚ) ≤ 1 := (div_le_one hDr_Q).mpr hDr_ge1
    have h4 : (10012 / 10000 : ℚ) * (122 : ℚ) ^ 2 + 2 ≤ ((123 : Nat) : ℚ) ^ 2 := by norm_num
    linarith only [h1, h2, h3, h4]
  exact ⟨hRtop_pos, hdelta_le, hrem0_ratio, hU_sq⟩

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

private theorem dual_suffix_and_sj_bounds {MU : Nat → Nat → Int} {a q s : Nat} {z : Nat → Int}
    (hq2 : 2 ≤ q) (hq160 : q ≤ 160) (hsq : s ≤ q)
    (hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P)
    (hw : ∀ u, s ≤ u → u < q →
      |(z u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((123 : Nat) : ℝ)) :
    (∀ u, s ≤ u → u < q → (z u).natAbs ≤ 10200) ∧
    (0 < s → |(fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ)| ≤ (10200 : ℝ) * (2 : ℝ) ^ FP_P) := by
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hP_big : (160 : ℝ) * ((q : ℝ) / (P2I : ℝ)) * (((123 : Nat) : ℝ) + 1) ≤ 1 := by
    have hq_le : (q : ℝ) ≤ 160 := by exact_mod_cast hq160
    have hP_ge : (2 : ℝ) ^ 30 ≤ (P2I : ℝ) := by
      have hI : (2 : Int) ^ 30 ≤ P2I := by rw [hP2I_eq]; exact pow_le_pow_right₀ (by decide) (by decide)
      exact_mod_cast hI
    have heq : (160 : ℝ) * ((q : ℝ) / (P2I : ℝ)) * (((123 : Nat) : ℝ) + 1) =
        ((160 : ℝ) * (q : ℝ) * (((123 : Nat) : ℝ) + 1)) / (P2I : ℝ) := by ring
    rw [heq, div_le_one h2P_pos]
    have h1 : (160 : ℝ) * (q : ℝ) * (((123 : Nat) : ℝ) + 1) ≤ 160 * 160 * 124 := by norm_num; nlinarith
    have h2 : (160 : ℝ) * 160 * 124 ≤ (2 : ℝ) ^ 30 := by norm_num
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
  have hfwd_le : ∀ i < m, |fwdSub L u_vec i| ≤ ((123 : Nat) : ℝ) + 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro him
      have hiq : i < q := by omega
      have hpid := dual_perturbation_identity L_hat L u_vec i
      have hwap : |u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j| ≤ ((123 : Nat) : ℝ) := by
        rw [← hsj_eq_sum i hiq]; exact hw (q - 1 - i) (by omega) (by omega)
      have herr : |∑ l ∈ Finset.range i,
          (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u_vec l| ≤ 1 := by
        calc _ ≤ ∑ l ∈ Finset.range i,
              |L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l| * |fwdSub L u_vec l| := by
              exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
          _ ≤ ∑ _l ∈ Finset.range i, (((q : ℝ) / (P2I : ℝ)) * (((123 : Nat) : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hli := Finset.mem_range.mp hl
              exact mul_le_mul (hres i hiq l hli) (ih l hli (by omega)) (abs_nonneg _) (by positivity)
          _ = (i : ℝ) * (((q : ℝ) / (P2I : ℝ)) * (((123 : Nat) : ℝ) + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 160 * ((q : ℝ) / (P2I : ℝ)) * (((123 : Nat) : ℝ) + 1) := by
              have hi160 : (i : ℝ) ≤ 160 := by exact_mod_cast (by omega : i ≤ 160)
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi160 (by positivity)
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
        (502 / 1000 : ℝ) * (i : ℝ) * (((123 : Nat) : ℝ) + 1) := fun i hiq him => by
    calc _ ≤ ∑ l ∈ Finset.range i, |L i l| * |fwdSub L u_vec l| := by
          exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
      _ ≤ ∑ _l ∈ Finset.range i, ((502 / 1000 : ℝ) * (((123 : Nat) : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hli := Finset.mem_range.mp hl
          exact mul_le_mul (hL_le i hiq l hli) (hfwd_le l (by omega)) (abs_nonneg _) (by norm_num)
      _ = (i : ℝ) * ((502 / 1000 : ℝ) * (((123 : Nat) : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (502 / 1000 : ℝ) * (i : ℝ) * (((123 : Nat) : ℝ) + 1) := by ring
  have hcap_10200 : ∀ i : Nat, i ≤ q - 1 →
      (((123 : Nat) : ℝ) + 1) + (502 / 1000 : ℝ) * (i : ℝ) * (((123 : Nat) : ℝ) + 1) ≤ 10200 := fun i hi => by
    have hi159 : (i : ℝ) ≤ 159 := by exact_mod_cast (by omega : i ≤ 159)
    norm_num; nlinarith only [hi159]
  constructor
  · intro u hu1 hu2
    set i := q - 1 - u
    have him : i < m := by omega
    have hu_eq : u_vec i = fwdSub L u_vec i + ∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l :=
      (fwdSub_spec L u_vec i).symm
    have habs : |u_vec i| ≤ 10200 := by
      rw [hu_eq]
      exact (abs_add_le _ _).trans ((add_le_add (hfwd_le i him) (hsum_L_le i (by omega) (by omega))).trans (hcap_10200 i (by omega)))
    have hzu : |(z u : ℝ)| ≤ 10200 := by simpa only [u_vec, show q - 1 - i = u by omega] using habs
    have hI : ((z u).natAbs : ℝ) ≤ (10200 : Nat) := by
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
        _ ≤ ∑ _l ∈ Finset.range i, (((q : ℝ) / (P2I : ℝ)) * (((123 : Nat) : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hli := Finset.mem_range.mp hl
            rw [hfwd' l hli]
            exact mul_le_mul (hres i hiq l hli) (hfwd_le l (by omega)) (abs_nonneg _) (by positivity)
        _ = (i : ℝ) * (((q : ℝ) / (P2I : ℝ)) * (((123 : Nat) : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 160 * ((q : ℝ) / (P2I : ℝ)) * (((123 : Nat) : ℝ) + 1) := by
            have hi160 : (i : ℝ) ≤ 160 := by exact_mod_cast (by omega : i ≤ 160)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi160 (by positivity)
        _ ≤ 1 := hP_big
    have hdiv_le : |(fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ) / (P2I : ℝ)| ≤ 10200 := by
      have heq : (fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ) / (P2I : ℝ) =
          -(∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l) +
          ∑ l ∈ Finset.range i, (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u' l := by
        linarith only [hpid]
      rw [heq]
      have htri := abs_add_le (-(∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l))
        (∑ l ∈ Finset.range i, (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u' l)
      rw [abs_neg] at htri
      have hL := hsum_L_le i hiq (by omega)
      have hcap := hcap_10200 i (by omega)
      have hRnn : (0 : ℝ) ≤ ((123 : Nat) : ℝ) := Nat.cast_nonneg _
      linarith only [htri, hL, herr', hcap, hRnn]
    rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at hdiv_le
    rwa [hP_castR]

private theorem dual_suffix_bounds_loc {MU : Nat → Nat → Int} {a q s : Nat} {z : Nat → Int}
    (hq2 : 2 ≤ q) (hq160 : q ≤ 160) (hsq : s ≤ q)
    (hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P)
    (hw : ∀ u, s ≤ u → u < q →
      |(z u : ℝ) + (fpSj (muLoc 46 (fpDualMUQ q MU a) 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ ((123 : Nat) : ℝ)) :
    ∀ u, s ≤ u → u < q → (z u).natAbs ≤ 10200 := by
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hE_pos : (0 : ℝ) < (2 : ℝ) ^ FP_ENUM_P := by positivity
  have hE_big : (160 : ℝ) * ((83 : ℝ) / (2 : ℝ) ^ FP_ENUM_P) * (((123 : Nat) : ℝ) + 1) ≤ 1 := by
    unfold FP_ENUM_P
    have h1 : (160 : ℝ) * 83 * (((123 : Nat) : ℝ) + 1) ≤ (2 : ℝ) ^ 192 := by norm_num
    have heq : (160 : ℝ) * ((83 : ℝ) / (2 : ℝ) ^ 192) * (((123 : Nat) : ℝ) + 1) =
        ((160 : ℝ) * 83 * (((123 : Nat) : ℝ) + 1)) / (2 : ℝ) ^ 192 := by ring
    rw [heq, div_le_one (by positivity)]; exact h1
  have hres0 : ∀ i < q, ∀ l < i,
      |(fpDualLInv MU a i l : ℝ) / (P2I : ℝ) + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i,
          ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))| ≤
      (q : ℝ) / (P2I : ℝ) := fun i hi l hl => by
    rw [← hP_castR]; exact fpDualLInv_residual_q hi hl
  rw [hP_castR] at hmu
  let m : Nat := q - s
  let L_hat : Nat → Nat → ℝ := fun i j => if j < i then (fpDualLInv MU a i j : ℝ) / (P2I : ℝ) else 0
  let L_hat_loc : Nat → Nat → ℝ := fun i j =>
    if j < i then (muLoc 46 (fpDualMUQ q MU a) 0 (q - 1 - j) (q - 1 - i) : ℝ) / (2 : ℝ) ^ FP_ENUM_P else 0
  let L : Nat → Nat → ℝ := fun i j => if j < i then (MU (a + i) (a + j) : ℝ) / (P2I : ℝ) else 0
  let u_vec : Nat → ℝ := fun i => (z (q - 1 - i) : ℝ)
  have hL_le : ∀ i < q, ∀ j < i, |L i j| ≤ 502 / 1000 := fun i hi j hj => by
    simp only [L, hj, ite_true, abs_div, abs_of_pos h2P_pos]
    rw [div_le_iff₀ h2P_pos]; simpa only [Int.cast_abs] using hmu i hi j hj
  have hdiff_loc : ∀ i < q, ∀ j < i, |L_hat_loc i j - L_hat i j| ≤ 1 / (2 : ℝ) ^ FP_ENUM_P := fun i hi j hj => by
    simp only [L_hat_loc, L_hat, hj, ite_true]
    have hmu_eq : muLoc 46 (fpDualMUQ q MU a) 0 (q - 1 - j) (q - 1 - i) =
        fpDualLInv MU a i j / (2 : Int) ^ (64 * 43) := by
      unfold muLoc fpDualMUQ FP_ENUM_P_WORDS
      simp only [Nat.zero_add, show q - 1 - (q - 1 - i) = i by omega, show q - 1 - (q - 1 - j) = j by omega]
    rw [hmu_eq, ← hP_castR]
    set d : Int := (2 : Int) ^ (64 * 43)
    have hd_pos : (0 : Int) < d := pow_pos (by decide) _
    have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd_pos
    have hP_split : (2 : ℝ) ^ FP_P = (2 : ℝ) ^ FP_ENUM_P * (d : ℝ) := by
      simp only [d, Int.cast_pow, Int.cast_ofNat, ← pow_add]; rfl
    have hlo : (fpDualLInv MU a i j : ℝ) / (d : ℝ) - 1 < ((fpDualLInv MU a i j / d : Int) : ℝ) := by
      have h1 : (fpDualLInv MU a i j : Int) < (fpDualLInv MU a i j / d + 1) * d :=
        Int.lt_ediv_add_one_mul_self _ hd_pos
      have h1R : (fpDualLInv MU a i j : ℝ) < (((fpDualLInv MU a i j / d : Int) : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast h1
      have h2 := (div_lt_iff₀ hdR).mpr h1R
      linarith only [h2]
    have hhi : ((fpDualLInv MU a i j / d : Int) : ℝ) ≤ (fpDualLInv MU a i j : ℝ) / (d : ℝ) := by
      have h1 : (fpDualLInv MU a i j / d) * d ≤ fpDualLInv MU a i j := Int.ediv_mul_le _ hd_pos.ne'
      have h1R : ((fpDualLInv MU a i j / d : Int) : ℝ) * (d : ℝ) ≤ (fpDualLInv MU a i j : ℝ) := by
        exact_mod_cast h1
      exact (le_div_iff₀ hdR).mpr h1R
    have hrew : ((fpDualLInv MU a i j / d : Int) : ℝ) / (2 : ℝ) ^ FP_ENUM_P -
        (fpDualLInv MU a i j : ℝ) / (2 : ℝ) ^ FP_P =
        (((fpDualLInv MU a i j / d : Int) : ℝ) - (fpDualLInv MU a i j : ℝ) / (d : ℝ)) / (2 : ℝ) ^ FP_ENUM_P := by
      rw [hP_split, sub_div, div_div, mul_comm ((d : ℝ))]
    rw [hrew, abs_div, abs_of_pos hE_pos]
    refine div_le_div_of_nonneg_right ?_ hE_pos.le
    rw [abs_le]; constructor <;> linarith only [hlo, hhi]
  have hres : ∀ i < q, ∀ l < i,
      |L_hat_loc i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat_loc i t * L t l| ≤
      (83 : ℝ) / (2 : ℝ) ^ FP_ENUM_P := fun i hi l hl => by
    have hres_glob : |L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l| ≤ (q : ℝ) / (P2I : ℝ) := by
      have heq : L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l =
          (fpDualLInv MU a i l : ℝ) / (P2I : ℝ) + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) := by
        simp only [L_hat, L, hl, ite_true]
        congr 1; refine Finset.sum_congr rfl fun t ht => ?_
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        simp only [h2, show l < t by omega, ite_true]
      rw [heq]; exact hres0 i hi l hl
    have hqP_le : (q : ℝ) / (P2I : ℝ) ≤ 1 / (2 : ℝ) ^ FP_ENUM_P := by
      rw [← hP_castR, div_le_div_iff₀ (by positivity) hE_pos, one_mul]
      have hqR : (q : ℝ) ≤ (2 : ℝ) ^ 8 := by
        have : (q : Nat) ≤ 2 ^ 8 := by omega
        exact_mod_cast this
      calc (q : ℝ) * (2 : ℝ) ^ FP_ENUM_P ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ FP_ENUM_P :=
            mul_le_mul_of_nonneg_right hqR hE_pos.le
        _ = (2 : ℝ) ^ (8 + FP_ENUM_P) := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ FP_P := pow_le_pow_right₀ (by norm_num) (by decide)
    have hsum_diff : |∑ t ∈ Finset.Ico (l + 1) i, (L_hat_loc i t - L_hat i t) * L t l| ≤
        (81 : ℝ) / (2 : ℝ) ^ FP_ENUM_P := by
      calc |∑ t ∈ Finset.Ico (l + 1) i, (L_hat_loc i t - L_hat i t) * L t l|
          ≤ ∑ t ∈ Finset.Ico (l + 1) i, |L_hat_loc i t - L_hat i t| * |L t l| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => abs_mul _ _))
        _ ≤ ∑ _t ∈ Finset.Ico (l + 1) i, ((1 / (2 : ℝ) ^ FP_ENUM_P) * (502 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            exact mul_le_mul (hdiff_loc i hi t ht2) (hL_le t (by omega) l (by omega)) (abs_nonneg _) (by positivity)
        _ = ((Finset.Ico (l + 1) i).card : ℝ) * ((1 / (2 : ℝ) ^ FP_ENUM_P) * (502 / 1000 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 160 * ((1 / (2 : ℝ) ^ FP_ENUM_P) * (502 / 1000 : ℝ)) := by
            have hc : ((Finset.Ico (l + 1) i).card : ℝ) ≤ 160 := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : i - (l + 1) ≤ 160)
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (160 * (502 / 1000 : ℝ)) / (2 : ℝ) ^ FP_ENUM_P := by ring
        _ ≤ (81 : ℝ) / (2 : ℝ) ^ FP_ENUM_P := div_le_div_of_nonneg_right (by norm_num) hE_pos.le
    have hsplit : L_hat_loc i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat_loc i t * L t l =
        (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) +
        (L_hat_loc i l - L_hat i l) +
        ∑ t ∈ Finset.Ico (l + 1) i, (L_hat_loc i t - L_hat i t) * L t l := by
      have hs : ∑ t ∈ Finset.Ico (l + 1) i, L_hat_loc i t * L t l =
          (∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) +
          ∑ t ∈ Finset.Ico (l + 1) i, (L_hat_loc i t - L_hat i t) * L t l := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      linarith only [hs]
    rw [hsplit]
    have htri1 := abs_add_le
      ((L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) + (L_hat_loc i l - L_hat i l))
      (∑ t ∈ Finset.Ico (l + 1) i, (L_hat_loc i t - L_hat i t) * L t l)
    have htri2 := abs_add_le
      (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l)
      (L_hat_loc i l - L_hat i l)
    have htri := htri1.trans (add_le_add htri2 le_rfl)
    have hd1 := hdiff_loc i hi l hl
    have hsum83 : (1 : ℝ) / (2 : ℝ) ^ FP_ENUM_P + 1 / (2 : ℝ) ^ FP_ENUM_P + 81 / (2 : ℝ) ^ FP_ENUM_P =
        83 / (2 : ℝ) ^ FP_ENUM_P := by ring
    linarith only [htri, hres_glob, hqP_le, hd1, hsum_diff, hsum83]
  have hsj_eq_sum : ∀ i < q,
      (fpSj (muLoc 46 (fpDualMUQ q MU a) 0) 0 (q - 1 - i) q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P =
      ∑ j ∈ Finset.range i, L_hat_loc i j * u_vec j := fun i hi => by
    unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_bij (fun t _ => q - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
    · intro t1 ht1 t2 ht2 h; rw [Finset.mem_Ico] at ht1 ht2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Ico] at ht
      simp only [L_hat_loc, u_vec, zero_add, show q - 1 - t < i by omega, ite_true,
        show q - 1 - (q - 1 - t) = t by omega, Int.cast_mul]
      ring
  have hfwd_le : ∀ i < m, |fwdSub L u_vec i| ≤ ((123 : Nat) : ℝ) + 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro him
      have hiq : i < q := by omega
      have hpid := dual_perturbation_identity L_hat_loc L u_vec i
      have hwap : |u_vec i + ∑ j ∈ Finset.range i, L_hat_loc i j * u_vec j| ≤ ((123 : Nat) : ℝ) := by
        rw [← hsj_eq_sum i hiq]; exact hw (q - 1 - i) (by omega) (by omega)
      have herr : |∑ l ∈ Finset.range i,
          (L_hat_loc i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat_loc i t * L t l) * fwdSub L u_vec l| ≤ 1 := by
        calc _ ≤ ∑ l ∈ Finset.range i,
              |L_hat_loc i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat_loc i t * L t l| * |fwdSub L u_vec l| := by
              exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
          _ ≤ ∑ _l ∈ Finset.range i, (((83 : ℝ) / (2 : ℝ) ^ FP_ENUM_P) * (((123 : Nat) : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hli := Finset.mem_range.mp hl
              exact mul_le_mul (hres i hiq l hli) (ih l hli (by omega)) (abs_nonneg _) (by positivity)
          _ = (i : ℝ) * (((83 : ℝ) / (2 : ℝ) ^ FP_ENUM_P) * (((123 : Nat) : ℝ) + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 160 * ((83 : ℝ) / (2 : ℝ) ^ FP_ENUM_P) * (((123 : Nat) : ℝ) + 1) := by
              have hi160 : (i : ℝ) ≤ 160 := by exact_mod_cast (by omega : i ≤ 160)
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi160 (by positivity)
          _ ≤ 1 := hE_big
      have hdiff : |fwdSub L u_vec i| ≤ |u_vec i + ∑ j ∈ Finset.range i, L_hat_loc i j * u_vec j| +
          |(u_vec i + ∑ j ∈ Finset.range i, L_hat_loc i j * u_vec j) - fwdSub L u_vec i| := by
        have hrew : fwdSub L u_vec i = (u_vec i + ∑ j ∈ Finset.range i, L_hat_loc i j * u_vec j) +
            (-((u_vec i + ∑ j ∈ Finset.range i, L_hat_loc i j * u_vec j) - fwdSub L u_vec i)) := by ring
        conv_lhs => rw [hrew]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      rw [hpid] at hdiff; linarith only [hdiff, hwap, herr]
  have hsum_L_le : ∀ i < q, i ≤ m →
      |∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l| ≤
        (502 / 1000 : ℝ) * (i : ℝ) * (((123 : Nat) : ℝ) + 1) := fun i hiq him => by
    calc _ ≤ ∑ l ∈ Finset.range i, |L i l| * |fwdSub L u_vec l| := by
          exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
      _ ≤ ∑ _l ∈ Finset.range i, ((502 / 1000 : ℝ) * (((123 : Nat) : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hli := Finset.mem_range.mp hl
          exact mul_le_mul (hL_le i hiq l hli) (hfwd_le l (by omega)) (abs_nonneg _) (by norm_num)
      _ = (i : ℝ) * ((502 / 1000 : ℝ) * (((123 : Nat) : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (502 / 1000 : ℝ) * (i : ℝ) * (((123 : Nat) : ℝ) + 1) := by ring
  have hcap_10200 : ∀ i : Nat, i ≤ q - 1 →
      (((123 : Nat) : ℝ) + 1) + (502 / 1000 : ℝ) * (i : ℝ) * (((123 : Nat) : ℝ) + 1) ≤ 10200 := fun i hi => by
    have hi159 : (i : ℝ) ≤ 159 := by exact_mod_cast (by omega : i ≤ 159)
    norm_num; nlinarith only [hi159]
  intro u hu1 hu2
  set i := q - 1 - u
  have him : i < m := by omega
  have hu_eq : u_vec i = fwdSub L u_vec i + ∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l :=
    (fwdSub_spec L u_vec i).symm
  have habs : |u_vec i| ≤ 10200 := by
    rw [hu_eq]
    exact (abs_add_le _ _).trans ((add_le_add (hfwd_le i him) (hsum_L_le i (by omega) (by omega))).trans (hcap_10200 i (by omega)))
  have hzu : |(z u : ℝ)| ≤ 10200 := by simpa only [u_vec, show q - 1 - i = u by omega] using habs
  have hI : ((z u).natAbs : ℝ) ≤ (10200 : Nat) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; simpa using hzu
  exact Nat.cast_le.mp hI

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

private theorem mkPrimalEnumArith1024 {k lo hi a q : Nat} {Cg : ℚ}
    {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ 148)
    (hCg : Cg ≤ fpParams1024.C_gap) (_hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) :
    (2 : Int) ^ 256 ≤ D a ∧
    D a < (2 : Int) ^ (64 * (FP_L_W - 1)) ∧
    1000 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ (x : Nat → Int), fpRho FP_P MU D a q x < fpRem0 (D a) →
      (∀ t < q, |(x t : ℚ)| < (2 : ℚ) ^ 101) ∧ ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 95) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq160 : q ≤ 160 := by omega
  have hsub : a + q - a = q := by omega
  have hb := lll_bounds1024_gap (by omega) hkN hhi_k hCg hdet0 hrows0 hlat inv hchain
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2 (a + j) (by omega)).1
  have hD_ge : ∀ j < q, (2 : Int) ^ 64 ≤ D (a + j) := fun j hj => by
    have hlo := (hb.2.2.2 (a + j) (by omega)).2.1
    have h64 : ((2 : Int) ^ 64 : ℚ) < (D (a + j) : ℚ) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using (q_pow2_lt (by decide : 64 < 2325)).trans hlo
    exact (Int.cast_lt.mp h64).le
  have hDa_lo : (2 : ℚ) ^ 2325 < (D a : ℚ) := (hb.2.2.2 a (by omega)).2.1
  have hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 4736 := fun j hj =>
    (hb.2.2.2 (a + j) (by omega)).2.2.trans (q_pow2_lt (by decide : 4117 < 4736))
  have hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 4736 := fun j hj => int_lt_pow2_of_rat_lt (hD_up j hj)
  have hgs_ratioQ : ∀ j (hj : j < q), gsSqQ R a (by omega) ≤ (122 : ℚ) ^ 2 * gsSqQ R (a + j) (by omega) := fun j hj => by
    refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by decide) ?_
    have hg := hgslo j hj
    unfold gsLoBound at hg
    simpa only [Nat.cast_ofNat] using hg
  have hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2 := fun j hj => by
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hD_pos j hj
    rw [div_le_iff₀ hDj_Q]
    have h0 := (hb.2.2.1 a (by omega)).2
    have hj_lo := (hb.2.2.1 (a + j) (by omega)).1
    have h0' : (D a : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P := by
      have := mul_le_mul_of_nonneg_right h0 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hj' : (9999999 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + j) : ℚ) := by
      have := mul_le_mul_of_nonneg_right hj_lo h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hgs := hgs_ratioQ j hj
    have hcoef : (10000001 / 10000000 : ℚ) ≤ (1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ) := by norm_num
    have hmul : (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) ≤
        ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * ((122 : ℚ) ^ 2 * gsSqQ R (a + j) (by omega)) :=
      mul_le_mul hcoef hgs (bStar_props R inv.hdet a (by omega)).2.1.le (by positivity)
    calc (D a : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P := h0'
      _ ≤ ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * ((122 : ℚ) ^ 2 * gsSqQ R (a + j) (by omega)) * (2 : ℚ) ^ FP_P :=
          mul_le_mul_of_nonneg_right hmul h2P_pos.le
      _ = (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2 * ((9999999 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P) := by ring
      _ ≤ (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2 * (D (a + j) : ℚ) :=
          mul_le_mul_of_nonneg_left hj' (by positivity)
  have hrt := block104_rtop_and_ratio (by omega) hq160 hD_pos hDa_lo hD_up hratio
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 4737 := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h2 : (D a : ℚ) < (2 : ℚ) ^ 4736 := by simpa only [Nat.add_zero] using hD_up 0 (by omega)
    have h3 : (1001 / 1000 : ℚ) * (D a : ℚ) + 1 < (2 : ℚ) ^ 4737 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 4736 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 4736 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 4736)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
      have h2' := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1001 / 1000)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 4736 + (1 / 2 : ℚ) * (2 : ℚ) ^ 4736 < 2 * (2 : ℚ) ^ 4736 := by
        rw [← add_mul]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (4737 : Nat) = 1 + 4736 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    exact int_lt_pow2_of_rat_lt (h1.trans_lt h3)
  have hsuf_bnd : ∀ (s : Nat) (x : Nat → Int), s ≤ q → fpTailRho FP_P MU D a s q x < fpRem0 (D a) →
      (∀ t, s ≤ t → t < q → |(x t : ℚ)| < (2 : ℚ) ^ 101) ∧
      (∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 95) ∧
      ((502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 101 ∨ s = 0) := by
    intro s x hsq htail
    have hu_suf : ∀ u, s ≤ u → u < q → |(x u : ℚ) + (fpSj MU a u q x : ℚ) / (2 : ℚ) ^ FP_P| ≤ ((123 : Nat) : ℚ) := fun u hu1 hu2 => by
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
      have hsq' : |(x u : ℚ) + (fpSj MU a u q x : ℚ) / P2| ^ 2 ≤ ((123 : Nat) : ℚ) ^ 2 := by
        rw [sq_abs]; exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (hrt.2.2.2 u hu2)
      nlinarith only [hsq', abs_nonneg ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2),
        show (0 : ℚ) ≤ ((123 : Nat) : ℚ) by positivity]
    let q' := q - s
    let x' : Nat → Int := fun i => x (s + i)
    let m' : Nat → Nat → ℚ := fun t i => (MU (a + (s + t)) (a + (s + i)) : ℚ) / (2 : ℚ) ^ FP_P
    have htri := fp_tri_x_bound (q := q') (x := x') (m := m') (U := ((123 : Nat) : ℚ)) (by positivity)
      (fun t i hti htq => fp_mu_abs_le_gap inv (by omega) (by omega))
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
      have h2 := pow_1502_147_le (r := q' - 1 - (t - s)) (by omega)
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt (by norm_num)
    · have h2 : (1502 / 1000 : ℚ) ^ q' ≤ (1502 / 1000 : ℚ) * 100000000000000000000000000 := by
        cases hq' : q' with
        | zero => norm_num
        | succ m => rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_1502_147_le (by omega)) (by norm_num)
      exact hgeom.trans (by linarith only [h2])
    · by_cases hs0 : s = 0
      · exact Or.inr hs0
      · left
        have hmul : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤
            ((123 : Nat) : ℚ) * ((1502 / 1000 : ℚ) ^ q' - 1) := by
          have h := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℚ) ≤ 502 / 1000)
          rwa [mul_div_cancel₀ _ (by norm_num : (502 / 1000 : ℚ) ≠ 0)] at h
        have h2 := pow_1502_147_le (r := q') (by omega)
        linarith only [hmul, h2]
  have h1000_rem0 : 1000 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    calc 1000 * fpRem0 (D a) < 1024 * (2 : Int) ^ 4737 := by
          have hpos : 0 < fpRem0 (D a) := lt_trans (hD_pos 0 (by omega)) (fpRem0_gt (hD_pos 0 (by omega)))
          exact lt_trans (by linarith only [hpos]) (mul_lt_mul_of_pos_left hrem0_lt (by decide))
      _ = (2 : Int) ^ 4747 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  have hDa_ge256 : (2 : Int) ^ 256 ≤ D a := by
    have h256 : ((2 : Int) ^ 256 : ℚ) < (D a : ℚ) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using (q_pow2_lt (by decide : 256 < 2325)).trans hDa_lo
    exact (Int.cast_lt.mp h256).le
  have hDa_lt_w : D a < (2 : Int) ^ (64 * (FP_L_W - 1)) :=
    lt_trans (by simpa only [Nat.add_zero] using hD_up_I 0 (by omega)) (int_pow2_lt (by decide))
  refine ⟨hDa_ge256, hDa_lt_w, h1000_rem0, fun x hrho => by
    have htail : fpTailRho FP_P MU D a 0 q x < fpRem0 (D a) := by simpa [fpRho] using hrho
    have hs := hsuf_bnd 0 x (Nat.zero_le q) htail
    exact ⟨fun t ht => hs.1 t (Nat.zero_le t) ht, by simpa only [Nat.Ico_zero_eq_range] using hs.2.1⟩⟩

private theorem mkDualSetupOnly1024 {k lo hi a q : Nat} {Cg : ℚ}
    {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hCg : Cg ≤ fpParams1024.C_gap) (_hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    DualSetupArithOk MU D a q ∧
    (∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P) ∧
    (∀ i < q, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 94 * (2 : Int) ^ FP_P) ∧
    fpDualDQ q D a 0 = (2 : Int) ^ FP_P ∧
    (∀ r < q, 0 < fpDualDQ q D a r ∧
      (2 : Int) ^ 64 ≤ fpDualDQ q D a r ∧
      (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 4736 ∧
      (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤
        (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq160 : q ≤ 160 := hqK
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_R : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hb := lll_bounds1024_gap (by omega) hkN hhi_k hCg hdet0 hrows0 hlat inv hchain
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2 (a + j) (by omega)).1
  have hmu_I : ∀ i < q, ∀ j < i, |MU (a + i) (a + j)| ≤ (2 : Int) ^ FP_P := fun i hiq j hj => by
    have h1 := fp_mu_abs_le_gap inv (show a + i < hi by omega) (show a + j < a + i by omega)
    have h2 : |(MU (a + i) (a + j) : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      exact h1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (502 / 1000 : ℚ) ≤ 1) h2P_pos.le)
    have h3 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (((2 : Int) ^ FP_P : Int) : ℚ) := by
      rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
    exact Int.cast_le.mp h3
  have hmu_R : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P := fun i hiq j hj => by
    have h1 := fp_mu_abs_le_gap inv (show a + i < hi by omega) (show a + j < a + i by omega)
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
  have hLinv_le : ∀ i < q, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 94 * (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := hLinv_R i hi j hj
    rw [hP_castR] at h1
    have hsub_lt : (1503 / 1000 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 94 := by
      have h301 := pow_1503_1000_159_lt_R (r := i - j) (by omega)
      linarith only [h301]
    have h2 : ((1503 / 1000 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) < (2 : ℝ) ^ 94 * (P2I : ℝ) :=
      mul_lt_mul_of_pos_right hsub_lt h2P_R
    have h3 : ((|fpDualLInv MU a i j| : Int) : ℝ) < (((2 : Int) ^ 94 * P2I : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact h1.trans_lt h2
    rw [← hP2I_eq]; exact Int.cast_lt.mp h3
  have hDD0 : fpDualDQ q D a 0 = (2 : Int) ^ FP_P := by
    unfold fpDualDQ
    have hpos := hD_pos (q - 1) (by omega)
    rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']
  have hDD_lo_hi : ∀ r < q, 0 < fpDualDQ q D a r ∧
      (2 : Int) ^ 64 ≤ fpDualDQ q D a r ∧
      (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 4736 ∧
      (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤ (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2 := fun r hr => by
    set j := q - 1 - r
    have hj : j < q := by omega
    have hDj_pos := hD_pos j hj
    have hDlast_pos := hD_pos (q - 1) (by omega)
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hDj_pos
    have hDlast_Q : (0 : ℚ) < (D (a + (q - 1)) : ℚ) := by exact_mod_cast hDlast_pos
    have hgs_rat : gsSqQ R (a + j) (by omega) ≤ (122 : ℚ) ^ 2 * gsSqQ R (a + (q - 1)) (by omega) := by
      refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by decide) ?_
      have hg := hgslo r hr
      unfold gsLoBound at hg
      simpa only [j, Nat.cast_ofNat] using hg
    have hrat_D : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) ≤ (10000001 / 9999999 : ℚ) * (122 : ℚ) ^ 2 := by
      rw [div_le_iff₀ hDlast_Q]
      have h1 := (hb.2.2.1 (a + j) (by omega)).2
      have h2 := (hb.2.2.1 (a + (q - 1)) (by omega)).1
      have h1' : (D (a + j) : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := by
        have := mul_le_mul_of_nonneg_right h1 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      have h2' : (9999999 / 10000000 : ℚ) * gsSqQ R (a + (q - 1)) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + (q - 1)) : ℚ) := by
        have := mul_le_mul_of_nonneg_right h2 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      calc (D (a + j) : ℚ)
          ≤ (10000001 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := h1'
        _ ≤ (10000001 / 10000000 : ℚ) * ((122 : ℚ) ^ 2 * gsSqQ R (a + (q - 1)) (by omega)) * (2 : ℚ) ^ FP_P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs_rat (by norm_num)) h2P_pos.le
        _ = (10000001 / 9999999 : ℚ) * (122 : ℚ) ^ 2 * ((9999999 / 10000000 : ℚ) * gsSqQ R (a + (q - 1)) (by omega) * (2 : ℚ) ^ FP_P) := by ring
        _ ≤ (10000001 / 9999999 : ℚ) * (122 : ℚ) ^ 2 * (D (a + (q - 1)) : ℚ) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
    have hD_div_up : (D (a + (q - 1)) : ℚ) / (D (a + j) : ℚ) < (2 : ℚ) ^ 1792 := by
      rw [div_lt_iff₀ hDj_Q]
      have h1 := (hb.2.2.2 (a + (q - 1)) (by omega)).2.2
      have h2 := (hb.2.2.2 (a + j) (by omega)).2.1
      calc (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 4117 := h1
        _ = (2 : ℚ) ^ 1792 * (2 : ℚ) ^ 2325 := by rw [← pow_add]
        _ < (2 : ℚ) ^ 1792 * (D (a + j) : ℚ) := mul_lt_mul_of_pos_left h2 (by positivity)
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
    have hdd_up : (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 4736 := by
      calc (fpDualDQ q D a r : ℚ)
          ≤ ((D (a + (q - 1)) : ℚ) / (D (a + j) : ℚ)) * (2 : ℚ) ^ FP_P := by rwa [div_mul_eq_mul_div]
        _ < (2 : ℚ) ^ 1792 * (2 : ℚ) ^ 2944 := mul_lt_mul_of_pos_right hD_div_up h2P_pos
        _ = (2 : ℚ) ^ 4736 := by rw [← pow_add]
    have hdd_lo : (2 : ℚ) ^ 2924 < (fpDualDQ q D a r : ℚ) := by
      have h1 : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 19 :=
        hrat_D.trans_lt (by norm_num)
      have h2 : (2 : ℚ) ^ 2925 < (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
        rw [lt_div_iff₀ hDj_Q]
        have h3 := mul_lt_mul_of_pos_left h1 hDlast_Q
        rw [mul_div_cancel₀ _ hDlast_Q.ne'] at h3
        have h4 : (2 : ℚ) ^ 2925 * (D (a + j) : ℚ) < (2 : ℚ) ^ 2925 * ((2 : ℚ) ^ 19 * (D (a + (q - 1)) : ℚ)) :=
          mul_lt_mul_of_pos_left (by linarith only [h3]) (by positivity)
        have h5 : (2 : ℚ) ^ 2925 * ((2 : ℚ) ^ 19 * (D (a + (q - 1)) : ℚ)) = (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 2944 := by
          rw [← mul_assoc, ← pow_add, mul_comm]
        exact h4.trans_eq h5
      have h6 : (2 : ℚ) ^ 2924 + 1 ≤ (2 : ℚ) ^ 2925 := by
        rw [show (2925 : Nat) = 1 + 2924 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
      exact (lt_sub_iff_add_lt.mpr (h6.trans_lt h2)).trans hdd_ge
    have hdd_pos : 0 < fpDualDQ q D a r := Int.cast_pos.mp (lt_trans (by positivity) hdd_lo)
    have hdd_ge64 : (2 : Int) ^ 64 ≤ fpDualDQ q D a r := by
      have h64 : ((2 : Int) ^ 64 : ℚ) < (fpDualDQ q D a r : ℚ) := by
        simpa only [Int.cast_pow, Int.cast_ofNat] using (q_pow2_lt (by decide : 64 < 2924)).trans hdd_lo
      exact (Int.cast_lt.mp h64).le
    have hdd_rat : (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤ (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2 := by
      have hdd_Q : (0 : ℚ) < (fpDualDQ q D a r : ℚ) := by exact_mod_cast hdd_pos
      rw [div_le_iff₀ hdd_Q, hDD0]
      have h1_tiny : (1 : ℚ) ≤ (1 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have h1 : (10000000 : ℚ) ≤ (2 : ℚ) ^ 2924 :=
          (by norm_num : (10000000 : ℚ) ≤ (2 : ℚ) ^ 24).trans (q_pow2_le (by decide))
        have hquot_gt : (10000000 : ℚ) < (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) :=
          h1.trans_lt (hdd_lo.trans_le hdd_le)
        linarith only [hquot_gt]
      have hdd_lo2 : (9999999 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤ (fpDualDQ q D a r : ℚ) := by
        linarith only [hdd_ge, h1_tiny]
      have hinv_rat : (2 : ℚ) ^ FP_P ≤ (10000001 / 9999999 : ℚ) * (122 : ℚ) ^ 2 *
          ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have hstep := mul_le_mul_of_nonneg_right hrat_D (div_nonneg (mul_nonneg hDlast_Q.le h2P_pos.le) hDj_Q.le)
        have hcancel : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) =
            (2 : ℚ) ^ FP_P := by field_simp [hDj_Q.ne', hDlast_Q.ne']
        rwa [hcancel] at hstep
      have hcoef : (10000001 / 9999999 : ℚ) ≤ (1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ) := by norm_num
      have hmul : (10000001 / 9999999 : ℚ) * (122 : ℚ) ^ 2 * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤
          (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2 * (fpDualDQ q D a r : ℚ) := by
        calc _ ≤ ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * (122 : ℚ) ^ 2 *
                ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
          _ = (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2 *
                ((9999999 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ))) := by ring
          _ ≤ (1000001 / 999999 : ℚ) * (122 : ℚ) ^ 2 * (fpDualDQ q D a r : ℚ) :=
              mul_le_mul_of_nonneg_left hdd_lo2 (by positivity)
      rw [Int.cast_pow, Int.cast_ofNat]
      exact hinv_rat.trans hmul
    exact ⟨hdd_pos, hdd_ge64, hdd_up, hdd_rat⟩
  have hFP_P_eq : FP_P = 2944 := rfl
  have hprod_div_le : ∀ i < q, ∀ j < i, ∀ t, j < t → t < i →
      |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 3038 := fun i hi j hj t ht1 ht2 => by
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    have h1 := hLinv_le i hi t ht2
    have h2 := hmu_I t (by omega) j ht1
    have hmul : |fpDualLInv MU a i t * MU (a + t) (a + j)| < (2 : Int) ^ 3038 * (2 : Int) ^ FP_P := by
      rw [abs_mul]
      calc |fpDualLInv MU a i t| * |MU (a + t) (a + j)|
          ≤ |fpDualLInv MU a i t| * (2 : Int) ^ FP_P := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ < (2 : Int) ^ 94 * (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := mul_lt_mul_of_pos_right h1 hdiv_pos
        _ = (2 : Int) ^ 3038 * (2 : Int) ^ FP_P := by rw [← pow_add, show 94 + FP_P = 3038 by decide]
    have hab := abs_lt.mp hmul
    have hhi : (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P < (2 : Int) ^ 3038 :=
      (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr hab.2
    have hlo : -((2 : Int) ^ 3038) ≤ (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P := by
      have hge : (-((2 : Int) ^ 3038)) * (2 : Int) ^ FP_P ≤ fpDualLInv MU a i t * MU (a + t) (a + j) := by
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
      have h1 : D (a + (q - 1)) < (2 : Int) ^ 4117 := int_lt_pow2_of_rat_lt (hb.2.2.2 (a + (q - 1)) (by omega)).2.2
      rw [hFP_P_eq]
      calc D (a + (q - 1)) * (2 : Int) ^ 2944 < (2 : Int) ^ 4117 * (2 : Int) ^ 2944 :=
            mul_lt_mul_of_pos_right h1 (pow_pos (by decide) 2944)
        _ = (2 : Int) ^ 7061 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hDualD_fit := fun r hr => lt_trans (int_lt_pow2_of_rat_lt (hDD_lo_hi r hr).2.2.1) (int_pow2_lt (by decide))
    hLInv_fit_MU := fun i hi j hj =>
      lt_trans (lt_of_lt_of_eq (hLinv_le i hi j hj) (by rw [← pow_add])) (int_pow2_lt (by decide))
    hProd_fit := fun i hi j hj t ht1 ht2 =>
      (hprod_div_le i hi j hj t ht1 ht2).trans_lt (int_pow2_lt (by decide))
    hAcc_fit := fun i hi j hj m hm1 hm2 => by
      calc |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P|
          ≤ |MU (a + i) (a + j)| + ∑ t ∈ Finset.Ico (j + 1) m, |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ (2 : Int) ^ FP_P + ∑ _t ∈ Finset.Ico (j + 1) m, (2 : Int) ^ 3038 :=
            add_le_add (hmu_I i hi j hj) (Finset.sum_le_sum fun t ht =>
              hprod_div_le i hi j hj t (Finset.mem_Ico.mp ht).1 (by have := (Finset.mem_Ico.mp ht).2; omega))
        _ ≤ (2 : Int) ^ 3038 + 160 * (2 : Int) ^ 3038 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hFP_P_eq]
            exact add_le_add (pow_le_pow_right₀ (by decide) (by decide))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m - (j + 1) ≤ 160 by omega)) (by positivity))
        _ = 161 * (2 : Int) ^ 3038 := by generalize (2 : Int) ^ 3038 = v; ring
        _ < (2 : Int) ^ 8 * (2 : Int) ^ 3038 := mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 3038)
        _ = (2 : Int) ^ 3046 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  }
  exact ⟨hds_ok, hmu_R, hLinv_le, hDD0, hDD_lo_hi⟩

private theorem mkDualSetupAndEnumArith1024 {k lo hi a q : Nat} {Cg : ℚ}
    {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hCg : Cg ≤ fpParams1024.C_gap) (hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    DualSetupArithOk MU D a q ∧
    (∀ j < q, 0 < fpDualDQ q D a j) ∧
    (∀ i j, i < q → j < i → |fpDualMUQ q MU a i j| < (2 : Int) ^ (FP_P + 95)) ∧
    (∀ r < q, ∀ z : Nat → Int,
      (∀ u, r < u → u < q → |(z u : ℝ) + (fpSj (muLoc 46 (fpDualMUQ q MU a) 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 123) →
      ∀ u, r < u → u < q → (z u).natAbs ≤ 10200) ∧
    (∀ r < q, ∀ z : Nat → Int,
      (∀ u, r < u → u < q → |(z u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ 123) →
      ∀ u, r < u → u < q → (z u).natAbs ≤ 10200) ∧
    1000 * fpRem0 (fpDualDQ q D a 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    1000 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ z : Nat → Int, fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z < fpRem0 (fpDualDQ q D a 0) →
      ∀ t < q, (z t).natAbs ≤ 10200) := by
  have hFP_P_eq : FP_P = 2944 := rfl
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  obtain ⟨hds_ok, hmu_R, hLinv_le, hDD0, hDD_lo_hi⟩ :=
    mkDualSetupOnly1024 hk2 hkN hq2 hqK hCg hlo_a haq_hi hhi_k hdet0 hrows0 hlat inv hchain hgslo
  have hDD0_lo : (2 : ℚ) ^ 2325 < (fpDualDQ q D a 0 : ℚ) := by
    rw [hDD0, Int.cast_pow, Int.cast_ofNat]; exact q_pow2_lt (by decide)
  have h1000_dd0 : 1000 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) := by
    rw [hDD0, hFP_P_eq]
    calc 1000 * (2 : Int) ^ 2944 < (2 : Int) ^ 10 * (2 : Int) ^ 2944 := mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 2944)
      _ = (2 : Int) ^ 2954 := by rw [← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  have h1000_rem0 : 1000 * fpRem0 (fpDualDQ q D a 0) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    have hrem_le : fpRem0 (fpDualDQ q D a 0) ≤ 2 * fpDualDQ q D a 0 := by
      unfold fpRem0
      have hpos : 0 < fpDualDQ q D a 0 := (hDD_lo_hi 0 (by omega)).1
      have h1 : (1001 * fpDualDQ q D a 0) / 1000 ≤ 2 * fpDualDQ q D a 0 - 1 := by
        have hlt : 1001 * fpDualDQ q D a 0 < (2 * fpDualDQ q D a 0) * 1000 := by omega
        have := (Int.ediv_lt_iff_lt_mul (by decide : (0 : Int) < 1000)).mpr hlt
        omega
      omega
    calc 1000 * fpRem0 (fpDualDQ q D a 0)
        ≤ 2000 * fpDualDQ q D a 0 := by omega
      _ < (2 : Int) ^ 11 * (2 : Int) ^ 2944 := by
          rw [hDD0, hFP_P_eq]; exact mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 2944)
      _ = (2 : Int) ^ 2955 := by rw [← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  have hDMU_bnd : ∀ i j, i < q → j < i → |fpDualMUQ q MU a i j| < (2 : Int) ^ (FP_P + 95) := fun i j hi hj => by
    unfold fpDualMUQ
    have h1 := hLinv_le (q - 1 - j) (by omega) (q - 1 - i) (by omega)
    have h2 : (2 : Int) ^ 94 * (2 : Int) ^ FP_P < (2 : Int) ^ (FP_P + 95) := by
      rw [← pow_add, show 94 + FP_P = FP_P + 94 by omega]
      exact int_pow2_lt (by omega)
    exact lt_trans h1 h2
  have hsuf_loc : ∀ r < q, ∀ z : Nat → Int,
      (∀ u, r < u → u < q → |(z u : ℝ) + (fpSj (muLoc 46 (fpDualMUQ q MU a) 0) 0 u q z : ℝ) / (2 : ℝ) ^ FP_ENUM_P| ≤ 123) →
      ∀ u, r < u → u < q → (z u).natAbs ≤ 10200 := fun r hr z hw u hu1 hu2 =>
    dual_suffix_bounds_loc hq2 hqK (by omega : r + 1 ≤ q) hmu_R
      (fun v hv1 hv2 => by simpa using hw v (by omega) hv2) u (by omega) hu2
  have hsuf_glob : ∀ r < q, ∀ z : Nat → Int,
      (∀ u, r < u → u < q → |(z u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ 123) →
      ∀ u, r < u → u < q → (z u).natAbs ≤ 10200 := fun r hr z hw u hu1 hu2 =>
    (dual_suffix_and_sj_bounds hq2 hqK (by omega : r + 1 ≤ q) hmu_R
      (fun v hv1 hv2 => by simpa using hw v (by omega) hv2)).1 u (by omega) hu2
  have hrt := block104_rtop_and_ratio (D := fpDualDQ q D a) (a := 0) (q := q) (by omega) hqK
    (fun j hj => by simpa only [zero_add] using (hDD_lo_hi j hj).1) hDD0_lo
    (fun j hj => by simpa only [zero_add] using (hDD_lo_hi j hj).2.2.1)
    (fun j hj => by simpa only [zero_add] using (hDD_lo_hi j hj).2.2.2)
  have hrho_10200 : ∀ z : Nat → Int,
      fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z < fpRem0 (fpDualDQ q D a 0) →
      ∀ t < q, (z t).natAbs ≤ 10200 := fun z hrho => by
    have hw0 : ∀ u, 0 ≤ u → u < q →
        |(z u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((123 : Nat) : ℝ) := fun u hu1 hu2 => by
      have hDu_pos := (hDD_lo_hi u hu2).1
      have hDu_Q : (0 : ℚ) < (fpDualDQ q D a u : ℚ) := by exact_mod_cast hDu_pos
      have hterm_le : fpTerm FP_P (fpDualDQ q D a u) (fpSj (fpDualMUQ q MU a) 0 u q z) (z u) ≤
          fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z := by
        unfold fpRho fpTailRho
        have h := Finset.single_le_sum (s := Finset.Ico 0 q)
          (f := fun j => fpTerm FP_P (fpDualDQ q D a (0 + j)) (fpSj (fpDualMUQ q MU a) 0 j q z) (z j))
          (fun j hj => fpTerm_nonneg (by simpa only [zero_add] using (hDD_lo_hi j (Finset.mem_Ico.mp hj).2).1))
          (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
        simpa only [zero_add] using h
      have hterm_lt : (fpTerm FP_P (fpDualDQ q D a u) (fpSj (fpDualMUQ q MU a) 0 u q z) (z u) : ℚ) <
          (fpRem0 (fpDualDQ q D a 0) : ℚ) := by exact_mod_cast lt_of_le_of_lt hterm_le hrho
      have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj (fpDualMUQ q MU a) 0 u q z) (xr := z u) hDu_pos).1
      set P2 : ℚ := (2 : ℚ) ^ FP_P
      have h1 : ((z u : ℚ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℚ) / P2) ^ 2 * ((fpDualDQ q D a u : ℚ) / P2) <
          ((fpRem0 (fpDualDQ q D a 0) : ℚ) + (fpDualDQ q D a u : ℚ) / P2 + 1) / P2 := by
        have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
        have hsp : ((fpRem0 (fpDualDQ q D a 0) : ℚ) + (fpDualDQ q D a u : ℚ) / P2 + 1) / P2 =
            (fpRem0 (fpDualDQ q D a 0) : ℚ) / P2 + ((fpDualDQ q D a u : ℚ) / P2 + 1) / P2 := by ring
        linarith only [htb, hlt, hsp]
      have h2 : ((z u : ℚ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℚ) / P2) ^ 2 * (fpDualDQ q D a u : ℚ) <
          (fpRem0 (fpDualDQ q D a 0) : ℚ) + (fpDualDQ q D a u : ℚ) / P2 + 1 := by
        have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
        rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
      have hsq' : |(z u : ℚ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℚ) / P2| ^ 2 ≤ ((123 : Nat) : ℚ) ^ 2 := by
        rw [sq_abs]
        exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (by simpa only [zero_add] using hrt.2.2.2 u hu2)
      have hQ : |(z u : ℚ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℚ) / P2| ≤ ((123 : Nat) : ℚ) := by
        nlinarith only [hsq', abs_nonneg ((z u : ℚ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℚ) / P2),
          show (0 : ℚ) ≤ ((123 : Nat) : ℚ) by positivity]
      have hR := Rat.cast_le (K := ℝ).mpr hQ
      simpa only [P2, Rat.cast_abs, Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P,
        Rat.cast_natCast] using hR
    exact fun t ht => (dual_suffix_and_sj_bounds hq2 hqK (Nat.zero_le q) hmu_R hw0).1 t (Nat.zero_le t) ht
  exact ⟨hds_ok, fun j hj => (hDD_lo_hi j hj).1, hDMU_bnd, hsuf_loc, hsuf_glob, h1000_rem0, h1000_dd0, hrho_10200⟩

private theorem primal_hprec1024 {k : Nat} {Cg : ℚ} (hkN : k ≤ 1024)
    (hCg_nn : 0 ≤ Cg) (hCg : Cg ≤ fpParams1024.C_gap) :
    let eps8 : ℝ := (Cg : ℝ) * 100 * ((163 / 50 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
    let du : ℝ := 4 * (((2 : ℚ) ^ 102 : ℚ) : ℝ) * eps8
    let rat : ℝ := (((2 : ℚ) ^ 1172 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 618 : ℚ) : ℝ)
    (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
      (1 + eps8) * rat * du ^ 2 +
      (2 * (((2 : ℚ) ^ 1172 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 618 : ℚ) : ℝ))) ≤
      (1 / 20000 : ℝ) := by
  intro eps8 du rat
  let eps8Q : ℚ := Cg * 100 * ((163 / 50 : ℚ) ^ k / (2 : ℚ) ^ FP_P)
  let duQ : ℚ := 4 * (2 : ℚ) ^ 102 * eps8Q
  let ratQ : ℚ := (2 : ℚ) ^ 1172 / (1 / (2 : ℚ) ^ 618)
  have hP_val : FP_P = 2944 := rfl
  have hQ160 : FP_MAX_Q = 160 := rfl
  have hC_le : Cg ≤ (2 : ℚ) ^ 84 := hCg.trans (q_pow2_le (by decide))
  have hratQ : ratQ = (2 : ℚ) ^ 1790 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 1106 := by
    dsimp only [eps8Q]; rw [hP_val, mul_div_assoc']
    have h8 : 100 * (163 / 50 : ℚ) ^ k ≤ (2 : ℚ) ^ 1754 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hkN) (by norm_num)).trans pow_163_50_N_mul100_tight
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Cg * 100 * (163 / 50 : ℚ) ^ k * (2 : ℚ) ^ 1106
        = Cg * (100 * (163 / 50 : ℚ) ^ k) * (2 : ℚ) ^ 1106 := by ring
      _ ≤ (2 : ℚ) ^ 84 * (2 : ℚ) ^ 1754 * (2 : ℚ) ^ 1106 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC_le h8 (by positivity) (by positivity)) (by positivity)
      _ = 1 * (2 : ℚ) ^ 2944 := by rw [one_mul, ← pow_add, ← pow_add]
  have heps_1 : eps8Q ≤ 1 := heps_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hdu_nn : 0 ≤ duQ := by dsimp only [duQ, eps8Q]; positivity
  have hdu_le : duQ ≤ 1 / (2 : ℚ) ^ 1002 := by
    dsimp only [duQ]
    calc 4 * (2 : ℚ) ^ 102 * eps8Q
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 102 * (1 / (2 : ℚ) ^ 1106) := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num]
          exact mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 104 / (2 : ℚ) ^ 1106 := by rw [← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 1002 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : eps8Q ≤ 1 / (2 : ℚ) ^ 30 :=
    heps_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + eps8Q) * (2 : ℚ) ^ 895 * duQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + eps8Q) * (2 : ℚ) ^ 895 * duQ
        ≤ 2 * 2 * (2 : ℚ) ^ 895 * (1 / (2 : ℚ) ^ 1002) := by
          apply mul_le_mul _ hdu_le hdu_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 897 / (2 : ℚ) ^ 1002 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 105 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + eps8Q) * ratQ * duQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + eps8Q) * (2 : ℚ) ^ 1790 * duQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 1790 * (1 / (2 : ℚ) ^ 1002) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hdu_nn hdu_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 1791 / (2 : ℚ) ^ 2004 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 1790 = (2 : ℚ) ^ 1791 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 213 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (2 * (2 : ℚ) ^ 1172 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 618)) ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hP_val]
    have hden : (2 : ℚ) ^ 2944 * (1 / (2 : ℚ) ^ 618) = (2 : ℚ) ^ 2326 := by
      rw [show (2944 : Nat) = 2326 + 618 by decide, pow_add, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
    rw [hden]
    have hnum : 2 * (2 : ℚ) ^ 1172 + 1 ≤ (2 : ℚ) ^ 1174 := by
      have h2a : (2 : ℚ) * (2 : ℚ) ^ 1172 = (2 : ℚ) ^ 1173 := by rw [← pow_succ']
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1173 := one_le_pow₀ (by norm_num)
      rw [h2a, show (1174 : Nat) = 1 + 1173 by decide, pow_add, pow_one, two_mul]
      exact add_le_add le_rfl h1
    calc (2 * (2 : ℚ) ^ 1172 + 1) / (2 : ℚ) ^ 2326
        ≤ (2 : ℚ) ^ 1174 / (2 : ℚ) ^ 2326 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 1152 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (FP_MAX_Q : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 895 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 1172 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 618))) ≤ (1 / 20000 : ℚ) := by
    rw [hQ160]
    have hsum : eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 895 * duQ + (1 + eps8Q) * ratQ * duQ ^ 2 +
        (2 * (2 : ℚ) ^ 1172 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 618)) ≤ 4 / (2 : ℚ) ^ 30 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (160 : ℚ) * _ ≤ (160 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 20000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 895 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 1790 = ((2 : ℚ) ^ 895) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, rat_cast_pow2]
  have hdu_R : (duQ : ℝ) = du := by
    dsimp only [duQ, du]; rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hdu2_R : (((duQ ^ 2 : ℚ) : ℝ)) = du ^ 2 := by rw [Rat.cast_pow, hdu_R]
  have hterm2_R : (((2 * (1 + eps8Q) * (2 : ℚ) ^ 895 * duQ : ℚ) : ℝ)) =
      2 * (1 + eps8) * Real.sqrt rat * du := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        heps_R, hdu_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + eps8Q) * ratQ * duQ ^ 2 : ℚ) : ℝ)) = (1 + eps8) * rat * du ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, heps_R, hrat_R, hdu2_R]
  have hterm4_R : ((((2 * (2 : ℚ) ^ 1172 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 618)) : ℚ) : ℝ)) =
      (2 * (((2 : ℚ) ^ 1172 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 618 : ℚ) : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_mul, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 20000 : ℚ) : ℝ)) = (1 / 20000 : ℝ) := by norm_num
  have hlhs_R : ((((FP_MAX_Q : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 895 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 1172 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 618))) : ℚ) : ℝ)) =
      (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
        (1 + eps8) * rat * du ^ 2 +
        (2 * (((2 : ℚ) ^ 1172 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 618 : ℚ) : ℝ))) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        heps_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

private theorem dual_hprec1024 {k : Nat} {Cg : ℚ} (hkN : k ≤ 1024)
    (hCg_nn : 0 ≤ Cg) (hCg : Cg ≤ fpParams1024.C_gap) :
    let eps8 : ℝ := (Cg : ℝ) * 100 * ((163 / 50 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
    let epsD : ℝ := 3 * eps8 + (14884 : ℝ) / (2 : ℝ) ^ FP_P
    let rat : ℝ := (((2 : ℚ) ^ 1172 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 618 : ℚ) : ℝ)
    let C_d : ℝ := (2 : ℝ) ^ 114 * eps8
    (FP_MAX_Q : ℝ) * (epsD +
      2 * (1 + epsD) * Real.sqrt rat * C_d +
      (1 + epsD) * rat * C_d ^ 2 +
      (14884 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) ≤ (1 / 20000 : ℝ) := by
  intro eps8 epsD rat C_d
  let eps8Q : ℚ := Cg * 100 * ((163 / 50 : ℚ) ^ k / (2 : ℚ) ^ FP_P)
  let epsDQ : ℚ := 3 * eps8Q + (14884 : ℚ) / (2 : ℚ) ^ FP_P
  let ratQ : ℚ := (2 : ℚ) ^ 1172 / (1 / (2 : ℚ) ^ 618)
  let C_dQ : ℚ := (2 : ℚ) ^ 114 * eps8Q
  have hP_val : FP_P = 2944 := rfl
  have hQ160 : FP_MAX_Q = 160 := rfl
  have hC_le : Cg ≤ (2 : ℚ) ^ 84 := hCg.trans (q_pow2_le (by decide))
  have hratQ : ratQ = (2 : ℚ) ^ 1790 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 1106 := by
    dsimp only [eps8Q]; rw [hP_val, mul_div_assoc']
    have h8 : 100 * (163 / 50 : ℚ) ^ k ≤ (2 : ℚ) ^ 1754 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hkN) (by norm_num)).trans pow_163_50_N_mul100_tight
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Cg * 100 * (163 / 50 : ℚ) ^ k * (2 : ℚ) ^ 1106
        = Cg * (100 * (163 / 50 : ℚ) ^ k) * (2 : ℚ) ^ 1106 := by ring
      _ ≤ (2 : ℚ) ^ 84 * (2 : ℚ) ^ 1754 * (2 : ℚ) ^ 1106 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC_le h8 (by positivity) (by positivity)) (by positivity)
      _ = 1 * (2 : ℚ) ^ 2944 := by rw [one_mul, ← pow_add, ← pow_add]
  have h11_le : (14884 : ℚ) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 1106 := by
    rw [hP_val, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (14884 : ℚ) * (2 : ℚ) ^ 1106 ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 1106 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1120 := by rw [← pow_add]
      _ ≤ 1 * (2 : ℚ) ^ 2944 := by rw [one_mul]; exact q_pow2_le (by decide)
  have hepsD_le : epsDQ ≤ 1 / (2 : ℚ) ^ 1104 := by
    dsimp only [epsDQ]
    have h1 : 3 * eps8Q + (14884 : ℚ) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 1106 := by
      have h3 : 3 * eps8Q ≤ 3 / (2 : ℚ) ^ 1106 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left heps_le (by norm_num : (0 : ℚ) ≤ 3)
      calc 3 * eps8Q + (14884 : ℚ) / (2 : ℚ) ^ FP_P
          ≤ 3 / (2 : ℚ) ^ 1106 + 1 / (2 : ℚ) ^ 1106 := add_le_add h3 h11_le
        _ = 4 / (2 : ℚ) ^ 1106 := by rw [← add_div]; norm_num
    have h2 : (4 : ℚ) / (2 : ℚ) ^ 1106 = 1 / (2 : ℚ) ^ 1104 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
    exact h1.trans_eq h2
  have hepsD_1 : epsDQ ≤ 1 := hepsD_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hCd_nn : 0 ≤ C_dQ := by dsimp only [C_dQ, eps8Q]; positivity
  have hCd_le : C_dQ ≤ 1 / (2 : ℚ) ^ 992 := by
    dsimp only [C_dQ]
    calc (2 : ℚ) ^ 114 * eps8Q ≤ (2 : ℚ) ^ 114 * (1 / (2 : ℚ) ^ 1106) := mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 114 / (2 : ℚ) ^ 1106 := by rw [mul_one_div]
      _ = 1 / (2 : ℚ) ^ 992 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : epsDQ ≤ 1 / (2 : ℚ) ^ 30 :=
    hepsD_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + epsDQ) * (2 : ℚ) ^ 895 * C_dQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + epsDQ) * (2 : ℚ) ^ 895 * C_dQ
        ≤ 2 * 2 * (2 : ℚ) ^ 895 * (1 / (2 : ℚ) ^ 992) := by
          apply mul_le_mul _ hCd_le hCd_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 897 / (2 : ℚ) ^ 992 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 95 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + epsDQ) * ratQ * C_dQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + epsDQ) * (2 : ℚ) ^ 1790 * C_dQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 1790 * (1 / (2 : ℚ) ^ 992) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hCd_nn hCd_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 1791 / (2 : ℚ) ^ 1984 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 1790 = (2 : ℚ) ^ 1791 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 193 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (14884 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ, hP_val]
    have hnum : (14884 : ℚ) * (2 * (2 : ℚ) ^ 1790 + 1) ≤ (2 : ℚ) ^ 1806 := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1791 := one_le_pow₀ (by norm_num)
      have h2 : 2 * (2 : ℚ) ^ 1790 + 1 ≤ (2 : ℚ) ^ 1792 := by
        have h2a : (2 : ℚ) * (2 : ℚ) ^ 1790 = (2 : ℚ) ^ 1791 := by rw [← pow_succ']
        rw [h2a, show (1792 : Nat) = 1 + 1791 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl h1
      calc (14884 : ℚ) * (2 * (2 : ℚ) ^ 1790 + 1)
          ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 1792 := mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 1806 := by rw [← pow_add]
    calc (14884 : ℚ) * (2 * (2 : ℚ) ^ 1790 + 1) / (2 : ℚ) ^ 2944
        ≤ (2 : ℚ) ^ 1806 / (2 : ℚ) ^ 2944 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 1138 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (FP_MAX_Q : ℚ) * (epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 895 * C_dQ +
      (1 + epsDQ) * ratQ * C_dQ ^ 2 +
      (14884 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P) ≤ (1 / 20000 : ℚ) := by
    rw [hQ160]
    have hsum : epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 895 * C_dQ +
        (1 + epsDQ) * ratQ * C_dQ ^ 2 +
        (14884 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 30 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (160 : ℚ) * _ ≤ (160 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 20000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 895 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 1790 = ((2 : ℚ) ^ 895) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, rat_cast_pow2]
  have hepsD_R : (epsDQ : ℝ) = epsD := by
    dsimp only [epsDQ, epsD]; rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, heps_R, Rat.cast_div, Rat.cast_ofNat, rat_cast_pow2]
  have hCd_R : (C_dQ : ℝ) = C_d := by
    dsimp only [C_dQ, C_d]; rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hCd2_R : (((C_dQ ^ 2 : ℚ) : ℝ)) = C_d ^ 2 := by rw [Rat.cast_pow, hCd_R]
  have hterm2_R : (((2 * (1 + epsDQ) * (2 : ℚ) ^ 895 * C_dQ : ℚ) : ℝ)) =
      2 * (1 + epsD) * Real.sqrt rat * C_d := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        hepsD_R, hCd_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + epsDQ) * ratQ * C_dQ ^ 2 : ℚ) : ℝ)) = (1 + epsD) * rat * C_d ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, hepsD_R, hrat_R, hCd2_R]
  have hterm4_R : ((((14884 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) =
      (14884 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_one, hrat_R, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 20000 : ℚ) : ℝ)) = (1 / 20000 : ℝ) := by norm_num
  have hlhs_R : ((((FP_MAX_Q : ℚ) * (epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 895 * C_dQ +
      (1 + epsDQ) * ratQ * C_dQ ^ 2 +
      (14884 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P) : ℚ) : ℝ)) =
      (FP_MAX_Q : ℝ) * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
        (1 + epsD) * rat * C_d ^ 2 + (14884 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        hepsD_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

-- =====================================================================
-- 7. Factored `SDCtrlArith` Helpers & Final Instance (`mkSDCtrlArith1024`)
-- =====================================================================

def sdFuel1 : Nat := 8367616
def sdFuel3 : Nat := 25102848
def sdPhiP  : Nat := 2 ^ 613
def sdMinitD : Nat := 2 ^ 518

private theorem sd_primal_rel_upper1024 {k lo hi a q : Nat} {Cg : ℚ}
    {B0 R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hCg : Cg ≤ fpParams1024.C_gap)
    (_hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) :
    ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q (by omega) y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 20000 : ℝ)) * (fpProjQForm R a q (by omega) y : ℝ) := by
  intro y hy_nz hy_le
  have haq : a + q ≤ k := by omega
  have hq160 : q ≤ 160 := hqK
  have hb := lll_bounds1024_gap (by omega) hkN hhi_k hCg hdet0 hrows0 hlat inv hchain
  have hy_leQ : fpProjQForm R a q haq y ≤ gsSqQ R a (by omega) := Rat.cast_le.mp hy_le
  have hy_u : ∀ r < q, |(y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
      (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0)| ≤
      ((123 : Nat) : ℚ) := fun r hr => by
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
    have hrat : gsSqQ R a (by omega) ≤ (122 : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := by
      refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by decide) ?_
      have hg := hgslo r hr
      unfold gsLoBound at hg; simpa using hg
    have hRc_sq : (122 : ℚ) ^ 2 ≤ ((123 : Nat) : ℚ) ^ 2 := by norm_num
    have hsq_le : ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
        ((123 : Nat) : ℚ) ^ 2 := by
      have hmul : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
          gsSqQ R (a + r) (by omega) * ((123 : Nat) : ℚ) ^ 2 := by
        calc _ ≤ gsSqQ R a (by omega) := hterm.trans hy_leQ
          _ ≤ (122 : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := hrat
          _ ≤ ((123 : Nat) : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := mul_le_mul_of_nonneg_right hRc_sq hgs_pos.le
          _ = gsSqQ R (a + r) (by omega) * ((123 : Nat) : ℚ) ^ 2 := mul_comm _ _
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
      show (0 : ℚ) ≤ ((123 : Nat) : ℚ) by positivity]
  let mY : Nat → Nat → ℚ := fun t r =>
    if h : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
  have htri := fp_tri_x_bound (q := q) (x := y) (m := mY) (U := ((123 : Nat) : ℚ)) (by positivity)
    (fun t r hrt htq => by
      simp only [mY, htq, hrt, and_self, dite_true]
      exact (inv.hmu (a + t) (a + r) (by omega) (by omega)).trans (by norm_num))
    hy_u
  have hsumY : ∑ t ∈ Finset.range q, |(y t : ℚ)| ≤ (2 : ℚ) ^ 102 := by
    have hgeom := htri.2 0 (Nat.zero_le q)
    rw [Nat.sub_zero, Nat.Ico_zero_eq_range] at hgeom
    have h2 : (1502 / 1000 : ℚ) ^ q ≤ (1502 / 1000 : ℚ) * 13000000000000000000000000000 := by
      rw [show q = (q - 1) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_1502_159_le (by omega)) (by norm_num)
    exact hgeom.trans (by linarith only [h2])
  exact (primal_fpRho_rel_bounds_q haq_hi hhi_k (hqK.trans (by decide)) inv hb.1 hb.2.1 (by positivity) hy_nz hsumY (by positivity)
    (primal_hprec1024 hkN (by linarith [inv.hC_ge]) hCg)).2

private theorem sd_primal_euclid1024 {k lo hi a q : Nat} {Cg : ℚ}
    {B0 R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int}
    (hk2 : 2 ≤ k) (hk1024 : k ≤ 1024) (hCg : Cg ≤ fpParams1024.C_gap)
    (hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ 148)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a)
    (hnz_bx : ∃ t < q, bestX t ≠ 0)
    (hrho_lt : fpRho FP_P MU D a q bestX < fpRem0 (D a)) :
    (∀ t < q, (bestX t).natAbs < 2 ^ 101) ∧
    primalPhi k a q bestX (fromFinRow k R) ≤ sdPhiP ∧
    (∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ sdPhiP) ∧
    (1 - (1 / 20000 : ℝ)) * (fpProjQForm R a q (by omega) bestX : ℝ) ≤ (fpRho FP_P MU D a q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q (by omega) y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 20000 : ℝ)) * (fpProjQForm R a q (by omega) y : ℝ)) := by
  have hkN : k ≤ 1024 := by omega
  have hrows0_554 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554 :=
    fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))
  have hb := lll_bounds1024_gap (by omega) hkN hhi_k hCg hdet0 hrows0_554 hlat inv hchain
  have hpe := mkPrimalEnumArith1024 hk2 hkN hq2 hqK hCg hlo_a haq_hi hhi_k hdet0 hrows0_554 hlat inv hchain hgslo
  have hbx_bnd := hpe.2.2.2 bestX hrho_lt
  have hbx_lt : ∀ t < q, (bestX t).natAbs < 2 ^ 101 := fun t ht => by
    have h1 := hbx_bnd.1 t ht
    have h2 : ((bestX t).natAbs : ℚ) < ((2 ^ 101 : Nat) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact h1
    exact Nat.cast_lt.mp h2
  have hbx_sum_nat : ∑ t ∈ Finset.range q, (bestX t).natAbs ≤ 2 ^ 95 := by
    have h1 : ((∑ t ∈ Finset.range q, (bestX t).natAbs : Nat) : ℚ) ≤ ((2 ^ 95 : Nat) : ℚ) := by
      push_cast
      have hcongr : ∑ t ∈ Finset.range q, ((bestX t).natAbs : ℚ) = ∑ t ∈ Finset.range q, |(bestX t : ℚ)| :=
        Finset.sum_congr rfl fun t _ => by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [hcongr]; exact hbx_bnd.2.trans_eq (by norm_num)
    exact Nat.cast_le.mp h1
  have hphiP : primalPhi k a q bestX (fromFinRow k R) ≤ sdPhiP := by
    unfold primalPhi sdPhiP
    calc ∑ t ∈ Finset.range q, (bestX t).natAbs * rowMax k (fromFinRow k R) (a + t)
        ≤ ∑ t ∈ Finset.range q, (bestX t).natAbs * (2 ^ 518) :=
          Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _
            (rowMax_le_518_gap (by omega) hk1024 hhi_k hCg hdet0 hrows0 hlat inv hchain (a + t) (by have := Finset.mem_range.mp ht; omega))
      _ = (∑ t ∈ Finset.range q, (bestX t).natAbs) * (2 ^ 518) := (Finset.sum_mul ..).symm
      _ ≤ (2 ^ 95) * (2 ^ 518) := Nat.mul_le_mul_right _ hbx_sum_nat
      _ = 2 ^ 613 := by rw [← pow_add]
  have hrm_le : ∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ sdPhiP := fun t ht =>
    (rowMax_le_518_gap (by omega) hk1024 hhi_k hCg hdet0 hrows0 hlat inv hchain (a + t) (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (by decide))
  have hbx_sum102 : ∑ t ∈ Finset.range q, |(bestX t : ℚ)| ≤ (2 : ℚ) ^ 102 := hbx_bnd.2.trans (q_pow2_le (by decide))
  have hrel_bx := (primal_fpRho_rel_bounds_q haq_hi hhi_k (hqK.trans (by decide)) inv hb.1 hb.2.1 (by positivity) hnz_bx hbx_sum102 (by positivity)
    (primal_hprec1024 hkN (by linarith [inv.hC_ge]) hCg)).1
  exact ⟨hbx_lt, hphiP, hrm_le, hrel_bx,
    sd_primal_rel_upper1024 hk2 hkN hCg hlo_a haq_hi hhi_k hq2 (hqK.trans (by decide)) hdet0 hrows0_554 hlat inv hchain hgslo⟩

private theorem sd_dual_rel_upper1024 {k lo hi a q : Nat} {Cg : ℚ}
    {B0 R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hCg : Cg ≤ fpParams1024.C_gap)
    (_hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (z (q - 1 - t) : ℝ)) c ^ 2) := by
  intro z hz_nz _
  have hb := lll_bounds1024_gap (by omega) hkN hhi_k hCg hdet0 hrows0 hlat inv hchain
  have hgslo_122 : ∀ j < q, (1 / 122 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := fun j hj => by
    simpa [gsLoBound] using hgslo j hj
  have hgs_eq : gsSq (rowToCol R) (a + (q - 1)) = (gsSqQ R (a + (q - 1)) (by omega) : ℝ) :=
    gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)
  have h := (dual_fpRho_rel_bounds_q hq2 hqK haq_hi hhi_k inv hb.1 hb.2.1 (by positivity) hgslo_122 hz_nz
    (dual_hprec1024 hkN (by linarith [inv.hC_ge]) hCg)).2
  rwa [hgs_eq] at h

private theorem sd_dual_euclid1024 {k lo hi a q : Nat} {Cg : ℚ}
    {B0 R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hCg : Cg ≤ fpParams1024.C_gap)
    (hlo_a : lo ≤ a) (haq_hi : a + q ≤ hi) (hhi_k : hi ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInvGap R MU D lo Cg hi FP_P fpParams1024.alpha)
    (hchain : ∀ r (hr : r < hi) t (_hrt : r ≤ t) (ht : t < k),
      gsSqQ R r (by omega) ≤ Cg * fpParams1024.alpha ^ (t - r) * gsSqQ R t ht)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    (hnz_bx : ∃ t < q, bestX t ≠ 0)
    (hrho_lt : fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX < fpRem0 (fpDualDQ q D a 0)) :
    (∀ t < q, (bestX t).natAbs ≤ 10200) ∧
    (1 - (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
      ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (bestX (q - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q (by omega) (fun t => (z (q - 1 - t) : ℝ)) c ^ 2)) := by
  have hb := lll_bounds1024_gap (by omega) hkN hhi_k hCg hdet0 hrows0 hlat inv hchain
  have hds := mkDualSetupAndEnumArith1024 hk2 hkN hq2 hqK hCg hlo_a haq_hi hhi_k hdet0 hrows0 hlat inv hchain hgslo
  have hbx_le := hds.2.2.2.2.2.2.2 bestX hrho_lt
  have hgslo_122 : ∀ j < q, (1 / 122 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := fun j hj => by
    simpa [gsLoBound] using hgslo j hj
  have hgs_eq : gsSq (rowToCol R) (a + (q - 1)) = (gsSqQ R (a + (q - 1)) (by omega) : ℝ) :=
    gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)
  have hrel_bx := (dual_fpRho_rel_bounds_q hq2 hqK haq_hi hhi_k inv hb.1 hb.2.1 (by positivity) hgslo_122 hnz_bx
    (dual_hprec1024 hkN (by linarith [inv.hC_ge]) hCg)).1
  rw [hgs_eq] at hrel_bx
  exact ⟨hbx_le, hrel_bx,
    sd_dual_rel_upper1024 hk2 hkN hCg hlo_a haq_hi hhi_k hq2 hqK hdet0 hrows0 hlat inv hchain hgslo⟩

private theorem sd_fuel1_1024 {k : Nat} {B0 R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    {m : Nat} (hm : m ≤ k) :
    (954 : Int) ^ sdFuel1 * bD (gramMat R) m < (1000 : Int) ^ sdFuel1 := by
  have ha_leM : fpParams1024.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 554 :=
    (pow_287_200_le_pow2_N (by omega)).trans (q_pow2_le (by decide))
  have hbD_Q := bD_le_pow_init_of_lll (by omega) hdet0 hlat hrows0 (one_le_pow₀ (by norm_num)) ha_leM inv m hm
  have hbD_le : bD (gramMat R) m ≤ (2 : Int) ^ 567296 := by
    have h1 : (bD (gramMat R) m : ℚ) ≤ (2 : ℚ) ^ 567296 :=
      hbD_Q.trans (by rw [← pow_mul]; exact q_pow2_le (by omega))
    exact_mod_cast h1
  have hstep : (16 : Int) * (954 : Int) ^ 59 < (1000 : Int) ^ 59 := by exact_mod_cast pow_half_954_59
  have hpow := pow_lt_pow_left₀ hstep (by positivity) (by decide : 141824 ≠ 0)
  have hL : (954 : Int) ^ sdFuel1 * (2 : Int) ^ 567296 = ((16 : Int) * (954 : Int) ^ 59) ^ 141824 := by
    unfold sdFuel1
    rw [show (567296 : Nat) = 4 * 141824 by decide, pow_mul, show (2 : Int) ^ 4 = 16 by decide,
        mul_pow, ← pow_mul, mul_comm]
  have hR : (1000 : Int) ^ sdFuel1 = ((1000 : Int) ^ 59) ^ 141824 := by unfold sdFuel1; rw [← pow_mul]
  have hmul : (954 : Int) ^ sdFuel1 * bD (gramMat R) m ≤ (954 : Int) ^ sdFuel1 * (2 : Int) ^ 567296 :=
    mul_le_mul_of_nonneg_left hbD_le (by positivity)
  exact (hmul.trans_eq hL).trans_lt (hpow.trans_eq hR.symm)

private theorem sd_fuel3_1024 {k : Nat} {B0 R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    {b1 b2 b3 : Nat} (hb1 : b1 ≤ k) (hb2 : b2 ≤ k) (hb3 : b3 ≤ k) :
    (954 : Int) ^ sdFuel3 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) < (1000 : Int) ^ sdFuel3 := by
  have ha_leM : fpParams1024.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 554 :=
    (pow_287_200_le_pow2_N (by omega)).trans (q_pow2_le (by decide))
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
  have hstep : (16 : Int) * (954 : Int) ^ 59 < (1000 : Int) ^ 59 := by exact_mod_cast pow_half_954_59
  have hpow := pow_lt_pow_left₀ hstep (by positivity) (by decide : 3 * 141824 ≠ 0)
  have hL : (954 : Int) ^ sdFuel3 * (2 : Int) ^ (3 * 567296) = ((16 : Int) * (954 : Int) ^ 59) ^ (3 * 141824) := by
    unfold sdFuel3
    rw [show (3 * 567296 : Nat) = 4 * (3 * 141824) by decide, pow_mul, show (2 : Int) ^ 4 = 16 by decide,
        mul_pow, ← pow_mul, mul_comm]
  have hR : (1000 : Int) ^ sdFuel3 = ((1000 : Int) ^ 59) ^ (3 * 141824) := by unfold sdFuel3; rw [← pow_mul]
  have hmul : (954 : Int) ^ sdFuel3 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) ≤
      (954 : Int) ^ sdFuel3 * (2 : Int) ^ (3 * 567296) :=
    mul_le_mul_of_nonneg_left hprod_le (by positivity)
  exact (hmul.trans_eq hL).trans_lt (hpow.trans_eq hR.symm)

private theorem gsSqQ_le_rowSqQ_local {k : Nat} {R : Fin k → Fin k → Int}
    (hdet : (Matrix.of R).det ≠ 0) {r : Nat} (hr : r < k) :
    gsSqQ R r hr ≤ rowSqQ R r hr := by
  rw [rowSqQ_eq_gsSqQ_add_sum R hdet hr]
  have hsum : 0 ≤ ∑ l : Fin r, gsMuQ R r l.val hr (by omega) ^ 2 * gsSqQ R l.val (by omega) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props R hdet l.val (by omega)).2.1.le
  linarith

private theorem sd_post_block_lll1024 {k a q : Nat} {R R' : Fin k → Fin k → Int}
    (hk2 : 2 ≤ k) (hdetR : (Matrix.of R).det ≠ 0)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ fpParams1024.M_sq_0)
    (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ fpParams1024.S1 ^ 2)
    (hblk : SameRowBlockSpan a q R R')
    (hrows_out : ∀ r (hr : r < k), (r < a ∨ a + q ≤ r) → R' ⟨r, hr⟩ = R ⟨r, hr⟩)
    (hrows_in : ∀ r (hr : r < k), a ≤ r → r < a + q → rowSqQ R' r hr ≤ fpParams1024.M_sq_0) :
    (∀ r (hr : r < k), gsSqQ R' r hr ≤ fpParams1024.M_sq_0) ∧
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.S1 ^ 2) ∧
    (fpParams1024.d_swap_num : Int) ^ (14 * (1236 * (k * (k - 1) / 2))) * lllPhi (gramMat R') <
      (fpParams1024.d_swap_den : Int) ^ (14 * (1236 * (k * (k - 1) / 2))) := by
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.1.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact hdetR (sq_eq_zero_iff.mp h)
  have hM_le_S1 : fpParams1024.M_sq_0 ≤ fpParams1024.S1 ^ 2 := by
    change (2 : ℚ) ^ 1236 ≤ ((2 ^ 624 : Nat) : ℚ) ^ 2
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact q_pow2_le (by decide)
  have hgs' : ∀ r (hr : r < k), gsSqQ R' r hr ≤ fpParams1024.M_sq_0 := fun r hr => by
    by_cases hin : a ≤ r ∧ r < a + q
    · exact (gsSqQ_le_rowSqQ_local hdetR' hr).trans (hrows_in r hr hin.1 hin.2)
    · have hout : r < a ∨ a + q ≤ r := by omega
      have hsp0 : PrefixSpanEqB R R' r (by omega) := hblk.2 r (by omega) (by omega)
      have hsp1 : PrefixSpanEqB R R' (r + 1) (by omega) := hblk.2 (r + 1) (by omega) (by omega)
      have hgs_eq : gsSqQ R' r hr = gsSqQ R r hr := by
        rw [gsSqQ_eq_bD_div R' hdetR' hr, gsSqQ_eq_bD_div R hdetR hr,
            bD_eq_of_prefixSpanEqB hdetR (by omega) hsp0,
            bD_eq_of_prefixSpanEqB hdetR (by omega) hsp1]
      rw [hgs_eq]; exact hgsR r hr
  have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.S1 ^ 2 := fun r hr => by
    by_cases hin : a ≤ r ∧ r < a + q
    · exact (hrows_in r hr hin.1 hin.2).trans hM_le_S1
    · have hout : r < a ∨ a + q ≤ r := by omega
      have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [congrFun (hrows_out r hr hout) c]
      rw [hrow_eq]; exact hrowsR r hr
  exact ⟨hgs', hrows', hadamard_lllPhi_bound1024 R' hdetR' hk2 hgs'⟩

theorem mkSDCtrlArith1024 {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk2 : 2 ≤ k) (hk1024 : k ≤ 1024)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) :
    SDCtrlArith fpParams1024 B0
      (14 * (1236 * (k * (k - 1) / 2))) 101 14 sdPhiP 10200 sdMinitD
      sdFuel1 sdFuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 where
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
    have hnat : 3 ^ 14 * 10200 * 2 ^ 518 < 2 ^ 639 := by
      have h1 : 3 ^ 14 * 10200 * 2 ^ 518 < 2 ^ 37 * 2 ^ 518 :=
        Nat.mul_lt_mul_of_pos_right (by decide : 3 ^ 14 * 10200 < 2 ^ 37) (Nat.pow_pos (by decide))
      rw [← pow_add] at h1
      exact Nat.lt_trans h1 (nat_pow2_lt (by decide))
    rw [he]
    have h := Int.ofNat_lt.mpr hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  hd_swap_954 := by unfold fpParams1024; decide
  hd_swap_9501 := by unfold fpParams1024; decide
  halpha_287_200 := by unfold fpParams1024; norm_num
  hdet0 := hdet0
  hD_err := fun R MU D lo hi Cg hCg hlat hinv hchain r hr => by
    have hkN : k ≤ 1024 := by omega
    have hb := lll_bounds1024_gap (by omega) hkN hinv.hi hCg hdet0 (fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))) hlat hinv hchain
    have hD_pos := (hb.2.2.2 r hr).1
    have hD_hi := int_lt_pow2_of_rat_lt (hb.2.2.2 r hr).2.2
    have h1000 : 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) := by
      calc 1000 * D r < 1024 * (2 : Int) ^ 4117 :=
            lt_trans (by linarith only [hD_pos]) (mul_lt_mul_of_pos_left hD_hi (by decide))
        _ = (2 : Int) ^ 4127 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    have herr := hb.2.2.1 r hr
    have hlo : (9999999 / 10000000 : ℝ) * (gsSqQ R r (lt_of_lt_of_le hr hinv.hi) : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P := by
      have h' := Rat.cast_le (K := ℝ).mpr herr.1
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, rat_cast_pow2 FP_P] using h'
    have hhi : (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r (lt_of_lt_of_le hr hinv.hi) : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr herr.2
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, rat_cast_pow2 FP_P] using h'
    exact ⟨hD_pos, h1000, hlo, hhi⟩
  hprimal_enum := fun R MU D lo hi a q Cg hCg hlo_a haq_hi hhi_k hq2 hqK hlat inv hchain hgslo => by
    have hkN : k ≤ 1024 := by omega
    have hrows0_554 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554 := fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))
    have hpe := mkPrimalEnumArith1024 hk2 hkN hq2 hqK hCg hlo_a haq_hi hhi_k hdet0 hrows0_554 hlat inv hchain hgslo
    exact ⟨hpe.1, hpe.2.1, hpe.2.2.1,
      sd_primal_rel_upper1024 hk2 hkN hCg hlo_a haq_hi hhi_k hq2 (hqK.trans (by decide)) hdet0 hrows0_554 hlat inv hchain hgslo⟩
  hprimal_euclid := fun R MU D bestX lo hi a q Cg hCg hlo_a haq_hi hhi_k hq2 hqK hlat inv hchain hgslo hnz_bx hmin_bx =>
    sd_primal_euclid1024 hk2 hk1024 hCg hlo_a haq_hi hhi_k hq2 hqK hdet0 hrows0 hlat inv hchain hgslo hnz_bx hmin_bx
  hpost_primal_lll := fun R R' MU D lo hi a q Cg _hCg _hq2 _hqK _hlo_a _haq_hi _hhi_k _hlat inv hgsR hrowsR hblk hrows_out hrm' =>
    sd_post_block_lll1024 hk2 inv.hdet hgsR hrowsR hblk hrows_out fun r hr h1 h2 => by
      have hkN : k ≤ 1024 := by omega
      have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 613 := by
        have h := hrm' (r - a) (by omega); rwa [show a + (r - a) = r by omega] at h
      have hsq := rowSqQ_le_of_rowMax hkN hr hrm
      calc rowSqQ R' r hr ≤ (1024 : ℚ) * ((2 ^ 613 : Nat) : ℚ) ^ 2 := hsq
        _ = (2 : ℚ) ^ 1236 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (1024 : ℚ) = (2 : ℚ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
  hdual_setup := fun R MU D lo hi a q Cg hCg hlo_a haq_hi hhi_k hq2 hqK hlat inv hchain hgslo => by
    have hkN : k ≤ 1024 := by omega
    have hrows0_554 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554 := fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))
    have hds := mkDualSetupAndEnumArith1024 hk2 hkN hq2 hqK hCg hlo_a haq_hi hhi_k hdet0 hrows0_554 hlat inv hchain hgslo
    have hbm : blockMax k a q (fromFinRow k R) ≤ sdMinitD := by
      unfold blockMax sdMinitD
      exact Finset.sup_le fun t ht =>
        rowMax_le_518_gap (by omega) hk1024 hhi_k hCg hdet0 hrows0 hlat inv hchain (a + t) (by have := Finset.mem_range.mp ht; omega)
    exact ⟨hds.1, hds.2.1, hds.2.2.1, hds.2.2.2.1, hds.2.2.2.2.1, hds.2.2.2.2.2.1, hds.2.2.2.2.2.2.1, hbm,
      sd_dual_rel_upper1024 hk2 hkN hCg hlo_a haq_hi hhi_k hq2 hqK hdet0 hrows0_554 hlat inv hchain hgslo⟩
  hdual_euclid := fun R MU D bestX lo hi a q Cg hCg hlo_a haq_hi hhi_k hq2 hqK hlat inv hchain hgslo hnz_bx hmin_bx =>
    sd_dual_euclid1024 hk2 (by omega) hCg hlo_a haq_hi hhi_k hq2 hqK hdet0 (fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))) hlat inv hchain hgslo hnz_bx hmin_bx
  hpost_dual_lll := fun R R' MU D lo hi a q Cg _hCg _hq2 _hqK _hlo_a _haq_hi _hhi_k _hlat inv hgsR hrowsR hblk hrows_out hbm' =>
    sd_post_block_lll1024 hk2 inv.hdet hgsR hrowsR hblk hrows_out fun r hr h1 h2 => by
      have hkN : k ≤ 1024 := by omega
      have hbm_le : blockMax k a q (fromFinRow k R') ≤ 2 ^ 555 := by
        calc blockMax k a q (fromFinRow k R') ≤ 3 ^ 14 * 10200 * 2 ^ 518 := hbm'
          _ ≤ 2 ^ 37 * 2 ^ 518 := Nat.mul_le_mul_right _ (by decide : 3 ^ 14 * 10200 ≤ 2 ^ 37)
          _ = 2 ^ 555 := by rw [← pow_add]
      have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 555 := by
        have h := rowMax_le_blockMax (k := k) (a := a) (q := q) (t := r - a) (B := fromFinRow k R') (by omega)
        rw [show a + (r - a) = r by omega] at h
        exact h.trans hbm_le
      have hsq := rowSqQ_le_of_rowMax hkN hr hrm
      calc rowSqQ R' r hr ≤ (1024 : ℚ) * ((2 ^ 555 : Nat) : ℚ) ^ 2 := hsq
        _ = (2 : ℚ) ^ 1120 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (1024 : ℚ) = (2 : ℚ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 1236 := q_pow2_le (by decide)
  hlll_prof21 := fun q gsRatio hq2 hq21 _ hlll =>
    ⟨⟨mkRMChernoffProfilePureLLL (bLim := 21) (by decide) (by omega) hq21 nodeCapLLL21 rm_S20_nat hlll, le_rfl,
      by dsimp [mkRMChernoffProfilePureLLL]; norm_num,
      by dsimp [mkRMChernoffProfilePureLLL, rmFZ, rmZRNum, rmZRows]; norm_num⟩,
     gsLoBound_le_of_lll23 (by omega) hlll⟩
  hlll_prof22 := fun q gsRatio hq2 hq22 _ hlll =>
    ⟨⟨mkRMChernoffProfilePureLLL (bLim := 22) (by decide) (by omega) hq22 nodeCapLLL22 rm_S21_nat hlll, le_rfl,
      by dsimp [mkRMChernoffProfilePureLLL]; norm_num,
      by dsimp [mkRMChernoffProfilePureLLL, rmFZ, rmZRNum, rmZRows]; norm_num⟩,
     gsLoBound_le_of_lll23 (by omega) hlll⟩
  hlll_prof23 := fun q gsRatio hq2 hq23 _ hlll =>
    ⟨⟨mkRMChernoffProfilePureLLL (bLim := 23) (by decide) (by omega) hq23 nodeCapLLL23 rm_S22_nat hlll, le_rfl,
      by dsimp [mkRMChernoffProfilePureLLL]; norm_num,
      by dsimp [mkRMChernoffProfilePureLLL, rmFZ, rmZRNum, rmZRows]; norm_num⟩,
     gsLoBound_le_of_lll23 hq23 hlll⟩
  hfuel1 := fun R MU D hlat inv m hm => sd_fuel1_1024 hk2 (by omega) hdet0 (fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))) hlat inv hm
  hfuel3 := fun R MU D hlat inv b1 b2 b3 hb1 hb2 hb3 => sd_fuel3_1024 hk2 (by omega) hdet0 (fun r hr => (hrows0 r hr).trans (q_pow2_le (by decide))) hlat inv hb1 hb2 hb3

end HermiteSVP.Gen
