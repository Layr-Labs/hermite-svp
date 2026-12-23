import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.ProgressiveLLLMath

/-!
# Certified RV64IM Two-Stage Progressive Fixed-Point Cholesky LLL Solver (`dim-768`, `n ≤ 768`)

Implements and formally certifies tight-error-base word-aligned (`P = 1728 = 27 × 64` bits)
two-stage progressive fixed-point Cholesky LLL (`delta₁ = 979/1000` with `alpha₁ = 11/8`,
followed by `delta₂ = 995/1000` with certified Lovász ratio `alpha₂ = 13442/10000`)
across all `1 ≤ k ≤ p ≤ 768` and all eligible inputs `RiscvDimensionInput p basis`.
-/

set_option exponentiation.threshold 1024

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 768

def cycleBound : Nat := 2068552454365862115285

def spaceBound : Nat := 837908448

def gammaNumerator : Nat := 4294880767662285712243546

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificate (`fpParams1012_stage1`, `fpParams1012_stage2`) & Hermite bound
-- =====================================================================

private theorem pow_89_50_768 : (89 / 50 : ℚ) ^ 768 ≤ (2 : ℚ) ^ 639 := by
  have h0 : (89 / 50 : ℚ) ^ 32 ≤ 103143074767 / 1000 := by norm_num
  have h1 : (103143074767 / 1000 : ℚ) ^ 4 ≤ 113177551872899835515600906381864 := by norm_num
  have h2 : (113177551872899835515600906381864 : ℚ) ^ 2 ≤ (2 : ℚ) ^ 213 := by norm_num
  have h256 : (89 / 50 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 213 := by
    calc (89 / 50 : ℚ) ^ 256 = (((89 / 50 : ℚ) ^ 32) ^ 4) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ ((103143074767 / 1000 : ℚ) ^ 4) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h0 4) 2
      _ ≤ (113177551872899835515600906381864 : ℚ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ (2 : ℚ) ^ 213 := h2
  calc (89 / 50 : ℚ) ^ 768 = ((89 / 50 : ℚ) ^ 256) ^ 3 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 213) ^ 3 := pow_le_pow_left₀ (by positivity) h256 3
    _ = (2 : ℚ) ^ 639 := by rw [← pow_mul]

private theorem pow_13_4_768 : (13 / 4 : ℚ) ^ 768 ≤ (2 : ℚ) ^ 1308 := by
  have h1 : (13 / 4 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 109 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 12
  calc (13 / 4 : ℚ) ^ 768 = ((13 / 4 : ℚ) ^ 64) ^ 12 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 109) ^ 12 := h2
    _ = (2 : ℚ) ^ 1308 := by rw [← pow_mul]

private theorem pow_191_50_768 : (191 / 50 : ℚ) ^ 768 ≤ (2 : ℚ) ^ 1488 := by
  have h1 : (191 / 50 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 124 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 12
  calc (191 / 50 : ℚ) ^ 768 = ((191 / 50 : ℚ) ^ 64) ^ 12 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 124) ^ 12 := h2
    _ = (2 : ℚ) ^ 1488 := by rw [← pow_mul]

private theorem pow_half_97901_33 : 2 * 97901 ^ 33 < 100000 ^ 33 := by norm_num

private theorem pow_half_99501_139 : 2 * 99501 ^ 139 < 100000 ^ 139 := by norm_num

private theorem pow_11_8_108 : (11 / 8 : ℚ) ^ 108 ≤ (2 : ℚ) ^ 50 := by
  have h0 : (11 / 8 : ℚ) ^ 18 ≤ 30864 / 100 := by norm_num
  have h1 : (30864 / 100 : ℚ) ^ 3 ≤ 29400630 := by norm_num
  calc (11 / 8 : ℚ) ^ 108 = (((11 / 8 : ℚ) ^ 18) ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul]
    _ ≤ ((30864 / 100 : ℚ) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h0 3) 2
    _ ≤ (29400630 : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ (2 : ℚ) ^ 50 := by norm_num

private theorem pow_alpha_1011 : (13442 / 10000 : ℚ) ^ 767 ≤ (gammaNumerator : ℚ) ^ 4 := by
  unfold gammaNumerator
  norm_num

private def maxSwaps1_1012 : Nat := 33 * (426 * (768 * 767 / 2))
private def maxE2_1012 : Nat := 34952500
private def maxSwaps2_1012 : Nat := 139 * maxE2_1012

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private def fpParams1012_stage1 : FPParams where
  alpha := 11 / 8
  M_sq_0 := (2 : ℚ) ^ 426
  S1_nat := 2 ^ 218
  d_swap_num := 97901
  d_swap_den := 100000
  e_half := 33
  delta_num := 979
  delta_den := 1000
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
    change (1 + (768 : ℚ)) * (2 : ℚ) ^ 426 ≤ ((2 ^ 218 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (768 : ℚ)) * (2 : ℚ) ^ 426
        ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 426 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 436 := by rw [← pow_add]
      _ = ((2 : ℚ) ^ 218) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (13 / 4 : ℚ) ^ 768 * 100000000 ≤ (2 : ℚ) ^ 1728
    calc (13 / 4 : ℚ) ^ 768 * 100000000
        ≤ (2 : ℚ) ^ 1308 * (2 : ℚ) ^ 27 := mul_le_mul pow_13_4_768 (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1335 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1728 := q_pow2_le (by decide)
  hP_tight := by
    change (13 / 4 : ℚ) ^ 768 * 1000000000 ≤ (2 : ℚ) ^ 1728
    calc (13 / 4 : ℚ) ^ 768 * 1000000000
        ≤ (2 : ℚ) ^ 1308 * (2 : ℚ) ^ 30 := mul_le_mul pow_13_4_768 (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1338 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1728 := q_pow2_le (by decide)
  hP_unred := by
    change 130000 * (191 / 50 : ℚ) ^ 768 * ((2 ^ 218 : Nat) : ℚ) ≤ (2 : ℚ) ^ 1728
    push_cast
    calc 130000 * (191 / 50 : ℚ) ^ 768 * (2 : ℚ) ^ 218
        ≤ (2 : ℚ) ^ 17 * (2 : ℚ) ^ 1488 * (2 : ℚ) ^ 218 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_191_50_768 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1723 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 1728 := q_pow2_le (by decide)
  halpha_def := by norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by norm_num
  he_half_pos := by decide
  hpow_half := pow_half_97901_33
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 4 - 1 = 255 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 218 < 255))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 4 + 1) - 1 = 575 by decide]
    have hnat : 768 * (2 ^ 218) ^ 2 < 2 ^ 575 := by
      calc 768 * (2 ^ 218) ^ 2 ≤ 2 ^ 10 * (2 ^ 218) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 10 * 2 ^ (218 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 218 * 2) := by rw [← pow_add]
        _ < 2 ^ 575 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (47 - 27) - 1 = 1279 by decide]
    have hnat : 768 * (2 ^ 218) ^ 2 < 2 ^ 1279 := by
      calc 768 * (2 ^ 218) ^ 2 ≤ 2 ^ 10 * (2 ^ 218) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 10 * 2 ^ (218 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 218 * 2) := by rw [← pow_add]
        _ < 2 ^ 1279 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (768 : ℚ) + 2) * ((2 ^ 218 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1728 < (2 : ℚ) ^ 3007
    push_cast
    calc (4 * (768 : ℚ) + 2) * ((2 : ℚ) ^ 218) ^ 2 * (2 : ℚ) ^ 1728
        ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 436 * (2 : ℚ) ^ 1728 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2176 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3007 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (89 / 50 : ℚ) ^ 768 * ((2 ^ 218 : Nat) : ℚ) < (2 : ℚ) ^ 1087
    push_cast
    calc 3 * (89 / 50 : ℚ) ^ 768 * (2 : ℚ) ^ 218
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 639 * (2 : ℚ) ^ 218 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_89_50_768 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 859 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1087 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (89 / 50 : ℚ) ^ 768 * ((2 ^ 218 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 1087
    push_cast
    calc 7 * (89 / 50 : ℚ) ^ 768 * ((2 : ℚ) ^ 218) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 639 * (2 : ℚ) ^ 436 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_89_50_768 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1078 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1087 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (89 / 50 : ℚ) ^ 768 * ((2 ^ 218 : Nat) : ℚ) * (2 : ℚ) ^ 1728 < (2 : ℚ) ^ 3007
    push_cast
    calc 3 * (89 / 50 : ℚ) ^ 768 * (2 : ℚ) ^ 218 * (2 : ℚ) ^ 1728
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 639 * (2 : ℚ) ^ 218 * (2 : ℚ) ^ 1728 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_89_50_768 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2587 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3007 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (89 / 50 : ℚ) ^ 768 * ((2 ^ 218 : Nat) : ℚ) * (2 : ℚ) ^ 1728 < (2 : ℚ) ^ 3007
    push_cast
    calc 6 * (89 / 50 : ℚ) ^ 768 * (2 : ℚ) ^ 218 * (2 : ℚ) ^ 1728
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 639 * (2 : ℚ) ^ 218 * (2 : ℚ) ^ 1728 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_89_50_768 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2588 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3007 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 1728 < (2 : ℚ) ^ 1791
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (768 : ℚ) + 2) * ((2 ^ 218 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1728 * (1000 : ℚ) < (2 : ℚ) ^ 3007
    push_cast
    calc (4 * (768 : ℚ) + 2) * ((2 : ℚ) ^ 218) ^ 2 * (2 : ℚ) ^ 1728 * (1000 : ℚ)
        ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 436 * (2 : ℚ) ^ 1728 * (2 : ℚ) ^ 10 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 2186 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3007 := q_pow2_lt (by decide)

private def fpParams1012_stage2 : FPParams where
  alpha := 13442 / 10000
  M_sq_0 := (2 : ℚ) ^ 434
  S1_nat := 2 ^ 222
  d_swap_num := 99501
  d_swap_den := 100000
  e_half := 139
  delta_num := FP_DELTA_NUM
  delta_den := FP_DELTA_DEN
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
    change (1 + (768 : ℚ)) * (2 : ℚ) ^ 434 ≤ ((2 ^ 222 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (768 : ℚ)) * (2 : ℚ) ^ 434
        ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 434 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 444 := by rw [← pow_add]
      _ = ((2 : ℚ) ^ 222) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (13 / 4 : ℚ) ^ 768 * 100000000 ≤ (2 : ℚ) ^ 1728
    calc (13 / 4 : ℚ) ^ 768 * 100000000
        ≤ (2 : ℚ) ^ 1308 * (2 : ℚ) ^ 27 := mul_le_mul pow_13_4_768 (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1335 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1728 := q_pow2_le (by decide)
  hP_tight := by
    change (13 / 4 : ℚ) ^ 768 * 1000000000 ≤ (2 : ℚ) ^ 1728
    calc (13 / 4 : ℚ) ^ 768 * 1000000000
        ≤ (2 : ℚ) ^ 1308 * (2 : ℚ) ^ 30 := mul_le_mul pow_13_4_768 (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1338 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1728 := q_pow2_le (by decide)
  hP_unred := by
    change 130000 * (191 / 50 : ℚ) ^ 768 * ((2 ^ 222 : Nat) : ℚ) ≤ (2 : ℚ) ^ 1728
    push_cast
    calc 130000 * (191 / 50 : ℚ) ^ 768 * (2 : ℚ) ^ 222
        ≤ (2 : ℚ) ^ 17 * (2 : ℚ) ^ 1488 * (2 : ℚ) ^ 222 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_191_50_768 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1727 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 1728 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_99501_139
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 4 - 1 = 255 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 222 < 255))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 4 + 1) - 1 = 575 by decide]
    have hnat : 768 * (2 ^ 222) ^ 2 < 2 ^ 575 := by
      calc 768 * (2 ^ 222) ^ 2 ≤ 2 ^ 10 * (2 ^ 222) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 10 * 2 ^ (222 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 222 * 2) := by rw [← pow_add]
        _ < 2 ^ 575 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (47 - 27) - 1 = 1279 by decide]
    have hnat : 768 * (2 ^ 222) ^ 2 < 2 ^ 1279 := by
      calc 768 * (2 ^ 222) ^ 2 ≤ 2 ^ 10 * (2 ^ 222) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 10 * 2 ^ (222 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 222 * 2) := by rw [← pow_add]
        _ < 2 ^ 1279 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (768 : ℚ) + 2) * ((2 ^ 222 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1728 < (2 : ℚ) ^ 3007
    push_cast
    calc (4 * (768 : ℚ) + 2) * ((2 : ℚ) ^ 222) ^ 2 * (2 : ℚ) ^ 1728
        ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 444 * (2 : ℚ) ^ 1728 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2184 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3007 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (89 / 50 : ℚ) ^ 768 * ((2 ^ 222 : Nat) : ℚ) < (2 : ℚ) ^ 1087
    push_cast
    calc 3 * (89 / 50 : ℚ) ^ 768 * (2 : ℚ) ^ 222
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 639 * (2 : ℚ) ^ 222 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_89_50_768 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 863 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1087 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (89 / 50 : ℚ) ^ 768 * ((2 ^ 222 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 1087
    push_cast
    calc 7 * (89 / 50 : ℚ) ^ 768 * ((2 : ℚ) ^ 222) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 639 * (2 : ℚ) ^ 444 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_89_50_768 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1086 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1087 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (89 / 50 : ℚ) ^ 768 * ((2 ^ 222 : Nat) : ℚ) * (2 : ℚ) ^ 1728 < (2 : ℚ) ^ 3007
    push_cast
    calc 3 * (89 / 50 : ℚ) ^ 768 * (2 : ℚ) ^ 222 * (2 : ℚ) ^ 1728
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 639 * (2 : ℚ) ^ 222 * (2 : ℚ) ^ 1728 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_89_50_768 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2591 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3007 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (89 / 50 : ℚ) ^ 768 * ((2 ^ 222 : Nat) : ℚ) * (2 : ℚ) ^ 1728 < (2 : ℚ) ^ 3007
    push_cast
    calc 6 * (89 / 50 : ℚ) ^ 768 * (2 : ℚ) ^ 222 * (2 : ℚ) ^ 1728
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 639 * (2 : ℚ) ^ 222 * (2 : ℚ) ^ 1728 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_89_50_768 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2592 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3007 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 1728 < (2 : ℚ) ^ 1791
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (768 : ℚ) + 2) * ((2 ^ 222 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1728 * (1000 : ℚ) < (2 : ℚ) ^ 3007
    push_cast
    calc (4 * (768 : ℚ) + 2) * ((2 : ℚ) ^ 222) ^ 2 * (2 : ℚ) ^ 1728 * (1000 : ℚ)
        ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 444 * (2 : ℚ) ^ 1728 * (2 : ℚ) ^ 10 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 2194 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3007 := q_pow2_lt (by decide)

-- =====================================================================
-- 2. Exact `getS` <-> `decodeSigned` bridge, ABI bounds, and layout
-- =====================================================================

private theorem bv64_toInt_eq_if (w : BitVec 64) :
    w.toInt = if w.toNat < 2 ^ 63 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 64 : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond w]
  have hiff : 2 * w.toNat < 2 ^ 64 ↔ w.toNat < 2 ^ 63 := by omega
  by_cases h : w.toNat < 2 ^ 63
  · simp only [h, hiff.mpr h, ite_true]
  · simp only [h, show ¬(2 * w.toNat < 2 ^ 64) from fun hc => h (hiff.mp hc), ite_false]

private theorem getS_eq_decodeSigned (s : State) :
    ∀ (L ptr : Nat), getS s ptr L = decodeSigned L (fun j => rdW s (ptr + 8 * j)) := by
  intro L
  induction L with
  | zero =>
    intro ptr
    simp [getS, getU, decodeSigned]
  | succ L ih =>
    intro ptr
    cases L with
    | zero =>
      simp only [getS, getU, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero,
        add_zero, pow_zero, mul_one, decodeSigned]
      exact (bv64_toInt_eq_if (rdW s ptr)).symm
    | succ m =>
      have hsp : getU s ptr (m + 2) = (rdW s ptr).toNat + 2 ^ 64 * getU s (ptr + 8) (m + 1) := by
        have h := getU_split s ptr 1 (m + 1)
        rw [show 1 + (m + 1) = m + 2 by omega] at h
        simpa [getU] using h
      have hlo_lt : (rdW s ptr).toNat < 2 ^ 64 := (rdW s ptr).isLt
      have hpow_hi : 2 ^ (64 * (m + 2) - 1) = 2 ^ 64 * 2 ^ (64 * (m + 1) - 1) := by
        rw [show 64 * (m + 2) - 1 = 64 + (64 * (m + 1) - 1) by omega, pow_add]
      have hpow_full : ((2 ^ (64 * (m + 2)) : Nat) : Int) =
          (2 : Int) ^ 64 * ((2 ^ (64 * (m + 1)) : Nat) : Int) := by
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        rw [show 64 * (m + 2) = 64 + 64 * (m + 1) by omega, pow_add]
      have hiff : getU s ptr (m + 2) < 2 ^ (64 * (m + 2) - 1) ↔
          getU s (ptr + 8) (m + 1) < 2 ^ (64 * (m + 1) - 1) := by
        rw [hsp, hpow_hi]; constructor <;> intro h <;> nlinarith
      have hstep : getS s ptr (m + 2) = (rdW s ptr).toNat + (2 : Int) ^ 64 * getS s (ptr + 8) (m + 1) := by
        by_cases h2 : getU s (ptr + 8) (m + 1) < 2 ^ (64 * (m + 1) - 1)
        · have h1 : getU s ptr (m + 2) < 2 ^ (64 * (m + 2) - 1) := hiff.mpr h2
          simp only [getS, h1, h2, ite_true]
          rw [hsp]; push_cast; ring
        · have h1 : ¬(getU s ptr (m + 2) < 2 ^ (64 * (m + 2) - 1)) := fun hc => h2 (hiff.mp hc)
          simp only [getS, h1, h2, ite_false]
          rw [hsp, hpow_full]; push_cast; ring
      have hfun : (fun j => rdW s (ptr + 8 + 8 * j)) = (fun j => rdW s (ptr + 8 * (j + 1))) :=
        funext fun j => by rw [show ptr + 8 + 8 * j = ptr + 8 * (j + 1) by ring]
      rw [hstep, decodeSigned, ih (ptr + 8), hfun]
      simp only [mul_zero, add_zero]

private theorem entryBits_le_208 {p : Nat} (hp : p ≤ 768) : riscvDimensionEntryBits p ≤ 208 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 192 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 768) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 4 := by
  have hb := entryBits_le_208 hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 768) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 5 := by
  have hb := entryBits_le_208 hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 4294880767662285712243546 := by decide
  have hlog : (4294880767662285712243546 : Nat).log2 = 81 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 5652 := by
  simp [Riscv.Image.byteSize, Gen.image_code_len, Gen.codeLen, Gen.image_data_empty]

private theorem regionContains_of_bounds {base len addr : Nat}
    (h1 : base ≤ addr) (h2 : addr + 8 ≤ base + len) :
    regionContains (base, len) addr 8 = true := by
  unfold regionContains; simp only [decide_eq_true_eq]; exact ⟨h1, h2⟩

private theorem permits_input {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.input.1 ≤ addr) (h2 : addr + 8 ≤ regions.input.1 + regions.input.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits; rw [regionContains_of_bounds h1 h2]; simp

private theorem permits_output {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.output.1 ≤ addr) (h2 : addr + 8 ≤ regions.output.1 + regions.output.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits; rw [regionContains_of_bounds h1 h2]; simp

private theorem permits_scratch {regions : MemoryRegions} {addr : Nat}
    (h1 : regions.scratch.1 ≤ addr) (h2 : addr + 8 ≤ regions.scratch.1 + regions.scratch.2) (w : Bool) :
    regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits; rw [regionContains_of_bounds h1 h2]; simp

private theorem mkFPLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp1012 : p ≤ 768) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ lay : FPLayout regions k inL outL,
      lay.inBase = DIMENSION_INPUT_BASE ∧
      lay.outBase = regions.output.1 ∧
      lay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hk1012 : k ≤ 768 := hkp.trans hp1012
  have hinB := inputLimbs_bounds hp1012
  have houtB := outputLimbs_bounds hp1012
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 768 * 768 := Nat.mul_le_mul hk1012 hk1012
  have htri : k * (k - 1) / 2 ≤ 768 * 767 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk1012 (by omega))
  have hin_words : k * k * inL ≤ 768 * 768 * 4 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 768 * 5 := Nat.mul_le_mul hk1012 houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (5652 + 8 * (1 + 768 * 768 * 4) + 8 * (768 * 5)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let scrWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 768 * 768 * FP_L_B + 768 * FP_L_BTMP +
      3 * 768 * FP_L_W + (768 * 767 / 2) * FP_L_MU := by
    dsimp only [scrWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hk1012
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 768 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (32 + 21 * FP_L_W + 768 * 768 * FP_L_B + 768 * FP_L_BTMP +
        3 * 768 * FP_L_W + (768 * 767 / 2) * FP_L_MU) +
        (33 * 64 + 8 * (5652 + 8 * (1 + 768 * 768 * 4) + 8 * (768 * 5))) ≤ spaceBound := by
      unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU spaceBound; decide
    omega
  have hvalid : DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
    unfold DimensionLayoutValid
    refine ⟨?_, ?_, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · unfold spaceBound; omega
    · unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE spaceBound Riscv.dataBase MEMORY_BYTES
      rw [Gen.image_data_empty, hin_eq, hout_eq]
      simp only [List.length_nil, Nat.sub_zero]; omega
  have hsb_eq : regions.scratch.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hout_base_eq : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have hsb_lt : regions.scratch.1 + 8 * scrWords < 2 ^ 64 := by
    rw [hsb_eq]
    dsimp only [scrWords] at hscr_le ⊢
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU at hscr_le ⊢
    unfold DIMENSION_INPUT_BASE; omega
  have hin_ok : BufOk regions (DIMENSION_INPUT_BASE + 8) (k * k * inL) false := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; decide, by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_input
      (by simp [regions, dimensionRegions, DIMENSION_INPUT_BASE]; omega)
      (by simp [regions, dimensionRegions, hin_eq]; omega) false
  have hout_ok : BufOk regions regions.output.1 (k * outL) true := by
    refine ⟨by rw [hout_base_eq]; unfold DIMENSION_INPUT_BASE; omega,
      by rw [hout_base_eq]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_output
      (by simp [regions, dimensionRegions])
      (by simp [regions, dimensionRegions, hout_eq]; omega) true
  have hsb_ok : BufOk regions regions.scratch.1 scrWords true := by
    refine ⟨by rw [hsb_eq]; unfold DIMENSION_INPUT_BASE; omega,
      by unfold MEMORY_BYTES; exact hsb_lt.le, fun t ht => ?_⟩
    exact permits_scratch
      (by simp [regions, dimensionRegions])
      (by simp [regions, dimensionRegions]; omega) true
  refine ⟨hvalid, ⟨{
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := regions.scratch.1
    hk1 := hk1
    hkN := hk1012
    hinL1 := hinB.1
    hinLB := by unfold FP_L_B; omega
    houtL1 := houtB.1
    houtL_lt := by omega
    hin_ok := hin_ok
    hout_ok := hout_ok
    hsb_ok := hsb_ok
    hsb_lt := hsb_lt
    hin_sb := by rw [hsb_eq]; omega
    hout_sb := by rw [hout_base_eq, hsb_eq]
    hin_out := by rw [hout_base_eq]; omega }, rfl, rfl, rfl⟩⟩

-- =====================================================================
-- 3. Pure lattice math bridges (Hadamard phi bound, det invariance, Hermite)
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

private theorem det_sq_eq_of_sameRowLat {k : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hlat : SameRowLat B1 B2) (hdet2 : (Matrix.of B2).det ≠ 0) :
    (Matrix.of B1).det ^ 2 = (Matrix.of B2).det ^ 2 := by
  have h1 : ∀ i : Fin k, ∃ c : Fin k → Int, ∀ j : Fin k, B1 i j = ∑ t : Fin k, c t * B2 t j := hlat.2
  have h2 : ∀ i : Fin k, ∃ c : Fin k → Int, ∀ j : Fin k, B2 i j = ∑ t : Fin k, c t * B1 t j := hlat.1
  choose U hU using h1
  choose V hV using h2
  have hMU : Matrix.of B1 = Matrix.of U * Matrix.of B2 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hU i j
  have hMV : Matrix.of B2 = Matrix.of V * Matrix.of B1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hV i j
  have hdU : (Matrix.of B1).det = (Matrix.of U).det * (Matrix.of B2).det := by rw [hMU, Matrix.det_mul]
  have hdV : (Matrix.of B2).det = (Matrix.of V).det * (Matrix.of B1).det := by rw [hMV, Matrix.det_mul]
  have hmul : (Matrix.of V).det * (Matrix.of U).det * (Matrix.of B2).det = 1 * (Matrix.of B2).det := by
    calc (Matrix.of V).det * (Matrix.of U).det * (Matrix.of B2).det
        = (Matrix.of V).det * ((Matrix.of U).det * (Matrix.of B2).det) := mul_assoc _ _ _
      _ = (Matrix.of V).det * (Matrix.of B1).det := by rw [← hdU]
      _ = (Matrix.of B2).det := hdV.symm
      _ = 1 * (Matrix.of B2).det := (one_mul _).symm
  have huv : (Matrix.of V).det * (Matrix.of U).det = 1 := mul_right_cancel₀ hdet2 hmul
  have hu_sq : (Matrix.of U).det ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  rw [hdU, mul_pow, hu_sq, one_mul]

private theorem stage1_phi0_bound {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk1012 : k ≤ 768)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 426) (_hk2 : 2 ≤ k) :
    (97901 : ℚ) ^ maxSwaps1_1012 * (lllPhi (gramMat B0) : ℚ) < (100000 : ℚ) ^ maxSwaps1_1012 * 1 := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 426) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 426 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (426 * (768 * 767 / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 426) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    have hexp : 426 * (k * (k - 1) / 2) ≤ 426 * (768 * 767 / 2) := by
      have htri : k * (k - 1) / 2 ≤ 768 * 767 / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hk1012 (by omega))
      omega
    exact h1.trans (q_pow2_le hexp)
  let E := 426 * (768 * 767 / 2)
  have hE_neq : E ≠ 0 := by unfold E; decide
  have hstepQ : ((97901 : ℚ) ^ 33 * 2) < (100000 : ℚ) ^ 33 := by
    have h : (2 : ℚ) * 97901 ^ 33 < 100000 ^ 33 := by exact_mod_cast pow_half_97901_33
    simpa [mul_comm] using h
  have hpow : ((97901 : ℚ) ^ 33 * 2) ^ E < ((100000 : ℚ) ^ 33) ^ E :=
    pow_lt_pow_left₀ hstepQ (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) hE_neq
  have hL : (97901 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ E = ((97901 : ℚ) ^ 33 * 2) ^ E := by
    have h1 : (97901 : ℚ) ^ maxSwaps1_1012 = ((97901 : ℚ) ^ 33) ^ E := by
      unfold maxSwaps1_1012 E
      rw [pow_mul]
    rw [h1, mul_pow]
  have hR : (100000 : ℚ) ^ maxSwaps1_1012 = ((100000 : ℚ) ^ 33) ^ E := by
    unfold maxSwaps1_1012 E
    rw [pow_mul]
  rw [mul_one]
  calc (97901 : ℚ) ^ maxSwaps1_1012 * (lllPhi (gramMat B0) : ℚ)
      ≤ (97901 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ E :=
        mul_le_mul_of_nonneg_left hphi_le (pow_nonneg (by norm_num) _)
    _ < (100000 : ℚ) ^ maxSwaps1_1012 := by rw [hL, hR]; exact hpow

private theorem stage2_phi_bound {k : Nat} (B1 : Fin k → Fin k → Int)
    (hk1012 : k ≤ 768) (_hk2 : 2 ≤ k)
    (hdet1 : (Matrix.of B1).det ≠ 0)
    (hratio : ∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ (11 / 8 : ℚ) * gsSqQ B1 (a + 1) (by omega)) :
    ∃ phiMinQ : ℚ,
      (∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B1 → (Matrix.of Bf).det ≠ 0 →
        phiMinQ ≤ (lllPhi (gramMat Bf) : ℚ)) ∧
      (99501 : ℚ) ^ maxSwaps2_1012 * (lllPhi (gramMat B1) : ℚ) < (100000 : ℚ) ^ maxSwaps2_1012 * phiMinQ := by
  let E2 : Nat := maxE2_1012
  let phiMinQ : ℚ := (lllPhi (gramMat B1) : ℚ) / (2 : ℚ) ^ E2
  have h2pow_pos : (0 : ℚ) < (2 : ℚ) ^ E2 := pow_pos (by norm_num) _
  have hE2_eq : E2 = 50 * 699050 := by unfold E2 maxE2_1012; decide
  refine ⟨phiMinQ, ?_, ?_⟩
  · intro Bf hlat hdetf
    have h6 := ProgressiveLLL.lllPhi_ratio_le_of_ratio B1 Bf (by norm_num : (1 : ℚ) ≤ 11 / 8)
      hdet1 hdetf hlat hratio
    have hexp_le : k * (k * k - 1) ≤ 6 * (108 * 699050) := by
      have hk1 : k * k ≤ 768 * 768 := Nat.mul_le_mul hk1012 hk1012
      have hk2 : k * (k * k - 1) ≤ 768 * (768 * 768 - 1) := Nat.mul_le_mul hk1012 (by omega)
      omega
    have halpha_bnd : (11 / 8 : ℚ) ^ (k * (k * k - 1)) ≤ ((2 : ℚ) ^ E2) ^ 6 := by
      rw [hE2_eq]
      calc (11 / 8 : ℚ) ^ (k * (k * k - 1))
          ≤ (11 / 8 : ℚ) ^ (6 * (108 * 699050)) := pow_le_pow_right₀ (by norm_num) hexp_le
        _ = (((11 / 8 : ℚ) ^ 108) ^ 699050) ^ 6 := by
            rw [← pow_mul, ← pow_mul, show 108 * 699050 * 6 = 6 * (108 * 699050) by decide]
        _ ≤ (((2 : ℚ) ^ 50) ^ 699050) ^ 6 :=
            pow_le_pow_left₀ (pow_nonneg (pow_nonneg (by norm_num) _) _)
              (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) pow_11_8_108 699050) 6
        _ = ((2 : ℚ) ^ (50 * 699050)) ^ 6 := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, show 50 * (699050 * 6) = (50 * 699050) * 6 by decide]
    have hle6 : (lllPhi (gramMat B1) : ℚ) ^ 6 ≤ ((2 : ℚ) ^ E2 * (lllPhi (gramMat Bf) : ℚ)) ^ 6 := by
      rw [mul_pow]
      exact h6.trans (mul_le_mul_of_nonneg_right halpha_bnd (pow_nonneg (by exact_mod_cast (lllPhi_pos Bf hdetf).le) _))
    have hle : (lllPhi (gramMat B1) : ℚ) ≤ (2 : ℚ) ^ E2 * (lllPhi (gramMat Bf) : ℚ) :=
      le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0)
        (mul_nonneg h2pow_pos.le (by exact_mod_cast (lllPhi_pos Bf hdetf).le)) hle6
    dsimp only [phiMinQ]
    rw [div_le_iff₀ h2pow_pos, mul_comm]
    exact hle
  · have hpos : (0 : ℚ) < (lllPhi (gramMat B1) : ℚ) := by exact_mod_cast lllPhi_pos B1 hdet1
    have hE2_neq : E2 ≠ 0 := by unfold E2 maxE2_1012; decide
    have hstepQ : ((99501 : ℚ) ^ 139 * 2) < (100000 : ℚ) ^ 139 := by
      have h : (2 : ℚ) * 99501 ^ 139 < 100000 ^ 139 := by exact_mod_cast pow_half_99501_139
      simpa [mul_comm] using h
    have hpow : ((99501 : ℚ) ^ 139 * 2) ^ E2 < ((100000 : ℚ) ^ 139) ^ E2 :=
      pow_lt_pow_left₀ hstepQ (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) hE2_neq
    have hL : (99501 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ E2 = ((99501 : ℚ) ^ 139 * 2) ^ E2 := by
      have h1 : (99501 : ℚ) ^ maxSwaps2_1012 = ((99501 : ℚ) ^ 139) ^ E2 := by
        unfold maxSwaps2_1012 E2
        rw [pow_mul]
      rw [h1, mul_pow]
    have hR : (100000 : ℚ) ^ maxSwaps2_1012 = ((100000 : ℚ) ^ 139) ^ E2 := by
      unfold maxSwaps2_1012 E2
      rw [pow_mul]
    have hcore : (99501 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ E2 < (100000 : ℚ) ^ maxSwaps2_1012 := by
      rw [hL, hR]; exact hpow
    dsimp only [phiMinQ]
    rw [mul_div_assoc', lt_div_iff₀ h2pow_pos]
    calc (99501 : ℚ) ^ maxSwaps2_1012 * (lllPhi (gramMat B1) : ℚ) * (2 : ℚ) ^ E2
        = ((99501 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ E2) * (lllPhi (gramMat B1) : ℚ) := by ring
      _ < (100000 : ℚ) ^ maxSwaps2_1012 * (lllPhi (gramMat B1) : ℚ) :=
          mul_lt_mul_of_pos_right hcore hpos

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hk1012 : k ≤ 768)
    (basis : Basis k) (hdet : basis.det ≠ 0) (Bf : Fin k → Fin k → Int)
    (hlat : SameRowLat Bf (fun r c => basis c r)) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams1012_stage2.alpha * gsSqQ Bf (a + 1) (by omega)) :
    HermiteLengthBound gammaNumerator gammaDenominator basis (Bf ⟨0, by omega⟩) := by
  let v : Vector k := Bf ⟨0, by omega⟩
  have hgs0 : gsSqQ Bf 0 (by omega) = (squaredNorm v : ℚ) := by
    rw [← gsR_self Bf hdetf (by omega), gsR_eq_cholesky Bf (by omega) (by omega)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    unfold gramMat squaredNorm v
    simp only [Matrix.of_apply, sq]
  have hsq_nn : (0 : ℝ) ≤ (squaredNorm v : ℝ) := by
    exact_mod_cast (Finset.sum_nonneg fun r _ => sq_nonneg (v r))
  have hdet_sq : ((Matrix.of Bf).det : ℝ) ^ 2 = (|basis.det| : ℝ) ^ 2 := by
    have htr : (Matrix.of (fun r c => basis c r)).det = basis.det := by
      have : Matrix.of (fun r c => basis c r) = basis.transpose := by ext r c; rfl
      rw [this, Matrix.det_transpose]
    have h1 := det_sq_eq_of_sameRowLat hlat (by rw [htr]; exact hdet)
    rw [htr] at h1
    have h2 : ((Matrix.of Bf).det : ℝ) ^ 2 = (basis.det : ℝ) ^ 2 := by exact_mod_cast h1
    rw [h2, sq_abs]
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 fpParams1012_stage2.halpha_ge hlov
  rw [hgs0] at hlll
  simp only [Rat.cast_intCast] at hlll
  rw [hdet_sq] at hlll
  have hsq2 : ((squaredNorm v : ℝ) ^ k) ^ 2 ≤
      (((fpParams1012_stage2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hsq_nn k) hlll 2
  have h2even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have halpha_k : ((fpParams1012_stage2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤
      ((gammaNumerator : ℝ) ^ 4) ^ k := by
    rw [← pow_mul, mul_comm (k * (k - 1) / 2) 2, h2even, mul_comm k (k - 1), pow_mul]
    have h1 : (fpParams1012_stage2.alpha : ℝ) ^ (k - 1) ≤ (fpParams1012_stage2.alpha : ℝ) ^ 767 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams1012_stage2.halpha_ge) (by omega)
    have h2 : (fpParams1012_stage2.alpha : ℝ) ^ 767 ≤ (gammaNumerator : ℝ) ^ 4 := by
      have hq := pow_alpha_1011
      have hR := Rat.cast_le (K := ℝ).mpr hq
      simpa [fpParams1012_stage2] using hR
    have halpha_nn : (0 : ℝ) ≤ (fpParams1012_stage2.alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (fpParams1012_stage2.alpha : ℝ) := by exact_mod_cast fpParams1012_stage2.halpha_ge
      linarith
    exact pow_le_pow_left₀ (pow_nonneg halpha_nn _) (h1.trans h2) k
  have hpow4k : (Real.sqrt (squaredNorm v : ℝ)) ^ (4 * k) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) := by
    have hL : (Real.sqrt (squaredNorm v : ℝ)) ^ (4 * k) = ((squaredNorm v : ℝ) ^ k) ^ 2 := by
      rw [show 4 * k = 2 * (k * 2) by ring, pow_mul, Real.sq_sqrt hsq_nn, pow_mul]
    have hR : ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) =
        ((gammaNumerator : ℝ) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 := by
      rw [mul_pow, show (gammaDenominator : ℝ) = 1 by unfold gammaDenominator; norm_num, div_one]
      have hdet_rpow : ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) = ((|basis.det| : ℝ) ^ 2) ^ 2 := by
        rw [mul_comm 4 k, pow_mul, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
        ring
      rw [hdet_rpow, pow_mul]
    rw [hL, hR]
    calc ((squaredNorm v : ℝ) ^ k) ^ 2
        ≤ (((fpParams1012_stage2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 := hsq2
      _ = ((fpParams1012_stage2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((|basis.det| : ℝ) ^ 2) ^ 2 := by rw [mul_pow]
      _ ≤ ((gammaNumerator : ℝ) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right halpha_k (by positivity)
  have h4k_ne : 4 * k ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) h4k_ne).mp hpow4k

private theorem cyMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp1012 : p ≤ 768) :
    cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * maxSwaps1_1012 + k) (2 * maxSwaps2_1012 + k) + 1 ≤ cycleBound := by
  have hk1012 : k ≤ 768 := hkp.trans hp1012
  have hin5 : inputLimbs p ≤ 4 := (inputLimbs_bounds hp1012).2
  have hout7 : outputLimbs p gammaNumerator gammaDenominator ≤ 5 := (outputLimbs_bounds hp1012).2
  have hgram : cyFPGram k ≤ cyFPGram 768 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _) _
  have hchol : cyFPChol k ≤ cyFPChol 768 := by
    unfold cyFPChol cyFPCholOuter
    have h1 := Nat.mul_le_mul_right cyFPCholInner hk1012
    have h2 : cyFPCholOuter k ≤ cyFPCholOuter 768 := by unfold cyFPCholOuter; omega
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) h2) _
  have hsr : cyFPSR k ≤ cyFPSR 768 := by
    have h1 : cyFPUpdb k ≤ cyFPUpdb 768 := by unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have h2 : cyFPUpdm k ≤ cyFPUpdm 768 := by unfold cyFPUpdm; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    unfold cyFPSR
    exact Nat.add_le_add_left (Nat.mul_le_mul hk1012 (by omega)) _
  have hiter : cyIter k ≤ cyIter 768 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 768 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 768 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have h3 : cyLov k ≤ cyLov 768 := by unfold cyLov; omega
    have h4 : cySwap k ≤ cySwap 768 := by
      unfold cySwap
      have := Nat.mul_le_mul_right FP_L_B hk1012; omega
    have h5 : cyPass k ≤ cyPass 768 := by
      unfold cyPass
      have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hk1012; omega
    unfold cyIter; omega
  have hmain_mono : cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * maxSwaps1_1012 + k) (2 * maxSwaps2_1012 + k) ≤
      cyMain 768 4 5 (2 * maxSwaps1_1012 + 768) (2 * maxSwaps2_1012 + 768) := by
    unfold cyMain cyFPLLL
    have h1 : max (inputLimbs p) FP_L_B ≤ max 4 FP_L_B := max_le_max_right _ hin5
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 5 := max_le_max_left _ hout7
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 768 * (30 + (7 + 9 * max 4 FP_L_B)) :=
      Nat.mul_le_mul hk1012 (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        768 * (15 + 768 * (30 + (7 + 9 * max 4 FP_L_B))) := Nat.mul_le_mul hk1012 (by omega)
    have h5a : (2 * maxSwaps1_1012 + k) * cyIter k ≤ (2 * maxSwaps1_1012 + 768) * cyIter 768 :=
      Nat.mul_le_mul (by omega) hiter
    have h5b : (2 * maxSwaps2_1012 + k) * cyIter k ≤ (2 * maxSwaps2_1012 + 768) * cyIter 768 :=
      Nat.mul_le_mul (by omega) hiter
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        768 * (20 + (7 + 9 * max FP_L_B 5)) := Nat.mul_le_mul hk1012 (by omega)
    omega
  have h1012_le : cyMain 768 4 5 (2 * maxSwaps1_1012 + 768) (2 * maxSwaps2_1012 + 768) + 1 ≤ cycleBound := by
    unfold cyMain cyFPLLL cyIter cyLov cySwap cyPass cyFPSR cyFPUpdb cyFPUpdm cyFPLdtmp cyFPSttmp
      cyFPChol cyFPCholOuter cyFPCholInner cyFPGram cyFPGramStep
      FP_P_WORDS FP_L_B FP_L_BTMP FP_L_W maxSwaps1_1012 maxSwaps2_1012 maxE2_1012 cycleBound
    decide
  omega

-- =====================================================================
-- 4. Main Scored Certificate (`certificate` & `image_matches_artifact`)
-- =====================================================================

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by rw [show image = Gen.image from rfl]; simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; omega, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hp1012 : p ≤ 768 := hpn
  have hk1012 : k ≤ 768 := by omega
  have hk1024 : k ≤ 1024 := by omega
  obtain ⟨hvalid, lay, hinBase_eq, houtBase_eq, hsb_eq⟩ := mkFPLayout hk hkp hp1012
  refine ⟨hvalid, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  obtain ⟨hdet, hfit⟩ := input
  let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
  let s0 := riscvDimensionInitial p Gen.image basis spaceBound gammaNumerator gammaDenominator
  let B0 : Fin k → Fin k → Int := fun r c => basis c r
  have hdet0 : (Matrix.of B0).det ≠ 0 := by
    have : Matrix.of B0 = basis.transpose := by ext r c; rfl
    rw [this, Matrix.det_transpose]; exact hdet
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams1012_stage1.M_sq_0 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits := entryBits_le_208 hp1012
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 208) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 208 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 208 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hmag.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 10 := by
      have : k ≤ 2 ^ 10 := hk1024
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 208) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 416 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 426 := by rw [← pow_add]
  have hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (lay.inBase + 8 + 8 * ((k * u + r) * inputLimbs p)) (inputLimbs p) = B0 ⟨r, hr⟩ ⟨u, hu⟩ := by
    intro r u hr hu
    rw [getS_eq_decodeSigned]
    have hdec_congr : ∀ (L : Nat) (f g : Nat → BitVec 64), (∀ j < L, f j = g j) →
        decodeSigned L f = decodeSigned L g := by
      intro L
      induction L with
      | zero => intro _ _ _; rfl
      | succ L ih =>
        cases L with
        | zero => intro f g h; simp [decodeSigned, h 0 (by omega)]
        | succ m =>
          intro f g h
          simp only [decodeSigned, h 0 (by omega)]
          rw [ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun i hi => h (i + 1) (by omega))]
    rw [hdec_congr (inputLimbs p) _ (signedLimb (basis ⟨u, hu⟩ ⟨r, hr⟩)) (fun j hj => by
      have hlimb := dimensionInitial_limb (by omega : p ≤ 1024) hkp Gen.image basis spaceBound
        gammaNumerator gammaDenominator ⟨u, hu⟩ ⟨r, hr⟩ j hj
      unfold rdW
      rw [hinBase_eq, show DIMENSION_INPUT_BASE + 8 + 8 * ((k * u + r) * inputLimbs p) + 8 * j =
        DIMENSION_INPUT_BASE + 8 * ((k * u + r) * inputLimbs p + j + 1) by ring]
      exact hlimb)]
    have hin_pos : 0 < inputLimbs p := (inputLimbs_bounds hp1012).1
    have hroom : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p := by
      have h := (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l (riscvDimensionEntryBits p + SIGN_BIT_COUNT)
      simpa [inputLimbs, WORD_BITS, SIGN_BIT_COUNT] using h
    have hmag : |basis ⟨u, hu⟩ ⟨r, hr⟩| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
      rw [← Int.natCast_natAbs]
      have h1 : (basis ⟨u, hu⟩ ⟨r, hr⟩).natAbs < 2 ^ (64 * inputLimbs p - 1) :=
        (hfit ⟨u, hu⟩ ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast h1
    exact decodeSigned_signedLimb hin_pos _ (abs_lt.mp hmag).1.le (abs_lt.mp hmag).2
  have hout_fit : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams1012_stage2.alpha * gsSqQ Bf (a + 1) (by omega)) →
      ∀ c : Fin k, -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ Bf ⟨0, by omega⟩ c ∧
        Bf ⟨0, by omega⟩ c < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
    intro Bf hlat hdetf hlov c
    have hhb := hermite_bound_from_lll hk hk1012 basis hdet Bf hlat hdetf hlov
    have hfits := hermite_output_fits hk hkp (by omega : p ≤ 1024) (by unfold gammaDenominator; decide)
      ⟨hdet, hfit⟩ hhb c
    have habs : |Bf ⟨0, by omega⟩ c| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hfits
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨sf, Bf, rMain, hfetch, hx5, hx10, hlatf, hdetf, hlovf, hout_f⟩ :=
    run_fplll_main lay fpParams1012_stage1 fpParams1012_stage2 B0 (s0 := s0)
      (maxSwaps1 := maxSwaps1_1012) (maxSwaps2 := maxSwaps2_1012)
      rfl rfl rfl rfl rfl rfl
      hdet0 hrows0
      (stage1_phi0_bound B0 hk1012 hdet0 hrows0)
      (fun B1 hk2 hdet1 hratio => stage2_phi_bound B1 hk1012 hk2 hdet1 hratio)
      hout_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
  have hcy := cyMain_le_cycleBound hk hkp hp1012
  have hhalt := rMain.halt_success (W := cycleBound) hcy hcy hfetch hx5 hx10
  refine ⟨hhalt.1, ?_, hhalt.2.2⟩
  change HermiteShortVector gammaNumerator gammaDenominator basis
    (riscvDimensionOutput p k gammaNumerator gammaDenominator (Riscv.execute Gen.image cycleBound s0 (some regions)).state)
  rw [hhalt.2.1]
  have hout_eq : riscvDimensionOutput p k gammaNumerator gammaDenominator sf = Bf ⟨0, by omega⟩ := by
    funext c
    unfold riscvDimensionOutput
    dsimp only
    have h1 := hout_f c.val c.isLt
    rw [getS_eq_decodeSigned] at h1
    rw [← h1, houtBase_eq]
    congr 1
    funext j
    unfold rdW
    simp only [dimensionRegions]
    congr 2; ring
  rw [hout_eq]
  refine ⟨?_, ?_, hermite_bound_from_lll hk hk1012 basis hdet Bf hlatf hdetf hlovf⟩
  · intro hv0
    have hrow0 : Matrix.of Bf ⟨0, by omega⟩ = 0 := hv0
    exact hdetf (Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun j => congrFun hrow0 j))
  · obtain ⟨c, hc⟩ := hlatf.2 ⟨0, by omega⟩
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
