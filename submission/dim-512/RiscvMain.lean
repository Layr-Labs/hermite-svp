import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.ProgressiveLLLMath

set_option maxRecDepth 16384

/-!
# Certified RV64IM Two-Stage Progressive Fixed-Point Cholesky LLL Solver (`dim-512`, `n ≤ 512`)

Implements and formally certifies word-aligned (`P = 1920 = 30 × 64` bits) two-stage
progressive fixed-point Cholesky LLL (`delta₁ = 1931/2000` with `alpha₁ = 7/5`, followed by
`delta₂ = 1977/2000` with certified Lovász ratio `alpha₂ = 135594/100000`)
across all `1 ≤ k ≤ p ≤ 512` and all eligible inputs `RiscvDimensionInput p basis`.
-/

set_option exponentiation.threshold 2048

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 512

def cycleBound : Nat := 5080428050889224499

def spaceBound : Nat := 230210816

def gammaNumerator : Nat := 6582839037792195797

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificate (`fpParams1012_stage1`, `fpParams1012_stage2`) & Hermite bound
-- =====================================================================

private theorem pow_2_512 : (2 : ℚ) ^ 512 ≤ (2 : ℚ) ^ 512 := le_rfl

private theorem pow_10_512 : (10 : ℚ) ^ 512 ≤ (2 : ℚ) ^ 1712 := by
  have h1 : (10 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 107 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 16
  calc (10 : ℚ) ^ 512 = ((10 : ℚ) ^ 32) ^ 16 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 107) ^ 16 := h2
    _ = (2 : ℚ) ^ 1712 := by rw [← pow_mul]

private theorem pow_B_256 : (889 / 200 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 551 := by norm_num

private theorem pow_B_512 : (889 / 200 : ℚ) ^ 512 ≤ (2 : ℚ) ^ 1102 := by
  calc (889 / 200 : ℚ) ^ 512 = ((889 / 200 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 551) ^ 2 := pow_le_pow_left₀ (by positivity) pow_B_256 2
    _ = (2 : ℚ) ^ 1102 := by rw [← pow_mul]

private theorem pow_big_256 : (889 / 250 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 512 := by norm_num

private theorem pow_big_512 : (889 / 250 : ℚ) ^ 512 ≤ (2 : ℚ) ^ 1024 := by
  calc (889 / 250 : ℚ) ^ 512 = ((889 / 250 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 512) ^ 2 := pow_le_pow_left₀ (by positivity) pow_big_256 2
    _ = (2 : ℚ) ^ 1024 := by rw [← pow_mul]

private theorem pow_half_stage1 : 2 * 891559 ^ 7 < 1000000 ^ 7 := by norm_num

private theorem pow_half_stage2 : 2 * 963372 ^ 19 < 1000000 ^ 19 := by norm_num

private theorem pow_half_8389_4 : 2 * 8389 ^ 4 < 10000 ^ 4 := by norm_num

private theorem pow_swap1_1_7 : (2 : ℚ) ^ 1 * (891559 : ℚ) ^ 7 ≤ (1000000 : ℚ) ^ 7 := by norm_num

private theorem pow_swap1_big : (2 : ℚ) ^ 297 * (891559 : ℚ) ^ 1794 < (1000000 : ℚ) ^ 1794 := by norm_num

private theorem pow_swap2_1_19 : (2 : ℚ) ^ 1 * (963372 : ℚ) ^ 19 ≤ (1000000 : ℚ) ^ 19 := by norm_num

private theorem pow_alpha1_200 : (3903 / 2500 : ℚ) ^ 200 ≤ (2 : ℚ) ^ 129 := by norm_num

private theorem pow_alpha_511 : (2047000000 / 1458180483 : ℚ) ^ 511 ≤ (gammaNumerator : ℚ) ^ 4 := by
  unfold gammaNumerator
  norm_num

private def maxSwaps1_1012 : Nat := 7 * 38852353
private def maxE2_1012 : Nat := 129 * 111848
private def maxSwaps2_1012 : Nat := 19 * (129 * 111848 + 1)

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private def fpParams1012_stage1 : FPParams where
  alpha := 3903 / 2500
  M_sq_0 := (2 : ℚ) ^ 297
  S1_nat := 2 ^ 154
  d_swap_num := 891559
  d_swap_den := 1000000
  e_half := 7
  delta_num := 1825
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
  halpha_branch := by right; exact le_rfl
  hM_pos := by positivity
  hS1_pos := Nat.one_le_pow _ _ (by decide)
  hM_S1 := by
    change (1 + (512 : ℚ)) * (2 : ℚ) ^ 297 ≤ ((2 ^ 154 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (512 : ℚ)) * (2 : ℚ) ^ 297
        ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 297 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 307 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 308 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 154) ^ 2 := by rw [← pow_mul]
  hS1_le_158 := by norm_num
  hP_big := by
    change (889 / 250 : ℚ) ^ 512 * 100000000 ≤ (2 : ℚ) ^ 1280
    calc (889 / 250 : ℚ) ^ 512 * 100000000
        ≤ (2 : ℚ) ^ 1024 * 100000000 := mul_le_mul_of_nonneg_right pow_big_512 (by norm_num)
      _ ≤ (2 : ℚ) ^ 1024 * (2 : ℚ) ^ 27 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1051 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1280 := q_pow2_le (by decide)
  hP_tight := by
    change (889 / 250 : ℚ) ^ 512 * 10000000 ≤ (2 : ℚ) ^ 1280
    calc (889 / 250 : ℚ) ^ 512 * 10000000
        ≤ (2 : ℚ) ^ 1024 * 10000000 := mul_le_mul_of_nonneg_right pow_big_512 (by norm_num)
      _ ≤ (2 : ℚ) ^ 1024 * (2 : ℚ) ^ 24 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1048 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1280 := q_pow2_le (by decide)
  hP_unred := by
    change 900000 * (889 / 200 : ℚ) ^ 512 * ((2 ^ 154 : Nat) : ℚ) ≤ (2 : ℚ) ^ 1280
    push_cast
    calc 900000 * (889 / 200 : ℚ) ^ 512 * (2 : ℚ) ^ 154
        ≤ (2 : ℚ) ^ 20 * (2 : ℚ) ^ 1102 * (2 : ℚ) ^ 154 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_B_512 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1276 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 1280 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_stage1
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 3 - 1 = 191 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 154 < 191))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 3 + 1) - 1 = 447 by decide]
    have hnat : 512 * (2 ^ 154) ^ 2 < 2 ^ 447 := by
      calc 512 * (2 ^ 154) ^ 2 = 2 ^ 9 * (2 ^ 154) ^ 2 := by rw [show (512 : Nat) = 2 ^ 9 by decide]
        _ = 2 ^ 9 * 2 ^ (154 * 2) := by rw [← pow_mul]
        _ = 2 ^ (9 + 154 * 2) := by rw [← pow_add]
        _ < 2 ^ 447 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (36 - 20) - 1 = 1023 by decide]
    have hnat : 512 * (2 ^ 154) ^ 2 < 2 ^ 1023 := by
      calc 512 * (2 ^ 154) ^ 2 = 2 ^ 9 * (2 ^ 154) ^ 2 := by rw [show (512 : Nat) = 2 ^ 9 by decide]
        _ = 2 ^ 9 * 2 ^ (154 * 2) := by rw [← pow_mul]
        _ = 2 ^ (9 + 154 * 2) := by rw [← pow_add]
        _ < 2 ^ 1023 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (512 : ℚ) + 2) * ((2 ^ 154 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1280 < (2 : ℚ) ^ 2303
    push_cast
    calc (4 * (512 : ℚ) + 2) * ((2 : ℚ) ^ 154) ^ 2 * (2 : ℚ) ^ 1280
        ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 308 * (2 : ℚ) ^ 1280 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1600 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2303 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (2 : ℚ) ^ 512 * ((2 ^ 154 : Nat) : ℚ) < (2 : ℚ) ^ 831
    push_cast
    calc 3 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 154
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 154 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_2_512 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 668 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 831 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (2 : ℚ) ^ 512 * ((2 ^ 154 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 831
    push_cast
    calc 7 * (2 : ℚ) ^ 512 * ((2 : ℚ) ^ 154) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 308 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_2_512 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 823 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 831 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (2 : ℚ) ^ 512 * ((2 ^ 154 : Nat) : ℚ) * (2 : ℚ) ^ 1280 < (2 : ℚ) ^ 2303
    push_cast
    calc 3 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 154 * (2 : ℚ) ^ 1280
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 154 * (2 : ℚ) ^ 1280 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_2_512 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1948 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2303 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (2 : ℚ) ^ 512 * ((2 ^ 154 : Nat) : ℚ) * (2 : ℚ) ^ 1280 < (2 : ℚ) ^ 2303
    push_cast
    calc 6 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 154 * (2 : ℚ) ^ 1280
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 154 * (2 : ℚ) ^ 1280 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_2_512 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1949 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2303 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 1280 < (2 : ℚ) ^ 1343
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (512 : ℚ) + 2) * ((2 ^ 154 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1280 * (2047 : ℚ) < (2 : ℚ) ^ 2303
    push_cast
    calc (4 * (512 : ℚ) + 2) * ((2 : ℚ) ^ 154) ^ 2 * (2 : ℚ) ^ 1280 * (2047 : ℚ)
        ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 308 * (2 : ℚ) ^ 1280 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1611 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2303 := q_pow2_lt (by decide)

private def fpParams1012_stage2 : FPParams where
  alpha := 2047000000 / 1458180483
  M_sq_0 := (2 : ℚ) ^ 305
  S1_nat := 2 ^ 158
  d_swap_num := 963372
  d_swap_den := 1000000
  e_half := 19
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
  halpha_branch := by left; norm_num
  hM_pos := by positivity
  hS1_pos := Nat.one_le_pow _ _ (by decide)
  hM_S1 := by
    change (1 + (512 : ℚ)) * (2 : ℚ) ^ 305 ≤ ((2 ^ 158 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (512 : ℚ)) * (2 : ℚ) ^ 305
        ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 305 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 315 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 316 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 158) ^ 2 := by rw [← pow_mul]
  hS1_le_158 := by norm_num
  hP_big := by
    change (889 / 250 : ℚ) ^ 512 * 100000000 ≤ (2 : ℚ) ^ 1280
    calc (889 / 250 : ℚ) ^ 512 * 100000000
        ≤ (2 : ℚ) ^ 1024 * 100000000 := mul_le_mul_of_nonneg_right pow_big_512 (by norm_num)
      _ ≤ (2 : ℚ) ^ 1024 * (2 : ℚ) ^ 27 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1051 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1280 := q_pow2_le (by decide)
  hP_tight := by
    change (889 / 250 : ℚ) ^ 512 * 10000000 ≤ (2 : ℚ) ^ 1280
    calc (889 / 250 : ℚ) ^ 512 * 10000000
        ≤ (2 : ℚ) ^ 1024 * 10000000 := mul_le_mul_of_nonneg_right pow_big_512 (by norm_num)
      _ ≤ (2 : ℚ) ^ 1024 * (2 : ℚ) ^ 24 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1048 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1280 := q_pow2_le (by decide)
  hP_unred := by
    change 900000 * (889 / 200 : ℚ) ^ 512 * ((2 ^ 158 : Nat) : ℚ) ≤ (2 : ℚ) ^ 1280
    push_cast
    calc 900000 * (889 / 200 : ℚ) ^ 512 * (2 : ℚ) ^ 158
        ≤ (2 : ℚ) ^ 20 * (2 : ℚ) ^ 1102 * (2 : ℚ) ^ 158 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_B_512 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1280 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 1280 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_stage2
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 3 - 1 = 191 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 158 < 191))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 3 + 1) - 1 = 447 by decide]
    have hnat : 512 * (2 ^ 158) ^ 2 < 2 ^ 447 := by
      calc 512 * (2 ^ 158) ^ 2 = 2 ^ 9 * (2 ^ 158) ^ 2 := by rw [show (512 : Nat) = 2 ^ 9 by decide]
        _ = 2 ^ 9 * 2 ^ (158 * 2) := by rw [← pow_mul]
        _ = 2 ^ (9 + 158 * 2) := by rw [← pow_add]
        _ < 2 ^ 447 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (36 - 20) - 1 = 1023 by decide]
    have hnat : 512 * (2 ^ 158) ^ 2 < 2 ^ 1023 := by
      calc 512 * (2 ^ 158) ^ 2 = 2 ^ 9 * (2 ^ 158) ^ 2 := by rw [show (512 : Nat) = 2 ^ 9 by decide]
        _ = 2 ^ 9 * 2 ^ (158 * 2) := by rw [← pow_mul]
        _ = 2 ^ (9 + 158 * 2) := by rw [← pow_add]
        _ < 2 ^ 1023 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (512 : ℚ) + 2) * ((2 ^ 158 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1280 < (2 : ℚ) ^ 2303
    push_cast
    calc (4 * (512 : ℚ) + 2) * ((2 : ℚ) ^ 158) ^ 2 * (2 : ℚ) ^ 1280
        ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 316 * (2 : ℚ) ^ 1280 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1608 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2303 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (2 : ℚ) ^ 512 * ((2 ^ 158 : Nat) : ℚ) < (2 : ℚ) ^ 831
    push_cast
    calc 3 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 158
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 158 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_2_512 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 672 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 831 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (2 : ℚ) ^ 512 * ((2 ^ 158 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 831
    push_cast
    norm_num
  hSR_MU_fit := by
    change 3 * (2 : ℚ) ^ 512 * ((2 ^ 158 : Nat) : ℚ) * (2 : ℚ) ^ 1280 < (2 : ℚ) ^ 2303
    push_cast
    calc 3 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 158 * (2 : ℚ) ^ 1280
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 158 * (2 : ℚ) ^ 1280 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_2_512 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1952 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2303 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (2 : ℚ) ^ 512 * ((2 ^ 158 : Nat) : ℚ) * (2 : ℚ) ^ 1280 < (2 : ℚ) ^ 2303
    push_cast
    calc 6 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 158 * (2 : ℚ) ^ 1280
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 512 * (2 : ℚ) ^ 158 * (2 : ℚ) ^ 1280 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_2_512 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1953 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2303 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 1280 < (2 : ℚ) ^ 1343
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (512 : ℚ) + 2) * ((2 ^ 158 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 1280 * (2047 : ℚ) < (2 : ℚ) ^ 2303
    push_cast
    calc (4 * (512 : ℚ) + 2) * ((2 : ℚ) ^ 158) ^ 2 * (2 : ℚ) ^ 1280 * (2047 : ℚ)
        ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 316 * (2 : ℚ) ^ 1280 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1619 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2303 := q_pow2_lt (by decide)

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

private theorem entryBits_le_144 {p : Nat} (hp : p ≤ 512) : riscvDimensionEntryBits p ≤ 144 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 128 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 512) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 3 := by
  have hb := entryBits_le_144 hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 512) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 4 := by
  have hb := entryBits_le_144 hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 6582839037792195797 := by decide
  have hlog : (6582839037792195797 : Nat).log2 = 62 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 5624 := by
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

private theorem mkFPLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp1012 : p ≤ 512) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ lay : FPLayout regions k inL outL,
      lay.inBase = DIMENSION_INPUT_BASE ∧
      lay.outBase = regions.output.1 ∧
      lay.sb = DIMENSION_INPUT_BASE + 8 * ((FP_N * (FP_N - 1) / 2) * FP_L_MU) := by
  intro regions inL outL
  have hk1012 : k ≤ 512 := hkp.trans hp1012
  have hk1024 : k ≤ 1024 := by omega
  have hinB := inputLimbs_bounds hp1012
  have houtB := outputLimbs_bounds hp1012
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 512 * 512 := Nat.mul_le_mul hk1012 hk1012
  have htri : k * (k - 1) / 2 ≤ 512 * 511 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk1012 (by omega))
  have hin_words : k * k * inL ≤ 512 * 512 * 3 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 512 * 4 := Nat.mul_le_mul hk1012 houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (5624 + 8 * (1 + 512 * 512 * 3) + 8 * (512 * 4)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  have hscr1_eq : regions.scratch.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hout_base_eq : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have htot : regions.scratch.1 + regions.scratch.2 = DIMENSION_INPUT_BASE + 8 * 3596308 := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hbyte, hin_eq, hout_eq]
    unfold fixedSpaceBits WORD_BITS spaceBound
    omega
  have hvalid : DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
    unfold DimensionLayoutValid
    refine ⟨?_, ?_, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · unfold spaceBound; omega
    · unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE spaceBound Riscv.dataBase MEMORY_BYTES
      rw [Gen.image_data_empty, hin_eq, hout_eq]
      simp only [List.length_nil, Nat.sub_zero]; omega
  let PREFIX := (FP_N * (FP_N - 1) / 2) * FP_L_MU
  let restWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 3 * k * FP_L_W
  let muWords := k * (k - 1) / 2 * FP_L_MU
  let sbVal := DIMENSION_INPUT_BASE + 8 * PREFIX
  have hPREFIX_val : PREFIX = 2747136 := by unfold PREFIX FP_N FP_L_MU; decide
  have hrest_le : restWords ≤ 849172 := by
    dsimp only [restWords]
    unfold FP_L_W FP_L_B FP_L_BTMP
    have h1 : k * k * 3 ≤ 512 * 512 * 3 := Nat.mul_le_mul_right 3 hk_sq
    have h2 : k * 13 ≤ 512 * 13 := Nat.mul_le_mul_right 13 hk1012
    have h3 : 3 * k * 36 ≤ 3 * 512 * 36 := by
      have := Nat.mul_le_mul_right 36 (Nat.mul_le_mul_left 3 hk1012)
      simpa [mul_assoc] using this
    omega
  have hmu_le_prefix : muWords ≤ PREFIX := by
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    dsimp only [muWords, PREFIX, FP_N]
    exact h4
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
  have hsb_ok : BufOk regions sbVal restWords true := by
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · unfold sbVal PREFIX DIMENSION_INPUT_BASE FP_N FP_L_MU; decide
    · have hsum : sbVal + 8 * restWords = DIMENSION_INPUT_BASE + 8 * (PREFIX + restWords) := by
        dsimp only [sbVal]; ring
      rw [hsum]
      have hle : PREFIX + restWords ≤ 3596308 := by omega
      have hlt : DIMENSION_INPUT_BASE + 8 * (PREFIX + restWords) < 2 ^ 64 := by
        unfold DIMENSION_INPUT_BASE; omega
      unfold MEMORY_BYTES; exact hlt.le
    · have h1 : regions.scratch.1 ≤ sbVal + 8 * t := by
        rw [hscr1_eq]
        have hw : 1 + k * k * inL + k * outL ≤ PREFIX := by omega
        dsimp only [sbVal]; omega
      have h2 : sbVal + 8 * t + 8 ≤ regions.scratch.1 + regions.scratch.2 := by
        rw [htot]
        have hle : PREFIX + t + 1 ≤ 3596308 := by omega
        dsimp only [sbVal]; omega
      exact permits_scratch h1 h2 true
  have hsb_lt : sbVal + 8 * restWords < 2 ^ 64 := by
    have hsum : sbVal + 8 * restWords = DIMENSION_INPUT_BASE + 8 * (PREFIX + restWords) := by
      dsimp only [sbVal]; ring
    rw [hsum]
    have hle : PREFIX + restWords ≤ 3596308 := by omega
    unfold DIMENSION_INPUT_BASE; omega
  have hmu_ok : BufOk regions DIMENSION_INPUT_BASE muWords true := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; decide, ?_, fun t ht => ?_⟩
    · have hsum : DIMENSION_INPUT_BASE + 8 * muWords ≤ DIMENSION_INPUT_BASE + 8 * PREFIX := by
        have := Nat.mul_le_mul_left 8 hmu_le_prefix; omega
      have hlt : DIMENSION_INPUT_BASE + 8 * muWords < 2 ^ 64 := by
        have hP : DIMENSION_INPUT_BASE + 8 * PREFIX = 2097152 + 8 * 2747136 := by
          unfold PREFIX DIMENSION_INPUT_BASE FP_N FP_L_MU; decide
        omega
      unfold MEMORY_BYTES; exact hlt.le
    · have hItot : regions.input.1 = DIMENSION_INPUT_BASE ∧
          regions.input.2 = 8 * (1 + k * k * inL) := by
        simp [regions, dimensionRegions, hin_eq]
      have hOtot : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) ∧
          regions.output.2 = 8 * (k * outL) := by
        refine ⟨hout_base_eq, ?_⟩
        simp [regions, dimensionRegions, hout_eq]
      by_cases hcase1 : t < 1 + k * k * inL
      · apply permits_input
        · have := hItot.1; omega
        · have := hItot.2; omega
      · by_cases hcase2 : t < (1 + k * k * inL) + k * outL
        · apply permits_output
          · have := hOtot.1; omega
          · have := hOtot.2; omega
        · apply permits_scratch
          · rw [hscr1_eq]; omega
          · rw [htot]
            have htbound : t + 1 ≤ 3596308 := by
              have := Nat.mul_le_mul_right FP_L_MU htri
              have hm : muWords ≤ 2747136 := by
                dsimp only [muWords]; omega
              omega
            omega
  refine ⟨hvalid, ⟨{
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := sbVal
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
    hmu_ok := hmu_ok
    hsb_eq := by dsimp only [sbVal, PREFIX]
    hin_sb := by
      dsimp only [sbVal]
      have hb : 8 + 8 * (k * k * inL) ≤ 8 * PREFIX := by
        have hw : 1 + k * k * inL ≤ PREFIX := by omega
        omega
      omega
    hout_sb := by
      dsimp only [sbVal]
      have hw : 1 + k * k * inL + k * outL ≤ PREFIX := by omega
      omega
    hin_out := by rw [hout_base_eq]; omega }, rfl, rfl, by dsimp only [sbVal, PREFIX]⟩⟩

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
    (hk1012 : k ≤ 512)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 297) (_hk2 : 2 ≤ k) :
    (891559 : ℚ) ^ maxSwaps1_1012 * (lllPhi (gramMat B0) : ℚ) < (1000000 : ℚ) ^ maxSwaps1_1012 * 1 := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 297) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 297 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (297 * (512 * 511 / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 297) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    have hexp : 297 * (k * (k - 1) / 2) ≤ 297 * (512 * 511 / 2) := by
      have htri : k * (k - 1) / 2 ≤ 512 * 511 / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hk1012 (by omega))
      omega
    exact h1.trans (q_pow2_le hexp)
  let E := 297 * (512 * 511 / 2)
  let Eblk := E / 1 + 1
  have hmax1 : maxSwaps1_1012 = 7 * Eblk := by unfold maxSwaps1_1012 Eblk E; decide
  have hEblk : E < 1 * Eblk := by unfold Eblk E; decide
  have h2E : (2 : ℚ) ^ E < (2 : ℚ) ^ (1 * Eblk) := q_pow2_lt hEblk
  have hblock : (891559 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ (1 * Eblk) ≤ (1000000 : ℚ) ^ maxSwaps1_1012 := by
    have hpow := pow_le_pow_left₀ (by positivity) pow_swap1_1_7 Eblk
    calc (891559 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ (1 * Eblk)
        = (2 : ℚ) ^ (1 * Eblk) * (891559 : ℚ) ^ (7 * Eblk) := by
            rw [hmax1]; ring
      _ = ((2 : ℚ) ^ 1 * (891559 : ℚ) ^ 7) ^ Eblk := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ ((1000000 : ℚ) ^ 7) ^ Eblk := hpow
      _ = (1000000 : ℚ) ^ maxSwaps1_1012 := by
            rw [hmax1, ← pow_mul]
  rw [mul_one]
  calc (891559 : ℚ) ^ maxSwaps1_1012 * (lllPhi (gramMat B0) : ℚ)
      ≤ (891559 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ E :=
        mul_le_mul_of_nonneg_left hphi_le (pow_nonneg (by norm_num) _)
    _ < (891559 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ (1 * Eblk) :=
        mul_lt_mul_of_pos_left h2E (pow_pos (by norm_num) _)
    _ ≤ (1000000 : ℚ) ^ maxSwaps1_1012 := hblock

private theorem stage1_swap_budget_bound {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk1012 : k ≤ 512)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 297) :
    ∀ j, 1 ≤ j → j < k →
      (891559 : ℚ) ^ (swapBudget1 j) * (bD (gramMat B0) j : ℚ) <
        (1000000 : ℚ) ^ (swapBudget1 j) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 297) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 297 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hblock : (2 : ℚ) ^ 297 * (891559 : ℚ) ^ 1794 < (1000000 : ℚ) ^ 1794 := pow_swap1_big
  intro j hj1 hjk
  let E := 297 * j
  have hb := hbD_le j (by omega)
  have hb2 : (bD (gramMat B0) j : ℚ) ≤ (2 : ℚ) ^ E := by
    dsimp only [E]
    rwa [← pow_mul] at hb
  have hpow : ((2 : ℚ) ^ 297 * (891559 : ℚ) ^ 1794) ^ j < ((1000000 : ℚ) ^ 1794) ^ j :=
    pow_lt_pow_left₀ hblock (by positivity) (by omega)
  have hL : (891559 : ℚ) ^ (swapBudget1 j) * (2 : ℚ) ^ E =
      ((2 : ℚ) ^ 297 * (891559 : ℚ) ^ 1794) ^ j := by
    unfold swapBudget1
    dsimp only [E]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    ring
  have hR : (1000000 : ℚ) ^ (swapBudget1 j) = ((1000000 : ℚ) ^ 1794) ^ j := by
    unfold swapBudget1
    rw [← pow_mul]
  calc (891559 : ℚ) ^ (swapBudget1 j) * (bD (gramMat B0) j : ℚ)
      ≤ (891559 : ℚ) ^ (swapBudget1 j) * (2 : ℚ) ^ E :=
        mul_le_mul_of_nonneg_left hb2 (pow_nonneg (by norm_num) _)
    _ = ((2 : ℚ) ^ 297 * (891559 : ℚ) ^ 1794) ^ j := hL
    _ < ((1000000 : ℚ) ^ 1794) ^ j := hpow
    _ = (1000000 : ℚ) ^ (swapBudget1 j) := by rw [hR]

private theorem stage2_swap_budget_bound {k : Nat} :
    ∀ j, 1 ≤ j → j < k →
      (963372 : ℚ) ^ (swapBudget2 k j) * (3903 / 2500 : ℚ) ^ (j * (k - j)) <
        (1000000 : ℚ) ^ (swapBudget2 k j) := by
  have hblock12 : (963372 : ℚ) ^ 12 * (3903 / 2500) ≤ (997670 / 1000000) * (1000000 : ℚ) ^ 12 := by norm_num
  have hrem11 : (963372 : ℚ) ^ 11 * (3903 / 2500) ≤ (1035602 / 1000000) * (1000000 : ℚ) ^ 11 := by norm_num
  have hbase : (963372 : ℚ) ^ 191 * (3903 / 2500 : ℚ) ^ 16 < (1000000 : ℚ) ^ 191 := by
    have hpow15 := pow_le_pow_left₀ (by positivity) hblock12 15
    have hrempos : 0 ≤ (963372 : ℚ) ^ 11 * (3903 / 2500) := by positivity
    have hbound : ((963372 : ℚ) ^ 12 * (3903 / 2500)) ^ 15 * ((963372 : ℚ) ^ 11 * (3903 / 2500)) ≤
        ((997670 / 1000000) * (1000000 : ℚ) ^ 12) ^ 15 *
          ((1035602 / 1000000) * (1000000 : ℚ) ^ 11) :=
      mul_le_mul hpow15 hrem11 hrempos (by positivity)
    have hfin : ((997670 / 1000000 : ℚ) * (1000000 : ℚ) ^ 12) ^ 15 *
        ((1035602 / 1000000) * (1000000 : ℚ) ^ 11) < (1000000 : ℚ) ^ 191 := by
      have heq : ((997670 / 1000000 : ℚ) * (1000000 : ℚ) ^ 12) ^ 15 *
          ((1035602 / 1000000) * (1000000 : ℚ) ^ 11) =
          ((997670 / 1000000 : ℚ) ^ 15 * (1035602 / 1000000)) * (1000000 : ℚ) ^ 191 := by
        calc ((997670 / 1000000 : ℚ) * (1000000 : ℚ) ^ 12) ^ 15 *
              ((1035602 / 1000000) * (1000000 : ℚ) ^ 11)
            = ((997670 / 1000000 : ℚ) ^ 15 * (1000000 : ℚ) ^ (12 * 15)) *
                ((1035602 / 1000000) * (1000000 : ℚ) ^ 11) := by rw [mul_pow, ← pow_mul]
          _ = ((997670 / 1000000 : ℚ) ^ 15 * (1035602 / 1000000)) *
                ((1000000 : ℚ) ^ (12 * 15) * (1000000 : ℚ) ^ 11) := by ring
          _ = ((997670 / 1000000 : ℚ) ^ 15 * (1035602 / 1000000)) *
                (1000000 : ℚ) ^ (12 * 15 + 11) := by rw [← pow_add]
          _ = ((997670 / 1000000 : ℚ) ^ 15 * (1035602 / 1000000)) *
                (1000000 : ℚ) ^ 191 := by
                have h1 : 12 * 15 + 11 = 191 := by norm_num
                rw [h1]
      rw [heq]
      have hcoef : (997670 / 1000000 : ℚ) ^ 15 * (1035602 / 1000000) < 1 := by norm_num
      have hpos : (0 : ℚ) < (1000000 : ℚ) ^ 191 := by positivity
      nlinarith
    have hlhs : ((963372 : ℚ) ^ 12 * (3903 / 2500)) ^ 15 * ((963372 : ℚ) ^ 11 * (3903 / 2500)) =
        (963372 : ℚ) ^ 191 * (3903 / 2500 : ℚ) ^ 16 := by
      calc ((963372 : ℚ) ^ 12 * (3903 / 2500)) ^ 15 * ((963372 : ℚ) ^ 11 * (3903 / 2500))
          = ((963372 : ℚ) ^ (12 * 15) * (3903 / 2500 : ℚ) ^ 15) *
              ((963372 : ℚ) ^ 11 * (3903 / 2500)) := by rw [mul_pow, ← pow_mul]
        _ = ((963372 : ℚ) ^ (12 * 15) * (963372 : ℚ) ^ 11) *
              ((3903 / 2500 : ℚ) ^ 15 * (3903 / 2500)) := by ring
        _ = (963372 : ℚ) ^ (12 * 15 + 11) * (3903 / 2500 : ℚ) ^ (15 + 1) := by
              have h1 : (963372 : ℚ) ^ (12 * 15) * (963372 : ℚ) ^ 11 =
                  (963372 : ℚ) ^ (12 * 15 + 11) := by rw [← pow_add]
              have h2 : (3903 / 2500 : ℚ) ^ 15 * (3903 / 2500) =
                  (3903 / 2500 : ℚ) ^ (15 + 1) := by rw [← pow_succ]
              rw [h1, h2]
        _ = (963372 : ℚ) ^ 191 * (3903 / 2500 : ℚ) ^ 16 := by
              have h1 : 12 * 15 + 11 = 191 := by norm_num
              have h2 : 15 + 1 = 16 := by norm_num
              rw [h1, h2]
    rw [← hlhs]
    exact lt_of_le_of_lt hbound hfin
  intro j hj1 hjk
  set x := j * (k - j) with hxdef
  have hxpos : 0 < x := by
    rw [hxdef]; exact Nat.mul_pos (by omega) (by omega)
  set S := swapBudget2 k j with hSdef
  have hSval : S = (191 * x) / 16 + 1 := by
    rw [hSdef]; unfold swapBudget2; rw [hxdef]
  have hSx : 191 * x < 16 * S := by
    have hdm := Nat.div_add_mod (191 * x) 16
    have hlt := Nat.mod_lt (191 * x) (by decide : 0 < 16)
    rw [hSval]
    omega
  set e := 16 * S - 191 * x with hedef
  have hepos : 1 ≤ e := by omega
  have heq : 16 * S = e + 191 * x := by omega
  have hdiff : (963372 : ℚ) ^ e ≤ (1000000 : ℚ) ^ e :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have hbx : ((963372 : ℚ) ^ 191 * (3903 / 2500 : ℚ) ^ 16) ^ x <
      ((1000000 : ℚ) ^ 191) ^ x :=
    pow_lt_pow_left₀ hbase (by positivity) (by omega : x ≠ 0)
  have hprod : (963372 : ℚ) ^ e * ((963372 : ℚ) ^ 191 * (3903 / 2500 : ℚ) ^ 16) ^ x <
      (1000000 : ℚ) ^ e * ((1000000 : ℚ) ^ 191) ^ x := by
    calc (963372 : ℚ) ^ e * ((963372 : ℚ) ^ 191 * (3903 / 2500 : ℚ) ^ 16) ^ x
        < (963372 : ℚ) ^ e * ((1000000 : ℚ) ^ 191) ^ x :=
          mul_lt_mul_of_pos_left hbx (by positivity)
      _ ≤ (1000000 : ℚ) ^ e * ((1000000 : ℚ) ^ 191) ^ x :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
  have hlhs : (963372 : ℚ) ^ e * ((963372 : ℚ) ^ 191 * (3903 / 2500 : ℚ) ^ 16) ^ x =
      ((963372 : ℚ) ^ S * (3903 / 2500 : ℚ) ^ x) ^ 16 := by
    calc (963372 : ℚ) ^ e * ((963372 : ℚ) ^ 191 * (3903 / 2500 : ℚ) ^ 16) ^ x
        = (963372 : ℚ) ^ e * ((963372 : ℚ) ^ (191 * x) * (3903 / 2500 : ℚ) ^ (16 * x)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = (963372 : ℚ) ^ (e + 191 * x) * (3903 / 2500 : ℚ) ^ (16 * x) := by
            rw [← mul_assoc, ← pow_add]
      _ = (963372 : ℚ) ^ (16 * S) * (3903 / 2500 : ℚ) ^ (16 * x) := by rw [← heq]
      _ = ((963372 : ℚ) ^ S * (3903 / 2500 : ℚ) ^ x) ^ 16 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            rw [show S * 16 = 16 * S by omega, show x * 16 = 16 * x by omega]
  have hrhs : (1000000 : ℚ) ^ e * ((1000000 : ℚ) ^ 191) ^ x =
      ((1000000 : ℚ) ^ S) ^ 16 := by
    rw [← pow_mul, ← pow_add, ← heq, ← pow_mul, show 16 * S = S * 16 by omega]
  have hpow16 : ((963372 : ℚ) ^ S * (3903 / 2500 : ℚ) ^ x) ^ 16 <
      ((1000000 : ℚ) ^ S) ^ 16 := by
    rw [← hlhs, ← hrhs]
    exact hprod
  exact lt_of_pow_lt_pow_left₀ 16 (by positivity) hpow16

private theorem stage2_phi_bound {k : Nat} (B1 : Fin k → Fin k → Int)
    (hk1012 : k ≤ 512) (_hk2 : 2 ≤ k)
    (hdet1 : (Matrix.of B1).det ≠ 0)
    (hratio : ∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ (3903 / 2500 : ℚ) * gsSqQ B1 (a + 1) (by omega)) :
    ∃ phiMinQ : ℚ,
      (∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B1 → (Matrix.of Bf).det ≠ 0 →
        phiMinQ ≤ (lllPhi (gramMat Bf) : ℚ)) ∧
      (963372 : ℚ) ^ maxSwaps2_1012 * (lllPhi (gramMat B1) : ℚ) < (1000000 : ℚ) ^ maxSwaps2_1012 * phiMinQ := by
  let E2 : Nat := maxE2_1012
  let phiMinQ : ℚ := (lllPhi (gramMat B1) : ℚ) / (2 : ℚ) ^ E2
  have h2pow_pos : (0 : ℚ) < (2 : ℚ) ^ E2 := pow_pos (by norm_num) _
  have hE2_eq : E2 = 129 * 111848 := by unfold E2 maxE2_1012; decide
  refine ⟨phiMinQ, ?_, ?_⟩
  · intro Bf hlat hdetf
    have h6 := ProgressiveLLL.lllPhi_ratio_le_of_ratio B1 Bf (by norm_num : (1 : ℚ) ≤ 3903 / 2500)
      hdet1 hdetf hlat hratio
    have hexp_le : k * (k * k - 1) ≤ 6 * (200 * 111848) := by
      have hk1 : k * k ≤ 512 * 512 := Nat.mul_le_mul hk1012 hk1012
      have hk2 : k * (k * k - 1) ≤ 512 * (512 * 512 - 1) := Nat.mul_le_mul hk1012 (by omega)
      omega
    have halpha_bnd : (3903 / 2500 : ℚ) ^ (k * (k * k - 1)) ≤ ((2 : ℚ) ^ E2) ^ 6 := by
      rw [hE2_eq]
      calc (3903 / 2500 : ℚ) ^ (k * (k * k - 1))
          ≤ (3903 / 2500 : ℚ) ^ (6 * (200 * 111848)) := pow_le_pow_right₀ (by norm_num) hexp_le
        _ = (((3903 / 2500 : ℚ) ^ 200) ^ 111848) ^ 6 := by
            rw [← pow_mul, ← pow_mul, show 200 * 111848 * 6 = 6 * (200 * 111848) by decide]
        _ ≤ (((2 : ℚ) ^ 129) ^ 111848) ^ 6 :=
            pow_le_pow_left₀ (pow_nonneg (pow_nonneg (by norm_num) _) _)
              (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) pow_alpha1_200 111848) 6
        _ = ((2 : ℚ) ^ (129 * 111848)) ^ 6 := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, show 129 * (111848 * 6) = (129 * 111848) * 6 by decide]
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
    let Eblk := E2 / 1 + 1
    have hmax2 : maxSwaps2_1012 = 19 * Eblk := by unfold maxSwaps2_1012 Eblk E2 maxE2_1012; decide
    have hEblk : E2 < 1 * Eblk := by unfold Eblk E2; decide
    have h2E2 : (2 : ℚ) ^ E2 < (2 : ℚ) ^ (1 * Eblk) := q_pow2_lt hEblk
    have hcore : (963372 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ E2 < (1000000 : ℚ) ^ maxSwaps2_1012 := by
      have hblock : (963372 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ (1 * Eblk) ≤
          (1000000 : ℚ) ^ maxSwaps2_1012 := by
        have hpow := pow_le_pow_left₀ (by positivity) pow_swap2_1_19 Eblk
        calc (963372 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ (1 * Eblk)
            = (2 : ℚ) ^ (1 * Eblk) * (963372 : ℚ) ^ (19 * Eblk) := by
                rw [hmax2]; ring
          _ = ((2 : ℚ) ^ 1 * (963372 : ℚ) ^ 19) ^ Eblk := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
          _ ≤ ((1000000 : ℚ) ^ 19) ^ Eblk := hpow
          _ = (1000000 : ℚ) ^ maxSwaps2_1012 := by
                rw [hmax2, ← pow_mul]
      calc (963372 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ E2
          < (963372 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ (1 * Eblk) :=
            mul_lt_mul_of_pos_left h2E2 (pow_pos (by norm_num) _)
        _ ≤ (1000000 : ℚ) ^ maxSwaps2_1012 := hblock
    dsimp only [phiMinQ]
    rw [mul_div_assoc', lt_div_iff₀ h2pow_pos]
    calc (963372 : ℚ) ^ maxSwaps2_1012 * (lllPhi (gramMat B1) : ℚ) * (2 : ℚ) ^ E2
        = ((963372 : ℚ) ^ maxSwaps2_1012 * (2 : ℚ) ^ E2) * (lllPhi (gramMat B1) : ℚ) := by ring
      _ < (1000000 : ℚ) ^ maxSwaps2_1012 * (lllPhi (gramMat B1) : ℚ) :=
          mul_lt_mul_of_pos_right hcore hpos

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hk1012 : k ≤ 512)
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
    have h1 : (fpParams1012_stage2.alpha : ℝ) ^ (k - 1) ≤ (fpParams1012_stage2.alpha : ℝ) ^ 511 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams1012_stage2.halpha_ge) (by omega)
    have h2 : (fpParams1012_stage2.alpha : ℝ) ^ 511 ≤ (gammaNumerator : ℝ) ^ 4 := by
      have hq := pow_alpha_511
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

private theorem cyMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp1012 : p ≤ 512) :
    cyMainRef k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator) + 1 ≤ cycleBound := by
  have hk1012 : k ≤ 512 := hkp.trans hp1012
  have hin3 : inputLimbs p ≤ 3 := (inputLimbs_bounds hp1012).2
  have hout4 : outputLimbs p gammaNumerator gammaDenominator ≤ 4 := (outputLimbs_bounds hp1012).2
  have hgram : cyFPGram k ≤ cyFPGram 512 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _) _
  have hbase_chol : cyFPCholBase k ≤ cyFPCholBase 512 := by
    unfold cyFPCholBase; omega
  have hIterAt_mono : ∀ j, j < k → cyIterAt k j ≤ cyIterAt 512 j := by
    intro j hjk
    have hcholAt0 : cyFPCholAt k j 0 ≤ cyFPCholAt 512 j 0 := by
      have hm : (j + 0) * cyFPCholBase k ≤ (j + 0) * cyFPCholBase 512 :=
        Nat.mul_le_mul_left _ hbase_chol
      unfold cyFPCholAt
      omega
    have hcholAt1 : cyFPCholAt k j 1 ≤ cyFPCholAt 512 j 1 := by
      have hm : (j + 1) * cyFPCholBase k ≤ (j + 1) * cyFPCholBase 512 :=
        Nat.mul_le_mul_left _ hbase_chol
      unfold cyFPCholAt
      omega
    have hsrAt : cyFPSRAt k j ≤ cyFPSRAt 512 j := by
      have hstep : cyFPSRStep k ≤ cyFPSRStep 512 := by
        have h1 : cyFPUpdb k ≤ cyFPUpdb 512 := by
          unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
        unfold cyFPSRStep; omega
      have hm : j * cyFPSRStep k ≤ j * cyFPSRStep 512 := Nat.mul_le_mul_left _ hstep
      unfold cyFPSRAt
      omega
    have hlovAt : cyLovAt k j ≤ cyLovAt 512 j := by
      unfold cyLovAt cyLovRest
      omega
    have hld : cyFPLdtmp k ≤ cyFPLdtmp 512 := by
      unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have hst : cyFPSttmp k ≤ cyFPSttmp 512 := by
      unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have hsw : cySwap k ≤ cySwap 512 := by
      unfold cySwap
      have := Nat.mul_le_mul_right FP_L_B hk1012; omega
    have hpa : cyPass k ≤ cyPass 512 := by
      unfold cyPass
      have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hk1012; omega
    unfold cyIterAt
    omega
  have hsubIco : Finset.Ico 1 k ⊆ Finset.Ico 1 512 := Finset.Ico_subset_Ico_right hk1012
  have hLB1 : loopBudget k swapBudget1 1 ≤ loopBudget 512 swapBudget1 1 := by
    unfold loopBudget
    apply Nat.add_le_add
    · exact (Finset.sum_le_sum fun j hj => hIterAt_mono j (Finset.mem_Ico.mp hj).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsubIco (fun x _ _ => Nat.zero_le _))
    · exact (Finset.sum_le_sum fun j hj =>
          Nat.mul_le_mul_left _ (hIterAt_mono j (Finset.mem_Ico.mp hj).2)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsubIco (fun x _ _ => Nat.zero_le _))
  have hLB2 : loopBudget k (swapBudget2 k) 1 ≤ loopBudget 512 (swapBudget2 512) 1 := by
    unfold loopBudget
    apply Nat.add_le_add
    · exact (Finset.sum_le_sum fun j hj => hIterAt_mono j (Finset.mem_Ico.mp hj).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsubIco (fun x _ _ => Nat.zero_le _))
    · exact (Finset.sum_le_sum fun j hj => by
          have hjk := (Finset.mem_Ico.mp hj).2
          have hw : swapBudget2 k j + swapBudget2 k (j + 1) ≤
              swapBudget2 512 j + swapBudget2 512 (j + 1) := by
            unfold swapBudget2
            have h1 : j * (k - j) ≤ j * (512 - j) := Nat.mul_le_mul_left j (by omega)
            have h2 : (j + 1) * (k - (j + 1)) ≤ (j + 1) * (512 - (j + 1)) :=
              Nat.mul_le_mul_left (j + 1) (by omega)
            have h1' : (191 * (j * (k - j))) / 16 ≤ (191 * (j * (512 - j))) / 16 :=
              Nat.div_le_div_right (Nat.mul_le_mul_left 191 h1)
            have h2' : (191 * ((j + 1) * (k - (j + 1)))) / 16 ≤
                (191 * ((j + 1) * (512 - (j + 1)))) / 16 :=
              Nat.div_le_div_right (Nat.mul_le_mul_left 191 h2)
            omega
          exact Nat.mul_le_mul hw (hIterAt_mono j hjk)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsubIco (fun x _ _ => Nat.zero_le _))
  have hmain_mono : cyMainRef k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator) ≤
      cyMainRef 512 3 4 := by
    unfold cyMainRef cyFPLLLRef
    have h1 : max (inputLimbs p) FP_L_B ≤ max 3 FP_L_B := max_le_max_right _ hin3
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 4 := max_le_max_left _ hout4
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 512 * (30 + (7 + 9 * max 3 FP_L_B)) :=
      Nat.mul_le_mul hk1012 (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        512 * (15 + 512 * (30 + (7 + 9 * max 3 FP_L_B))) := Nat.mul_le_mul hk1012 (by omega)
    have h5a : loopBudget k swapBudget1 1 ≤ loopBudget 512 swapBudget1 1 := hLB1
    have h5b : loopBudget k (swapBudget2 k) 1 ≤ loopBudget 512 (swapBudget2 512) 1 := hLB2
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        512 * (20 + (7 + 9 * max FP_L_B 4)) := Nat.mul_le_mul hk1012 (by omega)
    omega
  have h1012_le : cyMainRef 512 3 4 + 1 ≤ cycleBound := by
    unfold cyMainRef cyFPLLLRef loopBudget
    unfold cyIterAt cyLovAt cyLovRest cyFPCholAt
      cyFPCholBase cyFPCholInner cyFPSRAt cyFPSRStep cyFPUpdb cyFPUpdmC
      cyFPLdtmp cyFPSttmp cyFPGram cyFPGramStep swapBudget1 swapBudget2 cySwap cyPass
      FP_P_WORDS FP_L_B FP_L_BTMP FP_L_W FP_L_MUL cycleBound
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
  have hp1012 : p ≤ 512 := hpn
  have hk1012 : k ≤ 512 := by omega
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
    have hbits := entryBits_le_144 hp1012
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 144) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 144 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 144 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hmag.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 9 := by
      have : k ≤ 2 ^ 9 := hk1012
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 144) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 288 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 297 := by rw [← pow_add]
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
      (stage1_swap_budget_bound B0 hk1012 hdet0 hrows0)
      (stage2_swap_budget_bound (k := k))
      hout_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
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
