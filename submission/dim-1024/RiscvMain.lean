import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.ProgressiveLLLMath

/-!
# Certified RV64IM Two-Stage Progressive Fixed-Point Cholesky LLL Solver (`dim-1024`, `n ≤ 1024`)

Implements and formally certifies word-aligned (`P = 3776 = 59 × 64` bits) two-stage
progressive fixed-point Cholesky LLL (`delta₁ = 919/1000` with `alpha₁ = 3/2`, followed by
`delta₂ = 993/1000` with certified Lovász ratio `alpha₂ = 27/20 = 1.35`)
across all `1 ≤ k ≤ p ≤ 1024` and all eligible inputs `RiscvDimensionInput p basis`.
-/

set_option exponentiation.threshold 3000
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1024

def cycleBound : Nat := 803390185890128883809

def spaceBound : Nat := 1554385632

def gammaNumerator : Nat := 1213158888206530284296546125639436449

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificate (`fpParams1012_stage1`, `fpParams1012_stage2`) & Hermite bound
-- =====================================================================

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem pow_half_ds : 2 * 569 ^ 25 < 585 ^ 25 := by norm_num

private theorem pow_U_1024 :
    (313 / 85 : ℚ) ^ 1024 * 104400000 * (2 : ℚ) ^ 283 ≤ (2 : ℚ) ^ 2240 := by
  have hstep : (313 / 85 : ℚ) ^ 256 ≤ (3 / 2 : ℚ) * (2 : ℚ) ^ 481 := by norm_num
  have hstep4 := pow_le_pow_left₀ (by positivity) hstep 4
  have hpow : (313 / 85 : ℚ) ^ 1024 ≤ (3 / 2 : ℚ) ^ 4 * (2 : ℚ) ^ 1924 := by
    calc (313 / 85 : ℚ) ^ 1024 = ((313 / 85 : ℚ) ^ 256) ^ 4 := by rw [← pow_mul]
      _ ≤ ((3 / 2 : ℚ) * (2 : ℚ) ^ 481) ^ 4 := hstep4
      _ = (3 / 2 : ℚ) ^ 4 * (2 : ℚ) ^ 1924 := by rw [mul_pow, ← pow_mul]
  have hmul : (313 / 85 : ℚ) ^ 1024 * 104400000 * (2 : ℚ) ^ 283 ≤
      ((3 / 2 : ℚ) ^ 4 * (2 : ℚ) ^ 1924) * 104400000 * (2 : ℚ) ^ 283 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by norm_num)) (by positivity)
  have hfin : ((3 / 2 : ℚ) ^ 4 * (2 : ℚ) ^ 1924) * 104400000 * (2 : ℚ) ^ 283 ≤ (2 : ℚ) ^ 2240 := by
    have hc : (3 / 2 : ℚ) ^ 4 * 104400000 ≤ (2 : ℚ) ^ 29 := by norm_num
    have hre : ((3 / 2 : ℚ) ^ 4 * (2 : ℚ) ^ 1924) * 104400000 * (2 : ℚ) ^ 283 =
        ((3 / 2 : ℚ) ^ 4 * 104400000) * ((2 : ℚ) ^ 1924 * (2 : ℚ) ^ 283) := by ring
    rw [hre]
    calc ((3 / 2 : ℚ) ^ 4 * 104400000) * ((2 : ℚ) ^ 1924 * (2 : ℚ) ^ 283)
        ≤ (2 : ℚ) ^ 29 * ((2 : ℚ) ^ 1924 * (2 : ℚ) ^ 283) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (2 : ℚ) ^ 2236 := by
          rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 2240 := q_pow2_le (by decide)
  exact hmul.trans hfin

private theorem pow_Bsr_1024 : (151 / 85 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 850 := by
  have hstep : (151 / 85 : ℚ) ^ 256 ≤ (6 / 5 : ℚ) * (2 : ℚ) ^ 212 := by norm_num
  have hstep4 := pow_le_pow_left₀ (by positivity) hstep 4
  calc (151 / 85 : ℚ) ^ 1024 = ((151 / 85 : ℚ) ^ 256) ^ 4 := by rw [← pow_mul]
    _ ≤ ((6 / 5 : ℚ) * (2 : ℚ) ^ 212) ^ 4 := hstep4
    _ = (6 / 5 : ℚ) ^ 4 * (2 : ℚ) ^ 848 := by rw [mul_pow, ← pow_mul]
    _ ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 848 := by
        have hc : (6 / 5 : ℚ) ^ 4 ≤ 4 := by norm_num
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2 : ℚ) ^ 850 := by rw [← pow_add]

private theorem pow_49_40_1024 : (20 / 17 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 241 := by
  have hstep : (20 / 17 : ℚ) ^ 256 ≤ (26 / 25 : ℚ) * (2 : ℚ) ^ 60 := by norm_num
  have hstep4 := pow_le_pow_left₀ (by positivity) hstep 4
  calc (20 / 17 : ℚ) ^ 1024 = ((20 / 17 : ℚ) ^ 256) ^ 4 := by rw [← pow_mul]
    _ ≤ ((26 / 25 : ℚ) * (2 : ℚ) ^ 60) ^ 4 := hstep4
    _ = (26 / 25 : ℚ) ^ 4 * (2 : ℚ) ^ 240 := by rw [mul_pow, ← pow_mul]
    _ ≤ (2 : ℚ) ^ 1 * (2 : ℚ) ^ 240 := by
        have hc : (26 / 25 : ℚ) ^ 4 ≤ 2 := by norm_num
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2 : ℚ) ^ 241 := by rw [← pow_add]

private theorem pow_alpha_1011 : (276771 / 200000 : ℚ) ^ 1023 ≤ (gammaNumerator : ℚ) ^ 4 := by
  unfold gammaNumerator
  norm_num

private def maxSwaps1_1012 : Nat := 25 * (554 * (1024 * 1023 / 2))
private def maxSwaps2_1012 : Nat := 0

private theorem big_pow_le :
    104400000 * (313 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 ≤ (2 : ℚ) ^ 2240 := by
  calc 104400000 * (313 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283
      = (313 / 85 : ℚ) ^ 1024 * 104400000 * (2 : ℚ) ^ 283 := by ring
    _ ≤ (2 : ℚ) ^ 2240 := pow_U_1024

private theorem bs_rpow_fit_coeff (c : Nat) (hc : c ≤ 2 ^ 14) :
    (c : ℚ) * (151 / 85 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 864 := by
  have hp : (151 / 85 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 850 := pow_Bsr_1024
  have hcQ : (c : ℚ) ≤ (2 : ℚ) ^ 14 := by exact_mod_cast hc
  calc (c : ℚ) * (151 / 85 : ℚ) ^ 1024
      ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 850 := mul_le_mul hcQ hp (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 864 := by rw [← pow_add]

private def fpParams1012_stage1 : FPParams where
  alpha := 276771 / 200000
  M_sq_0 := (2 : ℚ) ^ 554
  S1_nat := 2 ^ 283
  d_swap_num := 569
  d_swap_den := 585
  e_half := 25
  delta_num := FP_DELTA_NUM
  delta_den := FP_DELTA_DEN
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h11Btmp_le_13W := by decide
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
    change (1 + (1024 : ℚ)) * (2 : ℚ) ^ 554 ≤ ((2 ^ 283 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (1024 : ℚ)) * (2 : ℚ) ^ 554
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 554 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 565 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 566 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 283) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (313 / 100 : ℚ) ^ 1024 * 1000000000 ≤ (2 : ℚ) ^ 2240
    have hK : (313 / 100 : ℚ) ^ 1024 ≤ (4 : ℚ) ^ 1024 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 1024
    have h1 : (313 / 100 : ℚ) ^ 1024 * 1000000000 ≤ (4 : ℚ) ^ 1024 * (2 : ℚ) ^ 30 :=
      mul_le_mul hK (by norm_num) (by norm_num) (by positivity)
    calc (313 / 100 : ℚ) ^ 1024 * 1000000000
        ≤ (4 : ℚ) ^ 1024 * (2 : ℚ) ^ 30 := h1
      _ = (2 : ℚ) ^ (2 * 1024) * (2 : ℚ) ^ 30 := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
      _ = (2 : ℚ) ^ 2078 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 2240 := q_pow2_le (by decide)
  hP_unred := by
    change 104400000 * (313 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) ≤ (2 : ℚ) ^ 2240
    push_cast
    exact big_pow_le
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_ds
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 5 - 1 = 319 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 283 < 319))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 5 + 1) - 1 = 703 by decide]
    have hnat : 1024 * (2 ^ 283) ^ 2 < 2 ^ 703 := by
      calc 1024 * (2 ^ 283) ^ 2 = 2 ^ 10 * (2 ^ 283) ^ 2 := by rw [show (1024 : Nat) = 2 ^ 10 by decide]
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 703 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (53 - 35) - 1 = 1151 by decide]
    have hnat : 1024 * (2 ^ 283) ^ 2 < 2 ^ 1151 := by
      calc 1024 * (2 ^ 283) ^ 2 = 2 ^ 10 * (2 ^ 283) ^ 2 := by rw [show (1024 : Nat) = 2 ^ 10 by decide]
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 1151 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ 3391
    push_cast
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2240 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2819 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3391 := q_pow2_lt (by decide)
  hChol_L_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ (64 * FP_L_MUL_CHOL - 1)
    rw [show 64 * FP_L_MUL_CHOL - 1 = 2879 by decide]
    push_cast
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2240 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2819 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2879 := q_pow2_lt (by decide)
  hD_div_fit := by
    change 2 * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ (64 * FP_L_DIV - 1)
    rw [show 64 * FP_L_DIV - 1 = 2815 by decide]
    push_cast
    calc 2 * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240
        = (2 : ℚ) ^ 1 * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240 := by norm_num
      _ = (2 : ℚ) ^ 1 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2240 := by rw [← pow_mul]
      _ = (2 : ℚ) ^ 2807 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2815 := q_pow2_lt (by decide)
  hMU_L_fit := by
    change (2 : ℚ) ^ 2240 * (((2 ^ 283 : Nat) : ℚ) * (20 / 17 : ℚ) ^ 1024 + 1) < (2 : ℚ) ^ (64 * FP_L_MUL_CHOL - 1)
    rw [show 64 * FP_L_MUL_CHOL - 1 = 2879 by decide]
    have hpow : (((2 ^ 283 : Nat)) : ℚ) = (2 : ℚ) ^ 283 := by norm_num
    rw [hpow]
    have hp := pow_49_40_1024
    have hpos283 : (0 : ℚ) ≤ (2 : ℚ) ^ 283 := by positivity
    have h1 : (2 : ℚ) ^ 283 * (20 / 17 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 524 := by
      have h := mul_le_mul_of_nonneg_left hp hpos283
      rw [← pow_add] at h
      exact h
    have h2 : (2 : ℚ) ^ 283 * (20 / 17 : ℚ) ^ 1024 + 1 ≤ (2 : ℚ) ^ 524 + 1 := by
      linarith
    have h3 : (2 : ℚ) ^ 524 + 1 ≤ (2 : ℚ) ^ 525 := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 524 := one_le_pow₀ (by norm_num)
      linarith
    have hmul : (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 283 * (20 / 17 : ℚ) ^ 1024 + 1) ≤
        (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 524 + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 2240)
    have hmul2 : (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 524 + 1) ≤ (2 : ℚ) ^ 2240 * (2 : ℚ) ^ 525 :=
      mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 2240)
    calc (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 283 * (20 / 17 : ℚ) ^ 1024 + 1)
        ≤ (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 524 + 1) := hmul
      _ ≤ (2 : ℚ) ^ 2240 * (2 : ℚ) ^ 525 := hmul2
      _ = (2 : ℚ) ^ 2765 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 2879 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (151 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) < (2 : ℚ) ^ 1151
    push_cast
    have h1 : 3 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 ≤
        (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 := by
      have h := bs_rpow_fit_coeff 3 (by decide : 3 ≤ 2 ^ 14)
      exact mul_le_mul_of_nonneg_right h (by positivity)
    calc 3 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283
        ≤ (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 := h1
      _ = (2 : ℚ) ^ 1147 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 1151 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (151 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 1471
    push_cast
    have hcoef : 7 * (151 / 85 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 864 :=
      bs_rpow_fit_coeff 7 (by decide : 7 ≤ 2 ^ 14)
    calc 7 * (151 / 85 : ℚ) ^ 1024 * ((2 : ℚ) ^ 283) ^ 2
        = (7 * (151 / 85 : ℚ) ^ 1024) * ((2 : ℚ) ^ 283 * (2 : ℚ) ^ 283) := by ring
      _ ≤ (2 : ℚ) ^ 864 * ((2 : ℚ) ^ 283 * (2 : ℚ) ^ 283) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (2 : ℚ) ^ 1430 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1471 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (151 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ 3391
    push_cast
    have h1 : 3 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 ≤
        (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 := by
      have h := bs_rpow_fit_coeff 3 (by decide : 3 ≤ 2 ^ 14)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    calc 3 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240
        ≤ (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 := h1
      _ = (2 : ℚ) ^ 3387 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3391 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 7 * (151 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ 3391
    push_cast
    have h1 : 7 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 ≤
        (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 := by
      have h := bs_rpow_fit_coeff 7 (by decide : 7 ≤ 2 ^ 14)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    calc 7 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240
        ≤ (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 := h1
      _ = (2 : ℚ) ^ 3387 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3391 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ (64 * FP_L_MU - 1)
    dsimp only [FP_L_MU]
    rw [show 64 * 36 - 1 = 2303 by decide, ← pow_succ']
    exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2240 * (1864 : ℚ) < (2 : ℚ) ^ 3391
    have hpow : (((2 ^ 283 : Nat)) : ℚ) = (2 : ℚ) ^ 283 := by norm_num
    rw [hpow]
    have hA : (4 * (1024 : ℚ) + 2) ≤ (2 : ℚ) ^ 13 := by norm_num
    have hB : ((2 : ℚ) ^ 283) ^ 2 = (2 : ℚ) ^ 566 := by rw [← pow_mul]
    have hC : (1864 : ℚ) ≤ (2 : ℚ) ^ 11 := by norm_num
    have h1 : (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 := by
      rw [hB]
      exact mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 566)
    have h2 : (2 : ℚ) ^ 2240 * (1864 : ℚ) ≤ (2 : ℚ) ^ 2240 * (2 : ℚ) ^ 11 :=
      mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 2240)
    have h3 : (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240 * (1864 : ℚ)
        = ((4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2) * ((2 : ℚ) ^ 2240 * (1864 : ℚ)) := by ring
    have h5 : ((4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2) * ((2 : ℚ) ^ 2240 * (1864 : ℚ)) ≤
        ((2 : ℚ) ^ 13 * (2 : ℚ) ^ 566) * ((2 : ℚ) ^ 2240 * (2 : ℚ) ^ 11) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h6 : ((2 : ℚ) ^ 13 * (2 : ℚ) ^ 566) * ((2 : ℚ) ^ 2240 * (2 : ℚ) ^ 11) = (2 : ℚ) ^ 2830 := by
      rw [← pow_add, ← pow_add, ← pow_add]
    have h7 : (2 : ℚ) ^ 2830 < (2 : ℚ) ^ 3391 := q_pow2_lt (by decide)
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240 * (1864 : ℚ)
        = _ := h3
      _ ≤ _ := h5
      _ = (2 : ℚ) ^ 2830 := h6
      _ < (2 : ℚ) ^ 3391 := h7

private def fpParams1012_stage2 : FPParams where
  alpha := 276771 / 200000
  M_sq_0 := (2 : ℚ) ^ 554
  S1_nat := 2 ^ 283
  d_swap_num := 569
  d_swap_den := 585
  e_half := 25
  delta_num := FP_DELTA_NUM
  delta_den := FP_DELTA_DEN
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h11Btmp_le_13W := by decide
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
    change (1 + (1024 : ℚ)) * (2 : ℚ) ^ 554 ≤ ((2 ^ 283 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (1024 : ℚ)) * (2 : ℚ) ^ 554
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 554 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 565 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 566 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 283) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (313 / 100 : ℚ) ^ 1024 * 1000000000 ≤ (2 : ℚ) ^ 2240
    have hK : (313 / 100 : ℚ) ^ 1024 ≤ (4 : ℚ) ^ 1024 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 1024
    have h1 : (313 / 100 : ℚ) ^ 1024 * 1000000000 ≤ (4 : ℚ) ^ 1024 * (2 : ℚ) ^ 30 :=
      mul_le_mul hK (by norm_num) (by norm_num) (by positivity)
    calc (313 / 100 : ℚ) ^ 1024 * 1000000000
        ≤ (4 : ℚ) ^ 1024 * (2 : ℚ) ^ 30 := h1
      _ = (2 : ℚ) ^ (2 * 1024) * (2 : ℚ) ^ 30 := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
      _ = (2 : ℚ) ^ 2078 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 2240 := q_pow2_le (by decide)
  hP_unred := by
    change 104400000 * (313 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) ≤ (2 : ℚ) ^ 2240
    push_cast
    exact big_pow_le
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_ds
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 5 - 1 = 319 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 283 < 319))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 5 + 1) - 1 = 703 by decide]
    have hnat : 1024 * (2 ^ 283) ^ 2 < 2 ^ 703 := by
      calc 1024 * (2 ^ 283) ^ 2 = 2 ^ 10 * (2 ^ 283) ^ 2 := by rw [show (1024 : Nat) = 2 ^ 10 by decide]
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 703 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (53 - 35) - 1 = 1151 by decide]
    have hnat : 1024 * (2 ^ 283) ^ 2 < 2 ^ 1151 := by
      calc 1024 * (2 ^ 283) ^ 2 = 2 ^ 10 * (2 ^ 283) ^ 2 := by rw [show (1024 : Nat) = 2 ^ 10 by decide]
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 1151 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ 3391
    push_cast
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2240 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2819 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3391 := q_pow2_lt (by decide)
  hChol_L_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ (64 * FP_L_MUL_CHOL - 1)
    rw [show 64 * FP_L_MUL_CHOL - 1 = 2879 by decide]
    push_cast
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2240 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2819 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2879 := q_pow2_lt (by decide)
  hD_div_fit := by
    change 2 * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ (64 * FP_L_DIV - 1)
    rw [show 64 * FP_L_DIV - 1 = 2815 by decide]
    push_cast
    calc 2 * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240
        = (2 : ℚ) ^ 1 * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240 := by norm_num
      _ = (2 : ℚ) ^ 1 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2240 := by rw [← pow_mul]
      _ = (2 : ℚ) ^ 2807 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2815 := q_pow2_lt (by decide)
  hMU_L_fit := by
    change (2 : ℚ) ^ 2240 * (((2 ^ 283 : Nat) : ℚ) * (20 / 17 : ℚ) ^ 1024 + 1) < (2 : ℚ) ^ (64 * FP_L_MUL_CHOL - 1)
    rw [show 64 * FP_L_MUL_CHOL - 1 = 2879 by decide]
    have hpow : (((2 ^ 283 : Nat)) : ℚ) = (2 : ℚ) ^ 283 := by norm_num
    rw [hpow]
    have hp := pow_49_40_1024
    have hpos283 : (0 : ℚ) ≤ (2 : ℚ) ^ 283 := by positivity
    have h1 : (2 : ℚ) ^ 283 * (20 / 17 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 524 := by
      have h := mul_le_mul_of_nonneg_left hp hpos283
      rw [← pow_add] at h
      exact h
    have h2 : (2 : ℚ) ^ 283 * (20 / 17 : ℚ) ^ 1024 + 1 ≤ (2 : ℚ) ^ 524 + 1 := by
      linarith
    have h3 : (2 : ℚ) ^ 524 + 1 ≤ (2 : ℚ) ^ 525 := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 524 := one_le_pow₀ (by norm_num)
      linarith
    have hmul : (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 283 * (20 / 17 : ℚ) ^ 1024 + 1) ≤
        (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 524 + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 2240)
    have hmul2 : (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 524 + 1) ≤ (2 : ℚ) ^ 2240 * (2 : ℚ) ^ 525 :=
      mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 2240)
    calc (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 283 * (20 / 17 : ℚ) ^ 1024 + 1)
        ≤ (2 : ℚ) ^ 2240 * ((2 : ℚ) ^ 524 + 1) := hmul
      _ ≤ (2 : ℚ) ^ 2240 * (2 : ℚ) ^ 525 := hmul2
      _ = (2 : ℚ) ^ 2765 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 2879 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (151 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) < (2 : ℚ) ^ 1151
    push_cast
    have h1 : 3 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 ≤
        (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 := by
      have h := bs_rpow_fit_coeff 3 (by decide : 3 ≤ 2 ^ 14)
      exact mul_le_mul_of_nonneg_right h (by positivity)
    calc 3 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283
        ≤ (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 := h1
      _ = (2 : ℚ) ^ 1147 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 1151 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (151 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 1471
    push_cast
    have hcoef : 7 * (151 / 85 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 864 :=
      bs_rpow_fit_coeff 7 (by decide : 7 ≤ 2 ^ 14)
    calc 7 * (151 / 85 : ℚ) ^ 1024 * ((2 : ℚ) ^ 283) ^ 2
        = (7 * (151 / 85 : ℚ) ^ 1024) * ((2 : ℚ) ^ 283 * (2 : ℚ) ^ 283) := by ring
      _ ≤ (2 : ℚ) ^ 864 * ((2 : ℚ) ^ 283 * (2 : ℚ) ^ 283) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (2 : ℚ) ^ 1430 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1471 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (151 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ 3391
    push_cast
    have h1 : 3 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 ≤
        (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 := by
      have h := bs_rpow_fit_coeff 3 (by decide : 3 ≤ 2 ^ 14)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    calc 3 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240
        ≤ (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 := h1
      _ = (2 : ℚ) ^ 3387 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3391 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 7 * (151 / 85 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ 3391
    push_cast
    have h1 : 7 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 ≤
        (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 := by
      have h := bs_rpow_fit_coeff 7 (by decide : 7 ≤ 2 ^ 14)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    calc 7 * (151 / 85 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240
        ≤ (2 : ℚ) ^ 864 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2240 := h1
      _ = (2 : ℚ) ^ 3387 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3391 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 2240 < (2 : ℚ) ^ (64 * FP_L_MU - 1)
    dsimp only [FP_L_MU]
    rw [show 64 * 36 - 1 = 2303 by decide, ← pow_succ']
    exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2240 * (1864 : ℚ) < (2 : ℚ) ^ 3391
    have hpow : (((2 ^ 283 : Nat)) : ℚ) = (2 : ℚ) ^ 283 := by norm_num
    rw [hpow]
    have hA : (4 * (1024 : ℚ) + 2) ≤ (2 : ℚ) ^ 13 := by norm_num
    have hB : ((2 : ℚ) ^ 283) ^ 2 = (2 : ℚ) ^ 566 := by rw [← pow_mul]
    have hC : (1864 : ℚ) ≤ (2 : ℚ) ^ 11 := by norm_num
    have h1 : (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 := by
      rw [hB]
      exact mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 566)
    have h2 : (2 : ℚ) ^ 2240 * (1864 : ℚ) ≤ (2 : ℚ) ^ 2240 * (2 : ℚ) ^ 11 :=
      mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 2240)
    have h3 : (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240 * (1864 : ℚ)
        = ((4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2) * ((2 : ℚ) ^ 2240 * (1864 : ℚ)) := by ring
    have h5 : ((4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2) * ((2 : ℚ) ^ 2240 * (1864 : ℚ)) ≤
        ((2 : ℚ) ^ 13 * (2 : ℚ) ^ 566) * ((2 : ℚ) ^ 2240 * (2 : ℚ) ^ 11) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h6 : ((2 : ℚ) ^ 13 * (2 : ℚ) ^ 566) * ((2 : ℚ) ^ 2240 * (2 : ℚ) ^ 11) = (2 : ℚ) ^ 2830 := by
      rw [← pow_add, ← pow_add, ← pow_add]
    have h7 : (2 : ℚ) ^ 2830 < (2 : ℚ) ^ 3391 := q_pow2_lt (by decide)
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 2240 * (1864 : ℚ)
        = _ := h3
      _ ≤ _ := h5
      _ = (2 : ℚ) ^ 2830 := h6
      _ < (2 : ℚ) ^ 3391 := h7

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

private theorem entryBits_le_272 {p : Nat} (hp : p ≤ 1024) : riscvDimensionEntryBits p ≤ 272 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 256 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 1024) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 5 := by
  have hb := entryBits_le_272 hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 1024) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 7 := by
  have hb := entryBits_le_272 hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 1213158888206530284296546125639436449 := by decide
  have hlog : (1213158888206530284296546125639436449 : Nat).log2 = 119 := by decide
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

private theorem permits_union {regions : MemoryRegions} {addr : Nat}
    (hin : regions.input.1 ≤ addr)
    (hscr : addr + 8 ≤ regions.scratch.1 + regions.scratch.2)
    (hcontig1 : regions.output.1 = regions.input.1 + regions.input.2)
    (hcontig2 : regions.scratch.1 = regions.output.1 + regions.output.2)
    (hal : addr % 8 = 0) (hbin : regions.input.1 % 8 = 0)
    (halin : regions.input.2 % 8 = 0) (halout : regions.output.2 % 8 = 0)
    (w : Bool) : regions.permits Gen.image addr 8 w = true := by
  unfold MemoryRegions.permits
  have ho8 : regions.output.1 % 8 = 0 := by rw [hcontig1]; omega
  have hs8 : regions.scratch.1 % 8 = 0 := by rw [hcontig2]; omega
  by_cases h1 : addr < regions.output.1
  · have h2 : addr + 8 ≤ regions.input.1 + regions.input.2 := by
      rw [← hcontig1]; omega
    rw [regionContains_of_bounds hin h2]; simp
  · by_cases h2 : addr < regions.scratch.1
    · have h3 : addr + 8 ≤ regions.output.1 + regions.output.2 := by
        rw [← hcontig2]; omega
      rw [regionContains_of_bounds (by omega) h3]; simp
    · have h3 : regions.scratch.1 ≤ addr := by omega
      rw [regionContains_of_bounds h3 hscr]; simp

private theorem quad_le_zero {a b c k K : ℚ} (hK : 0 < K) (hk0 : 0 ≤ k) (hkK : k ≤ K)
    (ha : 0 < a) (h0 : c ≤ 0) (hKv : a * K * K + b * K + c ≤ 0) :
    a * k * k + b * k + c ≤ 0 := by
  have hprod : 0 ≤ a * K * k * (K - k) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha.le hK.le) hk0) (by linarith)
  have h1 : (K - k) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
  have h2 : k * (a * K * K + b * K + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0 hKv
  have hid : K * (a * k * k + b * k + c) =
      (K - k) * c + k * (a * K * K + b * K + c) - a * K * k * (K - k) := by ring
  have hsum : K * (a * k * k + b * k + c) ≤ 0 := by linarith
  nlinarith

private theorem spill_quad (k : ℚ) (I O : Nat)
    (hk0 : 0 ≤ k) (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024)
    (hkI : k ≤ 256 * (I : ℚ) - 68) (hkO : k ≤ 256 * (O : ℚ) - 536)
    (hI1 : 1 ≤ I) (hI5 : I ≤ 5) (hO1 : 1 ≤ O) (hO7 : O ≤ 7) :
    k * (k - 1) * 36 ≤ 2 * (k * k * (I : ℚ) + k * (O : ℚ) + 13605888) := by
  have hIcases : I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 := by omega
  have hOcases : O = 1 ∨ O = 2 ∨ O = 3 ∨ O = 4 ∨ O = 5 ∨ O = 6 ∨ O = 7 := by omega
  rcases hIcases with rfl | rfl | rfl | rfl | rfl <;>
    rcases hOcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hkI hkO ⊢
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 34) (b := -42) (c := -27211776) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 34) (b := -44) (c := -27211776) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 34) (b := -46) (c := -27211776) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 34) (b := -48) (c := -27211776) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 34) (b := -50) (c := -27211776) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 32) (b := -42) (c := -27211776) (k := k) (K := 232)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 32) (b := -44) (c := -27211776) (k := k) (K := 444)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 32) (b := -46) (c := -27211776) (k := k) (K := 444)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 32) (b := -48) (c := -27211776) (k := k) (K := 444)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 32) (b := -50) (c := -27211776) (k := k) (K := 444)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 30) (b := -42) (c := -27211776) (k := k) (K := 232)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 30) (b := -44) (c := -27211776) (k := k) (K := 488)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 30) (b := -46) (c := -27211776) (k := k) (K := 700)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 30) (b := -48) (c := -27211776) (k := k) (K := 700)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 30) (b := -50) (c := -27211776) (k := k) (K := 700)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 28) (b := -42) (c := -27211776) (k := k) (K := 232)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 28) (b := -44) (c := -27211776) (k := k) (K := 488)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 28) (b := -46) (c := -27211776) (k := k) (K := 744)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 28) (b := -48) (c := -27211776) (k := k) (K := 956)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 28) (b := -50) (c := -27211776) (k := k) (K := 956)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 26) (b := -42) (c := -27211776) (k := k) (K := 232)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 26) (b := -44) (c := -27211776) (k := k) (K := 488)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 26) (b := -46) (c := -27211776) (k := k) (K := 744)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 26) (b := -48) (c := -27211776) (k := k) (K := 1000)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 26) (b := -50) (c := -27211776) (k := k) (K := 1024)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]

private theorem mu_spill_le {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 1024) (hk1 : 1 ≤ k) :
    (k * (k - 1) / 2) * FP_L_MU ≤ k * k * inputLimbs p +
      k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS := by
  have hinB := inputLimbs_bounds hp
  have houtB := outputLimbs_bounds hp
  have hroom : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p := by
    have h := (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l (riscvDimensionEntryBits p + SIGN_BIT_COUNT)
    have hs : SIGN_BIT_COUNT = 1 := rfl
    simpa [inputLimbs, WORD_BITS, hs] using h
  have hp4 : p ≤ 4 * (p ⌈/⌉ 4) :=
    (gc_mul_ceilDiv (by decide : 0 < 4)).le_u_l p
  have hp68 : p + 68 ≤ 256 * inputLimbs p := by
    have hr := hroom
    simp only [riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS, SIGN_BIT_COUNT] at hr
    omega
  have hk68 : k + 68 ≤ 256 * inputLimbs p := by omega
  have hO64 : riscvDimensionEntryBits p + 118 ≤ 64 * outputLimbs p gammaNumerator gammaDenominator := by
    have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 1213158888206530284296546125639436449 := by decide
    have hlog : (1213158888206530284296546125639436449 : Nat).log2 = 119 := by decide
    unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    refine le_trans ?_ ((gc_mul_ceilDiv (by decide : 0 < 64)).le_u_l
      (riscvDimensionEntryBits p + 10 + (119 + 1) + 1))
    omega
  have hp_entry : p ≤ 4 * (riscvDimensionEntryBits p - 16) := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have hp4 : p ≤ 4 * (p ⌈/⌉ 4) := (gc_mul_ceilDiv (by decide : 0 < 4)).le_u_l p
    omega
  have hO3 : 3 ≤ outputLimbs p gammaNumerator gammaDenominator := by
    have hp1 : 1 ≤ p := le_trans hk1 hkp
    have hentry : 17 ≤ riscvDimensionEntryBits p := by
      unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
      have hp4 : p ≤ 4 * (p ⌈/⌉ 4) := (gc_mul_ceilDiv (by decide : 0 < 4)).le_u_l p
      omega
    omega
  have hkO : k ≤ 256 * outputLimbs p gammaNumerator gammaDenominator - 536 := by
    have hp1 : 1 ≤ p := le_trans hk1 hkp
    omega
  have heven : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      have h2 : m + m = 2 * m := by omega
      have h3 : m + m - 1 = 2 * m - 1 := by omega
      refine ⟨m * (2 * m - 1), ?_⟩
      rw [h3, h2, mul_assoc]
    · subst hm
      refine ⟨(2 * m + 1) * m, ?_⟩
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]; ring
  have hdiv : (k * (k - 1) / 2) * 2 = k * (k - 1) := Nat.div_mul_cancel heven
  have hkIq : (k : ℚ) ≤ 256 * (inputLimbs p : ℚ) - 68 := by
    have hcast : (k : ℚ) ≤ ((256 * inputLimbs p - 68 : Nat) : ℚ) := by
      exact_mod_cast (show k ≤ 256 * inputLimbs p - 68 by omega)
    rw [Nat.cast_sub (by omega : 68 ≤ 256 * inputLimbs p)] at hcast
    push_cast at hcast; linarith
  have hkOq : (k : ℚ) ≤ 256 * (outputLimbs p gammaNumerator gammaDenominator : ℚ) - 536 := by
    have hcast : (k : ℚ) ≤ ((256 * outputLimbs p gammaNumerator gammaDenominator - 536 : Nat) : ℚ) := by
      exact_mod_cast hkO
    rw [Nat.cast_sub (by omega : 536 ≤ 256 * outputLimbs p gammaNumerator gammaDenominator)] at hcast
    push_cast at hcast; linarith
  have hQ := spill_quad (k := (k : ℚ)) (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
    (by positivity) (by exact_mod_cast hk1) (by exact_mod_cast (hkp.trans hp))
    hkIq hkOq hinB.1 hinB.2 houtB.1 houtB.2
  have hmul2 : 2 * ((k * (k - 1) / 2) * FP_L_MU) ≤
      2 * (k * k * inputLimbs p + k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS) := by
    have hQ2 : ((2 * ((k * (k - 1) / 2) * FP_L_MU) : Nat) : ℚ) ≤
        ((2 * (k * k * inputLimbs p + k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS) : Nat) : ℚ) := by
      have hmulQ : (((k * (k - 1) / 2) * 2) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
        have := congrArg (fun x : Nat => (x : ℚ)) hdiv
        push_cast at this
        have hkm1 : ((k - 1 : Nat) : ℚ) = (k : ℚ) - 1 := by
          rw [Nat.cast_sub hk1]; norm_num
        rw [hkm1] at this
        linarith
      have hleft : ((((k * (k - 1) / 2) * FP_L_MU : Nat)) : ℚ) * 2 =
          (k : ℚ) * ((k : ℚ) - 1) * 36 := by
        have hbas : (((k * (k - 1) / 2) : Nat) : ℚ) * 2 = (k : ℚ) * ((k : ℚ) - 1) := by
          have hmul_eq : ((((k * (k - 1) / 2) * 2 : Nat)) : ℚ) = (((k * (k - 1) / 2) : Nat) : ℚ) * 2 := by
            rw [Nat.cast_mul]; norm_num
          have hdivQ : ((((k * (k - 1) / 2) * 2 : Nat)) : ℚ) = ((k * (k - 1) : Nat) : ℚ) := by
            exact_mod_cast hdiv
          have hR : ((k * (k - 1) : Nat) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hk1]; norm_num
          linarith
        have hstep : ((((k * (k - 1) / 2) * FP_L_MU : Nat)) : ℚ) * 2 =
            ((((k * (k - 1) / 2) : Nat) : ℚ) * 2) * (FP_L_MU : ℚ) := by
          push_cast; ring
        rw [hstep, hbas]; unfold FP_L_MU; norm_num
      have hFPQ : (FP_ENTRY_WORDS : ℚ) = 13606094 := by unfold FP_ENTRY_WORDS; norm_num
      have hL : 2 * ((((k * (k - 1) / 2) * FP_L_MU : Nat)) : ℚ) =
          (k : ℚ) * ((k : ℚ) - 1) * 36 := by linarith [hleft]
      have hgoalL : ((2 * ((k * (k - 1) / 2) * FP_L_MU) : Nat) : ℚ) =
          2 * ((((k * (k - 1) / 2) * FP_L_MU : Nat)) : ℚ) := by push_cast; ring
      have hgoalR : ((2 * (k * k * inputLimbs p + k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS) : Nat) : ℚ) =
          2 * ((k : ℚ) * (k : ℚ) * (inputLimbs p : ℚ) +
            (k : ℚ) * (outputLimbs p gammaNumerator gammaDenominator : ℚ) + 13606094) := by
        push_cast [FP_ENTRY_WORDS]; ring
      rw [hgoalL, hgoalR, hL]
      linarith [hQ]
    exact_mod_cast hQ2
  omega

private theorem mkFPLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp1012 : p ≤ 1024) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ lay : FPLayout regions k inL outL,
      lay.inBase = DIMENSION_INPUT_BASE ∧
      lay.outBase = regions.output.1 ∧
      lay.sb = regions.scratch.1 + FP_ENTRY_BYTES ∧
      lay.preBase = regions.scratch.1 := by
  intro regions inL outL
  have hk1012 : k ≤ 1024 := hkp.trans hp1012
  have hk1024 : k ≤ 1024 := by omega
  have hinB := inputLimbs_bounds (by omega : p ≤ 1024)
  have houtB := outputLimbs_bounds (by omega : p ≤ 1024)
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk1012 hk1012
  have htri : k * (k - 1) / 2 ≤ 1024 * 1023 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk1012 (by omega))
  have hin_words : k * k * inL ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 1024 * 7 := Nat.mul_le_mul hk1012 houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (5652 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 7)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let scrWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 3 * k * FP_L_W
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 1024 * 1024 * FP_L_B + 1024 * FP_L_BTMP +
      3 * 1024 * FP_L_W := by
    dsimp only [scrWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hk1012
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 1024 by omega)
    omega
  have hscr_bytes : 8 * (FP_ENTRY_WORDS + scrWords) ≤
      (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (FP_ENTRY_WORDS + 32 + 21 * FP_L_W + 1024 * 1024 * FP_L_B + 1024 * FP_L_BTMP +
        3 * 1024 * FP_L_W) +
        (33 * 64 + 8 * (5652 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 7))) ≤ spaceBound := by
      unfold FP_ENTRY_WORDS FP_L_W FP_L_B FP_L_BTMP spaceBound; decide
    omega
  have hvalid : DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
    unfold DimensionLayoutValid
    refine ⟨?_, ?_, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · unfold spaceBound; omega
    · unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE spaceBound Riscv.dataBase MEMORY_BYTES
      rw [Gen.image_data_empty, hin_eq, hout_eq]
      simp only [List.length_nil, Nat.sub_zero]; omega
  have hscratch_eq : regions.scratch.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hout_base_eq : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have hscratch_bytes_eq : regions.scratch.2 =
      (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := rfl
  have hsb_def : regions.scratch.1 + FP_ENTRY_BYTES =
      DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) + 8 * FP_ENTRY_WORDS := by
    rw [hscratch_eq]; unfold FP_ENTRY_BYTES; ring
  have hsb_lt : (regions.scratch.1 + FP_ENTRY_BYTES) + 8 * scrWords < 2 ^ 64 := by
    rw [hsb_def]
    dsimp only [scrWords] at hscr_le ⊢
    unfold FP_L_W FP_L_B FP_L_BTMP at hscr_le ⊢
    unfold FP_ENTRY_WORDS DIMENSION_INPUT_BASE
    omega
  have hscratch_end : regions.scratch.1 + regions.scratch.2 =
      DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) +
        (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    rw [hscratch_bytes_eq, hscratch_eq]
  have hsb_ok : BufOk regions (regions.scratch.1 + FP_ENTRY_BYTES) scrWords true := by
    refine ⟨by rw [hsb_def]; unfold DIMENSION_INPUT_BASE; omega,
      by unfold MEMORY_BYTES; exact hsb_lt.le, fun t ht => ?_⟩
    have h1 : regions.scratch.1 ≤ regions.scratch.1 + FP_ENTRY_BYTES + 8 * t := by
      have := FP_ENTRY_WORDS; omega
    have h2 : regions.scratch.1 + FP_ENTRY_BYTES + 8 * t + 8 ≤
        regions.scratch.1 + regions.scratch.2 := by
      rw [hscratch_end]
      have := hscr_bytes
      dsimp only [scrWords] at ht hscr_bytes ⊢
      have hlt : t + 1 ≤ scrWords := by omega
      have h3 : 8 * (t + 1) ≤ 8 * scrWords := Nat.mul_le_mul_left 8 hlt
      rw [Nat.mul_add, Nat.mul_one] at h3
      omega
    exact permits_scratch h1 h2 true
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
  have hmu_base_eq : (DIMENSION_INPUT_BASE + 8) = DIMENSION_INPUT_BASE + 8 := rfl
  have hmu_end_le : (DIMENSION_INPUT_BASE + 8) +
      (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ regions.scratch.1 + FP_ENTRY_BYTES := by
    rw [hsb_def]
    have hspill := mu_spill_le hkp hp1012 hk1
    have hout1 : 1 ≤ outL := houtB.1
    have hkout1 : k ≤ k * outL := by
      calc k = k * 1 := by ring
        _ ≤ k * outL := Nat.mul_le_mul_left k hout1
    have hsp8 : (k * (k - 1) / 2) * (8 * FP_L_MU) ≤
        8 * (k * k * inL) + 8 * (k * outL) + 8 * FP_ENTRY_WORDS := by
      have h := Nat.mul_le_mul_left 8 hspill
      have hmul : 8 * ((k * (k - 1) / 2) * FP_L_MU) = (k * (k - 1) / 2) * (8 * FP_L_MU) := by ring
      have h8 : 8 * (k * k * inL + k * outL + FP_ENTRY_WORDS) =
          8 * (k * k * inL) + 8 * (k * outL) + 8 * FP_ENTRY_WORDS := by ring
      rw [hmul, h8] at h
      exact h
    rw [show 8 * (1 + k * k * inL) = 8 + 8 * (k * k * inL) by ring]
    unfold DIMENSION_INPUT_BASE
    omega
  have hsb_le_end : regions.scratch.1 + FP_ENTRY_BYTES + 8 * scrWords ≤
      regions.scratch.1 + regions.scratch.2 := by
    rw [hscratch_end, hsb_def]
    have := hscr_bytes
    dsimp only [scrWords] at hscr_bytes ⊢
    omega
  have hmod_in : regions.input.1 % 8 = 0 := by
    simp only [regions, dimensionRegions, DIMENSION_INPUT_BASE]
  have hmod_in2 : regions.input.2 % 8 = 0 := by
    simp only [regions, dimensionRegions]; rw [hin_eq]; omega
  have hmod_out2 : regions.output.2 % 8 = 0 := by
    simp only [regions, dimensionRegions]; rw [hout_eq]; omega
  have hcontig1 : regions.output.1 = regions.input.1 + regions.input.2 := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, inputBytes]
  have hcontig2 : regions.scratch.1 = regions.output.1 + regions.output.2 := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase]
  have hmu_buf : BufOk regions (DIMENSION_INPUT_BASE + 8)
      ((k * (k - 1) / 2) * FP_L_MU) true := by
    refine ⟨by decide, by
      have h1 := hmu_end_le
      have h2 := hsb_le_end
      have h3 := hvalid.2.2
      have hdata : Riscv.dataBase Gen.image = MEMORY_BYTES := by
        simp [Riscv.dataBase, MEMORY_BYTES, Gen.image_data_empty]
      unfold MEMORY_BYTES at hdata ⊢
      have hmul : 8 * ((k * (k - 1) / 2) * FP_L_MU) = (k * (k - 1) / 2) * (8 * FP_L_MU) := by ring
      omega, fun t ht => ?_⟩
    have hmal : (DIMENSION_INPUT_BASE + 8 + 8 * t) % 8 = 0 := by
      unfold DIMENSION_INPUT_BASE; omega
    have hmin : regions.input.1 ≤ DIMENSION_INPUT_BASE + 8 + 8 * t := by
      simp only [regions, dimensionRegions, DIMENSION_INPUT_BASE]; omega
    have hmend : DIMENSION_INPUT_BASE + 8 + 8 * t + 8 ≤ regions.scratch.1 + FP_ENTRY_BYTES := by
      have htri1 : t + 1 ≤ (k * (k - 1) / 2) * FP_L_MU := by omega
      have h := Nat.mul_le_mul_left 8 htri1
      rw [Nat.mul_add, Nat.mul_one] at h
      have hmul : 8 * ((k * (k - 1) / 2) * FP_L_MU) = (k * (k - 1) / 2) * (8 * FP_L_MU) := by ring
      rw [hmul] at h
      have hle := hmu_end_le
      omega
    have hmscr : DIMENSION_INPUT_BASE + 8 + 8 * t + 8 ≤ regions.scratch.1 + regions.scratch.2 := by
      have h1 := hsb_le_end; omega
    exact permits_union hmin hmscr hcontig1 hcontig2 hmal hmod_in hmod_in2 hmod_out2 true
  refine ⟨hvalid, ⟨{
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    preBase := regions.scratch.1
    sb := regions.scratch.1 + FP_ENTRY_BYTES
    muBase := DIMENSION_INPUT_BASE + 8
    hpre := rfl
    hmu_eq := rfl
    hInBase := rfl
    hmu_ge := by unfold DIMENSION_INPUT_BASE; omega
    hmu_end_le := hmu_end_le
    hmu_buf := hmu_buf
    hk1 := hk1
    hkN := hk1024
    hinL1 := hinB.1
    hinLB := by unfold FP_L_B; omega
    houtL1 := houtB.1
    houtL_lt := by omega
    hin_ok := hin_ok
    hout_ok := hout_ok
    hsb_ok := hsb_ok
    hsb_lt := hsb_lt
    hin_sb := by rw [hsb_def]; omega
    hout_sb := by rw [hsb_def, hout_base_eq]; omega
    hin_out := by rw [hout_base_eq]; omega }, rfl, rfl, rfl, rfl⟩⟩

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
    (hk1012 : k ≤ 1024)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) (_hk2 : 2 ≤ k) :
    (569 : ℚ) ^ maxSwaps1_1012 * (lllPhi (gramMat B0) : ℚ) < (585 : ℚ) ^ maxSwaps1_1012 * 1 := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 554) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 554 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (554 * (1024 * 1023 / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 554) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    have hexp : 554 * (k * (k - 1) / 2) ≤ 554 * (1024 * 1023 / 2) := by
      have htri : k * (k - 1) / 2 ≤ 1024 * 1023 / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hk1012 (by omega))
      omega
    exact h1.trans (q_pow2_le hexp)
  let E := 554 * (1024 * 1023 / 2)
  have hE_neq : E ≠ 0 := by unfold E; decide
  have hstepQ : ((569 : ℚ) ^ 25 * 2) < (585 : ℚ) ^ 25 := by
    have h : (2 : ℚ) * 569 ^ 25 < 585 ^ 25 := by exact_mod_cast pow_half_ds
    simpa [mul_comm] using h
  have hpow : ((569 : ℚ) ^ 25 * 2) ^ E < ((585 : ℚ) ^ 25) ^ E :=
    pow_lt_pow_left₀ hstepQ (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) hE_neq
  have hL : (569 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ E = ((569 : ℚ) ^ 25 * 2) ^ E := by
    have h1 : (569 : ℚ) ^ maxSwaps1_1012 = ((569 : ℚ) ^ 25) ^ E := by
      unfold maxSwaps1_1012 E
      rw [pow_mul]
    rw [h1, mul_pow]
  have hR : (585 : ℚ) ^ maxSwaps1_1012 = ((585 : ℚ) ^ 25) ^ E := by
    unfold maxSwaps1_1012 E
    rw [pow_mul]
  rw [mul_one]
  calc (569 : ℚ) ^ maxSwaps1_1012 * (lllPhi (gramMat B0) : ℚ)
      ≤ (569 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ E :=
        mul_le_mul_of_nonneg_left hphi_le (pow_nonneg (by norm_num) _)
    _ < (585 : ℚ) ^ maxSwaps1_1012 := by rw [hL, hR]; exact hpow

private theorem stage1_swap_budget_bound {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk1012 : k ≤ 1024)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) :
    ∀ j, 1 ≤ j → j < k →
      (569 : ℚ) ^ (swapBudget j) * (bD (gramMat B0) j : ℚ) <
        (585 : ℚ) ^ (swapBudget j) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 554) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 554 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hstepQ : ((569 : ℚ) ^ 25 * 2) < (585 : ℚ) ^ 25 := by
    have h : (2 : ℚ) * 569 ^ 25 < 585 ^ 25 := by exact_mod_cast pow_half_ds
    simpa [mul_comm] using h
  intro j hj1 hjk
  let E := 554 * j
  have hEpos : E ≠ 0 := by
    dsimp only [E]
    exact Nat.mul_ne_zero (by decide) (by omega)
  have hb := hbD_le j (by omega)
  have hb2 : (bD (gramMat B0) j : ℚ) ≤ (2 : ℚ) ^ E := by
    dsimp only [E]
    rwa [← pow_mul] at hb
  have hpow : ((569 : ℚ) ^ 25 * 2) ^ E < ((585 : ℚ) ^ 25) ^ E :=
    pow_lt_pow_left₀ hstepQ (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) hEpos
  have hSwap : swapBudget j = 25 * E := by
    unfold swapBudget
    dsimp only [E]
    ring
  have hL : (569 : ℚ) ^ (swapBudget j) * (2 : ℚ) ^ E =
      ((569 : ℚ) ^ 25 * 2) ^ E := by
    rw [hSwap, pow_mul, mul_pow]
  have hR : (585 : ℚ) ^ (swapBudget j) = ((585 : ℚ) ^ 25) ^ E := by
    rw [hSwap, pow_mul]
  calc (569 : ℚ) ^ (swapBudget j) * (bD (gramMat B0) j : ℚ)
      ≤ (569 : ℚ) ^ (swapBudget j) * (2 : ℚ) ^ E :=
        mul_le_mul_of_nonneg_left hb2 (pow_nonneg (by norm_num) _)
    _ = ((569 : ℚ) ^ 25 * 2) ^ E := hL
    _ < ((585 : ℚ) ^ 25) ^ E := hpow
    _ = (585 : ℚ) ^ (swapBudget j) := by rw [hR]


private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hk1012 : k ≤ 1024)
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
    have h1 : (fpParams1012_stage2.alpha : ℝ) ^ (k - 1) ≤ (fpParams1012_stage2.alpha : ℝ) ^ 1023 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams1012_stage2.halpha_ge) (by omega)
    have h2 : (fpParams1012_stage2.alpha : ℝ) ^ 1023 ≤ (gammaNumerator : ℝ) ^ 4 := by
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

private theorem cyMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp1012 : p ≤ 1024) :
    cyMainRef k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      swapBudget (2 * maxSwaps2_1012 + k) + 21 ≤ cycleBound := by
  have hk1012 : k ≤ 1024 := hkp.trans hp1012
  have hin5 : inputLimbs p ≤ 5 := (inputLimbs_bounds (by omega : p ≤ 1024)).2
  have hout7 : outputLimbs p gammaNumerator gammaDenominator ≤ 7 := (outputLimbs_bounds (by omega : p ≤ 1024)).2
  have hgram : cyFPGram k ≤ cyFPGram 1024 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _) _
  have hpart : cyFPCholOuterPart k ≤ cyFPCholOuterPart 1024 := by
    unfold cyFPCholOuterPart
    omega
  have hchol : cyFPChol k ≤ cyFPChol 1024 := by
    have h1 : (k + 1) * cyFPCholOuterPart k ≤ (1024 + 1) * cyFPCholOuterPart 1024 :=
      Nat.mul_le_mul (by omega) hpart
    have h2 : cyTri (k + 1) * cyFPCholInner ≤ cyTri (1024 + 1) * cyFPCholInner :=
      Nat.mul_le_mul_right _ (cyTri_le_of_le (by omega))
    unfold cyFPChol
    omega
  have hsr : cyFPSR k ≤ cyFPSR 1024 := by
    have h1 : cyFPUpdb k ≤ cyFPUpdb 1024 := by unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have h2 : k * cyFPSRStep k ≤ 1024 * cyFPSRStep 1024 :=
      Nat.mul_le_mul hk1012 (by unfold cyFPSRStep; omega)
    have h3 : cyTri k * cyFPUpdmInner ≤ cyTri 1024 * cyFPUpdmInner :=
      Nat.mul_le_mul_right _ (cyTri_le_of_le hk1012)
    unfold cyFPSR
    omega
  have hiter : cyIter k ≤ cyIter 1024 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 1024 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 1024 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have h3 : cyLov k ≤ cyLov 1024 := by unfold cyLov cyLovRest; omega
    have h4 : cySwap k ≤ cySwap 1024 := by
      unfold cySwap
      have := Nat.mul_le_mul_right FP_L_B hk1012; omega
    have h5 : cyPass k ≤ cyPass 1024 := by
      unfold cyPass
      have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hk1012; omega
    unfold cyIter; omega
  have hIterAt_mono : ∀ j, j < k → cyIterAt k j ≤ cyIterAt 1024 j := by
    intro j hjk
    have hcholAt0 : cyFPCholAt k j 0 ≤ cyFPCholAt 1024 j 0 := by
      unfold cyFPCholAt
      have hm : (j + 0) * cyFPCholOuterPart k ≤ (j + 0) * cyFPCholOuterPart 1024 :=
        Nat.mul_le_mul_left _ hpart
      omega
    have hcholAt1 : cyFPCholAt k j 1 ≤ cyFPCholAt 1024 j 1 := by
      unfold cyFPCholAt
      have hm : (j + 1) * cyFPCholOuterPart k ≤ (j + 1) * cyFPCholOuterPart 1024 :=
        Nat.mul_le_mul_left _ hpart
      omega
    have hsrAt : cyFPSRAt k j ≤ cyFPSRAt 1024 j := by
      have hstep : cyFPSRStep k ≤ cyFPSRStep 1024 := by
        have h1 : cyFPUpdb k ≤ cyFPUpdb 1024 := by unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
        unfold cyFPSRStep; omega
      unfold cyFPSRAt
      have hm : j * cyFPSRStep k ≤ j * cyFPSRStep 1024 := Nat.mul_le_mul_left _ hstep
      omega
    have hlovAt : cyLovAt k j ≤ cyLovAt 1024 j := by
      unfold cyLovAt cyLovRest
      omega
    have hld : cyFPLdtmp k ≤ cyFPLdtmp 1024 := by
      unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have hst : cyFPSttmp k ≤ cyFPSttmp 1024 := by
      unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk1012) _
    have hsw : cySwap k ≤ cySwap 1024 := by
      unfold cySwap
      have := Nat.mul_le_mul_right FP_L_B hk1012; omega
    have hpa : cyPass k ≤ cyPass 1024 := by
      unfold cyPass
      have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hk1012; omega
    unfold cyIterAt
    omega
  have hsubIco : Finset.Ico 1 k ⊆ Finset.Ico 1 1024 := Finset.Ico_subset_Ico_right hk1012
  have hLB : loopBudget k swapBudget 1 ≤ loopBudget 1024 swapBudget 1 := by
    unfold loopBudget
    apply Nat.add_le_add
    · exact (Finset.sum_le_sum fun j hj => hIterAt_mono j (Finset.mem_Ico.mp hj).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsubIco (fun x _ _ => Nat.zero_le _))
    · exact (Finset.sum_le_sum fun j hj =>
          Nat.mul_le_mul_left _ (hIterAt_mono j (Finset.mem_Ico.mp hj).2)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsubIco (fun x _ _ => Nat.zero_le _))
  have hmain_mono : cyMainRef k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      swapBudget (2 * maxSwaps2_1012 + k) ≤
      cyMainRef 1024 5 7 swapBudget (2 * maxSwaps2_1012 + 1024) := by
    unfold cyMainRef cyFPLLLRef cyFPLLL
    have h1 : max (inputLimbs p) FP_L_B ≤ max 5 FP_L_B := max_le_max_right _ hin5
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 7 := max_le_max_left _ hout7
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 1024 * (30 + (7 + 9 * max 5 FP_L_B)) :=
      Nat.mul_le_mul hk1012 (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        1024 * (15 + 1024 * (30 + (7 + 9 * max 5 FP_L_B))) := Nat.mul_le_mul hk1012 (by omega)
    have h5a : loopBudget k swapBudget 1 ≤ loopBudget 1024 swapBudget 1 := hLB
    have h5b : (2 * maxSwaps2_1012 + k) * cyIter k ≤ (2 * maxSwaps2_1012 + 1024) * cyIter 1024 :=
      Nat.mul_le_mul (by omega) hiter
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        1024 * (20 + (7 + 9 * max FP_L_B 7)) := Nat.mul_le_mul hk1012 (by omega)
    omega
  have h1012_le : cyMainRef 1024 5 7 swapBudget (2 * maxSwaps2_1012 + 1024) + 21 ≤ cycleBound := by
    unfold cyMainRef cyFPLLLRef cyFPLLL
    unfold loopBudget
    unfold cyIterAt cyIter cyLov cyLovRest cyLovAt cyFPCholAt cyFPChol
      cyFPCholOuterPart cyFPCholInner cyFPSR cyFPSRAt cyFPSRStep cyFPUpdb cyFPUpdmInner
      cyFPLdtmp cyFPSttmp cyTri cyFPGram cyFPGramStep swapBudget
      cySwap cyPass FP_P_WORDS FP_L_B FP_L_BTMP FP_L_W maxSwaps2_1012 cycleBound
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
  have hp1012 : p ≤ 1024 := hpn
  have hk1012 : k ≤ 1024 := by omega
  have hk1024 : k ≤ 1024 := by omega
  obtain ⟨hvalid, lay, hinBase_eq, houtBase_eq, hsb_eq, hpre_eq⟩ := mkFPLayout hk hkp hp1012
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
    have hbits := entryBits_le_272 (by omega : p ≤ 1024)
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 272) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 272 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 272 := by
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
        ≤ (k : ℚ) * ((2 : ℚ) ^ 272) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 544 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 554 := by rw [← pow_add]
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
    have hin_pos : 0 < inputLimbs p := (inputLimbs_bounds (by omega : p ≤ 1024)).1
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
      rfl rfl rfl rfl rfl rfl rfl
      hdet0 hrows0
      (stage1_phi0_bound B0 hk1012 hdet0 hrows0)
      (stage1_swap_budget_bound B0 hk1012 hdet0 hrows0)
      hout_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hpre_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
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
