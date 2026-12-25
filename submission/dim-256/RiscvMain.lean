import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.ProgressiveLLLMath

/-!
# Certified RV64IM Two-Stage Progressive Fixed-Point Cholesky LLL Solver (`dim-256`, `n ≤ 256`)
-/

set_option exponentiation.threshold 2048

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 256

def cycleBound : Nat := 11675045347526480472

def spaceBound : Nat := 30165920

def gammaNumerator : Nat := 100326228

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificate & Hermite bound
-- =====================================================================

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem pow_K_256 : (3019 / 1000 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 409 := by
  have h0 : (3019 / 1000 : ℚ) ^ 32 ≤ 2267877627497045354401500296 / 1000000000000 := by norm_num
  have h1 : (2267877627497045354401500296 / 1000000000000 : ℚ) ^ 8 ≤ (2 : ℚ) ^ 409 := by norm_num
  calc (3019 / 1000 : ℚ) ^ 256 = ((3019 / 1000 : ℚ) ^ 32) ^ 8 := by rw [← pow_mul]
    _ ≤ (2267877627497045354401500296 / 1000000000000 : ℚ) ^ 8 :=
        pow_le_pow_left₀ (by positivity) h0 8
    _ ≤ (2 : ℚ) ^ 409 := h1

private theorem pow_U_256 : (3493 / 1000 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 462 := by
  have h0 : (3493 / 1000 : ℚ) ^ 32 ≤ 241187469171829262436836795873 / 1000000000000 := by norm_num
  have h1 : (241187469171829262436836795873 / 1000000000000 : ℚ) ^ 8 ≤ (2 : ℚ) ^ 462 := by norm_num
  calc (3493 / 1000 : ℚ) ^ 256 = ((3493 / 1000 : ℚ) ^ 32) ^ 8 := by rw [← pow_mul]
    _ ≤ (241187469171829262436836795873 / 1000000000000 : ℚ) ^ 8 :=
        pow_le_pow_left₀ (by positivity) h0 8
    _ ≤ (2 : ℚ) ^ 462 := h1

private theorem pow_7_4_256 : (7 / 4 : ℚ) ^ 256 ≤ (2 : ℚ) ^ 207 := by norm_num

private theorem pow_half_stage1 : 2 * 9985355 ^ 473 < 10000000 ^ 473 := by
  let q : ℚ := 9985355 / 10000000
  have h10 : q ^ 10 ≤ 985451138256 / 1000000000000 := by norm_num [q]
  have h100 : q ^ 100 ≤ 863676205286 / 1000000000000 := by
    calc q ^ 100 = (q ^ 10) ^ 10 := by rw [← pow_mul]
      _ ≤ (985451138256 / 1000000000000 : ℚ) ^ 10 := pow_le_pow_left₀ (by positivity) h10 10
      _ ≤ 863676205286 / 1000000000000 := by norm_num
  have hsplit : q ^ 473 = (q ^ 100) ^ 4 * (q ^ 10) ^ 7 * q ^ 3 := by
    rw [show 473 = 100 * 4 + (10 * 7 + 3) by decide, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  have hbound : q ^ 473 ≤
      (863676205286 / 1000000000000 : ℚ) ^ 4 *
        (985451138256 / 1000000000000 : ℚ) ^ 7 * q ^ 3 := by
    rw [hsplit]
    gcongr <;> positivity
  have hb : (863676205286 / 1000000000000 : ℚ) ^ 4 *
        (985451138256 / 1000000000000 : ℚ) ^ 7 * q ^ 3 * 2 < 1 := by norm_num [q]
  have hfinal : q ^ 473 * (2 : ℚ) < 1 := by
    have h2 : q ^ 473 * (2 : ℚ) ≤
        ((863676205286 / 1000000000000 : ℚ) ^ 4 *
          (985451138256 / 1000000000000 : ℚ) ^ 7 * q ^ 3) * 2 :=
      mul_le_mul_of_nonneg_right hbound (by norm_num)
    exact lt_of_le_of_lt h2 hb
  have hq : q = (9985355 : ℚ) / 10000000 := rfl
  rw [hq, div_pow] at hfinal
  have hden : (0 : ℚ) < (10000000 : ℚ) ^ 473 := pow_pos (by norm_num) _
  have hratio : (((9985355 : ℚ) ^ 473 * (2 : ℚ)) / (10000000 : ℚ) ^ 473) =
      ((9985355 : ℚ) ^ 473 / (10000000 : ℚ) ^ 473) * 2 := by ring
  rw [← hratio] at hfinal
  have hfrac : (9985355 : ℚ) ^ 473 * 2 / (10000000 : ℚ) ^ 473 < 1 := hfinal
  have hnat : 2 * 9985355 ^ 473 < 10000000 ^ 473 := by
    have hQ : (9985355 : ℚ) ^ 473 * 2 < (10000000 : ℚ) ^ 473 := (div_lt_one hden).mp hfrac
    have hQ' : (2 : ℚ) * (9985355 : ℚ) ^ 473 < (10000000 : ℚ) ^ 473 := by linarith
    exact_mod_cast hQ'
  exact hnat

private theorem pow_half_stage2' : 2 * 9995125 ^ 1422 < 10000000 ^ 1422 := by
  let q : ℚ := 9995125 / 10000000
  have h10 : q ^ 10 ≤ 995135680641 / 1000000000000 := by norm_num [q]
  have h100 : q ^ 100 ≤ 952407883716 / 1000000000000 := by
    calc q ^ 100 = (q ^ 10) ^ 10 := by rw [← pow_mul]
      _ ≤ (995135680641 / 1000000000000 : ℚ) ^ 10 := pow_le_pow_left₀ (by positivity) h10 10
      _ ≤ 952407883716 / 1000000000000 := by norm_num
  have hsplit : q ^ 1422 = (q ^ 100) ^ 14 * (q ^ 10) ^ 2 * q ^ 2 := by
    rw [show 1422 = 100 * 14 + (10 * 2 + 2) by decide, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  have hbound : q ^ 1422 ≤
      (952407883716 / 1000000000000 : ℚ) ^ 14 *
        (995135680641 / 1000000000000 : ℚ) ^ 2 * q ^ 2 := by
    rw [hsplit]
    gcongr <;> positivity
  have hb : (952407883716 / 1000000000000 : ℚ) ^ 14 *
        (995135680641 / 1000000000000 : ℚ) ^ 2 * q ^ 2 * 2 < 1 := by norm_num [q]
  have hfinal : q ^ 1422 * (2 : ℚ) < 1 := by
    have h2 : q ^ 1422 * (2 : ℚ) ≤
        ((952407883716 / 1000000000000 : ℚ) ^ 14 *
          (995135680641 / 1000000000000 : ℚ) ^ 2 * q ^ 2) * 2 :=
      mul_le_mul_of_nonneg_right hbound (by norm_num)
    exact lt_of_le_of_lt h2 hb
  have hq : q = (9995125 : ℚ) / 10000000 := rfl
  rw [hq, div_pow] at hfinal
  have hden : (0 : ℚ) < (10000000 : ℚ) ^ 1422 := pow_pos (by norm_num) _
  have hratio : (((9995125 : ℚ) ^ 1422 * (2 : ℚ)) / (10000000 : ℚ) ^ 1422) =
      ((9995125 : ℚ) ^ 1422 / (10000000 : ℚ) ^ 1422) * 2 := by ring
  rw [← hratio] at hfinal
  have hfrac : (9995125 : ℚ) ^ 1422 * 2 / (10000000 : ℚ) ^ 1422 < 1 := hfinal
  have hnat : 2 * 9995125 ^ 1422 < 10000000 ^ 1422 := by
    have hQ : (9995125 : ℚ) ^ 1422 * 2 < (10000000 : ℚ) ^ 1422 := (div_lt_one hden).mp hfrac
    have hQ' : (2 : ℚ) * (9995125 : ℚ) ^ 1422 < (10000000 : ℚ) ^ 1422 := by linarith
    exact_mod_cast hQ'
  exact hnat

private theorem pow_alpha_221 : (1000000 / 747989 : ℚ) ^ 221 ≤ (2 : ℚ) ^ 93 := by
  have h0 : (1000000 / 747989 : ℚ) ^ 13 ≤ 43587530 / 1000000 := by norm_num
  have h1 : (43587530 / 1000000 : ℚ) ^ 17 ≤ (2 : ℚ) ^ 93 := by norm_num
  calc (1000000 / 747989 : ℚ) ^ 221 = ((1000000 / 747989 : ℚ) ^ 13) ^ 17 := by rw [← pow_mul]
    _ ≤ (43587530 / 1000000 : ℚ) ^ 17 := pow_le_pow_left₀ (by positivity) h0 17
    _ ≤ (2 : ℚ) ^ 93 := h1

private theorem pow_alpha_255 : (1000000 / 749010 : ℚ) ^ 255 ≤ (gammaNumerator : ℚ) ^ 4 := by
  have h0 : (1000000 / 749010 : ℚ) ^ 15 ≤ 76328329955 / 1000000000 := by norm_num
  have h1 : (76328329955 / 1000000000 : ℚ) ^ 17 ≤ (100326228 : ℚ) ^ 4 := by norm_num
  unfold gammaNumerator
  calc (1000000 / 749010 : ℚ) ^ 255 = ((1000000 / 749010 : ℚ) ^ 15) ^ 17 := by rw [← pow_mul]
    _ ≤ (76328329955 / 1000000000 : ℚ) ^ 17 := pow_le_pow_left₀ (by positivity) h0 17
    _ ≤ (100326228 : ℚ) ^ 4 := h1

private def maxSwaps1_256 : Nat := 473 * 5483520
private def maxSwaps2_256 : Nat := 1422 * 1176729


private def fpParams256_stage1 : FPParams where
  alpha := 1000000 / 747989
  M_sq_0 := (2 : ℚ) ^ 168
  S1_nat := 2 ^ 89
  d_swap_num := 9985355
  d_swap_den := 10000000
  delta_num := 2044
  delta_den := 2047
  e_half := 473
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h5W_le_9Btmp := by decide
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
    change (1 + (256 : ℚ)) * (2 : ℚ) ^ 168 ≤ ((2 ^ 89 : Nat) : ℚ) ^ 2
    push_cast
    have h1 : (1 + (256 : ℚ)) ≤ (2 : ℚ) ^ 9 := by norm_num
    calc (1 + (256 : ℚ)) * (2 : ℚ) ^ 168
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 168 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℚ) ^ 177 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 178 := q_pow2_le (by decide)
  hP_big := by
    change (3019 / 1000 : ℚ) ^ FP_N * 10000000000 ≤ (2 : ℚ) ^ FP_P
    have hK : (3019 / 1000 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 409 := by simpa [FP_N] using pow_K_256
    calc (3019 / 1000 : ℚ) ^ FP_N * 10000000000
        ≤ (2 : ℚ) ^ 409 * (2 : ℚ) ^ 34 :=
          mul_le_mul hK (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 443 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 576 := q_pow2_le (by decide)
  hP_unred := by
    change 3148000 * (3493 / 1000 : ℚ) ^ FP_N * ((2 ^ 89 : Nat) : ℚ) ≤ (2 : ℚ) ^ FP_P
    have hU : (3493 / 1000 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 462 := by simpa [FP_N] using pow_U_256
    have hM : (3148000 : ℚ) ≤ (2 : ℚ) ^ 22 := by norm_num
    have hS : ((2 ^ 89 : Nat) : ℚ) = (2 : ℚ) ^ 89 := by push_cast; norm_num
    rw [hS]
    have hmul : 3148000 * (3493 / 1000 : ℚ) ^ FP_N * (2 : ℚ) ^ 89 ≤
        (2 : ℚ) ^ 22 * (2 : ℚ) ^ 462 * (2 : ℚ) ^ 89 :=
      mul_le_mul (mul_le_mul hM hU (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
    refine le_trans hmul ?_
    calc (2 : ℚ) ^ 22 * (2 : ℚ) ^ 462 * (2 : ℚ) ^ 89
        = (2 : ℚ) ^ 573 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 576 := q_pow2_le (by decide)
  halpha_def := by
    have : (1000000 : ℚ) / 747989 = (1000000 : ℚ) / 747989 := rfl
    norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by norm_num
  he_half_pos := by decide
  hpow_half := pow_half_stage1
  hS1_fit_B := by
    change ((2 ^ 89 : Nat) : Int) < ((2 ^ 127 : Nat) : Int)
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 89 < 127))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 2 + 1) - 1 = 319 by decide]
    have hnat : 256 * (2 ^ 89) ^ 2 < 2 ^ 319 := by
      calc 256 * (2 ^ 89) ^ 2 = 2 ^ 8 * 2 ^ (89 * 2) := by rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul]
        _ = 2 ^ (8 + 89 * 2) := by rw [← pow_add]
        _ < 2 ^ 319 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (14 - 9) - 1 = 319 by decide]
    have hnat : 256 * (2 ^ 89) ^ 2 < 2 ^ 319 := by
      calc 256 * (2 ^ 89) ^ 2 = 2 ^ 8 * 2 ^ (89 * 2) := by rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul]
        _ = 2 ^ (8 + 89 * 2) := by rw [← pow_add]
        _ < 2 ^ 319 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (256 : ℚ) + 2) * ((2 ^ 89 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 576 < (2 : ℚ) ^ 895
    push_cast
    calc (4 * (256 : ℚ) + 2) * ((2 : ℚ) ^ 89) ^ 2 * (2 : ℚ) ^ 576
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 178 * (2 : ℚ) ^ 576 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 765 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (7 / 4 : ℚ) ^ FP_N * ((2 ^ 89 : Nat) : ℚ) < (2 : ℚ) ^ 511
    have hB : (7 / 4 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 207 := by simpa [FP_N] using pow_7_4_256
    push_cast
    have hmul : 3 * (7 / 4 : ℚ) ^ FP_N * (2 : ℚ) ^ 89 ≤
        3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    calc 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89 := by
          have : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
          gcongr
      _ = (2 : ℚ) ^ 298 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (7 / 4 : ℚ) ^ FP_N * ((2 ^ 89 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 511
    have hB : (7 / 4 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 207 := by simpa [FP_N] using pow_7_4_256
    push_cast
    have hmul : 7 * (7 / 4 : ℚ) ^ FP_N * ((2 : ℚ) ^ 89) ^ 2 ≤
        7 * (2 : ℚ) ^ 207 * ((2 : ℚ) ^ 89) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    calc 7 * (2 : ℚ) ^ 207 * ((2 : ℚ) ^ 89) ^ 2
        = 7 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 178 := by rw [← pow_mul]
      _ ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 178 := by
          have : (7 : ℚ) ≤ (2 : ℚ) ^ 3 := by norm_num
          gcongr
      _ = (2 : ℚ) ^ 388 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (7 / 4 : ℚ) ^ FP_N * ((2 ^ 89 : Nat) : ℚ) * (2 : ℚ) ^ 576 < (2 : ℚ) ^ 895
    have hB : (7 / 4 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 207 := by simpa [FP_N] using pow_7_4_256
    push_cast
    have hmul : 3 * (7 / 4 : ℚ) ^ FP_N * (2 : ℚ) ^ 89 * (2 : ℚ) ^ 576 ≤
        3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89 * (2 : ℚ) ^ 576 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    calc 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89 * (2 : ℚ) ^ 576
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89 * (2 : ℚ) ^ 576 := by
          have : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
          gcongr
      _ = (2 : ℚ) ^ 874 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (7 / 4 : ℚ) ^ FP_N * ((2 ^ 89 : Nat) : ℚ) * (2 : ℚ) ^ 576 < (2 : ℚ) ^ 895
    have hB : (7 / 4 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 207 := by simpa [FP_N] using pow_7_4_256
    push_cast
    have hmul : 6 * (7 / 4 : ℚ) ^ FP_N * (2 : ℚ) ^ 89 * (2 : ℚ) ^ 576 ≤
        6 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89 * (2 : ℚ) ^ 576 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    calc 6 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89 * (2 : ℚ) ^ 576
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 89 * (2 : ℚ) ^ 576 := by
          have : (6 : ℚ) ≤ (2 : ℚ) ^ 3 := by norm_num
          gcongr
      _ = (2 : ℚ) ^ 875 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 576 < (2 : ℚ) ^ (64 * 10 - 1)
    rw [show 64 * 10 - 1 = 639 by decide, ← pow_succ']
    exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (256 : ℚ) + 2) * ((2 ^ 89 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 576 * (2047 : ℚ) < (2 : ℚ) ^ 895
    push_cast
    calc (4 * (256 : ℚ) + 2) * ((2 : ℚ) ^ 89) ^ 2 * (2 : ℚ) ^ 576 * (2047 : ℚ)
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 178 * (2 : ℚ) ^ 576 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 776 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)

private def fpParams256 : FPParams where
  alpha := 1000000 / 749010
  M_sq_0 := (2 : ℚ) ^ 175
  S1_nat := 2 ^ 92
  d_swap_num := 9995125
  d_swap_den := 10000000
  delta_num := 2046
  delta_den := 2047
  e_half := 1422
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h5W_le_9Btmp := by decide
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
    change (1 + (256 : ℚ)) * (2 : ℚ) ^ 175 ≤ ((2 ^ 92 : Nat) : ℚ) ^ 2
    push_cast
    have h1 : (1 + (256 : ℚ)) ≤ (2 : ℚ) ^ 9 := by norm_num
    calc (1 + (256 : ℚ)) * (2 : ℚ) ^ 175
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 175 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℚ) ^ 184 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 184 := q_pow2_le (by decide)
  hP_big := by
    change (3019 / 1000 : ℚ) ^ FP_N * 10000000000 ≤ (2 : ℚ) ^ FP_P
    have hK : (3019 / 1000 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 409 := by simpa [FP_N] using pow_K_256
    calc (3019 / 1000 : ℚ) ^ FP_N * 10000000000
        ≤ (2 : ℚ) ^ 409 * (2 : ℚ) ^ 34 :=
          mul_le_mul hK (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 443 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 576 := q_pow2_le (by decide)
  hP_unred := by
    change 3148000 * (3493 / 1000 : ℚ) ^ FP_N * ((2 ^ 92 : Nat) : ℚ) ≤ (2 : ℚ) ^ FP_P
    have hU : (3493 / 1000 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 462 := by simpa [FP_N] using pow_U_256
    have hM : (3148000 : ℚ) ≤ (2 : ℚ) ^ 22 := by norm_num
    have hS : ((2 ^ 92 : Nat) : ℚ) = (2 : ℚ) ^ 92 := by push_cast; norm_num
    rw [hS]
    have hmul : 3148000 * (3493 / 1000 : ℚ) ^ FP_N * (2 : ℚ) ^ 92 ≤
        (2 : ℚ) ^ 22 * (2 : ℚ) ^ 462 * (2 : ℚ) ^ 92 :=
      mul_le_mul (mul_le_mul hM hU (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
    refine le_trans hmul ?_
    calc (2 : ℚ) ^ 22 * (2 : ℚ) ^ 462 * (2 : ℚ) ^ 92
        = (2 : ℚ) ^ 576 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 576 := q_pow2_le (by decide)
  halpha_def := by
    have : (1000000 : ℚ) / 749010 = (1000000 : ℚ) / 749010 := rfl
    norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by norm_num
  he_half_pos := by decide
  hpow_half := pow_half_stage2'
  hS1_fit_B := by
    change ((2 ^ 92 : Nat) : Int) < ((2 ^ 127 : Nat) : Int)
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 92 < 127))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 2 + 1) - 1 = 319 by decide]
    have hnat : 256 * (2 ^ 92) ^ 2 < 2 ^ 319 := by
      calc 256 * (2 ^ 92) ^ 2 = 2 ^ 8 * 2 ^ (92 * 2) := by rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul]
        _ = 2 ^ (8 + 92 * 2) := by rw [← pow_add]
        _ < 2 ^ 319 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (14 - 9) - 1 = 319 by decide]
    have hnat : 256 * (2 ^ 92) ^ 2 < 2 ^ 319 := by
      calc 256 * (2 ^ 92) ^ 2 = 2 ^ 8 * 2 ^ (92 * 2) := by rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul]
        _ = 2 ^ (8 + 92 * 2) := by rw [← pow_add]
        _ < 2 ^ 319 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (256 : ℚ) + 2) * ((2 ^ 92 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 576 < (2 : ℚ) ^ 895
    push_cast
    calc (4 * (256 : ℚ) + 2) * ((2 : ℚ) ^ 92) ^ 2 * (2 : ℚ) ^ 576
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 184 * (2 : ℚ) ^ 576 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 771 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (7 / 4 : ℚ) ^ FP_N * ((2 ^ 92 : Nat) : ℚ) < (2 : ℚ) ^ 511
    have hB : (7 / 4 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 207 := by simpa [FP_N] using pow_7_4_256
    push_cast
    have hmul : 3 * (7 / 4 : ℚ) ^ FP_N * (2 : ℚ) ^ 92 ≤
        3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    calc 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92 := by
          have : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
          gcongr
      _ = (2 : ℚ) ^ 301 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (7 / 4 : ℚ) ^ FP_N * ((2 ^ 92 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 511
    have hB : (7 / 4 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 207 := by simpa [FP_N] using pow_7_4_256
    push_cast
    have hmul : 7 * (7 / 4 : ℚ) ^ FP_N * ((2 : ℚ) ^ 92) ^ 2 ≤
        7 * (2 : ℚ) ^ 207 * ((2 : ℚ) ^ 92) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    calc 7 * (2 : ℚ) ^ 207 * ((2 : ℚ) ^ 92) ^ 2
        = 7 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 184 := by rw [← pow_mul]
      _ ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 184 := by
          have : (7 : ℚ) ≤ (2 : ℚ) ^ 3 := by norm_num
          gcongr
      _ = (2 : ℚ) ^ 394 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (7 / 4 : ℚ) ^ FP_N * ((2 ^ 92 : Nat) : ℚ) * (2 : ℚ) ^ 576 < (2 : ℚ) ^ 895
    have hB : (7 / 4 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 207 := by simpa [FP_N] using pow_7_4_256
    push_cast
    have hmul : 3 * (7 / 4 : ℚ) ^ FP_N * (2 : ℚ) ^ 92 * (2 : ℚ) ^ 576 ≤
        3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92 * (2 : ℚ) ^ 576 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    calc 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92 * (2 : ℚ) ^ 576
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92 * (2 : ℚ) ^ 576 := by
          have : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
          gcongr
      _ = (2 : ℚ) ^ 877 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (7 / 4 : ℚ) ^ FP_N * ((2 ^ 92 : Nat) : ℚ) * (2 : ℚ) ^ 576 < (2 : ℚ) ^ 895
    have hB : (7 / 4 : ℚ) ^ FP_N ≤ (2 : ℚ) ^ 207 := by simpa [FP_N] using pow_7_4_256
    push_cast
    have hmul : 6 * (7 / 4 : ℚ) ^ FP_N * (2 : ℚ) ^ 92 * (2 : ℚ) ^ 576 ≤
        6 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92 * (2 : ℚ) ^ 576 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)) (by positivity)
    refine lt_of_le_of_lt hmul ?_
    calc 6 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92 * (2 : ℚ) ^ 576
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 207 * (2 : ℚ) ^ 92 * (2 : ℚ) ^ 576 := by
          have : (6 : ℚ) ≤ (2 : ℚ) ^ 3 := by norm_num
          gcongr
      _ = (2 : ℚ) ^ 878 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 576 < (2 : ℚ) ^ (64 * 10 - 1)
    rw [show 64 * 10 - 1 = 639 by decide, ← pow_succ']
    exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (256 : ℚ) + 2) * ((2 ^ 92 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 576 * (2047 : ℚ) < (2 : ℚ) ^ 895
    push_cast
    calc (4 * (256 : ℚ) + 2) * ((2 : ℚ) ^ 92) ^ 2 * (2 : ℚ) ^ 576 * (2047 : ℚ)
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 184 * (2 : ℚ) ^ 576 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 782 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 895 := q_pow2_lt (by decide)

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

private theorem entryBits_le_80 {p : Nat} (hp : p ≤ 256) : riscvDimensionEntryBits p ≤ 80 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 64 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 256) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 2 := by
  have hb := entryBits_le_80 hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 256) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 2 := by
  have hb := entryBits_le_80 hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 100326228 := by decide
  have hlog : (100326228 : Nat).log2 = 26 := by decide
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

private theorem nat_quad1 {k : Nat} (hk : 1 ≤ k) : 5 * k ≤ 3 * k * k + 4 := by
  have hI : (5 : ℤ) * (k : ℤ) ≤ 3 * (k : ℤ) * (k : ℤ) + 4 := by
    have hkI : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hsq : (0 : ℤ) ≤ ((k : ℤ) - 1) * ((k : ℤ) - 1) := by nlinarith
    nlinarith
  exact_mod_cast hI

private theorem nat_quad2 {k : Nat} (hk : 1 ≤ k) : 7 * k ≤ 3 * k * k + 8 := by
  have hI : (7 : ℤ) * (k : ℤ) ≤ 3 * (k : ℤ) * (k : ℤ) + 8 := by
    have hkI : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hsq : (0 : ℤ) ≤ ((k : ℤ) - 2) * ((k : ℤ) - 2) := by nlinarith
    nlinarith
  exact_mod_cast hI

private theorem nat_quad3 {k : Nat} (hk : 1 ≤ k) : 7 * k ≤ 3 * k * k + 4 := by
  have hI : (7 : ℤ) * (k : ℤ) ≤ 3 * (k : ℤ) * (k : ℤ) + 4 := by
    have hkI : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    by_cases h2 : (2 : ℤ) ≤ (k : ℤ)
    · have hprod : (0 : ℤ) ≤ ((k : ℤ) - 1) * (3 * (k : ℤ) - 4) :=
        mul_nonneg (by omega) (by omega)
      nlinarith [hprod]
    · have hk1' : (k : ℤ) = 1 := by omega
      rw [hk1']; norm_num
  exact_mod_cast hI

private theorem mkFPLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp256 : p ≤ 256) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ lay : FPLayout regions k inL outL,
      lay.inBase = DIMENSION_INPUT_BASE ∧
      lay.outBase = regions.output.1 ∧
      lay.sb = DIMENSION_INPUT_BASE + 40 + 8 * ((k * (k - 1) / 2) * FP_L_MU) := by
  intro regions inL outL
  have hk256 : k ≤ 256 := hkp.trans hp256
  have hinB := inputLimbs_bounds hp256
  have houtB := outputLimbs_bounds hp256
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 256 * 256 := Nat.mul_le_mul hk256 hk256
  have htri : k * (k - 1) / 2 ≤ 256 * 255 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk256 (by omega))
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  let muW := (k * (k - 1) / 2) * FP_L_MU
  let muMax := (256 * 255 / 2) * FP_L_MU
  let nonMu := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 3 * k * FP_L_W
  let nonMuMax := 32 + 21 * FP_L_W + 256 * 256 * FP_L_B + 256 * FP_L_BTMP + 3 * 256 * FP_L_W
  let scrMax := nonMuMax + muMax
  have hmu_le : muW ≤ muMax := Nat.mul_le_mul_right _ htri
  have hnon_le : nonMu ≤ nonMuMax := by
    dsimp only [nonMu, nonMuMax]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hk256
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 256 by omega)
    omega
  have hscr_le : muW + nonMu ≤ scrMax := by
    dsimp only [scrMax]
    omega
  have hIO_le : inputBytes p k + outputBytes p k gammaNumerator gammaDenominator ≤
      40 + 8 * scrMax := by
    rw [hin_eq, hout_eq]
    have hin2 : k * k * inL ≤ k * k * 2 := Nat.mul_le_mul_left (k * k) hinB.2
    have hout2 : k * outL ≤ k * 2 := Nat.mul_le_mul_left k houtB.2
    have hsq2 : k * k * 2 ≤ 256 * 256 * 2 := Nat.mul_le_mul_right 2 hk_sq
    dsimp only [scrMax, nonMuMax, muMax]
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU
    omega
  have hfixed_eq : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator =
      33 * 64 + 8 * (5652 + inputBytes p k + outputBytes p k gammaNumerator gammaDenominator) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte]
  have hSfix : spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator =
      8 * ((40 + 8 * scrMax) - (inputBytes p k + outputBytes p k gammaNumerator gammaDenominator)) := by
    rw [hfixed_eq]
    unfold spaceBound
    dsimp only [scrMax, nonMuMax, muMax]
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU
    omega
  have hscr_eq : regions.scratch.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) + 8 * (k * outL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hout_base_eq : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k * inL) := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have hscr2 : regions.scratch.2 =
      (40 + 8 * scrMax) - (inputBytes p k + outputBytes p k gammaNumerator gammaDenominator) := by
    simp only [regions, dimensionRegions]
    rw [hSfix]
    rw [Nat.mul_comm 8]
    exact Nat.mul_div_cancel _ (by decide)
  have hscrEnd : regions.scratch.1 + regions.scratch.2 =
      DIMENSION_INPUT_BASE + 40 + 8 * scrMax := by
    rw [hscr_eq, hscr2]
    omega
  have hvalid : DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator := by
    unfold DimensionLayoutValid
    refine ⟨?_, ?_, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · rw [hfixed_eq]
      unfold spaceBound
      dsimp only [scrMax, nonMuMax, muMax] at hIO_le
      unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU at hIO_le
      omega
    · have hdb : Riscv.dataBase Gen.image = MEMORY_BYTES := by
        unfold Riscv.dataBase
        rw [Gen.image_data_empty]
        simp only [List.length_nil, Nat.sub_zero]
        exact Nat.mul_div_cancel' (by unfold MEMORY_BYTES; norm_num)
      rw [hdb, hscrEnd]
      dsimp only [scrMax, nonMuMax, muMax]
      unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU DIMENSION_INPUT_BASE MEMORY_BYTES
      omega
  have hin_ok : BufOk regions (DIMENSION_INPUT_BASE + 8) (k * k * inL) false := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; decide, ?_, fun t ht => ?_⟩
    · have hb : k * k * inL ≤ 256 * 256 * 2 := Nat.mul_le_mul hk_sq hinB.2
      have hnum : DIMENSION_INPUT_BASE + 8 + 8 * (256 * 256 * 2) ≤ MEMORY_BYTES := by
        unfold MEMORY_BYTES DIMENSION_INPUT_BASE; norm_num
      omega
    · exact permits_input
        (by simp [regions, dimensionRegions, DIMENSION_INPUT_BASE]; omega)
        (by simp [regions, dimensionRegions, hin_eq]; omega) false
  have hout_ok : BufOk regions regions.output.1 (k * outL) true := by
    refine ⟨by rw [hout_base_eq]; unfold DIMENSION_INPUT_BASE; omega, ?_, fun t ht => ?_⟩
    · have hb : k * k * inL ≤ 256 * 256 * 2 := Nat.mul_le_mul hk_sq hinB.2
      have hb2 : k * outL ≤ 256 * 2 := Nat.mul_le_mul hk256 houtB.2
      have hnum : DIMENSION_INPUT_BASE + 8 * (1 + 256 * 256 * 2) + 8 * (256 * 2) ≤ MEMORY_BYTES := by
        unfold MEMORY_BYTES DIMENSION_INPUT_BASE; norm_num
      rw [hout_base_eq]
      omega
    · exact permits_output
        (by simp [regions, dimensionRegions])
        (by simp [regions, dimensionRegions, hout_eq]; omega) true
  have hin1 : regions.input.1 = DIMENSION_INPUT_BASE := rfl
  have hout1eq : regions.output.1 = regions.input.1 + regions.input.2 := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq]
  have hscr1eq : regions.scratch.1 = regions.output.1 + regions.output.2 := by
    simp only [regions, dimensionRegions, riscvDimensionOutputBase, hin_eq, hout_eq]
  have hin_div : regions.input.2 % 8 = 0 := by
    rw [show regions.input.2 = inputBytes p k from rfl, hin_eq]; omega
  have hout_div : regions.output.2 % 8 = 0 := by
    rw [show regions.output.2 = outputBytes p k gammaNumerator gammaDenominator from rfl, hout_eq]; omega
  have hbase_div : DIMENSION_INPUT_BASE % 8 = 0 := by unfold DIMENSION_INPUT_BASE; decide
  have hPerm : ∀ addr w, DIMENSION_INPUT_BASE ≤ addr →
      addr + 8 ≤ regions.scratch.1 + regions.scratch.2 → addr % 8 = 0 →
      regions.permits Gen.image addr 8 w = true := by
    intro addr w hge hle hmod
    unfold MemoryRegions.permits
    by_cases h1 : addr + 8 ≤ regions.output.1
    · have hA : regionContains regions.input addr 8 = true := by
        unfold regionContains; simp only [decide_eq_true_eq]; omega
      simp [hA]
    · by_cases h2 : addr + 8 ≤ regions.scratch.1
      · have hA : regionContains regions.input addr 8 = false := by
          unfold regionContains; rw [decide_eq_false_iff_not]; omega
        have hB : regionContains regions.output addr 8 = true := by
          unfold regionContains; simp only [decide_eq_true_eq]; omega
        simp [hA, hB]
      · have hA : regionContains regions.input addr 8 = false := by
          unfold regionContains; rw [decide_eq_false_iff_not]; omega
        have hB : regionContains regions.output addr 8 = false := by
          unfold regionContains; rw [decide_eq_false_iff_not]; omega
        have hC : regionContains regions.scratch addr 8 = true := by
          unfold regionContains; simp only [decide_eq_true_eq]; omega
        simp [hA, hB, hC]
  have hscrBound := hscrEnd
  have hMemBase : regions.scratch.1 + regions.scratch.2 ≤ MEMORY_BYTES := by
    rw [hscrEnd]
    dsimp only [scrMax, nonMuMax, muMax]
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU DIMENSION_INPUT_BASE MEMORY_BYTES
    omega
  have hsb_ok : BufOk regions (DIMENSION_INPUT_BASE + 40 + 8 * muW) nonMu true := by
    have hb := hscr_le
    refine ⟨by unfold DIMENSION_INPUT_BASE; omega, ?_, fun t ht => ?_⟩
    · have h1 : 8 * (muW + nonMu) ≤ 8 * scrMax := Nat.mul_le_mul_left 8 hb
      have h2 : (DIMENSION_INPUT_BASE + 40 + 8 * muW) + 8 * nonMu ≤
          DIMENSION_INPUT_BASE + 40 + 8 * scrMax := by omega
      omega
    · have h1 : 8 * (muW + nonMu) ≤ 8 * scrMax := Nat.mul_le_mul_left 8 hb
      have h2 : (DIMENSION_INPUT_BASE + 40 + 8 * muW) + 8 * t + 8 ≤
          DIMENSION_INPUT_BASE + 40 + 8 * scrMax := by
        have ht' := ht
        dsimp only [nonMu] at ht'
        omega
      have h3 : (DIMENSION_INPUT_BASE + 40 + 8 * muW) + 8 * t + 8 ≤
          regions.scratch.1 + regions.scratch.2 := by rw [hscrBound]; omega
      have hmod : ((DIMENSION_INPUT_BASE + 40 + 8 * muW) + 8 * t) % 8 = 0 := by
        unfold DIMENSION_INPUT_BASE; omega
      exact hPerm _ true (by unfold DIMENSION_INPUT_BASE; omega) h3 hmod
  have hmuStore_ok : BufOk regions DIMENSION_INPUT_BASE muW true := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; decide, ?_, fun t ht => ?_⟩
    · have h1 : 8 * (muW + nonMu) ≤ 8 * scrMax := Nat.mul_le_mul_left 8 hscr_le
      have h2 : DIMENSION_INPUT_BASE + 8 * muW ≤ DIMENSION_INPUT_BASE + 40 + 8 * scrMax := by omega
      omega
    · have h1 : 8 * (muW + nonMu) ≤ 8 * scrMax := Nat.mul_le_mul_left 8 hscr_le
      have h2 : DIMENSION_INPUT_BASE + 8 * t + 8 ≤ regions.scratch.1 + regions.scratch.2 := by
        rw [hscrBound]
        have ht' := ht
        dsimp only [muW] at ht' ⊢
        omega
      have hmod : (DIMENSION_INPUT_BASE + 8 * t) % 8 = 0 := by
        unfold DIMENSION_INPUT_BASE; omega
      exact hPerm _ true (by unfold DIMENSION_INPUT_BASE; omega) h2 hmod
  have hsb_lt : (DIMENSION_INPUT_BASE + 40 + 8 * muW) +
      8 * (nonMu + (k * (k - 1) / 2) * FP_L_MU) < 2 ^ 64 := by
    have h1 : muW + nonMu ≤ scrMax := hscr_le
    have h2 : 8 * (muW + nonMu) ≤ 8 * scrMax := Nat.mul_le_mul_left 8 h1
    have h3 : DIMENSION_INPUT_BASE + 40 + 16 * scrMax < 2 ^ 64 := by
      dsimp only [scrMax, nonMuMax, muMax]
      unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU DIMENSION_INPUT_BASE
      omega
    omega
  refine ⟨hvalid, ⟨{
    inBase := DIMENSION_INPUT_BASE
    outBase := regions.output.1
    sb := DIMENSION_INPUT_BASE + 40 + 8 * muW
    hk1 := hk1
    hkN := hk256
    hinL1 := hinB.1
    hinLB := by unfold FP_L_B; omega
    houtL1 := houtB.1
    houtL_lt := by omega
    hin_ok := hin_ok
    hout_ok := hout_ok
    hsb_ok := hsb_ok
    hsb_lt := hsb_lt
    hmuStore_ok := hmuStore_ok
    hsb_formula := rfl
    hin_sb := by
      have hLb := hinB.2
      have hkpred : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos (by omega : 0 < k)).symm
      have hsq : k * k = k * (k - 1) + k := by
        have h1 : k * (k - 1) + k = k * ((k - 1) + 1) := by ring
        rw [h1, ← hkpred]
      have ht2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        have heven : Even (k * (k - 1)) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m - 1), by ring⟩
          · exact ⟨(2 * m + 1) * m, by simp; ring⟩
        exact Nat.mul_div_cancel' heven.two_dvd
      have hMU10 : ((k * (k - 1) / 2) * FP_L_MU) = 5 * (k * (k - 1)) := by
        have h10 : FP_L_MU = 10 := by decide
        rw [h10]
        calc (k * (k - 1) / 2) * 10
            = (k * (k - 1) / 2) * 2 * 5 := by ring
          _ = (k * (k - 1)) * 5 := by rw [Nat.mul_comm (k * (k - 1) / 2) 2, ht2]
          _ = 5 * (k * (k - 1)) := by ring
      have hin2 : k * k * inL ≤ k * k * 2 := Nat.mul_le_mul_left (k * k) hLb
      have hin3 : 8 * (k * k * inL) ≤ 16 * (k * (k - 1)) + 16 * k := by
        have h1 : 8 * (k * k * inL) ≤ 8 * (k * k * 2) := Nat.mul_le_mul_left 8 hin2
        have h2 : 8 * (k * k * 2) = 16 * (k * (k - 1)) + 16 * k := by rw [hsq]; ring
        omega
      have hq := nat_quad1 hk1
      rw [show 3 * k * k = 3 * (k * k) by ring, hsq] at hq
      have hlin : 16 * k ≤ 24 * (k * (k - 1)) + 32 := by omega
      dsimp only [muW]
      rw [hMU10]
      omega
    hout_sb := by
      have hLb := hinB.2
      have houtLb := houtB.2
      have hkpred : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos (by omega : 0 < k)).symm
      have hsq : k * k = k * (k - 1) + k := by
        have h1 : k * (k - 1) + k = k * ((k - 1) + 1) := by ring
        rw [h1, ← hkpred]
      have ht2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        have heven : Even (k * (k - 1)) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m - 1), by ring⟩
          · exact ⟨(2 * m + 1) * m, by simp; ring⟩
        exact Nat.mul_div_cancel' heven.two_dvd
      have hMU10 : ((k * (k - 1) / 2) * FP_L_MU) = 5 * (k * (k - 1)) := by
        have h10 : FP_L_MU = 10 := by decide
        rw [h10]
        calc (k * (k - 1) / 2) * 10
            = (k * (k - 1) / 2) * 2 * 5 := by ring
          _ = (k * (k - 1)) * 5 := by rw [Nat.mul_comm (k * (k - 1) / 2) 2, ht2]
          _ = 5 * (k * (k - 1)) := by ring
      have hin2 : k * k * inL ≤ k * k * 2 := Nat.mul_le_mul_left (k * k) hLb
      have hout2 : k * outL ≤ k * 2 := Nat.mul_le_mul_left k houtLb
      have hin3 : 8 * (k * k * inL) ≤ 16 * (k * (k - 1)) + 16 * k := by
        have h1 : 8 * (k * k * inL) ≤ 8 * (k * k * 2) := Nat.mul_le_mul_left 8 hin2
        have h2 : 8 * (k * k * 2) = 16 * (k * (k - 1)) + 16 * k := by rw [hsq]; ring
        omega
      have hout3 : 8 * (k * outL) ≤ 16 * k := by
        have h1 : 8 * (k * outL) ≤ 8 * (k * 2) := Nat.mul_le_mul_left 8 hout2
        omega
      have hq := nat_quad3 hk1
      rw [show 3 * k * k = 3 * (k * k) by ring, hsq] at hq
      have hlin : 32 * k ≤ 24 * (k * (k - 1)) + 32 := by omega
      dsimp only [muW]
      rw [hMU10, hout_base_eq]
      omega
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
    (hk256 : k ≤ 256)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 168) (_hk2 : 2 ≤ k) :
    (9985355 : ℚ) ^ maxSwaps1_256 * (lllPhi (gramMat B0) : ℚ) < (10000000 : ℚ) ^ maxSwaps1_256 * 1 := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 168) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 168 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ 5483520 := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 168) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    have hexp : 168 * (k * (k - 1) / 2) ≤ 5483520 := by
      have htri : k * (k - 1) / 2 ≤ 256 * 255 / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hk256 (by omega))
      omega
    exact h1.trans (q_pow2_le hexp)
  have hbase : (9985355 : ℚ) ^ 473 * (2 : ℚ) < (10000000 : ℚ) ^ 473 := by
    have hcast : ((2 * 9985355 ^ 473 : Nat) : ℚ) < ((10000000 ^ 473 : Nat) : ℚ) := by
      exact_mod_cast pow_half_stage1
    push_cast at hcast
    linarith
  have hpow : ((9985355 : ℚ) ^ 473 * (2 : ℚ)) ^ 5483520 < ((10000000 : ℚ) ^ 473) ^ 5483520 :=
    pow_lt_pow_left₀ hbase (by positivity) (by decide)
  have hL : (9985355 : ℚ) ^ maxSwaps1_256 * (2 : ℚ) ^ 5483520 =
      ((9985355 : ℚ) ^ 473 * (2 : ℚ)) ^ 5483520 := by
    unfold maxSwaps1_256; rw [mul_pow, ← pow_mul]
  have hR : (10000000 : ℚ) ^ maxSwaps1_256 = ((10000000 : ℚ) ^ 473) ^ 5483520 := by
    unfold maxSwaps1_256; rw [← pow_mul]
  rw [mul_one]
  calc (9985355 : ℚ) ^ maxSwaps1_256 * (lllPhi (gramMat B0) : ℚ)
      ≤ (9985355 : ℚ) ^ maxSwaps1_256 * (2 : ℚ) ^ 5483520 :=
        mul_le_mul_of_nonneg_left hphi_le (pow_nonneg (by norm_num) _)
    _ < (10000000 : ℚ) ^ maxSwaps1_256 := by rw [hL, hR]; exact hpow

private theorem stage2_phi_bound {k : Nat} (B1 : Fin k → Fin k → Int)
    (hk256 : k ≤ 256) (_hk2 : 2 ≤ k)
    (hdet1 : (Matrix.of B1).det ≠ 0)
    (hratio : ∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ (1000000 / 747989 : ℚ) * gsSqQ B1 (a + 1) (by omega)) :
    ∃ phiMinQ : ℚ,
      (∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B1 → (Matrix.of Bf).det ≠ 0 →
        phiMinQ ≤ (lllPhi (gramMat Bf) : ℚ)) ∧
      (9995125 : ℚ) ^ maxSwaps2_256 * (lllPhi (gramMat B1) : ℚ) < (10000000 : ℚ) ^ maxSwaps2_256 * phiMinQ := by
  let phiMinQ : ℚ := (lllPhi (gramMat B1) : ℚ) / (2 : ℚ) ^ 1176729
  have h2pow_pos : (0 : ℚ) < (2 : ℚ) ^ 1176729 := pow_pos (by norm_num) _
  refine ⟨phiMinQ, ?_, ?_⟩
  · intro Bf hlat hdetf
    have h6 := ProgressiveLLL.lllPhi_ratio_le_of_ratio B1 Bf (by norm_num : (1 : ℚ) ≤ 1000000 / 747989)
      hdet1 hdetf hlat hratio
    have hexp_le : k * (k * k - 1) ≤ 6 * (221 * 12653) := by
      have hk1 : k * k ≤ 256 * 256 := Nat.mul_le_mul hk256 hk256
      have hk2 : k * (k * k - 1) ≤ 256 * (256 * 256 - 1) := Nat.mul_le_mul hk256 (by omega)
      omega
    have hbaseEq : ((2 : ℚ) ^ 93) ^ 12653 = (2 : ℚ) ^ 1176729 := by
      rw [← pow_mul, show 93 * 12653 = 1176729 by norm_num]
    have halpha_bnd : (1000000 / 747989 : ℚ) ^ (k * (k * k - 1)) ≤ ((2 : ℚ) ^ 1176729) ^ 6 := by
      calc (1000000 / 747989 : ℚ) ^ (k * (k * k - 1))
          ≤ (1000000 / 747989 : ℚ) ^ (6 * (221 * 12653)) := pow_le_pow_right₀ (by norm_num) hexp_le
        _ = (((1000000 / 747989 : ℚ) ^ 221) ^ 12653) ^ 6 := by
            rw [← pow_mul, ← pow_mul, show 221 * 12653 * 6 = 6 * (221 * 12653) by decide]
        _ ≤ (((2 : ℚ) ^ 93) ^ 12653) ^ 6 :=
            pow_le_pow_left₀ (pow_nonneg (pow_nonneg (by norm_num) _) _)
              (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) pow_alpha_221 12653) 6
        _ = ((2 : ℚ) ^ 1176729) ^ 6 := by rw [hbaseEq]
    have hle6 : (lllPhi (gramMat B1) : ℚ) ^ 6 ≤ ((2 : ℚ) ^ 1176729 * (lllPhi (gramMat Bf) : ℚ)) ^ 6 := by
      rw [mul_pow]
      exact h6.trans (mul_le_mul_of_nonneg_right halpha_bnd (pow_nonneg (by exact_mod_cast (lllPhi_pos Bf hdetf).le) _))
    have hle : (lllPhi (gramMat B1) : ℚ) ≤ (2 : ℚ) ^ 1176729 * (lllPhi (gramMat Bf) : ℚ) :=
      le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0)
        (mul_nonneg h2pow_pos.le (by exact_mod_cast (lllPhi_pos Bf hdetf).le)) hle6
    dsimp only [phiMinQ]
    rw [div_le_iff₀ h2pow_pos, mul_comm]
    exact hle
  · have hpos : (0 : ℚ) < (lllPhi (gramMat B1) : ℚ) := by exact_mod_cast lllPhi_pos B1 hdet1
    have hbase : (9995125 : ℚ) ^ 1422 * (2 : ℚ) < (10000000 : ℚ) ^ 1422 := by
      have hcast : ((2 * 9995125 ^ 1422 : Nat) : ℚ) < ((10000000 ^ 1422 : Nat) : ℚ) := by
        exact_mod_cast pow_half_stage2'
      push_cast at hcast; linarith
    have hpow : ((9995125 : ℚ) ^ 1422 * (2 : ℚ)) ^ 1176729 < ((10000000 : ℚ) ^ 1422) ^ 1176729 :=
      pow_lt_pow_left₀ hbase (by positivity) (by decide)
    have hL : (9995125 : ℚ) ^ maxSwaps2_256 * (2 : ℚ) ^ 1176729 =
        ((9995125 : ℚ) ^ 1422 * (2 : ℚ)) ^ 1176729 := by
      unfold maxSwaps2_256; rw [mul_pow, ← pow_mul]
    have hR : (10000000 : ℚ) ^ maxSwaps2_256 = ((10000000 : ℚ) ^ 1422) ^ 1176729 := by
      unfold maxSwaps2_256; rw [← pow_mul]
    have hcore : (9995125 : ℚ) ^ maxSwaps2_256 * (2 : ℚ) ^ 1176729 < (10000000 : ℚ) ^ maxSwaps2_256 := by
      rw [hL, hR]; exact hpow
    dsimp only [phiMinQ]
    rw [mul_div_assoc', lt_div_iff₀ h2pow_pos]
    calc (9995125 : ℚ) ^ maxSwaps2_256 * (lllPhi (gramMat B1) : ℚ) * (2 : ℚ) ^ 1176729
        = ((9995125 : ℚ) ^ maxSwaps2_256 * (2 : ℚ) ^ 1176729) * (lllPhi (gramMat B1) : ℚ) := by ring
      _ < (10000000 : ℚ) ^ maxSwaps2_256 * (lllPhi (gramMat B1) : ℚ) :=
          mul_lt_mul_of_pos_right hcore hpos

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hk256 : k ≤ 256)
    (basis : Basis k) (hdet : basis.det ≠ 0) (Bf : Fin k → Fin k → Int)
    (hlat : SameRowLat Bf (fun r c => basis c r)) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams256.alpha * gsSqQ Bf (a + 1) (by omega)) :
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
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 fpParams256.halpha_ge hlov
  rw [hgs0] at hlll
  simp only [Rat.cast_intCast] at hlll
  rw [hdet_sq] at hlll
  have hsq2 : ((squaredNorm v : ℝ) ^ k) ^ 2 ≤
      (((fpParams256.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hsq_nn k) hlll 2
  have h2even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have halpha_k : ((fpParams256.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤
      ((gammaNumerator : ℝ) ^ 4) ^ k := by
    rw [← pow_mul, mul_comm (k * (k - 1) / 2) 2, h2even, mul_comm k (k - 1), pow_mul]
    have h1 : (fpParams256.alpha : ℝ) ^ (k - 1) ≤ (fpParams256.alpha : ℝ) ^ 255 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams256.halpha_ge) (by omega)
    have h2 : (fpParams256.alpha : ℝ) ^ 255 ≤ (gammaNumerator : ℝ) ^ 4 := by
      have hq := pow_alpha_255
      have hR := Rat.cast_le (K := ℝ).mpr hq
      simpa [fpParams256] using hR
    have halpha_nn : (0 : ℝ) ≤ (fpParams256.alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (fpParams256.alpha : ℝ) := by exact_mod_cast fpParams256.halpha_ge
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
        ≤ (((fpParams256.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 := hsq2
      _ = ((fpParams256.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((|basis.det| : ℝ) ^ 2) ^ 2 := by rw [mul_pow]
      _ ≤ ((gammaNumerator : ℝ) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right halpha_k (by positivity)
  have h4k_ne : 4 * k ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) h4k_ne).mp hpow4k

private theorem cyMain_le_cycleBound {p k : Nat} (_hk1 : 1 ≤ k) (hkp : k ≤ p) (hp256 : p ≤ 256) :
    cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * maxSwaps1_256 + k) (2 * maxSwaps2_256 + k) + 1 ≤ cycleBound := by
  have hk256 : k ≤ 256 := hkp.trans hp256
  have hin2 : inputLimbs p ≤ 2 := (inputLimbs_bounds hp256).2
  have hout2 : outputLimbs p gammaNumerator gammaDenominator ≤ 2 := (outputLimbs_bounds hp256).2
  have hgram : cyFPGram k ≤ cyFPGram 256 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk256) _) _
  have hchol : cyFPChol k ≤ cyFPChol 256 := by
    have hbase : cyFPCholBase k ≤ cyFPCholBase 256 := by unfold cyFPCholBase; omega
    have htri : k * (k - 1) / 2 ≤ 256 * (256 - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hk256 (Nat.sub_le_sub_right hk256 1))
    have h1 : k * (cyFPCholBase k + 64) ≤ 256 * (cyFPCholBase 256 + 64) :=
      Nat.mul_le_mul hk256 (by omega)
    have h2 : (k * (k - 1) / 2) * cyFPCholInner ≤ (256 * (256 - 1) / 2) * cyFPCholInner :=
      Nat.mul_le_mul_right _ htri
    unfold cyFPChol; omega
  have hsr : cyFPSR k ≤ cyFPSR 256 := by
    have hstep : cyFPSRStep k ≤ cyFPSRStep 256 := by
      have hmul : k * (50 + (7 + 9 * FP_L_BTMP) +
          (120 + 64 * FP_L_BTMP + FP_L_BTMP * (13 + 21 * FP_L_BTMP)) + (4 + 15 * FP_L_BTMP)) ≤
          256 * (50 + (7 + 9 * FP_L_BTMP) +
          (120 + 64 * FP_L_BTMP + FP_L_BTMP * (13 + 21 * FP_L_BTMP)) + (4 + 15 * FP_L_BTMP)) :=
        Nat.mul_le_mul hk256 le_rfl
      unfold cyFPSRStep cyFPUpdb
      omega
    have htri : k * (k - 1) / 2 ≤ 256 * (256 - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hk256 (Nat.sub_le_sub_right hk256 1))
    have hA : k * (cyFPSRStep k + 10) ≤ 256 * (cyFPSRStep 256 + 10) :=
      Nat.mul_le_mul hk256 (by omega)
    have hB : (k * (k - 1) / 2) * cyFPSRPer ≤ (256 * (256 - 1) / 2) * cyFPSRPer :=
      Nat.mul_le_mul_right _ htri
    have hC : 16 * k ≤ 16 * 256 := Nat.mul_le_mul_left 16 hk256
    unfold cyFPSR
    rw [cyFPSRLoop_eq, cyFPSRLoop_eq]
    omega
  have hiter : cyIter k ≤ cyIter 256 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 256 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk256) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 256 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk256) _
    have h3 : cyLov k ≤ cyLov 256 := by unfold cyLov; omega
    have h4 : cySwap k ≤ cySwap 256 := by
      unfold cySwap
      have := Nat.mul_le_mul_right FP_L_B hk256; omega
    have h5 : cyPass k ≤ cyPass 256 := by
      unfold cyPass
      have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hk256; omega
    unfold cyIter; omega
  have hmain_mono : cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * maxSwaps1_256 + k) (2 * maxSwaps2_256 + k) ≤
      cyMain 256 2 2 (2 * maxSwaps1_256 + 256) (2 * maxSwaps2_256 + 256) := by
    unfold cyMain cyFPLLL
    have h1 : max (inputLimbs p) FP_L_B ≤ max 2 FP_L_B := max_le_max_right _ hin2
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 2 := max_le_max_left _ hout2
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 256 * (30 + (7 + 9 * max 2 FP_L_B)) :=
      Nat.mul_le_mul hk256 (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        256 * (15 + 256 * (30 + (7 + 9 * max 2 FP_L_B))) := Nat.mul_le_mul hk256 (by omega)
    have h5a : (2 * maxSwaps1_256 + k) * cyIter k ≤ (2 * maxSwaps1_256 + 256) * cyIter 256 :=
      Nat.mul_le_mul (by omega) hiter
    have h5b : (2 * maxSwaps2_256 + k) * cyIter k ≤ (2 * maxSwaps2_256 + 256) * cyIter 256 :=
      Nat.mul_le_mul (by omega) hiter
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        256 * (20 + (7 + 9 * max FP_L_B 2)) := Nat.mul_le_mul hk256 (by omega)
    omega
  have h256_le : cyMain 256 2 2 (2 * maxSwaps1_256 + 256) (2 * maxSwaps2_256 + 256) + 1 ≤ cycleBound := by
    unfold cyMain cyFPLLL cyIter cyLov cySwap cyPass cyFPLdtmp cyFPSttmp
      cyFPChol cyFPCholBase cyFPCholInner cyFPGram cyFPGramStep
      FP_P_WORDS FP_L_B FP_L_BTMP FP_L_W maxSwaps1_256 maxSwaps2_256 cycleBound
    simp only [cyFPSR, cyFPSRLoop_eq, cyFPSRPer, cyFPSRStep, cyFPUpdb]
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
  have hk256 : k ≤ 256 := hkp.trans hpn
  obtain ⟨hvalid, lay, hinBase_eq, houtBase_eq, hsb_formula⟩ := mkFPLayout hk hkp hpn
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
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams256_stage1.M_sq_0 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits := entryBits_le_80 hpn
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 80) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 80 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 80 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hmag.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 8 := by
      have : k ≤ 2 ^ 8 := hk256
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 80) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 8 * (2 : ℚ) ^ 160 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 168 := by rw [← pow_add]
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
    have hin_pos : 0 < inputLimbs p := (inputLimbs_bounds hpn).1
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
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams256.alpha * gsSqQ Bf (a + 1) (by omega)) →
      ∀ c : Fin k, -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ Bf ⟨0, by omega⟩ c ∧
        Bf ⟨0, by omega⟩ c < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
    intro Bf hlat hdetf hlov c
    have hhb := hermite_bound_from_lll hk hk256 basis hdet Bf hlat hdetf hlov
    have hfits := hermite_output_fits hk hkp (by omega : p ≤ 1024) (by unfold gammaDenominator; decide)
      ⟨hdet, hfit⟩ hhb c
    have habs : |Bf ⟨0, by omega⟩ c| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hfits
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨sf, Bf, rMain, hfetch, hx5, hx10, hlatf, hdetf, hlovf, hout_f⟩ :=
    run_fplll_main lay fpParams256_stage1 fpParams256 B0 (s0 := s0)
      (maxSwaps1 := maxSwaps1_256) (maxSwaps2 := maxSwaps2_256)
      rfl rfl rfl rfl rfl rfl
      hdet0 hrows0
      (stage1_phi0_bound B0 hk256 hdet0 hrows0)
      (fun B1 hk2 hdet1 hratio => stage2_phi_bound B1 hk256 hk2 hdet1 hratio)
      hout_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
  have hcy := cyMain_le_cycleBound hk hkp hpn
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
  refine ⟨?_, ?_, hermite_bound_from_lll hk hk256 basis hdet Bf hlatf hdetf hlovf⟩
  · intro hv0
    have hrow0 : Matrix.of Bf ⟨0, by omega⟩ = 0 := hv0
    exact hdetf (Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun j => congrFun hrow0 j))
  · obtain ⟨c, hc⟩ := hlatf.2 ⟨0, by omega⟩
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
