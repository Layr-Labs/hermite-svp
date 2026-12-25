import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.ProgLLLMath

/-!
# Certified RV64IM 2-Stage Progressive Fixed-Point Cholesky LLL Solver (`dim-64`, `n ≤ 64`)

Implements and formally certifies compact word-aligned (`P = 192 = 3 × 64` bits, `L_MU = 4`, `L_W = 5`,
unified `divskip256` / `divskip192` division trampoline, triangular Cholesky/SR bounds)
2-stage Progressive Fixed-Point Cholesky LLL:
- Stage 1: `delta_1 = 909/1000` (`alpha_1 = 38/25`, `d_swap = 90901/100000`)
- Stage 2: `delta_2 = 961/1000` (`alpha_2 = 14085/10000`, `d_swap = 96101/100000`, `gamma = 2203/10 = 220.3`)
across all `1 ≤ k ≤ p ≤ 64` and all eligible inputs `RiscvDimensionInput p basis`.
-/

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 22572786212665

def spaceBound : Nat := 1197216

def gammaNumerator : Nat := 2203

def gammaDenominator : Nat := 10

-- =====================================================================
-- 1. Track-level numeric certificates (`fpParams64_s1`, `fpParams64_s2`)
-- =====================================================================

private theorem pow_15_4_64 : (15 / 4 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 124 := by
  have h1 : (15 / 4 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 31 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  calc (15 / 4 : ℚ) ^ 64 = ((15 / 4 : ℚ) ^ 16) ^ 4 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) ^ 31) ^ 4 := h2
    _ = (2 : ℚ) ^ 124 := by rw [← pow_mul]

private theorem pow_93_20_62 : (93 / 20 : ℚ) ^ 62 ≤ (1197 / 1000 : ℚ) ^ 4 * (93 / 20 : ℚ) ^ 2 * (2 : ℚ) ^ 132 := by
  have h1 : (93 / 20 : ℚ) ^ 15 ≤ (1197 / 1000 : ℚ) * (2 : ℚ) ^ 33 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  calc (93 / 20 : ℚ) ^ 62 = ((93 / 20 : ℚ) ^ 15) ^ 4 * (93 / 20 : ℚ) ^ 2 := by rw [← pow_mul, ← pow_add]
    _ ≤ ((1197 / 1000 : ℚ) * (2 : ℚ) ^ 33) ^ 4 * (93 / 20 : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (1197 / 1000 : ℚ) ^ 4 * (93 / 20 : ℚ) ^ 2 * (2 : ℚ) ^ 132 := by rw [mul_pow, ← pow_mul]; ring

private theorem pow_31_25_62 : (31 / 25 : ℚ) ^ 62 ≤ (2 : ℚ) ^ 20 := by
  have h1 : (31 / 25 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 5 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  have h64 : (31 / 25 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 20 := by
    calc (31 / 25 : ℚ) ^ 64 = ((31 / 25 : ℚ) ^ 16) ^ 4 := by rw [← pow_mul]
      _ ≤ ((2 : ℚ) ^ 5) ^ 4 := h2
      _ = (2 : ℚ) ^ 20 := by rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num) (by decide : 62 ≤ 64)).trans h64

private theorem pow_248_125_62 : (248 / 125 : ℚ) ^ 62 ≤ (2 : ℚ) ^ 62 :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) 62

private theorem pow_half_90901_8 : 2 * 90901 ^ 8 < 100000 ^ 8 := by norm_num

private theorem pow_70_90901_509 : (2 : ℚ) ^ 70 * (90901 : ℚ) ^ 509 < (100000 : ℚ) ^ 509 := by
  have h1 : (90901 / 100000 : ℚ) ^ 17 ≤ 19755 / 100000 := by norm_num
  have h2 : (19755 / 100000 : ℚ) ^ 10 ≤ 906 / 10000000000 := by norm_num
  have h3 : (90901 / 100000 : ℚ) ^ 16 ≤ 21732 / 100000 := by norm_num
  have h10 : ((90901 / 100000 : ℚ) ^ 17) ^ 10 ≤ 906 / 10000000000 :=
    (pow_le_pow_left₀ (by positivity) h1 10).trans h2
  have h20 := pow_le_pow_left₀ (by positivity) h10 2
  have h9 := pow_le_pow_left₀ (by positivity) h1 9
  have h29 : ((90901 / 100000 : ℚ) ^ 17) ^ 29 ≤ (906 / 10000000000 : ℚ) ^ 2 * (19755 / 100000 : ℚ) ^ 9 := by
    calc ((90901 / 100000 : ℚ) ^ 17) ^ 29
        = (((90901 / 100000 : ℚ) ^ 17) ^ 10) ^ 2 * ((90901 / 100000 : ℚ) ^ 17) ^ 9 := by
          rw [← pow_mul ((90901 / 100000 : ℚ) ^ 17) 10 2, ← pow_add]
      _ ≤ (906 / 10000000000 : ℚ) ^ 2 * (19755 / 100000 : ℚ) ^ 9 :=
          mul_le_mul h20 h9 (by positivity) (by positivity)
  have h509 : (90901 / 100000 : ℚ) ^ 509 ≤
      (906 / 10000000000 : ℚ) ^ 2 * (19755 / 100000 : ℚ) ^ 9 * (21732 / 100000 : ℚ) := by
    calc (90901 / 100000 : ℚ) ^ 509
        = ((90901 / 100000 : ℚ) ^ 17) ^ 29 * (90901 / 100000 : ℚ) ^ 16 := by rw [← pow_mul, ← pow_add]
      _ ≤ ((906 / 10000000000 : ℚ) ^ 2 * (19755 / 100000 : ℚ) ^ 9) * (21732 / 100000 : ℚ) :=
          mul_le_mul h29 h3 (by positivity) (by positivity)
  have hnum : (2 : ℚ) ^ 70 * ((906 / 10000000000 : ℚ) ^ 2 * (19755 / 100000 : ℚ) ^ 9 * (21732 / 100000 : ℚ)) < 1 := by
    norm_num
  have h4 : (2 : ℚ) ^ 70 * (90901 / 100000 : ℚ) ^ 509 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left h509 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 70)) hnum
  rw [div_pow] at h4
  have hden : (0 : ℚ) < (100000 : ℚ) ^ 509 := by positivity
  rwa [mul_div_assoc', div_lt_one hden] at h4

private theorem pow_half_96101_18 : 2 * 96101 ^ 18 < 100000 ^ 18 := by norm_num

private theorem pow_stage2_A : (38 / 25 : ℚ) ^ 32 * (96101 / 100000 : ℚ) ^ 337 < 1 := by
  have ha1 : (38 / 25 : ℚ) ^ 16 ≤ 8119 / 10 := by norm_num
  have ha32 : (38 / 25 : ℚ) ^ 32 ≤ (8119 / 10 : ℚ) ^ 2 := by
    calc (38 / 25 : ℚ) ^ 32 = ((38 / 25 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ (8119 / 10 : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) ha1 2
  have hb1 : (96101 / 100000 : ℚ) ^ 16 ≤ 52924 / 100000 := by norm_num
  have hb7 : (52924 / 100000 : ℚ) ^ 7 ≤ 1163 / 100000 := by norm_num
  have hb112 : ((96101 / 100000 : ℚ) ^ 16) ^ 7 ≤ 1163 / 100000 :=
    (pow_le_pow_left₀ (by positivity) hb1 7).trans hb7
  have hb336 : ((96101 / 100000 : ℚ) ^ 16) ^ 21 ≤ (1163 / 100000 : ℚ) ^ 3 := by
    calc ((96101 / 100000 : ℚ) ^ 16) ^ 21 = (((96101 / 100000 : ℚ) ^ 16) ^ 7) ^ 3 := by
          rw [← pow_mul ((96101 / 100000 : ℚ) ^ 16) 7 3]
      _ ≤ (1163 / 100000 : ℚ) ^ 3 := pow_le_pow_left₀ (by positivity) hb112 3
  have hb337 : (96101 / 100000 : ℚ) ^ 337 ≤ (1163 / 100000 : ℚ) ^ 3 * (96101 / 100000 : ℚ) := by
    calc (96101 / 100000 : ℚ) ^ 337
        = ((96101 / 100000 : ℚ) ^ 16) ^ 21 * (96101 / 100000 : ℚ) := by rw [← pow_mul, ← pow_succ]
      _ ≤ (1163 / 100000 : ℚ) ^ 3 * (96101 / 100000 : ℚ) :=
          mul_le_mul_of_nonneg_right hb336 (by norm_num)
  have hnum : (8119 / 10 : ℚ) ^ 2 * ((1163 / 100000 : ℚ) ^ 3 * (96101 / 100000 : ℚ)) < 1 := by norm_num
  exact lt_of_le_of_lt (mul_le_mul ha32 hb337 (by positivity) (by positivity)) hnum

private theorem pow_alpha_63 :
    (14085 / 10000 : ℚ) ^ 63 ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := by
  have h1 : (14085 / 10000 : ℚ) ^ 16 ≤ 239944 / 1000 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  have h3 : (239944 / 1000 : ℚ) ^ 4 ≤
      ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 * (14085 / 10000 : ℚ) := by
    unfold gammaNumerator gammaDenominator; norm_num
  have h64 : (14085 / 10000 : ℚ) ^ 64 ≤
      ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 * (14085 / 10000 : ℚ) := by
    calc (14085 / 10000 : ℚ) ^ 64 = ((14085 / 10000 : ℚ) ^ 16) ^ 4 := by rw [← pow_mul]
      _ ≤ (239944 / 1000 : ℚ) ^ 4 := h2
      _ ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 * (14085 / 10000 : ℚ) := h3
  rw [show (64 : Nat) = 63 + 1 by decide, pow_succ] at h64
  exact le_of_mul_le_mul_right h64 (by norm_num)

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem hP_big_64 : (15 / 4 : ℚ) ^ 64 * 20000000 ≤ (2 : ℚ) ^ 192 := by
  calc (15 / 4 : ℚ) ^ 64 * 20000000
      ≤ (2 : ℚ) ^ 124 * (2 : ℚ) ^ 25 := mul_le_mul pow_15_4_64 (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 149 := by rw [← pow_add]
    _ ≤ (2 : ℚ) ^ 192 := q_pow2_le (by decide)

private theorem cast_S1_64 : ((33 * 2 ^ 32 : Nat) : ℚ) = 33 * (2 : ℚ) ^ 32 := by norm_num

private theorem h33_le_64 : 33 * (2 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 38 := by
  calc 33 * (2 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 32 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 : ℚ) ^ 38 := by rw [← pow_add]

private theorem h33_sq_le_64 : (33 * (2 : ℚ) ^ 32) ^ 2 ≤ (2 : ℚ) ^ 76 := by
  calc (33 * (2 : ℚ) ^ 32) ^ 2 ≤ ((2 : ℚ) ^ 38) ^ 2 := pow_le_pow_left₀ (by positivity) h33_le_64 2
    _ = (2 : ℚ) ^ 76 := by rw [← pow_mul]

private theorem hSR_MU_fit_64 :
    2 * (248 / 125 : ℚ) ^ (FP_N - 2) * ((33 * 2 ^ 32 : Nat) : ℚ) * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
  dsimp only [FP_N, FP_P, FP_L_W]
  rw [show (64 - 2 : Nat) = 62 by decide, show 64 * 5 - 1 = 319 by decide, cast_S1_64]
  calc 2 * (248 / 125 : ℚ) ^ 62 * (33 * (2 : ℚ) ^ 32) * (2 : ℚ) ^ 192
      ≤ 2 * (2 : ℚ) ^ 62 * (2 : ℚ) ^ 38 * (2 : ℚ) ^ 192 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left pow_248_125_62 (by norm_num)) h33_le_64 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 293 := by rw [← pow_succ', ← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)

private theorem hSR_prod_fit_64 :
    4 * (248 / 125 : ℚ) ^ (FP_N - 2) * ((33 * 2 ^ 32 : Nat) : ℚ) * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
  dsimp only [FP_N, FP_P, FP_L_W]
  rw [show (64 - 2 : Nat) = 62 by decide, show 64 * 5 - 1 = 319 by decide, cast_S1_64]
  calc 4 * (248 / 125 : ℚ) ^ 62 * (33 * (2 : ℚ) ^ 32) * (2 : ℚ) ^ 192
      ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 62 * (2 : ℚ) ^ 38 * (2 : ℚ) ^ 192 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (by norm_num) pow_248_125_62 (by positivity) (by positivity)) h33_le_64 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 294 := by rw [← pow_add, ← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)

private theorem hLov_fit_64 :
    (4 * (FP_N : ℚ) + 2) * ((33 * 2 ^ 32 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ FP_P * (FP_DELTA_DEN : ℚ) < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
  dsimp only [FP_N, FP_P, FP_L_W, FP_DELTA_DEN]
  rw [show 64 * 5 - 1 = 319 by decide, cast_S1_64, show ((64 : Nat) : ℚ) = 64 by norm_num,
      show ((1000 : Nat) : ℚ) = 1000 by norm_num]
  calc (4 * (64 : ℚ) + 2) * (33 * (2 : ℚ) ^ 32) ^ 2 * (2 : ℚ) ^ 192 * (1000 : ℚ)
      ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 76 * (2 : ℚ) ^ 192 * (2 : ℚ) ^ 10 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h33_sq_le_64 (by positivity) (by positivity)) (by positivity))
          (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 287 := by rw [← pow_add, ← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)

private theorem hP_unred_64 : 148000 * (93 / 20 : ℚ) ^ 62 * ((33 * 2 ^ 32 : Nat) : ℚ) ≤ (2 : ℚ) ^ 192 := by
  rw [cast_S1_64]
  have hcoef : 148000 * ((1197 / 1000 : ℚ) ^ 4 * (93 / 20 : ℚ) ^ 2) * 33 ≤ (2 : ℚ) ^ 28 := by norm_num
  calc 148000 * (93 / 20 : ℚ) ^ 62 * (33 * (2 : ℚ) ^ 32)
      ≤ 148000 * ((1197 / 1000 : ℚ) ^ 4 * (93 / 20 : ℚ) ^ 2 * (2 : ℚ) ^ 132) * (33 * (2 : ℚ) ^ 32) := by
        have h1 := mul_le_mul_of_nonneg_left pow_93_20_62 (by norm_num : (0 : ℚ) ≤ 148000)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (148000 * ((1197 / 1000 : ℚ) ^ 4 * (93 / 20 : ℚ) ^ 2) * 33) * ((2 : ℚ) ^ 132 * (2 : ℚ) ^ 32) := by ring
    _ ≤ (2 : ℚ) ^ 28 * ((2 : ℚ) ^ 132 * (2 : ℚ) ^ 32) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (2 : ℚ) ^ 192 := by rw [← pow_add, ← pow_add]

private theorem hS1_shr_64 :
    2 * (33 * (2 : ℚ) ^ 32) ^ 2 * (2 : ℚ) ^ FP_P ≤ (1 / 20 : ℚ) * (2 : ℚ) ^ 272 := by
  dsimp only [FP_P]
  have h1 : 2 * (33 * (2 : ℚ) ^ 32) ^ 2 = 2178 * (2 : ℚ) ^ 64 := by ring
  rw [h1, mul_assoc, ← pow_add]
  have h2 : (2178 : ℚ) ≤ (1 / 20 : ℚ) * (2 : ℚ) ^ 16 := by norm_num
  calc (2178 : ℚ) * (2 : ℚ) ^ (64 + 192)
      ≤ ((1 / 20 : ℚ) * (2 : ℚ) ^ 16) * (2 : ℚ) ^ (64 + 192) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (1 / 20 : ℚ) * (2 : ℚ) ^ 272 := by rw [mul_assoc, ← pow_add]

private theorem h38_25_63 : (38 / 25 : ℚ) ^ (FP_N - 1) ≤ (2 : ℚ) ^ 40 := by
  dsimp only [FP_N]
  have h16 : (38 / 25 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 10 := by norm_num
  have h64 : (38 / 25 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 40 := by
    calc (38 / 25 : ℚ) ^ 64 = ((38 / 25 : ℚ) ^ 16) ^ 4 := by rw [← pow_mul]
      _ ≤ ((2 : ℚ) ^ 10) ^ 4 := pow_le_pow_left₀ (by positivity) h16 4
      _ = (2 : ℚ) ^ 40 := by rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num) (by decide : 64 - 1 ≤ 64)).trans h64

private theorem hInvD_gt144_64 :
    (2 : ℚ) ^ 144 * (38 / 25 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) < (2 : ℚ) ^ FP_P := by
  dsimp only [FP_P]
  calc (2 : ℚ) ^ 144 * (38 / 25 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ)
      ≤ (2 : ℚ) ^ 144 * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 1 := by
        have := mul_le_mul_of_nonneg_left h38_25_63 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 144)
        exact mul_le_mul this (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 185 := by rw [← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 192 := q_pow2_lt (by decide)

private theorem hInvD_lt319_64 :
    (38 / 25 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (2 : ℚ) ^ 272 < (2 : ℚ) ^ 319 := by
  calc (38 / 25 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (2 : ℚ) ^ 272
      ≤ (2 : ℚ) ^ 40 * (2 : ℚ) ^ 1 * (2 : ℚ) ^ 272 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h38_25_63 (by norm_num) (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 313 := by rw [← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)

private def fpParams64_s1 : FPParams where
  delta_num := 909
  alpha := 38 / 25
  M_sq_0 := (2 : ℚ) ^ 70
  S1_nat := 33 * 2 ^ 32
  d_swap_num := 90901
  d_swap_den := 100000
  e_half := 8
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
  hdelta_lt63 := by decide
  halpha_ge := by norm_num
  halpha_le := by norm_num
  hM_pos := by positivity
  hS1_200 := by decide
  hM_S1 := by
    dsimp only [FP_N]
    rw [show (64 - 1 : Nat) = 63 by decide, cast_S1_64, show ((63 : Nat) : ℚ) = 63 by norm_num]
    have hc : (1 + (63 : ℚ) * (501 / 1000 : ℚ) ^ 2) * (2 : ℚ) ^ 6 ≤ (33 : ℚ) ^ 2 := by norm_num
    calc (1 + (63 : ℚ) * (501 / 1000 : ℚ) ^ 2) * (2 : ℚ) ^ 70
        = ((1 + (63 : ℚ) * (501 / 1000 : ℚ) ^ 2) * (2 : ℚ) ^ 6) * (2 : ℚ) ^ 64 := by rw [mul_assoc, ← pow_add]
      _ ≤ (33 : ℚ) ^ 2 * (2 : ℚ) ^ 64 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (33 * (2 : ℚ) ^ 32) ^ 2 := by rw [mul_pow, ← pow_mul]
  hP_big := hP_big_64
  hP_unred := hP_unred_64
  halpha_def := by unfold FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_90901_8
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 1 - 1 = 63 by decide]
    have hnat : 33 * 2 ^ 32 < 2 ^ 63 := by
      calc 33 * 2 ^ 32 ≤ 2 ^ 6 * 2 ^ 32 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 38 := by rw [← pow_add]
        _ < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 1) - 1 = 127 by decide]
    have hnat : 64 * (33 * 2 ^ 32) ^ 2 < 2 ^ 127 := by
      have h33 : 33 * 2 ^ 32 ≤ 2 ^ 38 := by
        calc 33 * 2 ^ 32 ≤ 2 ^ 6 * 2 ^ 32 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 38 := by rw [← pow_add]
      calc 64 * (33 * 2 ^ 32) ^ 2 ≤ 2 ^ 6 * (2 ^ 38) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h33 2)
        _ = 2 ^ 82 := by rw [← pow_mul, ← pow_add]
        _ < 2 ^ 127 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (5 - 3) - 1 = 127 by decide]
    have hnat : 64 * (33 * 2 ^ 32) ^ 2 < 2 ^ 127 := by
      have h33 : 33 * 2 ^ 32 ≤ 2 ^ 38 := by
        calc 33 * 2 ^ 32 ≤ 2 ^ 6 * 2 ^ 32 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 38 := by rw [← pow_add]
      calc 64 * (33 * 2 ^ 32) ^ 2 ≤ 2 ^ 6 * (2 ^ 38) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h33 2)
        _ = 2 ^ 82 := by rw [← pow_mul, ← pow_add]
        _ < 2 ^ 127 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hS1_shr := by rw [cast_S1_64]; exact hS1_shr_64
  hInvD_gt144 := hInvD_gt144_64
  hInvD_lt319 := hInvD_lt319_64
  hChol_R_fit := by
    dsimp only [FP_N, FP_P, FP_L_W]
    rw [show 64 * 5 - 1 = 319 by decide, cast_S1_64, show ((64 : Nat) : ℚ) = 64 by norm_num]
    calc (4 * (64 : ℚ) + 2) * (33 * (2 : ℚ) ^ 32) ^ 2 * (2 : ℚ) ^ 192
        ≤ (2 : ℚ) ^ 9 * (2 : ℚ) ^ 76 * (2 : ℚ) ^ 192 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h33_sq_le_64 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 277 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 319 := q_pow2_lt (by decide)
  hDivSkip0 := by
    dsimp only [FP_N]
    rw [show (64 - 2 : Nat) = 62 by decide, cast_S1_64]
    have h1 : 33 * (2 : ℚ) ^ 32 * (31 / 25 : ℚ) ^ 62 ≤ 33 * (2 : ℚ) ^ 32 * (2 : ℚ) ^ 20 :=
      mul_le_mul_of_nonneg_left pow_31_25_62 (by positivity)
    have h2 : 33 * (2 : ℚ) ^ 32 * (2 : ℚ) ^ 20 + 1 < (999 / 1000 : ℚ) * (2 : ℚ) ^ 64 := by norm_num
    linarith
  hSR_q_fit := by
    dsimp only [FP_N, FP_L_BTMP]
    rw [show (64 - 2 : Nat) = 62 by decide, show 64 * 3 - 1 = 191 by decide, cast_S1_64]
    calc 2 * (248 / 125 : ℚ) ^ 62 * (33 * (2 : ℚ) ^ 32)
        ≤ (2 : ℚ) ^ 1 * (2 : ℚ) ^ 62 * (2 : ℚ) ^ 38 :=
          mul_le_mul (mul_le_mul_of_nonneg_left pow_248_125_62 (by norm_num)) h33_le_64 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 101 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 191 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    dsimp only [FP_N, FP_L_BTMP]
    rw [show (64 - 2 : Nat) = 62 by decide, show 64 * 3 - 1 = 191 by decide, cast_S1_64]
    calc 4 * (248 / 125 : ℚ) ^ 62 * (33 * (2 : ℚ) ^ 32) ^ 2
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 62 * (2 : ℚ) ^ 76 :=
          mul_le_mul (mul_le_mul (by norm_num) pow_248_125_62 (by positivity) (by positivity)) h33_sq_le_64 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 140 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 191 := q_pow2_lt (by decide)
  hSR_MU_fit := hSR_MU_fit_64
  hSR_prod_fit := hSR_prod_fit_64
  hMU_store_fit := by
    dsimp only [FP_P, FP_L_MU]
    rw [show 64 * 4 - 1 = 255 by decide, ← pow_succ']
    exact q_pow2_lt (by decide)
  hLov_fit := hLov_fit_64

private def fpParams64_s2 : FPParams :=
  { fpParams64_s1 with
    delta_num := 961
    alpha := 14085 / 10000
    d_swap_num := 96101
    d_swap_den := 100000
    e_half := 18
    hdelta_le := by decide
    hdelta_lt63 := by decide
    halpha_ge := by norm_num
    halpha_le := by norm_num
    halpha_def := by unfold FP_DELTA_DEN; norm_num
    hd_swap_den_pos := by decide
    hd_swap_lt := by decide
    hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
    he_half_pos := by decide
    hpow_half := pow_half_96101_18 }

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

private theorem entryBits_le_32 {p : Nat} (hp : p ≤ 64) : riscvDimensionEntryBits p ≤ 32 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 16 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 64) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 1 := by
  have hb := entryBits_le_32 hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 64) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 1 := by
  have hb := entryBits_le_32 hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 221 := by decide
  have hlog : (221 : Nat).log2 = 7 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 5948 := by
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

private theorem mkFPLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp64 : p ≤ 64) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ lay : FPLayout regions k inL outL,
      lay.inBase = DIMENSION_INPUT_BASE ∧
      lay.outBase = regions.output.1 ∧
      lay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hk64 : k ≤ 64 := hkp.trans hp64
  have hinB := inputLimbs_bounds hp64
  have houtB := outputLimbs_bounds hp64
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 64 * 64 := Nat.mul_le_mul hk64 hk64
  have htri : k * (k - 1) / 2 ≤ 64 * 63 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk64 (by omega))
  have hin_words : k * k * inL ≤ 64 * 64 * 1 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 64 * 1 := Nat.mul_le_mul hk64 houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (5948 + 8 * (1 + 64 * 64 * 1) + 8 * (64 * 1)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let scrWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU + k * FP_L_W
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 64 * 64 * FP_L_B + 64 * FP_L_BTMP +
      3 * 64 * FP_L_W + (64 * 63 / 2) * FP_L_MU + 64 * FP_L_W := by
    dsimp only [scrWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hk64
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 64 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    have h5 := Nat.mul_le_mul_right FP_L_W hk64
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (32 + 21 * FP_L_W + 64 * 64 * FP_L_B + 64 * FP_L_BTMP +
        3 * 64 * FP_L_W + (64 * 63 / 2) * FP_L_MU + 64 * FP_L_W) +
        (33 * 64 + 8 * (5948 + 8 * (1 + 64 * 64 * 1) + 8 * (64 * 1))) ≤ spaceBound := by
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
    hkN := hk64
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
-- 3. Pure lattice math bridges (Stage 1 Hadamard, Stage 2 Progressive, Hermite)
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

private theorem hadamard_stage1_bound {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70) (hk2 : 2 ≤ k) :
    (90901 : ℚ) ^ (509 * (k * (k - 1) / 2)) * (lllPhi (gramMat B0) : ℚ) <
      (100000 : ℚ) ^ (509 * (k * (k - 1) / 2)) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B0) m : ℚ) ≤ ((2 : ℚ) ^ 70) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B0 hdet0 hm]
    have hprod : ∏ j : Fin m, gsSqQ B0 j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 70 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props B0 hdet0 j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B0 j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 j.val (by omega) ≤ rowSqQ B0 j.val (by omega)).trans (hrows0 j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (70 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B0) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 70) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B0 hdet0 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  set E := k * (k - 1) / 2
  have hE_pos : 1 ≤ E := by
    have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
    dsimp only [E]; omega
  have hpow_lt : ((2 : ℚ) ^ 70 * (90901 : ℚ) ^ 509) ^ E < ((100000 : ℚ) ^ 509) ^ E :=
    pow_lt_pow_left₀ pow_70_90901_509 (by positivity) (by omega)
  have hL : (90901 : ℚ) ^ (509 * E) * (2 : ℚ) ^ (70 * E) = ((2 : ℚ) ^ 70 * (90901 : ℚ) ^ 509) ^ E := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hR : (100000 : ℚ) ^ (509 * E) = ((100000 : ℚ) ^ 509) ^ E := by rw [← pow_mul]
  have hmul : (90901 : ℚ) ^ (509 * E) * (lllPhi (gramMat B0) : ℚ) ≤
      (90901 : ℚ) ^ (509 * E) * (2 : ℚ) ^ (70 * E) :=
    mul_le_mul_of_nonneg_left hphi_le (by positivity)
  rw [hR]; exact lt_of_le_of_lt hmul (by rw [hL]; exact hpow_lt)

private def maxSwaps2Of (k : Nat) : Nat :=
  337 * ((k * (k * k - 1) / 6 + 31) / 32)

private theorem stage2_progressive_bound {k : Nat} (B0 : Fin k → Fin k → Int) (hk2 : 2 ≤ k) :
    ∀ B1 : Fin k → Fin k → Int,
      SameRowLat B1 B0 → (Matrix.of B1).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ fpParams64_s1.alpha * gsSqQ B1 (a + 1) (by omega)) →
      ∃ phiMin : ℚ, 0 < phiMin ∧
        (∀ B' : Fin k → Fin k → Int, SameRowLat B' B1 → (Matrix.of B').det ≠ 0 →
          phiMin ≤ (lllPhi (gramMat B') : ℚ)) ∧
        (fpParams64_s2.d_swap_num : ℚ) ^ maxSwaps2Of k * (lllPhi (gramMat B1) : ℚ) <
          (fpParams64_s2.d_swap_den : ℚ) ^ maxSwaps2Of k * phiMin := by
  intro B1 _ hdet1 hlov1
  set M := k * (k * k - 1) / 6
  set Q := (M + 31) / 32
  have hM_pos : 1 ≤ M := by
    have hkk : 6 ≤ k * (k * k - 1) := by
      have h1 : 4 ≤ k * k := Nat.mul_le_mul hk2 hk2
      have h2 : 3 ≤ k * k - 1 := by omega
      exact (show 6 = 2 * 3 by decide) ▸ Nat.mul_le_mul hk2 h2
    dsimp only [M]; omega
  have hQ_pos : 1 ≤ Q := by dsimp only [Q]; omega
  have hM_le : M ≤ 32 * Q := by dsimp only [Q]; omega
  have hphi1_pos : (0 : ℚ) < (lllPhi (gramMat B1) : ℚ) := by exact_mod_cast lllPhi_pos B1 hdet1
  have ha_pos : (0 : ℚ) < (38 / 25 : ℚ) ^ M := by positivity
  let phiMin : ℚ := (lllPhi (gramMat B1) : ℚ) / (38 / 25 : ℚ) ^ M
  refine ⟨phiMin, div_pos hphi1_pos ha_pos, ?_, ?_⟩
  · intro B' hlat' hdet'
    have hrat := lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz B1 B' hdet1 hdet' hlat'
      (by norm_num : (1 : ℚ) ≤ 38 / 25) (by simpa [fpParams64_s1] using hlov1)
    dsimp only [phiMin]
    rw [div_le_iff₀ ha_pos]
    simpa [M, mul_comm] using hrat
  · -- Direct rational chunking: ((38/25)^32 * (96101/100000)^337)^Q < 1!
    have hstep : (38 / 25 : ℚ) ^ 32 * (96101 : ℚ) ^ 337 < (100000 : ℚ) ^ 337 := by
      have h := pow_stage2_A
      rw [div_pow (96101 : ℚ) 100000 337] at h
      have hden : (0 : ℚ) < (100000 : ℚ) ^ 337 := by positivity
      rwa [mul_div_assoc', div_lt_one hden] at h
    have hpow_lt : ((38 / 25 : ℚ) ^ 32 * (96101 : ℚ) ^ 337) ^ Q < ((100000 : ℚ) ^ 337) ^ Q :=
      pow_lt_pow_left₀ hstep (by positivity) (by omega)
    have hL : (96101 : ℚ) ^ (337 * Q) * (38 / 25 : ℚ) ^ (32 * Q) = ((38 / 25 : ℚ) ^ 32 * (96101 : ℚ) ^ 337) ^ Q := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
    have hR : (100000 : ℚ) ^ (337 * Q) = ((100000 : ℚ) ^ 337) ^ Q := by rw [← pow_mul]
    have hms_eq : maxSwaps2Of k = 337 * Q := rfl
    have hmain : (96101 : ℚ) ^ maxSwaps2Of k * (38 / 25 : ℚ) ^ M < (100000 : ℚ) ^ maxSwaps2Of k := by
      rw [hms_eq, hR]
      have h38_le : (38 / 25 : ℚ) ^ M ≤ (38 / 25 : ℚ) ^ (32 * Q) := pow_le_pow_right₀ (by norm_num) hM_le
      have hmul := mul_le_mul_of_nonneg_left h38_le (by positivity : (0 : ℚ) ≤ (96101 : ℚ) ^ (337 * Q))
      rw [hL] at hmul
      exact lt_of_le_of_lt hmul hpow_lt
    have hfin := mul_lt_mul_of_pos_right hmain (div_pos hphi1_pos ha_pos)
    have heqL : (96101 : ℚ) ^ maxSwaps2Of k * (38 / 25 : ℚ) ^ M * ((lllPhi (gramMat B1) : ℚ) / (38 / 25 : ℚ) ^ M) =
        (96101 : ℚ) ^ maxSwaps2Of k * (lllPhi (gramMat B1) : ℚ) := by
      field_simp [ha_pos.ne']
    rw [heqL] at hfin
    simpa [fpParams64_s2, phiMin] using hfin

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    (basis : Basis k) (hdet : basis.det ≠ 0) (Bf : Fin k → Fin k → Int)
    (hlat : SameRowLat Bf (fun r c => basis c r)) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams64_s2.alpha * gsSqQ Bf (a + 1) (by omega)) :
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
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 fpParams64_s2.halpha_ge hlov
  rw [hgs0] at hlll
  simp only [Rat.cast_intCast] at hlll
  rw [hdet_sq] at hlll
  have hsq2 : ((squaredNorm v : ℝ) ^ k) ^ 2 ≤
      (((fpParams64_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hsq_nn k) hlll 2
  have h2even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have halpha_k : ((fpParams64_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤
      (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k := by
    rw [← pow_mul, mul_comm (k * (k - 1) / 2) 2, h2even, mul_comm k (k - 1), pow_mul]
    have h1 : (fpParams64_s2.alpha : ℝ) ^ (k - 1) ≤ (fpParams64_s2.alpha : ℝ) ^ 63 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams64_s2.halpha_ge) (by omega)
    have h2 : (fpParams64_s2.alpha : ℝ) ^ 63 ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4 := by
      have halpha_eq : fpParams64_s2.alpha = 14085 / 10000 := rfl
      rw [halpha_eq, ← Rat.cast_pow, ← Rat.cast_natCast (α := ℝ) gammaNumerator,
          ← Rat.cast_natCast (α := ℝ) gammaDenominator, ← Rat.cast_div, ← Rat.cast_pow]
      exact Rat.cast_le.mpr pow_alpha_63
    have halpha_nn : (0 : ℝ) ≤ (fpParams64_s2.alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (fpParams64_s2.alpha : ℝ) := by exact_mod_cast fpParams64_s2.halpha_ge
      linarith
    exact pow_le_pow_left₀ (pow_nonneg halpha_nn _) (h1.trans h2) k
  have hpow4k : (Real.sqrt (squaredNorm v : ℝ)) ^ (4 * k) ≤
      ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) := by
    have hL : (Real.sqrt (squaredNorm v : ℝ)) ^ (4 * k) = ((squaredNorm v : ℝ) ^ k) ^ 2 := by
      rw [show 4 * k = 2 * (k * 2) by ring, pow_mul, Real.sq_sqrt hsq_nn, pow_mul]
    have hR : ((gammaNumerator : ℝ) / (gammaDenominator : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) =
        (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 := by
      rw [mul_pow]
      have hdet_rpow : ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) = ((|basis.det| : ℝ) ^ 2) ^ 2 := by
        rw [mul_comm 4 k, pow_mul, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
        ring
      rw [hdet_rpow, pow_mul]
    rw [hL, hR]
    calc ((squaredNorm v : ℝ) ^ k) ^ 2
        ≤ (((fpParams64_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 := hsq2
      _ = ((fpParams64_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((|basis.det| : ℝ) ^ 2) ^ 2 := by rw [mul_pow]
      _ ≤ (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right halpha_k (by positivity)
  have h4k_ne : 4 * k ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) h4k_ne).mp hpow4k

private theorem cyFPCholLoop_mono_both {k1 k2 mode : Nat} (hk : k1 ≤ k2) :
    ∀ (r1 r2 j : Nat), r1 ≤ r2 → cyFPCholLoop k1 mode j r1 ≤ cyFPCholLoop k2 mode j r2 := by
  have hgram : cyFPGram k1 ≤ cyFPGram k2 := by unfold cyFPGram; omega
  have hbase : cyFPCholBase k1 ≤ cyFPCholBase k2 := by unfold cyFPCholBase; omega
  have hge5 : ∀ k j r, 5 ≤ cyFPCholLoop k mode j r := by
    intro k j r; induction r generalizing j with
    | zero => unfold cyFPCholLoop; omega
    | succ r ih => have := ih (j + 1); unfold cyFPCholLoop; omega
  intro r1
  induction r1 with
  | zero =>
    intro r2 j _
    cases r2 with
    | zero => exact le_rfl
    | succ r2 => have := hge5 k2 (j + 1) r2; unfold cyFPCholLoop; omega
  | succ r1 ih =>
    intro r2 j hle
    cases r2 with
    | zero => omega
    | succ r2 =>
      have hstep := ih r2 (j + 1) (by omega)
      have hdiv_ge3 : 3 ≤ cyFPCholDiv mode := by unfold cyFPCholDiv; omega
      unfold cyFPCholLoop
      split_ifs <;> omega

private theorem cyMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp64 : p ≤ 64) :
    cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (509 * (k * (k - 1) / 2)) (maxSwaps2Of k) + 1 ≤ cycleBound := by
  have hk64 : k ≤ 64 := hkp.trans hp64
  have hin1 : inputLimbs p ≤ 1 := (inputLimbs_bounds hp64).2
  have hout1 : outputLimbs p gammaNumerator gammaDenominator ≤ 1 := (outputLimbs_bounds hp64).2
  have htri : k * (k - 1) / 2 ≤ 64 * 63 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk64 (by omega))
  have hcub : k * (k * k - 1) / 6 ≤ 64 * (64 * 64 - 1) / 6 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk64 (Nat.sub_le_sub_right (Nat.mul_le_mul hk64 hk64) 1))
  have hms1 : 509 * (k * (k - 1) / 2) ≤ 509 * (64 * 63 / 2) := Nat.mul_le_mul_left _ htri
  have hms2 : maxSwaps2Of k ≤ maxSwaps2Of 64 := by
    unfold maxSwaps2Of
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
  have hgram : cyFPGram k ≤ cyFPGram 64 := by unfold cyFPGram; omega
  have hchol : ∀ mode, cyFPChol k mode ≤ cyFPChol 64 mode := fun mode => by
    unfold cyFPChol
    have hrem : (if mode = 0 then k - 1 else k) ≤ (if mode = 0 then 64 - 1 else 64) := by
      split_ifs <;> omega
    exact Nat.add_le_add_left (cyFPCholLoop_mono_both hk64 _ _ 0 hrem) 15
  have hsr : cyFPSR k ≤ cyFPSR 64 := by
    have hupdb : cyFPUpdb k ≤ cyFPUpdb 64 := by
      unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk64) _
    have hloop_k : ∀ n, cyFPSRLoop k n ≤ cyFPSRLoop 64 n := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        unfold cyFPSRLoop cyFPSRStep; omega
    unfold cyFPSR
    exact Nat.add_le_add_left ((hloop_k (k - 1)).trans (cyFPSRLoop_mono (by omega : k - 1 ≤ 64 - 1))) 15
  have hswap : cySwap k ≤ cySwap 64 := by
    have h1 : cySwap1 k ≤ cySwap1 64 := by
      unfold cySwap1; have := Nat.mul_le_mul_right FP_L_B hk64; omega
    have h2 : cySwapCas k ≤ cySwapCas 64 := by
      unfold cySwapCas; have := Nat.mul_le_mul_right FP_L_B hk64; omega
    exact max_le_max h1 h2
  have hpass : cyPass k ≤ cyPass 64 := by
    unfold cyPass; have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hk64; omega
  have hfresh : cyFresh k ≤ cyFresh 64 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 64 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk64) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 64 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk64) _
    have h3 : cyLov k ≤ cyLov 64 := by unfold cyLov; have := hchol 1; omega
    have h0 := hchol 0
    unfold cyFresh; omega
  have hcached : cyCached k ≤ cyCached 64 := by unfold cyCached; omega
  have hmain_mono : cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (509 * (k * (k - 1) / 2)) (maxSwaps2Of k) ≤
      cyMain 64 1 1 (509 * (64 * 63 / 2)) (maxSwaps2Of 64) := by
    unfold cyMain cyFPLLL
    have h1 : max (inputLimbs p) FP_L_B ≤ max 1 FP_L_B := max_le_max_right _ hin1
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 1 := max_le_max_left _ hout1
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 64 * (30 + (7 + 9 * max 1 FP_L_B)) :=
      Nat.mul_le_mul hk64 (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        64 * (15 + 64 * (30 + (7 + 9 * max 1 FP_L_B))) := Nat.mul_le_mul hk64 (by omega)
    have h5a : (509 * (k * (k - 1) / 2) + k) * cyFresh k ≤
        (509 * (64 * 63 / 2) + 64) * cyFresh 64 := Nat.mul_le_mul (by omega) hfresh
    have h5b : (509 * (k * (k - 1) / 2)) * cyCached k ≤
        (509 * (64 * 63 / 2)) * cyCached 64 := Nat.mul_le_mul hms1 hcached
    have h5c : (maxSwaps2Of k + k) * cyFresh k ≤
        (maxSwaps2Of 64 + 64) * cyFresh 64 := Nat.mul_le_mul (by omega) hfresh
    have h5d : maxSwaps2Of k * cyCached k ≤
        maxSwaps2Of 64 * cyCached 64 := Nat.mul_le_mul hms2 hcached
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        64 * (20 + (7 + 9 * max FP_L_B 1)) := Nat.mul_le_mul hk64 (by omega)
    omega
  have h64_le : cyMain 64 1 1 (509 * (64 * 63 / 2)) (maxSwaps2Of 64) + 1 ≤ cycleBound := by
    decide
  omega

-- =====================================================================
-- 4. Main Scored Certificate (`certificate` & `image_matches_artifact`)
-- =====================================================================

set_option maxHeartbeats 400000 in
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by rw [show image = Gen.image from rfl]; simp [Gen.image_code_len, Gen.codeLen],
    by unfold cycleBound MAX_CYCLES; omega, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hk64 : k ≤ 64 := hkp.trans hpn
  obtain ⟨hvalid, lay, hinBase_eq, houtBase_eq, hsb_eq⟩ := mkFPLayout hk hkp hpn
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
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams64_s1.M_sq_0 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits := entryBits_le_32 hpn
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 32) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 32 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 32 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hmag.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 6 := by
      have : k ≤ 2 ^ 6 := hk64
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 32) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 64 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 70 := by rw [← pow_add]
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
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams64_s2.alpha * gsSqQ Bf (a + 1) (by omega)) →
      ∀ c : Fin k, -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ Bf ⟨0, by omega⟩ c ∧
        Bf ⟨0, by omega⟩ c < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
    intro Bf hlat hdetf hlov c
    have hhb := hermite_bound_from_lll hk hk64 basis hdet Bf hlat hdetf hlov
    have hfits := hermite_output_fits hk hkp (by omega : p ≤ 1024) (by unfold gammaDenominator; decide)
      ⟨hdet, hfit⟩ hhb c
    have habs : |Bf ⟨0, by omega⟩ c| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hfits
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨sf, Bf, rMain, hfetch, hx5, hx10, hlatf, hdetf, hlovf, hout_f⟩ :=
    run_fplll_main lay fpParams64_s1 fpParams64_s2 B0 (s0 := s0)
      (maxSwaps1 := 509 * (k * (k - 1) / 2)) (maxSwaps2 := maxSwaps2Of k)
      rfl rfl rfl rfl
      hdet0 hrows0 (hadamard_stage1_bound B0 hdet0 hrows0) (stage2_progressive_bound B0) hout_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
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
  refine ⟨?_, ?_, hermite_bound_from_lll hk hk64 basis hdet Bf hlatf hdetf hlovf⟩
  · intro hv0
    have hrow0 : Matrix.of Bf ⟨0, by omega⟩ = 0 := hv0
    exact hdetf (Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun j => congrFun hrow0 j))
  · obtain ⟨c, hc⟩ := hlatf.2 ⟨0, by omega⟩
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
