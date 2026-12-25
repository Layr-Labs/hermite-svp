import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.ProgLLLMath

/-!
# Certified RV64IM 3-Stage Progressive Zero-Drift Reciprocal-Cache FP-LLL (`dim-64`, `gamma = 101.1`)

Implements and formally certifies compact word-aligned (`P = 192 = 3 × 64` bits, `L_MU = 4`, `L_W = 5`,
native `1×1` leaf Gram, native `3×1` `fl_updb` leaf, register-held `5×5` Baugh-Wooley `bi_mul_s5`,
in-place `reuse-io` transpose inside `regions.input`, zero-drift `invD[j]` reciprocal cache, exact
Swap-Cascade re-entry, and Per-Index `bD(j)` Weighted Swap-Cascade cycle accounting) 3-stage Progressive FP-LLL:
- Stage 1: `delta_1 = 909/1000` (`alpha_1 = 38/25`, `d_swap = 90901/100000`)
- Stage 2: `delta_2 = 970/1000` (`alpha_2 = 13909/10000`, `d_swap = 97001/100000`)
- Stage 3: `delta_3 = 997/1000` (`alpha_3 = 134051/100000`, `d_swap = 99701/100000`, `gamma = 1011/10 = 101.1`)
across all `1 ≤ k ≤ p ≤ 64` and all eligible inputs `RiscvDimensionInput p basis`.
-/

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 9261568015522

def spaceBound : Nat := 935168

def gammaNumerator : Nat := 1011

def gammaDenominator : Nat := 10

-- =====================================================================
-- 1. Track-level numeric certificates (`fpParams64_s1`, `s2`, `s3`)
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

private theorem pow_half_97001_23 : 2 * 97001 ^ 23 < 100000 ^ 23 := by norm_num

private theorem pow_half_99701_232 : 2 * 99701 ^ 232 < 100000 ^ 232 := by
  have he16 : (99701 / 100000 : ℚ) ^ 16 ≤ 47661 / 50000 := by norm_num
  have he112 : ((99701 / 100000 : ℚ) ^ 16) ^ 7 ≤ 7151 / 10000 :=
    (pow_le_pow_left₀ (by positivity) he16 7).trans (by norm_num)
  have he224 : ((99701 / 100000 : ℚ) ^ 16) ^ 14 ≤ (7151 / 10000 : ℚ) ^ 2 := by
    calc ((99701 / 100000 : ℚ) ^ 16) ^ 14 = (((99701 / 100000 : ℚ) ^ 16) ^ 7) ^ 2 := by
          rw [← pow_mul ((99701 / 100000 : ℚ) ^ 16) 7 2]
      _ ≤ (7151 / 10000 : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) he112 2
  have he232 : (99701 / 100000 : ℚ) ^ 232 ≤ (7151 / 10000 : ℚ) ^ 2 * (99701 / 100000 : ℚ) ^ 8 := by
    calc (99701 / 100000 : ℚ) ^ 232
        = ((99701 / 100000 : ℚ) ^ 16) ^ 14 * (99701 / 100000 : ℚ) ^ 8 := by rw [← pow_mul, ← pow_add]
      _ ≤ (7151 / 10000 : ℚ) ^ 2 * (99701 / 100000 : ℚ) ^ 8 :=
          mul_le_mul_of_nonneg_right he224 (by positivity)
  have hnum : 2 * ((7151 / 10000 : ℚ) ^ 2 * (99701 / 100000 : ℚ) ^ 8) < 1 := by norm_num
  have hq : 2 * (99701 / 100000 : ℚ) ^ 232 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left he232 (by norm_num)) hnum
  rw [div_pow (99701 : ℚ) 100000 232] at hq
  have hden : (0 : ℚ) < (100000 : ℚ) ^ 232 := by positivity
  rw [mul_div_assoc', div_lt_one hden] at hq
  exact_mod_cast hq

private theorem pow_stage2_B : (38 / 25 : ℚ) ^ 21 * (97001 / 100000 : ℚ) ^ 289 < 1 := by
  have ha16 : (38 / 25 : ℚ) ^ 16 ≤ 8119 / 10 := by norm_num
  have ha5 : (38 / 25 : ℚ) ^ 5 ≤ 203 / 25 := by norm_num
  have ha21 : (38 / 25 : ℚ) ^ 21 ≤ (8119 / 10 : ℚ) * (203 / 25 : ℚ) := by
    calc (38 / 25 : ℚ) ^ 21 = (38 / 25 : ℚ) ^ 16 * (38 / 25 : ℚ) ^ 5 := by rw [← pow_add]
      _ ≤ (8119 / 10 : ℚ) * (203 / 25 : ℚ) := mul_le_mul ha16 ha5 (by positivity) (by positivity)
  have hb15 : (97001 / 100000 : ℚ) ^ 15 ≤ 12667 / 20000 := by norm_num
  have hb9 : ((97001 / 100000 : ℚ) ^ 15) ^ 9 ≤ 41 / 2500 :=
    (pow_le_pow_left₀ (by positivity) hb15 9).trans (by norm_num)
  have hb10 : ((97001 / 100000 : ℚ) ^ 15) ^ 10 ≤ 1039 / 100000 :=
    (pow_le_pow_left₀ (by positivity) hb15 10).trans (by norm_num)
  have hb19 : ((97001 / 100000 : ℚ) ^ 15) ^ 19 ≤ (41 / 2500 : ℚ) * (1039 / 100000 : ℚ) := by
    calc ((97001 / 100000 : ℚ) ^ 15) ^ 19
        = ((97001 / 100000 : ℚ) ^ 15) ^ 9 * ((97001 / 100000 : ℚ) ^ 15) ^ 10 := by rw [← pow_add]
      _ ≤ (41 / 2500 : ℚ) * (1039 / 100000 : ℚ) := mul_le_mul hb9 hb10 (by positivity) (by positivity)
  have hb289 : (97001 / 100000 : ℚ) ^ 289 ≤ (41 / 2500 : ℚ) * (1039 / 100000 : ℚ) * (97001 / 100000 : ℚ) ^ 4 := by
    calc (97001 / 100000 : ℚ) ^ 289
        = ((97001 / 100000 : ℚ) ^ 15) ^ 19 * (97001 / 100000 : ℚ) ^ 4 := by rw [← pow_mul, ← pow_add]
      _ ≤ ((41 / 2500 : ℚ) * (1039 / 100000 : ℚ)) * (97001 / 100000 : ℚ) ^ 4 :=
          mul_le_mul_of_nonneg_right hb19 (by positivity)
  have hnum : ((8119 / 10 : ℚ) * (203 / 25 : ℚ)) * ((41 / 2500 : ℚ) * (1039 / 100000 : ℚ) * (97001 / 100000 : ℚ) ^ 4) < 1 := by
    norm_num
  exact lt_of_le_of_lt (mul_le_mul ha21 hb289 (by positivity) (by positivity)) hnum

private theorem pow_stage3_B : (13909 / 10000 : ℚ) ^ 16 * (99701 / 100000 : ℚ) ^ 1763 < 1 := by
  have ha16 : (13909 / 10000 : ℚ) ^ 16 ≤ 196217 / 1000 := by norm_num
  have he16 : (99701 / 100000 : ℚ) ^ 16 ≤ 476609 / 500000 := by norm_num
  have he176 : ((99701 / 100000 : ℚ) ^ 16) ^ 11 ≤ 590357 / 1000000 :=
    (pow_le_pow_left₀ (by positivity) he16 11).trans (by norm_num)
  have he1760 : ((99701 / 100000 : ℚ) ^ 16) ^ 110 ≤ (590357 / 1000000 : ℚ) ^ 10 := by
    calc ((99701 / 100000 : ℚ) ^ 16) ^ 110 = (((99701 / 100000 : ℚ) ^ 16) ^ 11) ^ 10 := by
          rw [← pow_mul ((99701 / 100000 : ℚ) ^ 16) 11 10]
      _ ≤ (590357 / 1000000 : ℚ) ^ 10 := pow_le_pow_left₀ (by positivity) he176 10
  have he1763 : (99701 / 100000 : ℚ) ^ 1763 ≤ (590357 / 1000000 : ℚ) ^ 10 * (99701 / 100000 : ℚ) ^ 3 := by
    calc (99701 / 100000 : ℚ) ^ 1763
        = ((99701 / 100000 : ℚ) ^ 16) ^ 110 * (99701 / 100000 : ℚ) ^ 3 := by rw [← pow_mul, ← pow_add]
      _ ≤ (590357 / 1000000 : ℚ) ^ 10 * (99701 / 100000 : ℚ) ^ 3 :=
          mul_le_mul_of_nonneg_right he1760 (by positivity)
  have hnum : (196217 / 1000 : ℚ) * ((590357 / 1000000 : ℚ) ^ 10 * (99701 / 100000 : ℚ) ^ 3) < 1 := by norm_num
  exact lt_of_le_of_lt (mul_le_mul ha16 he1763 (by positivity) (by positivity)) hnum

private theorem pow_alpha_63 :
    (134051 / 100000 : ℚ) ^ 63 ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := by
  have h1 : (134051 / 100000 : ℚ) ^ 16 ≤ 108723 / 1000 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  have h3 : (108723 / 1000 : ℚ) ^ 4 ≤
      ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 * (134051 / 100000 : ℚ) := by
    unfold gammaNumerator gammaDenominator; norm_num
  have h64 : (134051 / 100000 : ℚ) ^ 64 ≤
      ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 * (134051 / 100000 : ℚ) := by
    calc (134051 / 100000 : ℚ) ^ 64 = ((134051 / 100000 : ℚ) ^ 16) ^ 4 := by rw [← pow_mul]
      _ ≤ (108723 / 1000 : ℚ) ^ 4 := h2
      _ ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 * (134051 / 100000 : ℚ) := h3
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
    delta_num := 970
    alpha := 13909 / 10000
    d_swap_num := 97001
    d_swap_den := 100000
    e_half := 23
    hdelta_le := by decide
    hdelta_lt63 := by decide
    halpha_ge := by norm_num
    halpha_le := by norm_num
    halpha_def := by unfold FP_DELTA_DEN; norm_num
    hd_swap_den_pos := by decide
    hd_swap_lt := by decide
    hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
    he_half_pos := by decide
    hpow_half := pow_half_97001_23 }

private def fpParams64_s3 : FPParams :=
  { fpParams64_s1 with
    delta_num := 997
    alpha := 134051 / 100000
    d_swap_num := 99701
    d_swap_den := 100000
    e_half := 232
    hdelta_le := by decide
    hdelta_lt63 := by decide
    halpha_ge := by norm_num
    halpha_le := by norm_num
    halpha_def := by unfold FP_DELTA_DEN; norm_num
    hd_swap_den_pos := by decide
    hd_swap_lt := by decide
    hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
    he_half_pos := by decide
    hpow_half := pow_half_99701_232 }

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
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 102 := by decide
  have hlog : (102 : Nat).log2 = 6 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 5960 := by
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
      33 * 64 + 8 * (5960 + 8 * (1 + 64 * 64 * 1) + 8 * (64 * 1)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let scrWords := 32 + 21 * FP_L_W + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU + k * FP_L_W
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 64 * FP_L_BTMP +
      3 * 64 * FP_L_W + (64 * 63 / 2) * FP_L_MU + 64 * FP_L_W := by
    dsimp only [scrWords]
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hk64
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 64 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    have h5 := Nat.mul_le_mul_right FP_L_W hk64
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (32 + 21 * FP_L_W + 64 * FP_L_BTMP +
        3 * 64 * FP_L_W + (64 * 63 / 2) * FP_L_MU + 64 * FP_L_W) +
        (33 * 64 + 8 * (5960 + 8 * (1 + 64 * 64 * 1) + 8 * (64 * 1))) ≤ spaceBound := by
      unfold FP_L_W FP_L_BTMP FP_L_MU spaceBound; decide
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
    unfold FP_L_W FP_L_BTMP FP_L_MU at hscr_le ⊢
    unfold DIMENSION_INPUT_BASE; omega
  have hin_ok : BufOk regions (DIMENSION_INPUT_BASE + 8) (k * k * inL) true := by
    refine ⟨by unfold DIMENSION_INPUT_BASE; decide, by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega, fun t ht => ?_⟩
    exact permits_input
      (by simp [regions, dimensionRegions, DIMENSION_INPUT_BASE]; omega)
      (by simp [regions, dimensionRegions, hin_eq]; omega) true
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
    hinLB_eq := by unfold FP_L_B; omega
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
-- 3. Pure lattice math bridges (Per-Index Stage 1/2/3 & Hermite)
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

private theorem rat_pow_lt_one_of_pow_lt {x : ℚ} {D : Nat} (h : x ^ D < 1) : x < 1 := by
  by_contra hge
  push Not at hge
  have h1 : (1 : ℚ) ^ D ≤ x ^ D := pow_le_pow_left₀ zero_le_one hge D
  simp only [one_pow] at h1
  linarith

private theorem stage_ratio_per_idx {alpha : ℚ} {d_num d_den D N m : Nat}
    (ha1 : 1 ≤ alpha) (hden : 0 < d_den) (hnum_le : d_num ≤ d_den)
    (hD : 0 < D) (hm : 1 ≤ m)
    (hstep : alpha ^ D * ((d_num : ℚ) / (d_den : ℚ)) ^ N < 1) :
    let s := (m * N + (D - 1)) / D
    (d_num : ℚ) ^ s * alpha ^ m < (d_den : ℚ) ^ s := by
  intro s
  have hdenQ : (0 : ℚ) < d_den := by exact_mod_cast hden
  have hratio_nn : (0 : ℚ) ≤ (d_num : ℚ) / (d_den : ℚ) := by positivity
  have hratio_le1 : (d_num : ℚ) / (d_den : ℚ) ≤ 1 := (div_le_one hdenQ).mpr (by exact_mod_cast hnum_le)
  have hDs : m * N ≤ D * s := by
    have hdiv := Nat.div_add_mod (m * N + (D - 1)) D
    have hmod := Nat.mod_lt (m * N + (D - 1)) hD
    dsimp only [s]; omega
  have hpow_le : ((d_num : ℚ) / (d_den : ℚ)) ^ (D * s) ≤ ((d_num : ℚ) / (d_den : ℚ)) ^ (m * N) :=
    pow_le_pow_of_le_one hratio_nn hratio_le1 hDs
  have hprod_D : (alpha ^ m * ((d_num : ℚ) / (d_den : ℚ)) ^ s) ^ D < 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m D, mul_comm s D]
    have h1 : alpha ^ (D * m) * ((d_num : ℚ) / (d_den : ℚ)) ^ (D * s) ≤
        alpha ^ (D * m) * ((d_num : ℚ) / (d_den : ℚ)) ^ (m * N) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have h2 : alpha ^ (D * m) * ((d_num : ℚ) / (d_den : ℚ)) ^ (m * N) =
        (alpha ^ D * ((d_num : ℚ) / (d_den : ℚ)) ^ N) ^ m := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m N]
    have h3 : (alpha ^ D * ((d_num : ℚ) / (d_den : ℚ)) ^ N) ^ m < 1 := by
      simpa [one_pow] using pow_lt_pow_left₀ hstep (by positivity) (by omega)
    linarith
  have hlt1 : alpha ^ m * ((d_num : ℚ) / (d_den : ℚ)) ^ s < 1 :=
    rat_pow_lt_one_of_pow_lt hprod_D
  rw [div_pow, mul_div_assoc', div_lt_one (by positivity)] at hlt1
  linarith

private def sw1Of (j : Nat) : Nat := 509 * j
private def sw2Of (k j : Nat) : Nat := (j * (k - j) * 289 + 20) / 21
private def sw3Of (k j : Nat) : Nat := (j * (k - j) * 1763 + 15) / 16

private theorem hadamard_stage1_per_idx {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70) (_hk2 : 2 ≤ k) :
    ∀ j, 1 ≤ j → j < k →
      (90901 : ℚ) ^ sw1Of j * (bD (gramMat B0) j : ℚ) < (100000 : ℚ) ^ sw1Of j := by
  intro j hj1 hjk
  have hbD_le : (bD (gramMat B0) j : ℚ) ≤ ((2 : ℚ) ^ 70) ^ j := by
    rw [bD_eq_prod_gsSqQ B0 hdet0 (by omega)]
    have hprod : ∏ t : Fin j, gsSqQ B0 t.val (by omega) ≤ ∏ _t : Fin j, (2 : ℚ) ^ 70 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun t _ => (bStar_props B0 hdet0 t.val (by omega)).2.1.le) (fun t _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show t.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin t.val, (gsMuQ B0 t.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 t.val (by omega) ≤ rowSqQ B0 t.val (by omega)).trans (hrows0 t.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hpow_lt : ((2 : ℚ) ^ 70 * (90901 : ℚ) ^ 509) ^ j < ((100000 : ℚ) ^ 509) ^ j :=
    pow_lt_pow_left₀ pow_70_90901_509 (by positivity) (by omega)
  have hL : (90901 : ℚ) ^ (509 * j) * ((2 : ℚ) ^ 70) ^ j = ((2 : ℚ) ^ 70 * (90901 : ℚ) ^ 509) ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm]
    congr 1; rw [pow_mul]
  have hR : (100000 : ℚ) ^ (509 * j) = ((100000 : ℚ) ^ 509) ^ j := by rw [← pow_mul]
  have hmul : (90901 : ℚ) ^ (509 * j) * (bD (gramMat B0) j : ℚ) ≤
      (90901 : ℚ) ^ (509 * j) * ((2 : ℚ) ^ 70) ^ j :=
    mul_le_mul_of_nonneg_left hbD_le (by positivity)
  unfold sw1Of
  rw [hR]; exact lt_of_le_of_lt hmul (by rw [hL]; exact hpow_lt)

private theorem stage_progressive_per_idx {k : Nat} (B0 : Fin k → Fin k → Int)
    (pPrev pNext : FPParams) (D N : Nat) (hD : 0 < D)
    (hstep : pPrev.alpha ^ D * ((pNext.d_swap_num : ℚ) / (pNext.d_swap_den : ℚ)) ^ N < 1)
    (_hk2 : 2 ≤ k) :
    ∀ B1 : Fin k → Fin k → Int,
      SameRowLat B1 B0 → (Matrix.of B1).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ pPrev.alpha * gsSqQ B1 (a + 1) (by omega)) →
      ∃ bDmin : Nat → ℚ, (∀ j, 1 ≤ j → j < k → 0 < bDmin j) ∧
        (∀ B' : Fin k → Fin k → Int, SameRowLat B' B1 → (Matrix.of B').det ≠ 0 →
          ∀ j, 1 ≤ j → j < k → bDmin j ≤ (bD (gramMat B') j : ℚ)) ∧
        (∀ j, 1 ≤ j → j < k →
          (pNext.d_swap_num : ℚ) ^ ((j * (k - j) * N + (D - 1)) / D) * (bD (gramMat B1) j : ℚ) <
            (pNext.d_swap_den : ℚ) ^ ((j * (k - j) * N + (D - 1)) / D) * bDmin j) := by
  intro B1 _ hdet1 hlov1
  let bDmin : Nat → ℚ := fun j => (bD (gramMat B1) j : ℚ) / pPrev.alpha ^ (j * (k - j))
  have ha_pos : ∀ m : Nat, (0 : ℚ) < pPrev.alpha ^ m := fun m => pow_pos (by linarith [pPrev.halpha_ge]) m
  refine ⟨bDmin, ?_, ?_, ?_⟩
  · intro j hj1 hjk
    have hpos1 : (0 : ℚ) < (bD (gramMat B1) j : ℚ) := by exact_mod_cast bD_gram_pos B1 hdet1 (by omega)
    exact div_pos hpos1 (ha_pos _)
  · intro B' hlat' hdet' j hj1 hjk
    have hrat := bD_le_alpha_pow_mul_bD_of_lovasz B1 B' hdet1 hdet' hlat' pPrev.halpha_ge hlov1 (by omega : j ≤ k)
    dsimp only [bDmin]
    rw [div_le_iff₀ (ha_pos _)]
    simpa [mul_comm] using hrat
  · intro j hj1 hjk
    have hm_pos : 1 ≤ j * (k - j) := by
      have : 1 * 1 ≤ j * (k - j) := Nat.mul_le_mul hj1 (by omega)
      omega
    have hmain := stage_ratio_per_idx pPrev.halpha_ge pNext.hd_swap_den_pos pNext.hd_swap_lt.le hD hm_pos hstep
    have hpos1 : (0 : ℚ) < (bD (gramMat B1) j : ℚ) := by exact_mod_cast bD_gram_pos B1 hdet1 (by omega)
    have hfin := mul_lt_mul_of_pos_right hmain (div_pos hpos1 (ha_pos (j * (k - j))))
    have heqL : (pNext.d_swap_num : ℚ) ^ ((j * (k - j) * N + (D - 1)) / D) * pPrev.alpha ^ (j * (k - j)) *
        ((bD (gramMat B1) j : ℚ) / pPrev.alpha ^ (j * (k - j))) =
        (pNext.d_swap_num : ℚ) ^ ((j * (k - j) * N + (D - 1)) / D) * (bD (gramMat B1) j : ℚ) := by
      have hne := (ha_pos (j * (k - j))).ne'
      field_simp [hne]
    rw [heqL] at hfin
    exact hfin

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    (basis : Basis k) (hdet : basis.det ≠ 0) (Bf : Fin k → Fin k → Int)
    (hlat : SameRowLat Bf (fun r c => basis c r)) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams64_s3.alpha * gsSqQ Bf (a + 1) (by omega)) :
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
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 fpParams64_s3.halpha_ge hlov
  rw [hgs0] at hlll
  simp only [Rat.cast_intCast] at hlll
  rw [hdet_sq] at hlll
  have hsq2 : ((squaredNorm v : ℝ) ^ k) ^ 2 ≤
      (((fpParams64_s3.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hsq_nn k) hlll 2
  have h2even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have halpha_k : ((fpParams64_s3.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤
      (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k := by
    rw [← pow_mul, mul_comm (k * (k - 1) / 2) 2, h2even, mul_comm k (k - 1), pow_mul]
    have h1 : (fpParams64_s3.alpha : ℝ) ^ (k - 1) ≤ (fpParams64_s3.alpha : ℝ) ^ 63 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams64_s3.halpha_ge) (by omega)
    have h2 : (fpParams64_s3.alpha : ℝ) ^ 63 ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4 := by
      have halpha_eq : fpParams64_s3.alpha = 134051 / 100000 := rfl
      rw [halpha_eq, ← Rat.cast_pow, ← Rat.cast_natCast (α := ℝ) gammaNumerator,
          ← Rat.cast_natCast (α := ℝ) gammaDenominator, ← Rat.cast_div, ← Rat.cast_pow]
      exact Rat.cast_le.mpr pow_alpha_63
    have halpha_nn : (0 : ℝ) ≤ (fpParams64_s3.alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (fpParams64_s3.alpha : ℝ) := by exact_mod_cast fpParams64_s3.halpha_ge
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
        ≤ (((fpParams64_s3.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 := hsq2
      _ = ((fpParams64_s3.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((|basis.det| : ℝ) ^ 2) ^ 2 := by rw [mul_pow]
      _ ≤ (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right halpha_k (by positivity)
  have h4k_ne : 4 * k ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) h4k_ne).mp hpow4k

private theorem cyFPCholLoop_mono_k {k1 k2 mode : Nat} (hk : k1 ≤ k2) :
    ∀ (rem j : Nat), cyFPCholLoop k1 mode j rem ≤ cyFPCholLoop k2 mode j rem := by
  have hgram : cyFPGram k1 ≤ cyFPGram k2 := by unfold cyFPGram; omega
  have hbase : cyFPCholBase k1 ≤ cyFPCholBase k2 := by unfold cyFPCholBase; omega
  intro rem
  induction rem with
  | zero => intro j; exact le_rfl
  | succ rem ih =>
    intro j
    have hstep := ih (j + 1)
    unfold cyFPCholLoop
    split_ifs <;> omega

private theorem cyPhi_mono {k1 k2 : Nat} (hk : k1 ≤ k2) {sw1 sw2 : Nat → Nat}
    (hsw : ∀ j < k1, sw1 j ≤ sw2 j) :
    cyPhi k1 1 false sw1 ≤ cyPhi k2 1 false sw2 := by
  have hswap : cySwap k1 ≤ cySwap k2 := by
    have h1 : cySwap1 k1 ≤ cySwap1 k2 := by
      unfold cySwap1 cyFPGram; have := Nat.mul_le_mul_right FP_L_B hk; omega
    have h2 : cySwapCas k1 ≤ cySwapCas k2 := by
      unfold cySwapCas; have := Nat.mul_le_mul_right FP_L_B hk; omega
    exact max_le_max h1 h2
  have hfresh : ∀ j, cyFreshAt k1 j ≤ cyFreshAt k2 j := fun j => by
    have h0 : cyFPCholAt k1 0 j ≤ cyFPCholAt k2 0 j := Nat.add_le_add_left (cyFPCholLoop_mono_k hk _ 0) 15
    have h1 : cyFPCholAt k1 1 j ≤ cyFPCholAt k2 1 j := Nat.add_le_add_left (cyFPCholLoop_mono_k hk _ 0) 15
    have hld : cyFPLdtmp k1 ≤ cyFPLdtmp k2 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    have hst : cyFPSttmp k1 ≤ cyFPSttmp k2 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    have hupdb : cyFPUpdb k1 ≤ cyFPUpdb k2 := by unfold cyFPUpdb; omega
    have hsr : cyFPSRAt k1 j ≤ cyFPSRAt k2 j := by
      have hloop : ∀ m, cyFPSRLoop k1 m ≤ cyFPSRLoop k2 m := by
        intro m; induction m with
        | zero => exact le_rfl
        | succ m ih => unfold cyFPSRLoop cyFPSRStep; omega
      unfold cyFPSRAt; exact Nat.add_le_add_left (hloop j) 15
    have hlov : cyLovAt k1 j ≤ cyLovAt k2 j := by unfold cyLovAt; omega
    unfold cyFreshAt; omega
  have hcached : ∀ j, cyCachedAt k1 j ≤ cyCachedAt k2 j := fun j => by
    unfold cyCachedAt; omega
  have hsub1 : Finset.Ico 1 k1 ⊆ Finset.Ico 1 k2 := Finset.Ico_subset_Ico_right hk
  have hsub2 : Finset.Ico 2 k1 ⊆ Finset.Ico 2 k2 := Finset.Ico_subset_Ico_right hk
  have hs1 : ∑ j ∈ Finset.Ico 1 k1, cyFreshAt k1 j ≤ ∑ j ∈ Finset.Ico 1 k2, cyFreshAt k2 j :=
    (Finset.sum_le_sum fun j _ => hfresh j).trans (Finset.sum_le_sum_of_subset hsub1)
  have hs2 : ∑ j ∈ Finset.Ico 1 k1, sw1 j * cyFreshAt k1 j ≤ ∑ j ∈ Finset.Ico 1 k2, sw2 j * cyFreshAt k2 j :=
    (Finset.sum_le_sum fun j hj => Nat.mul_le_mul (hsw j (Finset.mem_Ico.mp hj).2) (hfresh j)).trans
      (Finset.sum_le_sum_of_subset hsub1)
  have hs3 : ∑ j ∈ Finset.Ico 2 k1, sw1 j * cyCachedAt k1 (j - 1) ≤ ∑ j ∈ Finset.Ico 2 k2, sw2 j * cyCachedAt k2 (j - 1) :=
    (Finset.sum_le_sum fun j hj => Nat.mul_le_mul (hsw j (Finset.mem_Ico.mp hj).2) (hcached (j - 1))).trans
      (Finset.sum_le_sum_of_subset hsub2)
  simp only [cyPhi, Bool.false_eq_true, ite_false, add_zero]
  omega

private theorem cyMain3_le_cycleBound {p k : Nat} (_hk1 : 1 ≤ k) (hkp : k ≤ p) (hp64 : p ≤ 64) :
    cyMain3 k (outputLimbs p gammaNumerator gammaDenominator)
      sw1Of (sw2Of k) (sw3Of k) + 1 ≤ cycleBound := by
  have hk64 : k ≤ 64 := hkp.trans hp64
  have hout1 : outputLimbs p gammaNumerator gammaDenominator ≤ 1 := (outputLimbs_bounds hp64).2
  have hgram : cyFPGram k ≤ cyFPGram 64 := by unfold cyFPGram; omega
  have hphi1 : cyPhi k 1 false sw1Of ≤ cyPhi 64 1 false sw1Of := cyPhi_mono hk64 (fun _ _ => le_rfl)
  have hphi2 : cyPhi k 1 false (sw2Of k) ≤ cyPhi 64 1 false (sw2Of 64) :=
    cyPhi_mono hk64 (fun j _ => by
      unfold sw2Of
      exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left j (by omega))) _))
  have hphi3 : cyPhi k 1 false (sw3Of k) ≤ cyPhi 64 1 false (sw3Of 64) :=
    cyPhi_mono hk64 (fun j _ => by
      unfold sw3Of
      exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left j (by omega))) _))
  have hmain_mono : cyMain3 k (outputLimbs p gammaNumerator gammaDenominator)
      sw1Of (sw2Of k) (sw3Of k) ≤
      cyMain3 64 1 sw1Of (sw2Of 64) (sw3Of 64) := by
    unfold cyMain3 cyFPLLLAt
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 1 := max_le_max_left _ hout1
    have hswap : k * (5 + 17 * k) ≤ 64 * (5 + 17 * 64) := Nat.mul_le_mul hk64 (by omega)
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        64 * (20 + (7 + 9 * max FP_L_B 1)) := Nat.mul_le_mul hk64 (by omega)
    omega
  have h64_le : cyMain3 64 1 sw1Of (sw2Of 64) (sw3Of 64) + 1 ≤ cycleBound := by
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
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams64_s3.alpha * gsSqQ Bf (a + 1) (by omega)) →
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
    run_fplll_main lay fpParams64_s1 fpParams64_s2 fpParams64_s3 B0 (s0 := s0)
      (sw1 := sw1Of) (sw2 := sw2Of k) (sw3 := sw3Of k)
      rfl rfl rfl rfl rfl rfl rfl
      hdet0 hrows0
      (hadamard_stage1_per_idx B0 hdet0 hrows0)
      (stage_progressive_per_idx B0 fpParams64_s1 fpParams64_s2 21 289 (by decide) pow_stage2_B)
      (stage_progressive_per_idx B0 fpParams64_s2 fpParams64_s3 16 1763 (by decide) pow_stage3_B)
      hout_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
  have hcy := cyMain3_le_cycleBound hk hkp hpn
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
