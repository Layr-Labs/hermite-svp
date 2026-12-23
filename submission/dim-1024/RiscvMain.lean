import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.ProgLLLMath

/-!
# Certified RV64IM 2-Stage Progressive Fixed-Point Cholesky LLL Solver (`dim-1024`, `n ≤ 1024`)

Implements and formally certifies word-aligned (`P = 3584 = 56 × 64` bits, `L_B = 5`, `L_BTMP = 24`,
`L_MU = 57`, `L_W = 76`) 2-stage Progressive Fixed-Point Cholesky LLL:
- Stage 1: `delta_1 = 966/1000` (`alpha_1 = 7/5`, `d_swap = 96601/100000`)
- Stage 2: `delta_2 = 997/1000` (`alpha_2 = 13406/10000`, `d_swap = 99701/100000`, `gamma = 360400000000000000000000000000000/1`)
across all `1 ≤ k ≤ p ≤ 1024` and all eligible inputs `RiscvDimensionInput p basis`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1024

def cycleBound : Nat := 25306550883131406853332

def spaceBound : Nat := 2598948896

def gammaNumerator : Nat := 360400000000000000000000000000000

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificates (`fpParams_s1`, `fpParams_s2`)
-- =====================================================================

private theorem pow_48_25_1024 : (48 / 25 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 964 := by
  have hp0 : (48 / 25 : ℚ) ^ 1 ≤ (32212255 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by norm_num
  have hsq1 : (32212255 / 16777216 : ℚ) ^ 2 ≤ (30923766 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (48 / 25 : ℚ) ^ 2 ≤ (30923766 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (48 / 25 : ℚ) ^ 2 = ((48 / 25 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((32212255 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (32212255 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((30923766 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      _ = (30923766 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hsq2 : (30923766 / 16777216 : ℚ) ^ 2 ≤ (28499345 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (48 / 25 : ℚ) ^ 4 ≤ (28499345 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (48 / 25 : ℚ) ^ 4 = ((48 / 25 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30923766 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (30923766 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((28499345 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (28499345 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (28499345 / 16777216 : ℚ) ^ 2 ≤ (24205824 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (48 / 25 : ℚ) ^ 8 ≤ (24205824 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by
    calc (48 / 25 : ℚ) ^ 8 = ((48 / 25 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28499345 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (28499345 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((24205824 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (24205824 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (24205824 / 16777216 : ℚ) ^ 2 ≤ (17461834 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (48 / 25 : ℚ) ^ 16 ≤ (17461834 / 16777216 : ℚ) * (2 : ℚ) ^ 15 := by
    calc (48 / 25 : ℚ) ^ 16 = ((48 / 25 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((24205824 / 16777216 : ℚ) * (2 : ℚ) ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (24205824 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 14 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((17461834 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
      _ = (17461834 / 16777216 : ℚ) * (2 : ℚ) ^ 15 := by rw [mul_assoc, ← pow_succ']
  have hsq5 : (17461834 / 16777216 : ℚ) ^ 2 ≤ (18174389 / 16777216 : ℚ) := by norm_num
  have hp5 : (48 / 25 : ℚ) ^ 32 ≤ (18174389 / 16777216 : ℚ) * (2 : ℚ) ^ 30 := by
    calc (48 / 25 : ℚ) ^ 32 = ((48 / 25 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((17461834 / 16777216 : ℚ) * (2 : ℚ) ^ 15) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (17461834 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 30 := by rw [mul_pow, ← pow_mul]
      _ ≤ (18174389 / 16777216 : ℚ) * (2 : ℚ) ^ 30 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
  have hsq6 : (18174389 / 16777216 : ℚ) ^ 2 ≤ (19687916 / 16777216 : ℚ) := by norm_num
  have hp6 : (48 / 25 : ℚ) ^ 64 ≤ (19687916 / 16777216 : ℚ) * (2 : ℚ) ^ 60 := by
    calc (48 / 25 : ℚ) ^ 64 = ((48 / 25 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18174389 / 16777216 : ℚ) * (2 : ℚ) ^ 30) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (18174389 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 60 := by rw [mul_pow, ← pow_mul]
      _ ≤ (19687916 / 16777216 : ℚ) * (2 : ℚ) ^ 60 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
  have hsq7 : (19687916 / 16777216 : ℚ) ^ 2 ≤ (23103597 / 16777216 : ℚ) := by norm_num
  have hp7 : (48 / 25 : ℚ) ^ 128 ≤ (23103597 / 16777216 : ℚ) * (2 : ℚ) ^ 120 := by
    calc (48 / 25 : ℚ) ^ 128 = ((48 / 25 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((19687916 / 16777216 : ℚ) * (2 : ℚ) ^ 60) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (19687916 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 120 := by rw [mul_pow, ← pow_mul]
      _ ≤ (23103597 / 16777216 : ℚ) * (2 : ℚ) ^ 120 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
  have hsq8 : (23103597 / 16777216 : ℚ) ^ 2 ≤ (31815541 / 16777216 : ℚ) := by norm_num
  have hp8 : (48 / 25 : ℚ) ^ 256 ≤ (31815541 / 16777216 : ℚ) * (2 : ℚ) ^ 240 := by
    calc (48 / 25 : ℚ) ^ 256 = ((48 / 25 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23103597 / 16777216 : ℚ) * (2 : ℚ) ^ 120) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (23103597 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 240 := by rw [mul_pow, ← pow_mul]
      _ ≤ (31815541 / 16777216 : ℚ) * (2 : ℚ) ^ 240 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
  have hsq9 : (31815541 / 16777216 : ℚ) ^ 2 ≤ (30166765 / 16777216 : ℚ) * 2 := by norm_num
  have hp9 : (48 / 25 : ℚ) ^ 512 ≤ (30166765 / 16777216 : ℚ) * (2 : ℚ) ^ 481 := by
    calc (48 / 25 : ℚ) ^ 512 = ((48 / 25 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31815541 / 16777216 : ℚ) * (2 : ℚ) ^ 240) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (31815541 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 480 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((30166765 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 480 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
      _ = (30166765 / 16777216 : ℚ) * (2 : ℚ) ^ 481 := by rw [mul_assoc, ← pow_succ']
  have hsq10 : (30166765 / 16777216 : ℚ) ^ 2 ≤ (27121119 / 16777216 : ℚ) * 2 := by norm_num
  have hp10 : (48 / 25 : ℚ) ^ 1024 ≤ (27121119 / 16777216 : ℚ) * (2 : ℚ) ^ 963 := by
    calc (48 / 25 : ℚ) ^ 1024 = ((48 / 25 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30166765 / 16777216 : ℚ) * (2 : ℚ) ^ 481) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (30166765 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 962 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27121119 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 962 := mul_le_mul_of_nonneg_right hsq10 (by positivity)
      _ = (27121119 / 16777216 : ℚ) * (2 : ℚ) ^ 963 := by rw [mul_assoc, ← pow_succ']
  have hM : (27121119 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (48 / 25 : ℚ) ^ 1024
      ≤ (27121119 / 16777216 : ℚ) * (2 : ℚ) ^ 963 := hp10
    _ ≤ 2 * (2 : ℚ) ^ 963 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 964 := by rw [← pow_succ']

private theorem pow_7_1024 : (7 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 2875 := by
  have hp0 : (7 : ℚ) ^ 1 ≤ (29360128 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := by norm_num
  have hsq1 : (29360128 / 16777216 : ℚ) ^ 2 ≤ (25690112 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (7 : ℚ) ^ 2 ≤ (25690112 / 16777216 : ℚ) * (2 : ℚ) ^ 5 := by
    calc (7 : ℚ) ^ 2 = ((7 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((29360128 / 16777216 : ℚ) * (2 : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (29360128 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 4 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((25690112 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 4 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      _ = (25690112 / 16777216 : ℚ) * (2 : ℚ) ^ 5 := by rw [mul_assoc, ← pow_succ']
  have hsq2 : (25690112 / 16777216 : ℚ) ^ 2 ≤ (19668992 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (7 : ℚ) ^ 4 ≤ (19668992 / 16777216 : ℚ) * (2 : ℚ) ^ 11 := by
    calc (7 : ℚ) ^ 4 = ((7 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((25690112 / 16777216 : ℚ) * (2 : ℚ) ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (25690112 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 10 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((19668992 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 10 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (19668992 / 16777216 : ℚ) * (2 : ℚ) ^ 11 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (19668992 / 16777216 : ℚ) ^ 2 ≤ (23059204 / 16777216 : ℚ) := by norm_num
  have hp3 : (7 : ℚ) ^ 8 ≤ (23059204 / 16777216 : ℚ) * (2 : ℚ) ^ 22 := by
    calc (7 : ℚ) ^ 8 = ((7 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((19668992 / 16777216 : ℚ) * (2 : ℚ) ^ 11) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (19668992 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 22 := by rw [mul_pow, ← pow_mul]
      _ ≤ (23059204 / 16777216 : ℚ) * (2 : ℚ) ^ 22 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
  have hsq4 : (23059204 / 16777216 : ℚ) ^ 2 ≤ (31693393 / 16777216 : ℚ) := by norm_num
  have hp4 : (7 : ℚ) ^ 16 ≤ (31693393 / 16777216 : ℚ) * (2 : ℚ) ^ 44 := by
    calc (7 : ℚ) ^ 16 = ((7 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23059204 / 16777216 : ℚ) * (2 : ℚ) ^ 22) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (23059204 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 44 := by rw [mul_pow, ← pow_mul]
      _ ≤ (31693393 / 16777216 : ℚ) * (2 : ℚ) ^ 44 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
  have hsq5 : (31693393 / 16777216 : ℚ) ^ 2 ≤ (29935574 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (7 : ℚ) ^ 32 ≤ (29935574 / 16777216 : ℚ) * (2 : ℚ) ^ 89 := by
    calc (7 : ℚ) ^ 32 = ((7 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31693393 / 16777216 : ℚ) * (2 : ℚ) ^ 44) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (31693393 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 88 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((29935574 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 88 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (29935574 / 16777216 : ℚ) * (2 : ℚ) ^ 89 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (29935574 / 16777216 : ℚ) ^ 2 ≤ (26707012 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (7 : ℚ) ^ 64 ≤ (26707012 / 16777216 : ℚ) * (2 : ℚ) ^ 179 := by
    calc (7 : ℚ) ^ 64 = ((7 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((29935574 / 16777216 : ℚ) * (2 : ℚ) ^ 89) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (29935574 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 178 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((26707012 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 178 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
      _ = (26707012 / 16777216 : ℚ) * (2 : ℚ) ^ 179 := by rw [mul_assoc, ← pow_succ']
  have hsq7 : (26707012 / 16777216 : ℚ) ^ 2 ≤ (21256939 / 16777216 : ℚ) * 2 := by norm_num
  have hp7 : (7 : ℚ) ^ 128 ≤ (21256939 / 16777216 : ℚ) * (2 : ℚ) ^ 359 := by
    calc (7 : ℚ) ^ 128 = ((7 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26707012 / 16777216 : ℚ) * (2 : ℚ) ^ 179) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (26707012 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 358 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((21256939 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 358 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
      _ = (21256939 / 16777216 : ℚ) * (2 : ℚ) ^ 359 := by rw [mul_assoc, ← pow_succ']
  have hsq8 : (21256939 / 16777216 : ℚ) ^ 2 ≤ (26932804 / 16777216 : ℚ) := by norm_num
  have hp8 : (7 : ℚ) ^ 256 ≤ (26932804 / 16777216 : ℚ) * (2 : ℚ) ^ 718 := by
    calc (7 : ℚ) ^ 256 = ((7 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21256939 / 16777216 : ℚ) * (2 : ℚ) ^ 359) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (21256939 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 718 := by rw [mul_pow, ← pow_mul]
      _ ≤ (26932804 / 16777216 : ℚ) * (2 : ℚ) ^ 718 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
  have hsq9 : (26932804 / 16777216 : ℚ) ^ 2 ≤ (21617888 / 16777216 : ℚ) * 2 := by norm_num
  have hp9 : (7 : ℚ) ^ 512 ≤ (21617888 / 16777216 : ℚ) * (2 : ℚ) ^ 1437 := by
    calc (7 : ℚ) ^ 512 = ((7 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26932804 / 16777216 : ℚ) * (2 : ℚ) ^ 718) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (26932804 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 1436 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((21617888 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 1436 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
      _ = (21617888 / 16777216 : ℚ) * (2 : ℚ) ^ 1437 := by rw [mul_assoc, ← pow_succ']
  have hsq10 : (21617888 / 16777216 : ℚ) ^ 2 ≤ (27855223 / 16777216 : ℚ) := by norm_num
  have hp10 : (7 : ℚ) ^ 1024 ≤ (27855223 / 16777216 : ℚ) * (2 : ℚ) ^ 2874 := by
    calc (7 : ℚ) ^ 1024 = ((7 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21617888 / 16777216 : ℚ) * (2 : ℚ) ^ 1437) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (21617888 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2874 := by rw [mul_pow, ← pow_mul]
      _ ≤ (27855223 / 16777216 : ℚ) * (2 : ℚ) ^ 2874 := mul_le_mul_of_nonneg_right hsq10 (by positivity)
  have hM : (27855223 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (7 : ℚ) ^ 1024
      ≤ (27855223 / 16777216 : ℚ) * (2 : ℚ) ^ 2874 := hp10
    _ ≤ 2 * (2 : ℚ) ^ 2874 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 2875 := by rw [← pow_succ']

private theorem pow_9_1024 : (9 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 3247 := by
  have hp0 : (9 : ℚ) ^ 1 ≤ (18874368 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by norm_num
  have hsq1 : (18874368 / 16777216 : ℚ) ^ 2 ≤ (21233664 / 16777216 : ℚ) := by norm_num
  have hp1 : (9 : ℚ) ^ 2 ≤ (21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (9 : ℚ) ^ 2 = ((9 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18874368 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (18874368 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ (21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
  have hsq2 : (21233664 / 16777216 : ℚ) ^ 2 ≤ (26873856 / 16777216 : ℚ) := by norm_num
  have hp2 : (9 : ℚ) ^ 4 ≤ (26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 12 := by
    calc (9 : ℚ) ^ 4 = ((9 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (21233664 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 12 := by rw [mul_pow, ← pow_mul]
      _ ≤ (26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
  have hsq3 : (26873856 / 16777216 : ℚ) ^ 2 ≤ (21523361 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (9 : ℚ) ^ 8 ≤ (21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 25 := by
    calc (9 : ℚ) ^ 8 = ((9 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 12) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (26873856 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 24 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((21523361 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 24 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 25 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (21523361 / 16777216 : ℚ) ^ 2 ≤ (27612154 / 16777216 : ℚ) := by norm_num
  have hp4 : (9 : ℚ) ^ 16 ≤ (27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 50 := by
    calc (9 : ℚ) ^ 16 = ((9 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 25) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (21523361 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 50 := by rw [mul_pow, ← pow_mul]
      _ ≤ (27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 50 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
  have hsq5 : (27612154 / 16777216 : ℚ) ^ 2 ≤ (22722216 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (9 : ℚ) ^ 32 ≤ (22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 101 := by
    calc (9 : ℚ) ^ 32 = ((9 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 50) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (27612154 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 100 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22722216 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 100 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 101 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (22722216 / 16777216 : ℚ) ^ 2 ≤ (30773825 / 16777216 : ℚ) := by norm_num
  have hp6 : (9 : ℚ) ^ 64 ≤ (30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 202 := by
    calc (9 : ℚ) ^ 64 = ((9 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 101) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (22722216 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 202 := by rw [mul_pow, ← pow_mul]
      _ ≤ (30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 202 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
  have hsq7 : (30773825 / 16777216 : ℚ) ^ 2 ≤ (28223643 / 16777216 : ℚ) * 2 := by norm_num
  have hp7 : (9 : ℚ) ^ 128 ≤ (28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 405 := by
    calc (9 : ℚ) ^ 128 = ((9 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 202) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (30773825 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 404 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((28223643 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 404 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
      _ = (28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 405 := by rw [mul_assoc, ← pow_succ']
  have hsq8 : (28223643 / 16777216 : ℚ) ^ 2 ≤ (23739756 / 16777216 : ℚ) * 2 := by norm_num
  have hp8 : (9 : ℚ) ^ 256 ≤ (23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 811 := by
    calc (9 : ℚ) ^ 256 = ((9 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 405) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (28223643 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 810 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((23739756 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 810 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
      _ = (23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 811 := by rw [mul_assoc, ← pow_succ']
  have hsq9 : (23739756 / 16777216 : ℚ) ^ 2 ≤ (16795875 / 16777216 : ℚ) * 2 := by norm_num
  have hp9 : (9 : ℚ) ^ 512 ≤ (16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 1623 := by
    calc (9 : ℚ) ^ 512 = ((9 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 811) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (23739756 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 1622 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((16795875 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 1622 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
      _ = (16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 1623 := by rw [mul_assoc, ← pow_succ']
  have hsq10 : (16795875 / 16777216 : ℚ) ^ 2 ≤ (16814555 / 16777216 : ℚ) := by norm_num
  have hp10 : (9 : ℚ) ^ 1024 ≤ (16814555 / 16777216 : ℚ) * (2 : ℚ) ^ 3246 := by
    calc (9 : ℚ) ^ 1024 = ((9 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 1623) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (16795875 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 3246 := by rw [mul_pow, ← pow_mul]
      _ ≤ (16814555 / 16777216 : ℚ) * (2 : ℚ) ^ 3246 := mul_le_mul_of_nonneg_right hsq10 (by positivity)
  have hM : (16814555 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (9 : ℚ) ^ 1024
      ≤ (16814555 / 16777216 : ℚ) * (2 : ℚ) ^ 3246 := hp10
    _ ≤ 2 * (2 : ℚ) ^ 3246 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 3247 := by rw [← pow_succ']

private theorem pow_half_96601_21 : 2 * 96601 ^ 21 < 100000 ^ 21 := by
  have h1 : (96601 / 100000 : ℚ) ^ 7 ≤ 7852 / 10000 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (2 : ℚ) * (7852 / 10000 : ℚ) ^ 3 < 1 := by norm_num
  have h4 : (2 : ℚ) * (96601 / 100000 : ℚ) ^ 21 < 1 := by
    have heq : (96601 / 100000 : ℚ) ^ 21 = ((96601 / 100000 : ℚ) ^ 7) ^ 3 := by rw [← pow_mul]
    rw [heq]; linarith
  rw [div_pow] at h4
  have hden : (0 : ℚ) < (100000 : ℚ) ^ 21 := by positivity
  have h5 : (2 : ℚ) * (96601 : ℚ) ^ 21 < (100000 : ℚ) ^ 21 := by
    rwa [mul_div_assoc', div_lt_one hden] at h4
  exact_mod_cast h5

private theorem pow_pair_96601_11105 : (96601 / 100000 : ℚ) ^ 11105 < 1 / (2 : ℚ) ^ 554 := by
  have hp0 : (96601 / 100000 : ℚ) ^ 1 ≤ (32413917 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by norm_num
  have hsq1 : (32413917 / 16777216 : ℚ) ^ 2 ≤ (31312169 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (96601 / 100000 : ℚ) ^ 2 ≤ (31312169 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by
    calc (96601 / 100000 : ℚ) ^ 2 = ((96601 / 100000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((32413917 / 16777216 : ℚ) / (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (32413917 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 2 := by rw [div_pow, ← pow_mul]
      _ ≤ ((31312169 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 2 := div_le_div_of_nonneg_right hsq1 (by positivity)
      _ = (31312169 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by rw [show (2 : ℚ) ^ 2 = (2 : ℚ) ^ 1 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq2 : (31312169 / 16777216 : ℚ) ^ 2 ≤ (29219745 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (96601 / 100000 : ℚ) ^ 4 ≤ (29219745 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by
    calc (96601 / 100000 : ℚ) ^ 4 = ((96601 / 100000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31312169 / 16777216 : ℚ) / (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (31312169 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 2 := by rw [div_pow, ← pow_mul]
      _ ≤ ((29219745 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 2 := div_le_div_of_nonneg_right hsq2 (by positivity)
      _ = (29219745 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by rw [show (2 : ℚ) ^ 2 = (2 : ℚ) ^ 1 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq3 : (29219745 / 16777216 : ℚ) ^ 2 ≤ (25445030 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (96601 / 100000 : ℚ) ^ 8 ≤ (25445030 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by
    calc (96601 / 100000 : ℚ) ^ 8 = ((96601 / 100000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((29219745 / 16777216 : ℚ) / (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (29219745 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 2 := by rw [div_pow, ← pow_mul]
      _ ≤ ((25445030 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 2 := div_le_div_of_nonneg_right hsq3 (by positivity)
      _ = (25445030 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by rw [show (2 : ℚ) ^ 2 = (2 : ℚ) ^ 1 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq4 : (25445030 / 16777216 : ℚ) ^ 2 ≤ (19295501 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (96601 / 100000 : ℚ) ^ 16 ≤ (19295501 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by
    calc (96601 / 100000 : ℚ) ^ 16 = ((96601 / 100000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((25445030 / 16777216 : ℚ) / (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (25445030 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 2 := by rw [div_pow, ← pow_mul]
      _ ≤ ((19295501 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 2 := div_le_div_of_nonneg_right hsq4 (by positivity)
      _ = (19295501 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by rw [show (2 : ℚ) ^ 2 = (2 : ℚ) ^ 1 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq5 : (19295501 / 16777216 : ℚ) ^ 2 ≤ (22191785 / 16777216 : ℚ) := by norm_num
  have hp5 : (96601 / 100000 : ℚ) ^ 32 ≤ (22191785 / 16777216 : ℚ) / (2 : ℚ) ^ 2 := by
    calc (96601 / 100000 : ℚ) ^ 32 = ((96601 / 100000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((19295501 / 16777216 : ℚ) / (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (19295501 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 2 := by rw [div_pow, ← pow_mul]
      _ ≤ (22191785 / 16777216 : ℚ) / (2 : ℚ) ^ 2 := div_le_div_of_nonneg_right hsq5 (by positivity)
  have hsq6 : (22191785 / 16777216 : ℚ) ^ 2 ≤ (29353817 / 16777216 : ℚ) := by norm_num
  have hp6 : (96601 / 100000 : ℚ) ^ 64 ≤ (29353817 / 16777216 : ℚ) / (2 : ℚ) ^ 4 := by
    calc (96601 / 100000 : ℚ) ^ 64 = ((96601 / 100000 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22191785 / 16777216 : ℚ) / (2 : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (22191785 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 4 := by rw [div_pow, ← pow_mul]
      _ ≤ (29353817 / 16777216 : ℚ) / (2 : ℚ) ^ 4 := div_le_div_of_nonneg_right hsq6 (by positivity)
  have hsq7 : (29353817 / 16777216 : ℚ) ^ 2 ≤ (25679069 / 16777216 : ℚ) * 2 := by norm_num
  have hp7 : (96601 / 100000 : ℚ) ^ 128 ≤ (25679069 / 16777216 : ℚ) / (2 : ℚ) ^ 7 := by
    calc (96601 / 100000 : ℚ) ^ 128 = ((96601 / 100000 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((29353817 / 16777216 : ℚ) / (2 : ℚ) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (29353817 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 8 := by rw [div_pow, ← pow_mul]
      _ ≤ ((25679069 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 8 := div_le_div_of_nonneg_right hsq7 (by positivity)
      _ = (25679069 / 16777216 : ℚ) / (2 : ℚ) ^ 7 := by rw [show (2 : ℚ) ^ 8 = (2 : ℚ) ^ 7 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq8 : (25679069 / 16777216 : ℚ) ^ 2 ≤ (19652087 / 16777216 : ℚ) * 2 := by norm_num
  have hp8 : (96601 / 100000 : ℚ) ^ 256 ≤ (19652087 / 16777216 : ℚ) / (2 : ℚ) ^ 13 := by
    calc (96601 / 100000 : ℚ) ^ 256 = ((96601 / 100000 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((25679069 / 16777216 : ℚ) / (2 : ℚ) ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (25679069 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 14 := by rw [div_pow, ← pow_mul]
      _ ≤ ((19652087 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 14 := div_le_div_of_nonneg_right hsq8 (by positivity)
      _ = (19652087 / 16777216 : ℚ) / (2 : ℚ) ^ 13 := by rw [show (2 : ℚ) ^ 14 = (2 : ℚ) ^ 13 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq9 : (19652087 / 16777216 : ℚ) ^ 2 ≤ (23019584 / 16777216 : ℚ) := by norm_num
  have hp9 : (96601 / 100000 : ℚ) ^ 512 ≤ (23019584 / 16777216 : ℚ) / (2 : ℚ) ^ 26 := by
    calc (96601 / 100000 : ℚ) ^ 512 = ((96601 / 100000 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((19652087 / 16777216 : ℚ) / (2 : ℚ) ^ 13) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (19652087 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 26 := by rw [div_pow, ← pow_mul]
      _ ≤ (23019584 / 16777216 : ℚ) / (2 : ℚ) ^ 26 := div_le_div_of_nonneg_right hsq9 (by positivity)
  have hsq10 : (23019584 / 16777216 : ℚ) ^ 2 ≤ (31584576 / 16777216 : ℚ) := by norm_num
  have hp10 : (96601 / 100000 : ℚ) ^ 1024 ≤ (31584576 / 16777216 : ℚ) / (2 : ℚ) ^ 52 := by
    calc (96601 / 100000 : ℚ) ^ 1024 = ((96601 / 100000 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23019584 / 16777216 : ℚ) / (2 : ℚ) ^ 26) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (23019584 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 52 := by rw [div_pow, ← pow_mul]
      _ ≤ (31584576 / 16777216 : ℚ) / (2 : ℚ) ^ 52 := div_le_div_of_nonneg_right hsq10 (by positivity)
  have hsq11 : (31584576 / 16777216 : ℚ) ^ 2 ≤ (29730363 / 16777216 : ℚ) * 2 := by norm_num
  have hp11 : (96601 / 100000 : ℚ) ^ 2048 ≤ (29730363 / 16777216 : ℚ) / (2 : ℚ) ^ 103 := by
    calc (96601 / 100000 : ℚ) ^ 2048 = ((96601 / 100000 : ℚ) ^ 1024) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31584576 / 16777216 : ℚ) / (2 : ℚ) ^ 52) ^ 2 := pow_le_pow_left₀ (by positivity) hp10 2
      _ = (31584576 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 104 := by rw [div_pow, ← pow_mul]
      _ ≤ ((29730363 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 104 := div_le_div_of_nonneg_right hsq11 (by positivity)
      _ = (29730363 / 16777216 : ℚ) / (2 : ℚ) ^ 103 := by rw [show (2 : ℚ) ^ 104 = (2 : ℚ) ^ 103 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq12 : (29730363 / 16777216 : ℚ) ^ 2 ≤ (26342109 / 16777216 : ℚ) * 2 := by norm_num
  have hp12 : (96601 / 100000 : ℚ) ^ 4096 ≤ (26342109 / 16777216 : ℚ) / (2 : ℚ) ^ 205 := by
    calc (96601 / 100000 : ℚ) ^ 4096 = ((96601 / 100000 : ℚ) ^ 2048) ^ 2 := by rw [← pow_mul]
      _ ≤ ((29730363 / 16777216 : ℚ) / (2 : ℚ) ^ 103) ^ 2 := pow_le_pow_left₀ (by positivity) hp11 2
      _ = (29730363 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 206 := by rw [div_pow, ← pow_mul]
      _ ≤ ((26342109 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 206 := div_le_div_of_nonneg_right hsq12 (by positivity)
      _ = (26342109 / 16777216 : ℚ) / (2 : ℚ) ^ 205 := by rw [show (2 : ℚ) ^ 206 = (2 : ℚ) ^ 205 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq13 : (26342109 / 16777216 : ℚ) ^ 2 ≤ (20680032 / 16777216 : ℚ) * 2 := by norm_num
  have hp13 : (96601 / 100000 : ℚ) ^ 8192 ≤ (20680032 / 16777216 : ℚ) / (2 : ℚ) ^ 409 := by
    calc (96601 / 100000 : ℚ) ^ 8192 = ((96601 / 100000 : ℚ) ^ 4096) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26342109 / 16777216 : ℚ) / (2 : ℚ) ^ 205) ^ 2 := pow_le_pow_left₀ (by positivity) hp12 2
      _ = (26342109 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 410 := by rw [div_pow, ← pow_mul]
      _ ≤ ((20680032 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 410 := div_le_div_of_nonneg_right hsq13 (by positivity)
      _ = (20680032 / 16777216 : ℚ) / (2 : ℚ) ^ 409 := by rw [show (2 : ℚ) ^ 410 = (2 : ℚ) ^ 409 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hcm1 : (32413917 / 16777216 : ℚ) * (22191785 / 16777216 : ℚ) ≤ (21437487 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (96601 / 100000 : ℚ) ^ 33 ≤ (21437487 / 16777216 : ℚ) / (2 : ℚ) ^ 2 := by
    calc (96601 / 100000 : ℚ) ^ 33 = (96601 / 100000 : ℚ) ^ 1 * (96601 / 100000 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((32413917 / 16777216 : ℚ) / (2 : ℚ) ^ 1) * ((22191785 / 16777216 : ℚ) / (2 : ℚ) ^ 2) := mul_le_mul hp0 hp5 (by positivity) (by positivity)
      _ = ((32413917 / 16777216 : ℚ) * (22191785 / 16777216 : ℚ)) / (2 : ℚ) ^ 3 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ ((21437487 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 3 := div_le_div_of_nonneg_right hcm1 (by positivity)
      _ = (21437487 / 16777216 : ℚ) / (2 : ℚ) ^ 2 := by rw [show (2 : ℚ) ^ 3 = (2 : ℚ) ^ 2 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hcm2 : (21437487 / 16777216 : ℚ) * (29353817 / 16777216 : ℚ) ≤ (18753770 / 16777216 : ℚ) * 2 := by norm_num
  have hc2 : (96601 / 100000 : ℚ) ^ 97 ≤ (18753770 / 16777216 : ℚ) / (2 : ℚ) ^ 5 := by
    calc (96601 / 100000 : ℚ) ^ 97 = (96601 / 100000 : ℚ) ^ 33 * (96601 / 100000 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((21437487 / 16777216 : ℚ) / (2 : ℚ) ^ 2) * ((29353817 / 16777216 : ℚ) / (2 : ℚ) ^ 4) := mul_le_mul hc1 hp6 (by positivity) (by positivity)
      _ = ((21437487 / 16777216 : ℚ) * (29353817 / 16777216 : ℚ)) / (2 : ℚ) ^ 6 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ ((18753770 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 6 := div_le_div_of_nonneg_right hcm2 (by positivity)
      _ = (18753770 / 16777216 : ℚ) / (2 : ℚ) ^ 5 := by rw [show (2 : ℚ) ^ 6 = (2 : ℚ) ^ 5 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hcm3 : (18753770 / 16777216 : ℚ) * (19652087 / 16777216 : ℚ) ≤ (21967335 / 16777216 : ℚ) := by norm_num
  have hc3 : (96601 / 100000 : ℚ) ^ 353 ≤ (21967335 / 16777216 : ℚ) / (2 : ℚ) ^ 18 := by
    calc (96601 / 100000 : ℚ) ^ 353 = (96601 / 100000 : ℚ) ^ 97 * (96601 / 100000 : ℚ) ^ 256 := by rw [← pow_add]
      _ ≤ ((18753770 / 16777216 : ℚ) / (2 : ℚ) ^ 5) * ((19652087 / 16777216 : ℚ) / (2 : ℚ) ^ 13) := mul_le_mul hc2 hp8 (by positivity) (by positivity)
      _ = ((18753770 / 16777216 : ℚ) * (19652087 / 16777216 : ℚ)) / (2 : ℚ) ^ 18 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ (21967335 / 16777216 : ℚ) / (2 : ℚ) ^ 18 := div_le_div_of_nonneg_right hcm3 (by positivity)
  have hcm4 : (21967335 / 16777216 : ℚ) * (23019584 / 16777216 : ℚ) ≤ (30140812 / 16777216 : ℚ) := by norm_num
  have hc4 : (96601 / 100000 : ℚ) ^ 865 ≤ (30140812 / 16777216 : ℚ) / (2 : ℚ) ^ 44 := by
    calc (96601 / 100000 : ℚ) ^ 865 = (96601 / 100000 : ℚ) ^ 353 * (96601 / 100000 : ℚ) ^ 512 := by rw [← pow_add]
      _ ≤ ((21967335 / 16777216 : ℚ) / (2 : ℚ) ^ 18) * ((23019584 / 16777216 : ℚ) / (2 : ℚ) ^ 26) := mul_le_mul hc3 hp9 (by positivity) (by positivity)
      _ = ((21967335 / 16777216 : ℚ) * (23019584 / 16777216 : ℚ)) / (2 : ℚ) ^ 44 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ (30140812 / 16777216 : ℚ) / (2 : ℚ) ^ 44 := div_le_div_of_nonneg_right hcm4 (by positivity)
  have hcm5 : (30140812 / 16777216 : ℚ) * (29730363 / 16777216 : ℚ) ≤ (26705781 / 16777216 : ℚ) * 2 := by norm_num
  have hc5 : (96601 / 100000 : ℚ) ^ 2913 ≤ (26705781 / 16777216 : ℚ) / (2 : ℚ) ^ 146 := by
    calc (96601 / 100000 : ℚ) ^ 2913 = (96601 / 100000 : ℚ) ^ 865 * (96601 / 100000 : ℚ) ^ 2048 := by rw [← pow_add]
      _ ≤ ((30140812 / 16777216 : ℚ) / (2 : ℚ) ^ 44) * ((29730363 / 16777216 : ℚ) / (2 : ℚ) ^ 103) := mul_le_mul hc4 hp11 (by positivity) (by positivity)
      _ = ((30140812 / 16777216 : ℚ) * (29730363 / 16777216 : ℚ)) / (2 : ℚ) ^ 147 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ ((26705781 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 147 := div_le_div_of_nonneg_right hcm5 (by positivity)
      _ = (26705781 / 16777216 : ℚ) / (2 : ℚ) ^ 146 := by rw [show (2 : ℚ) ^ 147 = (2 : ℚ) ^ 146 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hcm6 : (26705781 / 16777216 : ℚ) * (20680032 / 16777216 : ℚ) ≤ (32918239 / 16777216 : ℚ) := by norm_num
  have hc6 : (96601 / 100000 : ℚ) ^ 11105 ≤ (32918239 / 16777216 : ℚ) / (2 : ℚ) ^ 555 := by
    calc (96601 / 100000 : ℚ) ^ 11105 = (96601 / 100000 : ℚ) ^ 2913 * (96601 / 100000 : ℚ) ^ 8192 := by rw [← pow_add]
      _ ≤ ((26705781 / 16777216 : ℚ) / (2 : ℚ) ^ 146) * ((20680032 / 16777216 : ℚ) / (2 : ℚ) ^ 409) := mul_le_mul hc5 hp13 (by positivity) (by positivity)
      _ = ((26705781 / 16777216 : ℚ) * (20680032 / 16777216 : ℚ)) / (2 : ℚ) ^ 555 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ (32918239 / 16777216 : ℚ) / (2 : ℚ) ^ 555 := div_le_div_of_nonneg_right hcm6 (by positivity)
  have hMlt : (32918239 / 16777216 : ℚ) < 2 := by norm_num
  have h2le : (2 : ℚ) ^ (554 + 1) ≤ (2 : ℚ) ^ 555 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfin : (32918239 / 16777216 : ℚ) / (2 : ℚ) ^ 555 < 1 / (2 : ℚ) ^ 554 := by
    calc (32918239 / 16777216 : ℚ) / (2 : ℚ) ^ 555
        < 2 / (2 : ℚ) ^ 555 := div_lt_div_of_pos_right hMlt (by positivity)
      _ ≤ 2 / (2 : ℚ) ^ (554 + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2le
      _ = 1 / (2 : ℚ) ^ 554 := by rw [pow_succ', ← div_div, div_self (by norm_num)]
  exact lt_of_le_of_lt hc6 hfin

private theorem pow_m_96601 : (2 : ℚ) ^ 554 * (96601 : ℚ) ^ 11105 < (100000 : ℚ) ^ 11105 := by
  have h1 := pow_pair_96601_11105
  have h2 : (2 : ℚ) ^ 554 * (96601 / 100000 : ℚ) ^ 11105 < 1 := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ 554 := by positivity
    have hmul := mul_lt_mul_of_pos_left h1 hpos
    rwa [mul_one_div_cancel hpos.ne'] at hmul
  rw [div_pow] at h2
  have hden : (0 : ℚ) < (100000 : ℚ) ^ 11105 := by positivity
  rwa [mul_div_assoc', div_lt_one hden] at h2

private theorem pow_half_99701_232 : 2 * 99701 ^ 232 < 100000 ^ 232 := by
  have h1 : (99701 / 100000 : ℚ) ^ 29 ≤ 91684 / 100000 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 8
  have h3 : (2 : ℚ) * (91684 / 100000 : ℚ) ^ 8 < 1 := by norm_num
  have h4 : (2 : ℚ) * (99701 / 100000 : ℚ) ^ 232 < 1 := by
    have heq : (99701 / 100000 : ℚ) ^ 232 = ((99701 / 100000 : ℚ) ^ 29) ^ 8 := by rw [← pow_mul]
    rw [heq]; linarith
  rw [div_pow] at h4
  have hden : (0 : ℚ) < (100000 : ℚ) ^ 232 := by positivity
  have h5 : (2 : ℚ) * (99701 : ℚ) ^ 232 < (100000 : ℚ) ^ 232 := by
    rwa [mul_div_assoc', div_lt_one hden] at h4
  exact_mod_cast h5

private theorem pow_7_5_35 : (7 / 5 : ℚ) ^ 35 ≤ (2 : ℚ) ^ 17 := by
  have h1 : (7 / 5 : ℚ) ^ 7 ≤ 1055 / 100 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 5
  have h3 : (1055 / 100 : ℚ) ^ 5 ≤ (2 : ℚ) ^ 17 := by norm_num
  calc (7 / 5 : ℚ) ^ 35 = ((7 / 5 : ℚ) ^ 7) ^ 5 := by rw [← pow_mul]
    _ ≤ (1055 / 100 : ℚ) ^ 5 := h2
    _ ≤ (2 : ℚ) ^ 17 := h3

private theorem pow_alpha_1023 : (13406 / 10000 : ℚ) ^ 1023 ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := by
  have hp0 : (13406 / 10000 : ℚ) ^ 1 ≤ (22491536 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by norm_num
  have hsq1 : (22491536 / 16777216 : ℚ) ^ 2 ≤ (30152154 / 16777216 : ℚ) := by norm_num
  have hp1 : (13406 / 10000 : ℚ) ^ 2 ≤ (30152154 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by
    calc (13406 / 10000 : ℚ) ^ 2 = ((13406 / 10000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22491536 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (22491536 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ (30152154 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
  have hsq2 : (30152154 / 16777216 : ℚ) ^ 2 ≤ (27094853 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (13406 / 10000 : ℚ) ^ 4 ≤ (27094853 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (13406 / 10000 : ℚ) ^ 4 = ((13406 / 10000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30152154 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (30152154 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27094853 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (27094853 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (27094853 / 16777216 : ℚ) ^ 2 ≤ (21878811 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (13406 / 10000 : ℚ) ^ 8 ≤ (21878811 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (13406 / 10000 : ℚ) ^ 8 = ((13406 / 10000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27094853 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (27094853 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((21878811 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (21878811 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (21878811 / 16777216 : ℚ) ^ 2 ≤ (28531693 / 16777216 : ℚ) := by norm_num
  have hp4 : (13406 / 10000 : ℚ) ^ 16 ≤ (28531693 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (13406 / 10000 : ℚ) ^ 16 = ((13406 / 10000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21878811 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (21878811 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ (28531693 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
  have hsq5 : (28531693 / 16777216 : ℚ) ^ 2 ≤ (24260805 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (13406 / 10000 : ℚ) ^ 32 ≤ (24260805 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by
    calc (13406 / 10000 : ℚ) ^ 32 = ((13406 / 10000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28531693 / 16777216 : ℚ) * (2 : ℚ) ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (28531693 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 12 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((24260805 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (24260805 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (24260805 / 16777216 : ℚ) ^ 2 ≤ (17541250 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (13406 / 10000 : ℚ) ^ 64 ≤ (17541250 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by
    calc (13406 / 10000 : ℚ) ^ 64 = ((13406 / 10000 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((24260805 / 16777216 : ℚ) * (2 : ℚ) ^ 13) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (24260805 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 26 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((17541250 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
      _ = (17541250 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by rw [mul_assoc, ← pow_succ']
  have hsq7 : (17541250 / 16777216 : ℚ) ^ 2 ≤ (18340079 / 16777216 : ℚ) := by norm_num
  have hp7 : (13406 / 10000 : ℚ) ^ 128 ≤ (18340079 / 16777216 : ℚ) * (2 : ℚ) ^ 54 := by
    calc (13406 / 10000 : ℚ) ^ 128 = ((13406 / 10000 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((17541250 / 16777216 : ℚ) * (2 : ℚ) ^ 27) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (17541250 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 54 := by rw [mul_pow, ← pow_mul]
      _ ≤ (18340079 / 16777216 : ℚ) * (2 : ℚ) ^ 54 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
  have hsq8 : (18340079 / 16777216 : ℚ) ^ 2 ≤ (20048529 / 16777216 : ℚ) := by norm_num
  have hp8 : (13406 / 10000 : ℚ) ^ 256 ≤ (20048529 / 16777216 : ℚ) * (2 : ℚ) ^ 108 := by
    calc (13406 / 10000 : ℚ) ^ 256 = ((13406 / 10000 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18340079 / 16777216 : ℚ) * (2 : ℚ) ^ 54) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (18340079 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 108 := by rw [mul_pow, ← pow_mul]
      _ ≤ (20048529 / 16777216 : ℚ) * (2 : ℚ) ^ 108 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
  have hsq9 : (20048529 / 16777216 : ℚ) ^ 2 ≤ (23957701 / 16777216 : ℚ) := by norm_num
  have hp9 : (13406 / 10000 : ℚ) ^ 512 ≤ (23957701 / 16777216 : ℚ) * (2 : ℚ) ^ 216 := by
    calc (13406 / 10000 : ℚ) ^ 512 = ((13406 / 10000 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((20048529 / 16777216 : ℚ) * (2 : ℚ) ^ 108) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (20048529 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 216 := by rw [mul_pow, ← pow_mul]
      _ ≤ (23957701 / 16777216 : ℚ) * (2 : ℚ) ^ 216 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
  have hcm1 : (22491536 / 16777216 : ℚ) * (30152154 / 16777216 : ℚ) ≤ (20210990 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (13406 / 10000 : ℚ) ^ 3 ≤ (20210990 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (13406 / 10000 : ℚ) ^ 3 = (13406 / 10000 : ℚ) ^ 1 * (13406 / 10000 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ ((22491536 / 16777216 : ℚ) * (2 : ℚ) ^ 0) * ((30152154 / 16777216 : ℚ) * (2 : ℚ) ^ 0) := mul_le_mul hp0 hp1 (by positivity) (by positivity)
      _ = ((22491536 / 16777216 : ℚ) * (30152154 / 16777216 : ℚ)) * (2 : ℚ) ^ 0 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((20210990 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ = (20210990 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hcm2 : (20210990 / 16777216 : ℚ) * (27094853 / 16777216 : ℚ) ≤ (32640327 / 16777216 : ℚ) := by norm_num
  have hc2 : (13406 / 10000 : ℚ) ^ 7 ≤ (32640327 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := by
    calc (13406 / 10000 : ℚ) ^ 7 = (13406 / 10000 : ℚ) ^ 3 * (13406 / 10000 : ℚ) ^ 4 := by rw [← pow_add]
      _ ≤ ((20210990 / 16777216 : ℚ) * (2 : ℚ) ^ 1) * ((27094853 / 16777216 : ℚ) * (2 : ℚ) ^ 1) := mul_le_mul hc1 hp2 (by positivity) (by positivity)
      _ = ((20210990 / 16777216 : ℚ) * (27094853 / 16777216 : ℚ)) * (2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (32640327 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hcm2 (by positivity)
  have hcm3 : (32640327 / 16777216 : ℚ) * (21878811 / 16777216 : ℚ) ≤ (21282779 / 16777216 : ℚ) * 2 := by norm_num
  have hc3 : (13406 / 10000 : ℚ) ^ 15 ≤ (21282779 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (13406 / 10000 : ℚ) ^ 15 = (13406 / 10000 : ℚ) ^ 7 * (13406 / 10000 : ℚ) ^ 8 := by rw [← pow_add]
      _ ≤ ((32640327 / 16777216 : ℚ) * (2 : ℚ) ^ 2) * ((21878811 / 16777216 : ℚ) * (2 : ℚ) ^ 3) := mul_le_mul hc2 hp3 (by positivity) (by positivity)
      _ = ((32640327 / 16777216 : ℚ) * (21878811 / 16777216 : ℚ)) * (2 : ℚ) ^ 5 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((21282779 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 5 := mul_le_mul_of_nonneg_right hcm3 (by positivity)
      _ = (21282779 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by rw [mul_assoc, ← pow_succ']
  have hcm4 : (21282779 / 16777216 : ℚ) * (28531693 / 16777216 : ℚ) ≤ (18096975 / 16777216 : ℚ) * 2 := by norm_num
  have hc4 : (13406 / 10000 : ℚ) ^ 31 ≤ (18096975 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by
    calc (13406 / 10000 : ℚ) ^ 31 = (13406 / 10000 : ℚ) ^ 15 * (13406 / 10000 : ℚ) ^ 16 := by rw [← pow_add]
      _ ≤ ((21282779 / 16777216 : ℚ) * (2 : ℚ) ^ 6) * ((28531693 / 16777216 : ℚ) * (2 : ℚ) ^ 6) := mul_le_mul hc3 hp4 (by positivity) (by positivity)
      _ = ((21282779 / 16777216 : ℚ) * (28531693 / 16777216 : ℚ)) * (2 : ℚ) ^ 12 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((18096975 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hcm4 (by positivity)
      _ = (18096975 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by rw [mul_assoc, ← pow_succ']
  have hcm5 : (18096975 / 16777216 : ℚ) * (24260805 / 16777216 : ℚ) ≤ (26169252 / 16777216 : ℚ) := by norm_num
  have hc5 : (13406 / 10000 : ℚ) ^ 63 ≤ (26169252 / 16777216 : ℚ) * (2 : ℚ) ^ 26 := by
    calc (13406 / 10000 : ℚ) ^ 63 = (13406 / 10000 : ℚ) ^ 31 * (13406 / 10000 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((18096975 / 16777216 : ℚ) * (2 : ℚ) ^ 13) * ((24260805 / 16777216 : ℚ) * (2 : ℚ) ^ 13) := mul_le_mul hc4 hp5 (by positivity) (by positivity)
      _ = ((18096975 / 16777216 : ℚ) * (24260805 / 16777216 : ℚ)) * (2 : ℚ) ^ 26 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (26169252 / 16777216 : ℚ) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hcm5 (by positivity)
  have hcm6 : (26169252 / 16777216 : ℚ) * (17541250 / 16777216 : ℚ) ≤ (27361000 / 16777216 : ℚ) := by norm_num
  have hc6 : (13406 / 10000 : ℚ) ^ 127 ≤ (27361000 / 16777216 : ℚ) * (2 : ℚ) ^ 53 := by
    calc (13406 / 10000 : ℚ) ^ 127 = (13406 / 10000 : ℚ) ^ 63 * (13406 / 10000 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((26169252 / 16777216 : ℚ) * (2 : ℚ) ^ 26) * ((17541250 / 16777216 : ℚ) * (2 : ℚ) ^ 27) := mul_le_mul hc5 hp6 (by positivity) (by positivity)
      _ = ((26169252 / 16777216 : ℚ) * (17541250 / 16777216 : ℚ)) * (2 : ℚ) ^ 53 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (27361000 / 16777216 : ℚ) * (2 : ℚ) ^ 53 := mul_le_mul_of_nonneg_right hcm6 (by positivity)
  have hcm7 : (27361000 / 16777216 : ℚ) * (18340079 / 16777216 : ℚ) ≤ (29909784 / 16777216 : ℚ) := by norm_num
  have hc7 : (13406 / 10000 : ℚ) ^ 255 ≤ (29909784 / 16777216 : ℚ) * (2 : ℚ) ^ 107 := by
    calc (13406 / 10000 : ℚ) ^ 255 = (13406 / 10000 : ℚ) ^ 127 * (13406 / 10000 : ℚ) ^ 128 := by rw [← pow_add]
      _ ≤ ((27361000 / 16777216 : ℚ) * (2 : ℚ) ^ 53) * ((18340079 / 16777216 : ℚ) * (2 : ℚ) ^ 54) := mul_le_mul hc6 hp7 (by positivity) (by positivity)
      _ = ((27361000 / 16777216 : ℚ) * (18340079 / 16777216 : ℚ)) * (2 : ℚ) ^ 107 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (29909784 / 16777216 : ℚ) * (2 : ℚ) ^ 107 := mul_le_mul_of_nonneg_right hcm7 (by positivity)
  have hcm8 : (29909784 / 16777216 : ℚ) * (20048529 / 16777216 : ℚ) ≤ (17870879 / 16777216 : ℚ) * 2 := by norm_num
  have hc8 : (13406 / 10000 : ℚ) ^ 511 ≤ (17870879 / 16777216 : ℚ) * (2 : ℚ) ^ 216 := by
    calc (13406 / 10000 : ℚ) ^ 511 = (13406 / 10000 : ℚ) ^ 255 * (13406 / 10000 : ℚ) ^ 256 := by rw [← pow_add]
      _ ≤ ((29909784 / 16777216 : ℚ) * (2 : ℚ) ^ 107) * ((20048529 / 16777216 : ℚ) * (2 : ℚ) ^ 108) := mul_le_mul hc7 hp8 (by positivity) (by positivity)
      _ = ((29909784 / 16777216 : ℚ) * (20048529 / 16777216 : ℚ)) * (2 : ℚ) ^ 215 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((17870879 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 215 := mul_le_mul_of_nonneg_right hcm8 (by positivity)
      _ = (17870879 / 16777216 : ℚ) * (2 : ℚ) ^ 216 := by rw [mul_assoc, ← pow_succ']
  have hcm9 : (17870879 / 16777216 : ℚ) * (23957701 / 16777216 : ℚ) ≤ (25519442 / 16777216 : ℚ) := by norm_num
  have hc9 : (13406 / 10000 : ℚ) ^ 1023 ≤ (25519442 / 16777216 : ℚ) * (2 : ℚ) ^ 432 := by
    calc (13406 / 10000 : ℚ) ^ 1023 = (13406 / 10000 : ℚ) ^ 511 * (13406 / 10000 : ℚ) ^ 512 := by rw [← pow_add]
      _ ≤ ((17870879 / 16777216 : ℚ) * (2 : ℚ) ^ 216) * ((23957701 / 16777216 : ℚ) * (2 : ℚ) ^ 216) := mul_le_mul hc8 hp9 (by positivity) (by positivity)
      _ = ((17870879 / 16777216 : ℚ) * (23957701 / 16777216 : ℚ)) * (2 : ℚ) ^ 432 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (25519442 / 16777216 : ℚ) * (2 : ℚ) ^ 432 := mul_le_mul_of_nonneg_right hcm9 (by positivity)
  have hcr4 : (25519442 / 16777216 : ℚ) * (2 : ℚ) ^ 0 ≤ (18631925 / 16777216 : ℚ) ^ 4 := by norm_num
  have h4 : (25519442 / 16777216 : ℚ) * (2 : ℚ) ^ 432 ≤ ((18631925 / 16777216 : ℚ) * (2 : ℚ) ^ 108) ^ 4 := by
    calc (25519442 / 16777216 : ℚ) * (2 : ℚ) ^ 432
        = ((25519442 / 16777216 : ℚ) * (2 : ℚ) ^ 0) * ((2 : ℚ) ^ 108) ^ 4 := by rw [mul_assoc, ← pow_mul, ← pow_add]
      _ ≤ (18631925 / 16777216 : ℚ) ^ 4 * ((2 : ℚ) ^ 108) ^ 4 := mul_le_mul_of_nonneg_right hcr4 (by positivity)
      _ = ((18631925 / 16777216 : ℚ) * (2 : ℚ) ^ 108) ^ 4 := by rw [← mul_pow]
  have hg : (18631925 / 16777216 : ℚ) * (2 : ℚ) ^ 108 ≤ (gammaNumerator : ℚ) / (gammaDenominator : ℚ) := by
    unfold gammaNumerator gammaDenominator
    have h2q : (2 : ℚ) ^ 108 = (2 : ℚ) ^ 12 * ((2 : ℚ) ^ 32) ^ 3 := by rw [← pow_mul, ← pow_add]
    rw [h2q]
    norm_num
  exact (hc9.trans h4).trans (pow_le_pow_left₀ (by positivity) hg 4)

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem hP_big_n : (7 : ℚ) ^ 1024 * 1000000 ≤ (2 : ℚ) ^ 3584 := by
  calc (7 : ℚ) ^ 1024 * 1000000
      ≤ (2 : ℚ) ^ 2875 * (2 : ℚ) ^ 20 := mul_le_mul pow_7_1024 (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 2895 := by rw [← pow_add]
    _ ≤ (2 : ℚ) ^ 3584 := q_pow2_le (by decide)

private theorem hP_unred_n : 7000 * (9 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) ≤ (2 : ℚ) ^ 3584 := by
  push_cast
  calc 7000 * (9 : ℚ) ^ 1024 * (2 : ℚ) ^ 283
      ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 3247 * (2 : ℚ) ^ 283 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_9_1024 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 3543 := by rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 3584 := q_pow2_le (by decide)

private def fpParams_s1 : FPParams where
  delta_num := 966
  alpha := 7 / 5
  M_sq_0 := (2 : ℚ) ^ 554
  S1_nat := 2 ^ 283
  d_swap_num := 96601
  d_swap_den := 100000
  e_half := 21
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
  hdelta_lt63 := by decide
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
  hP_big := hP_big_n
  hP_unred := hP_unred_n
  halpha_def := by unfold FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_96601_21
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 5 - 1 = 319 by decide]
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 283 < 319))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 5 + 1) - 1 = 703 by decide]
    have hnat : 1024 * (2 ^ 283) ^ 2 < 2 ^ 703 := by
      calc 1024 * (2 ^ 283) ^ 2 ≤ 2 ^ 10 * (2 ^ 283) ^ 2 :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 703 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (76 - 56) - 1 = 1279 by decide]
    have hnat : 1024 * (2 ^ 283) ^ 2 < 2 ^ 1279 := by
      calc 1024 * (2 ^ 283) ^ 2 ≤ 2 ^ 10 * (2 ^ 283) ^ 2 :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 1279 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 3584 < (2 : ℚ) ^ 4863
    push_cast
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 3584
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 3584 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4163 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 4863 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) < (2 : ℚ) ^ 1535
    push_cast
    calc 3 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 283
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 964 * (2 : ℚ) ^ 283 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_1024 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1249 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1535 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 1535
    push_cast
    calc 6 * (48 / 25 : ℚ) ^ 1024 * ((2 : ℚ) ^ 283) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 964 * (2 : ℚ) ^ 566 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_1024 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1533 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1535 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) * (2 : ℚ) ^ 3584 < (2 : ℚ) ^ 4863
    push_cast
    calc 3 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 3584
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 964 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 3584 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_1024 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4833 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 4863 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) * (2 : ℚ) ^ 3584 < (2 : ℚ) ^ 4863
    push_cast
    calc 6 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 3584
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 964 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 3584 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_1024 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4834 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 4863 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 3584 < (2 : ℚ) ^ 3647
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 3584 * (1000 : ℚ) < (2 : ℚ) ^ 4863
    push_cast
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 3584 * (1000 : ℚ)
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 3584 * (2 : ℚ) ^ 10 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 4173 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 4863 := q_pow2_lt (by decide)

private def fpParams_s2 : FPParams :=
  { fpParams_s1 with
    delta_num := 997
    alpha := 13406 / 10000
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
  | zero => intro ptr; simp [getS, getU, decodeSigned]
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

private theorem entryBits_le_b {p : Nat} (hp : p ≤ 1024) : riscvDimensionEntryBits p ≤ 272 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 256 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 1024) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 5 := by
  have hb := entryBits_le_b hp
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
  have hb := entryBits_le_b hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 360400000000000000000000000000000 := by
    unfold gammaNumerator gammaDenominator; decide
  have hlog : (360400000000000000000000000000000 : Nat).log2 = 108 := by
    rw [Nat.log2_eq_iff (by decide)]
    constructor
    · have h : (2 : Nat) ^ 108 = 2 ^ 12 * (2 ^ 32) ^ 3 := by rw [← pow_mul, ← pow_add]
      rw [h]; norm_num
    · have h : (2 : Nat) ^ (108 + 1) = 2 ^ 13 * (2 ^ 32) ^ 3 := by rw [← pow_mul, ← pow_add]
      rw [h]; norm_num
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

private theorem mkFPLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpn : p ≤ 1024) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ lay : FPLayout regions k inL outL,
      lay.inBase = DIMENSION_INPUT_BASE ∧
      lay.outBase = regions.output.1 ∧
      lay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hkn : k ≤ 1024 := hkp.trans hpn
  have hinB := inputLimbs_bounds hpn
  have houtB := outputLimbs_bounds hpn
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hkn hkn
  have htri : k * (k - 1) / 2 ≤ 1024 * 1023 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkn (by omega))
  have hin_words : k * k * inL ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 1024 * 7 := Nat.mul_le_mul hkn houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (5652 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 7)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let scrWords := 32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 1024 * 1024 * FP_L_B + 1024 * FP_L_BTMP +
      3 * 1024 * FP_L_W + (1024 * 1023 / 2) * FP_L_MU := by
    dsimp only [scrWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hkn
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 1024 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (32 + 21 * FP_L_W + 1024 * 1024 * FP_L_B + 1024 * FP_L_BTMP +
        3 * 1024 * FP_L_W + (1024 * 1023 / 2) * FP_L_MU) +
        (33 * 64 + 8 * (5652 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 7))) ≤ spaceBound := by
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
    hkN := hkn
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
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) (hk2 : 2 ≤ k) :
    (96601 : ℚ) ^ (11105 * (k * (k - 1) / 2)) * (lllPhi (gramMat B0) : ℚ) <
      (100000 : ℚ) ^ (11105 * (k * (k - 1) / 2)) := by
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
  have hphi_le : (lllPhi (gramMat B0) : ℚ) ≤ (2 : ℚ) ^ (554 * (k * (k - 1) / 2)) := by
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
    exact h1
  set E := k * (k - 1) / 2
  have hE_pos : 1 ≤ E := by
    have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
    dsimp only [E]; omega
  have hpow_lt : ((2 : ℚ) ^ 554 * (96601 : ℚ) ^ 11105) ^ E < ((100000 : ℚ) ^ 11105) ^ E :=
    pow_lt_pow_left₀ pow_m_96601 (by positivity) (by omega)
  have hL : (96601 : ℚ) ^ (11105 * E) * (2 : ℚ) ^ (554 * E) = ((2 : ℚ) ^ 554 * (96601 : ℚ) ^ 11105) ^ E := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hR : (100000 : ℚ) ^ (11105 * E) = ((100000 : ℚ) ^ 11105) ^ E := by rw [← pow_mul]
  have hmul : (96601 : ℚ) ^ (11105 * E) * (lllPhi (gramMat B0) : ℚ) ≤
      (96601 : ℚ) ^ (11105 * E) * (2 : ℚ) ^ (554 * E) :=
    mul_le_mul_of_nonneg_left hphi_le (by positivity)
  rw [hL] at hmul
  rw [hR]
  exact lt_of_le_of_lt hmul hpow_lt

private def maxSwaps2Of (k : Nat) : Nat :=
  232 * 17 * ((k * (k * k - 1) / 6 + 34) / 35)

private theorem stage2_progressive_bound {k : Nat} (B0 : Fin k → Fin k → Int) (hk2 : 2 ≤ k) :
    ∀ B1 : Fin k → Fin k → Int,
      SameRowLat B1 B0 → (Matrix.of B1).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ fpParams_s1.alpha * gsSqQ B1 (a + 1) (by omega)) →
      ∃ phiMin : ℚ, 0 < phiMin ∧
        (∀ B' : Fin k → Fin k → Int, SameRowLat B' B1 → (Matrix.of B').det ≠ 0 →
          phiMin ≤ (lllPhi (gramMat B') : ℚ)) ∧
        (fpParams_s2.d_swap_num : ℚ) ^ maxSwaps2Of k * (lllPhi (gramMat B1) : ℚ) <
          (fpParams_s2.d_swap_den : ℚ) ^ maxSwaps2Of k * phiMin := by
  intro B1 _ hdet1 hlov1
  set M := k * (k * k - 1) / 6
  set Q := (M + 34) / 35
  have hM_pos : 1 ≤ M := by
    have hkk : 6 ≤ k * (k * k - 1) := by
      have h1 : 4 ≤ k * k := Nat.mul_le_mul hk2 hk2
      have h2 : 3 ≤ k * k - 1 := by omega
      exact (show 6 = 2 * 3 by decide) ▸ Nat.mul_le_mul hk2 h2
    dsimp only [M]; omega
  have hQ_pos : 1 ≤ Q := by dsimp only [Q]; omega
  have hM_le : M ≤ 35 * Q := by dsimp only [Q]; omega
  have hphi1_pos : (0 : ℚ) < (lllPhi (gramMat B1) : ℚ) := by exact_mod_cast lllPhi_pos B1 hdet1
  have ha_pos : (0 : ℚ) < (7 / 5 : ℚ) ^ M := by positivity
  let phiMin : ℚ := (lllPhi (gramMat B1) : ℚ) / (7 / 5 : ℚ) ^ M
  refine ⟨phiMin, div_pos hphi1_pos ha_pos, ?_, ?_⟩
  · intro B' hlat' hdet'
    have hrat := lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz B1 B' hdet1 hdet' hlat'
      (by norm_num : (1 : ℚ) ≤ 7 / 5) (by simpa [fpParams_s1] using hlov1)
    dsimp only [phiMin]
    rw [div_le_iff₀ ha_pos]
    simpa [M, mul_comm] using hrat
  · have h75_le : (7 / 5 : ℚ) ^ M ≤ (2 : ℚ) ^ (17 * Q) := by
      calc (7 / 5 : ℚ) ^ M ≤ (7 / 5 : ℚ) ^ (35 * Q) := pow_le_pow_right₀ (by norm_num) hM_le
        _ = ((7 / 5 : ℚ) ^ 35) ^ Q := by rw [pow_mul]
        _ ≤ ((2 : ℚ) ^ 17) ^ Q := pow_le_pow_left₀ (by positivity) pow_7_5_35 Q
        _ = (2 : ℚ) ^ (17 * Q) := by rw [← pow_mul]
    have hstep : (2 : ℚ) * (99701 : ℚ) ^ 232 < (100000 : ℚ) ^ 232 := by exact_mod_cast pow_half_99701_232
    have hpow_lt : ((2 : ℚ) * (99701 : ℚ) ^ 232) ^ (17 * Q) < ((100000 : ℚ) ^ 232) ^ (17 * Q) :=
      pow_lt_pow_left₀ hstep (by positivity) (by omega)
    have hL : (99701 : ℚ) ^ (232 * (17 * Q)) * (2 : ℚ) ^ (17 * Q) = ((2 : ℚ) * (99701 : ℚ) ^ 232) ^ (17 * Q) := by
      rw [mul_pow, ← pow_mul, mul_comm]
    have hR : (100000 : ℚ) ^ (232 * (17 * Q)) = ((100000 : ℚ) ^ 232) ^ (17 * Q) := by rw [← pow_mul]
    have hms_eq : maxSwaps2Of k = 232 * (17 * Q) := by unfold maxSwaps2Of; dsimp only [Q, M]; ring
    have hmain : (99701 : ℚ) ^ maxSwaps2Of k * (7 / 5 : ℚ) ^ M < (100000 : ℚ) ^ maxSwaps2Of k := by
      rw [hms_eq, hR]
      have hmul := mul_le_mul_of_nonneg_left h75_le (by positivity : (0 : ℚ) ≤ (99701 : ℚ) ^ (232 * (17 * Q)))
      rw [hL] at hmul
      exact lt_of_le_of_lt hmul hpow_lt
    have hfin := mul_lt_mul_of_pos_right hmain (div_pos hphi1_pos ha_pos)
    have heqL : (99701 : ℚ) ^ maxSwaps2Of k * (7 / 5 : ℚ) ^ M * ((lllPhi (gramMat B1) : ℚ) / (7 / 5 : ℚ) ^ M) =
        (99701 : ℚ) ^ maxSwaps2Of k * (lllPhi (gramMat B1) : ℚ) := by
      field_simp [ha_pos.ne']
    rw [heqL] at hfin
    simpa [fpParams_s2, phiMin] using hfin

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ 1024)
    (basis : Basis k) (hdet : basis.det ≠ 0) (Bf : Fin k → Fin k → Int)
    (hlat : SameRowLat Bf (fun r c => basis c r)) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams_s2.alpha * gsSqQ Bf (a + 1) (by omega)) :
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
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 fpParams_s2.halpha_ge hlov
  rw [hgs0] at hlll
  simp only [Rat.cast_intCast] at hlll
  rw [hdet_sq] at hlll
  have hsq2 : ((squaredNorm v : ℝ) ^ k) ^ 2 ≤
      (((fpParams_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hsq_nn k) hlll 2
  have h2even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have halpha_k : ((fpParams_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤
      (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k := by
    rw [← pow_mul, mul_comm (k * (k - 1) / 2) 2, h2even, mul_comm k (k - 1), pow_mul]
    have h1 : (fpParams_s2.alpha : ℝ) ^ (k - 1) ≤ (fpParams_s2.alpha : ℝ) ^ 1023 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams_s2.halpha_ge) (by omega)
    have h2 : (fpParams_s2.alpha : ℝ) ^ 1023 ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4 := by
      have hq := pow_alpha_1023
      have hR := Rat.cast_le (K := ℝ).mpr hq
      simpa [fpParams_s2] using hR
    have halpha_nn : (0 : ℝ) ≤ (fpParams_s2.alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (fpParams_s2.alpha : ℝ) := by exact_mod_cast fpParams_s2.halpha_ge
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
        ≤ (((fpParams_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 := hsq2
      _ = ((fpParams_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((|basis.det| : ℝ) ^ 2) ^ 2 := by rw [mul_pow]
      _ ≤ (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right halpha_k (by positivity)
  have h4k_ne : 4 * k ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) h4k_ne).mp hpow4k

private theorem cyMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpn : p ≤ 1024) :
    cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * (11105 * (k * (k - 1) / 2)) + k) (2 * maxSwaps2Of k + k) + 1 ≤ cycleBound := by
  have hkn : k ≤ 1024 := hkp.trans hpn
  have hinB : inputLimbs p ≤ 5 := (inputLimbs_bounds hpn).2
  have houtB : outputLimbs p gammaNumerator gammaDenominator ≤ 7 := (outputLimbs_bounds hpn).2
  have htri : k * (k - 1) / 2 ≤ 1024 * 1023 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkn (by omega))
  have hcub : k * (k * k - 1) / 6 ≤ 1024 * (1024 * 1024 - 1) / 6 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkn (Nat.sub_le_sub_right (Nat.mul_le_mul hkn hkn) 1))
  have hms2 : maxSwaps2Of k ≤ maxSwaps2Of 1024 := by
    unfold maxSwaps2Of
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
  have hIters1 : 2 * (11105 * (k * (k - 1) / 2)) + k ≤ 2 * (11105 * (1024 * 1023 / 2)) + 1024 := by omega
  have hIters2 : 2 * maxSwaps2Of k + k ≤ 2 * maxSwaps2Of 1024 + 1024 := by omega
  have hgram : cyFPGram k ≤ cyFPGram 1024 := by
    unfold cyFPGram; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hkn) _) _
  have hchol : cyFPChol k ≤ cyFPChol 1024 := by
    unfold cyFPChol cyFPCholOuter
    have h1 := Nat.mul_le_mul_right cyFPCholInner hkn
    have h2 : cyFPCholOuter k ≤ cyFPCholOuter 1024 := by unfold cyFPCholOuter; omega
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) h2) _
  have hsr : cyFPSR k ≤ cyFPSR 1024 := by
    have h1 : cyFPUpdb k ≤ cyFPUpdb 1024 := by unfold cyFPUpdb; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkn) _
    have h2 : cyFPUpdm k ≤ cyFPUpdm 1024 := by unfold cyFPUpdm; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkn) _
    unfold cyFPSR
    exact Nat.add_le_add_left (Nat.mul_le_mul hkn (by omega)) _
  have hiter : cyIter k ≤ cyIter 1024 := by
    have h1 : cyFPLdtmp k ≤ cyFPLdtmp 1024 := by unfold cyFPLdtmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkn) _
    have h2 : cyFPSttmp k ≤ cyFPSttmp 1024 := by unfold cyFPSttmp; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkn) _
    have h3 : cyLov k ≤ cyLov 1024 := by unfold cyLov; omega
    have h4 : cySwap k ≤ cySwap 1024 := by
      unfold cySwap
      have := Nat.mul_le_mul_right FP_L_B hkn; omega
    have h5 : cyPass k ≤ cyPass 1024 := by
      unfold cyPass
      have := Nat.mul_le_mul_right (25 + (7 + 9 * FP_L_W)) hkn; omega
    unfold cyIter; omega
  have hmain_mono : cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * (11105 * (k * (k - 1) / 2)) + k) (2 * maxSwaps2Of k + k) ≤
      cyMain 1024 5 7 (2 * (11105 * (1024 * 1023 / 2)) + 1024) (2 * maxSwaps2Of 1024 + 1024) := by
    unfold cyMain cyFPLLL
    have h1 : max (inputLimbs p) FP_L_B ≤ max 5 FP_L_B := max_le_max_right _ hinB
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 7 := max_le_max_left _ houtB
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 1024 * (30 + (7 + 9 * max 5 FP_L_B)) :=
      Nat.mul_le_mul hkn (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        1024 * (15 + 1024 * (30 + (7 + 9 * max 5 FP_L_B))) := Nat.mul_le_mul hkn (by omega)
    have h5a : (2 * (11105 * (k * (k - 1) / 2)) + k) * cyIter k ≤
        (2 * (11105 * (1024 * 1023 / 2)) + 1024) * cyIter 1024 := Nat.mul_le_mul hIters1 hiter
    have h5b : (2 * maxSwaps2Of k + k) * cyIter k ≤
        (2 * maxSwaps2Of 1024 + 1024) * cyIter 1024 := Nat.mul_le_mul hIters2 hiter
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        1024 * (20 + (7 + 9 * max FP_L_B 7)) := Nat.mul_le_mul hkn (by omega)
    omega
  have hn_le : cyMain 1024 5 7 (2 * (11105 * (1024 * 1023 / 2)) + 1024) (2 * maxSwaps2Of 1024 + 1024) + 1 ≤ cycleBound := by
    unfold cyMain cyFPLLL cyIter cyLov cySwap cyPass cyFPSR cyFPUpdb cyFPUpdm cyFPLdtmp cyFPSttmp
      cyFPChol cyFPCholOuter cyFPCholInner cyFPGram cyFPGramStep maxSwaps2Of
      FP_P_WORDS FP_L_B FP_L_BTMP FP_L_W cycleBound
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
  have hkn : k ≤ 1024 := hkp.trans hpn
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
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams_s1.M_sq_0 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits := entryBits_le_b hpn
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
      have : k ≤ 2 ^ 10 := hkn.trans (by decide)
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
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams_s2.alpha * gsSqQ Bf (a + 1) (by omega)) →
      ∀ c : Fin k, -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ Bf ⟨0, by omega⟩ c ∧
        Bf ⟨0, by omega⟩ c < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
    intro Bf hlat hdetf hlov c
    have hhb := hermite_bound_from_lll hk hkn basis hdet Bf hlat hdetf hlov
    have hfits := hermite_output_fits hk hkp (by omega : p ≤ 1024) (by unfold gammaDenominator; decide)
      ⟨hdet, hfit⟩ hhb c
    have habs : |Bf ⟨0, by omega⟩ c| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hfits
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨sf, Bf, rMain, hfetch, hx5, hx10, hlatf, hdetf, hlovf, hout_f⟩ :=
    run_fplll_main lay fpParams_s1 fpParams_s2 B0 (s0 := s0)
      (maxSwaps1 := 11105 * (k * (k - 1) / 2)) (maxSwaps2 := maxSwaps2Of k)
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
  refine ⟨?_, ?_, hermite_bound_from_lll hk hkn basis hdet Bf hlatf hdetf hlovf⟩
  · intro hv0
    have hrow0 : Matrix.of Bf ⟨0, by omega⟩ = 0 := hv0
    exact hdetf (Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun j => congrFun hrow0 j))
  · obtain ⟨c, hc⟩ := hlatf.2 ⟨0, by omega⟩
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
