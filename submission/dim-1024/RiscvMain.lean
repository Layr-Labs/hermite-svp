import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL

/-!
# Certified RV64IM Fast Fixed-Point Cholesky LLL Solver (`dim-1024`, `n ≤ 1024`)

Implements and formally certifies word-aligned (`P = 4608 = 72 × 64` bits, `L_B = 5`, `L_BTMP = 28`,
`L_MU = 73`, `L_W = 96`) fixed-point Cholesky LLL (`delta = 800/1000`, certified Lovász ratio
`alpha = 183/100 = 1.83`, `gamma = 13240000000000000000000000000000000000000000000000000000000000000000/1`) across all `1 ≤ k ≤ p ≤ 1024` and all eligible inputs
`RiscvDimensionInput p basis`.
-/

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1024

def cycleBound : Nat := 1382227736163099344123

def spaceBound : Nat := 3139582016

def gammaNumerator : Nat := 13240000000000000000000000000000000000000000000000000000000000000000

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificate (`fpParams_n`) & Hermite bound
-- =====================================================================

private theorem pow_56_25_1024 : (56 / 25 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 1192 := by
  have hp0 : (56 / 25 : ℚ) ^ 1 ≤ (18790482 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by norm_num
  have hsq1 : (18790482 / 16777216 : ℚ) ^ 2 ≤ (21045340 / 16777216 : ℚ) := by norm_num
  have hp1 : (56 / 25 : ℚ) ^ 2 ≤ (21045340 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := by
    calc (56 / 25 : ℚ) ^ 2 = ((56 / 25 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18790482 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (18790482 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ (21045340 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
  have hsq2 : (21045340 / 16777216 : ℚ) ^ 2 ≤ (26399275 / 16777216 : ℚ) := by norm_num
  have hp2 : (56 / 25 : ℚ) ^ 4 ≤ (26399275 / 16777216 : ℚ) * (2 : ℚ) ^ 4 := by
    calc (56 / 25 : ℚ) ^ 4 = ((56 / 25 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21045340 / 16777216 : ℚ) * (2 : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (21045340 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 4 := by rw [mul_pow, ← pow_mul]
      _ ≤ (26399275 / 16777216 : ℚ) * (2 : ℚ) ^ 4 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
  have hsq3 : (26399275 / 16777216 : ℚ) ^ 2 ≤ (20769886 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (56 / 25 : ℚ) ^ 8 ≤ (20769886 / 16777216 : ℚ) * (2 : ℚ) ^ 9 := by
    calc (56 / 25 : ℚ) ^ 8 = ((56 / 25 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26399275 / 16777216 : ℚ) * (2 : ℚ) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (26399275 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 8 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((20769886 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 8 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (20769886 / 16777216 : ℚ) * (2 : ℚ) ^ 9 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (20769886 / 16777216 : ℚ) ^ 2 ≤ (25712739 / 16777216 : ℚ) := by norm_num
  have hp4 : (56 / 25 : ℚ) ^ 16 ≤ (25712739 / 16777216 : ℚ) * (2 : ℚ) ^ 18 := by
    calc (56 / 25 : ℚ) ^ 16 = ((56 / 25 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((20769886 / 16777216 : ℚ) * (2 : ℚ) ^ 9) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (20769886 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 18 := by rw [mul_pow, ← pow_mul]
      _ ≤ (25712739 / 16777216 : ℚ) * (2 : ℚ) ^ 18 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
  have hsq5 : (25712739 / 16777216 : ℚ) ^ 2 ≤ (19703655 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (56 / 25 : ℚ) ^ 32 ≤ (19703655 / 16777216 : ℚ) * (2 : ℚ) ^ 37 := by
    calc (56 / 25 : ℚ) ^ 32 = ((56 / 25 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((25712739 / 16777216 : ℚ) * (2 : ℚ) ^ 18) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (25712739 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 36 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((19703655 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 36 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (19703655 / 16777216 : ℚ) * (2 : ℚ) ^ 37 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (19703655 / 16777216 : ℚ) ^ 2 ≤ (23140551 / 16777216 : ℚ) := by norm_num
  have hp6 : (56 / 25 : ℚ) ^ 64 ≤ (23140551 / 16777216 : ℚ) * (2 : ℚ) ^ 74 := by
    calc (56 / 25 : ℚ) ^ 64 = ((56 / 25 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((19703655 / 16777216 : ℚ) * (2 : ℚ) ^ 37) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (19703655 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 74 := by rw [mul_pow, ← pow_mul]
      _ ≤ (23140551 / 16777216 : ℚ) * (2 : ℚ) ^ 74 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
  have hsq7 : (23140551 / 16777216 : ℚ) ^ 2 ≤ (31917400 / 16777216 : ℚ) := by norm_num
  have hp7 : (56 / 25 : ℚ) ^ 128 ≤ (31917400 / 16777216 : ℚ) * (2 : ℚ) ^ 148 := by
    calc (56 / 25 : ℚ) ^ 128 = ((56 / 25 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23140551 / 16777216 : ℚ) * (2 : ℚ) ^ 74) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (23140551 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 148 := by rw [mul_pow, ← pow_mul]
      _ ≤ (31917400 / 16777216 : ℚ) * (2 : ℚ) ^ 148 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
  have hsq8 : (31917400 / 16777216 : ℚ) ^ 2 ≤ (30360235 / 16777216 : ℚ) * 2 := by norm_num
  have hp8 : (56 / 25 : ℚ) ^ 256 ≤ (30360235 / 16777216 : ℚ) * (2 : ℚ) ^ 297 := by
    calc (56 / 25 : ℚ) ^ 256 = ((56 / 25 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31917400 / 16777216 : ℚ) * (2 : ℚ) ^ 148) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (31917400 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 296 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((30360235 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 296 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
      _ = (30360235 / 16777216 : ℚ) * (2 : ℚ) ^ 297 := by rw [mul_assoc, ← pow_succ']
  have hsq9 : (30360235 / 16777216 : ℚ) ^ 2 ≤ (27470108 / 16777216 : ℚ) * 2 := by norm_num
  have hp9 : (56 / 25 : ℚ) ^ 512 ≤ (27470108 / 16777216 : ℚ) * (2 : ℚ) ^ 595 := by
    calc (56 / 25 : ℚ) ^ 512 = ((56 / 25 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30360235 / 16777216 : ℚ) * (2 : ℚ) ^ 297) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (30360235 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 594 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27470108 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 594 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
      _ = (27470108 / 16777216 : ℚ) * (2 : ℚ) ^ 595 := by rw [mul_assoc, ← pow_succ']
  have hsq10 : (27470108 / 16777216 : ℚ) ^ 2 ≤ (22489037 / 16777216 : ℚ) * 2 := by norm_num
  have hp10 : (56 / 25 : ℚ) ^ 1024 ≤ (22489037 / 16777216 : ℚ) * (2 : ℚ) ^ 1191 := by
    calc (56 / 25 : ℚ) ^ 1024 = ((56 / 25 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27470108 / 16777216 : ℚ) * (2 : ℚ) ^ 595) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (27470108 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 1190 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22489037 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 1190 := mul_le_mul_of_nonneg_right hsq10 (by positivity)
      _ = (22489037 / 16777216 : ℚ) * (2 : ℚ) ^ 1191 := by rw [mul_assoc, ← pow_succ']
  have hM : (22489037 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (56 / 25 : ℚ) ^ 1024
      ≤ (22489037 / 16777216 : ℚ) * (2 : ℚ) ^ 1191 := hp10
    _ ≤ 2 * (2 : ℚ) ^ 1191 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 1192 := by rw [← pow_succ']

private theorem pow_12_1024 : (12 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 3672 := by
  have hp0 : (12 : ℚ) ^ 1 ≤ (25165824 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by norm_num
  have hsq1 : (25165824 / 16777216 : ℚ) ^ 2 ≤ (18874368 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (12 : ℚ) ^ 2 ≤ (18874368 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by
    calc (12 : ℚ) ^ 2 = ((12 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((25165824 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (25165824 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((18874368 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      _ = (18874368 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by rw [mul_assoc, ← pow_succ']
  have hsq2 : (18874368 / 16777216 : ℚ) ^ 2 ≤ (21233664 / 16777216 : ℚ) := by norm_num
  have hp2 : (12 : ℚ) ^ 4 ≤ (21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 14 := by
    calc (12 : ℚ) ^ 4 = ((12 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18874368 / 16777216 : ℚ) * (2 : ℚ) ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (18874368 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 14 := by rw [mul_pow, ← pow_mul]
      _ ≤ (21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
  have hsq3 : (21233664 / 16777216 : ℚ) ^ 2 ≤ (26873856 / 16777216 : ℚ) := by norm_num
  have hp3 : (12 : ℚ) ^ 8 ≤ (26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 28 := by
    calc (12 : ℚ) ^ 8 = ((12 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 14) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (21233664 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 28 := by rw [mul_pow, ← pow_mul]
      _ ≤ (26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 28 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
  have hsq4 : (26873856 / 16777216 : ℚ) ^ 2 ≤ (21523361 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (12 : ℚ) ^ 16 ≤ (21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 57 := by
    calc (12 : ℚ) ^ 16 = ((12 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 28) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (26873856 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 56 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((21523361 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 56 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
      _ = (21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 57 := by rw [mul_assoc, ← pow_succ']
  have hsq5 : (21523361 / 16777216 : ℚ) ^ 2 ≤ (27612154 / 16777216 : ℚ) := by norm_num
  have hp5 : (12 : ℚ) ^ 32 ≤ (27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 114 := by
    calc (12 : ℚ) ^ 32 = ((12 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 57) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (21523361 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 114 := by rw [mul_pow, ← pow_mul]
      _ ≤ (27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 114 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
  have hsq6 : (27612154 / 16777216 : ℚ) ^ 2 ≤ (22722216 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (12 : ℚ) ^ 64 ≤ (22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 229 := by
    calc (12 : ℚ) ^ 64 = ((12 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 114) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (27612154 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 228 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22722216 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 228 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
      _ = (22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 229 := by rw [mul_assoc, ← pow_succ']
  have hsq7 : (22722216 / 16777216 : ℚ) ^ 2 ≤ (30773825 / 16777216 : ℚ) := by norm_num
  have hp7 : (12 : ℚ) ^ 128 ≤ (30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 458 := by
    calc (12 : ℚ) ^ 128 = ((12 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 229) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (22722216 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 458 := by rw [mul_pow, ← pow_mul]
      _ ≤ (30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 458 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
  have hsq8 : (30773825 / 16777216 : ℚ) ^ 2 ≤ (28223643 / 16777216 : ℚ) * 2 := by norm_num
  have hp8 : (12 : ℚ) ^ 256 ≤ (28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 917 := by
    calc (12 : ℚ) ^ 256 = ((12 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 458) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (30773825 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 916 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((28223643 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 916 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
      _ = (28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 917 := by rw [mul_assoc, ← pow_succ']
  have hsq9 : (28223643 / 16777216 : ℚ) ^ 2 ≤ (23739756 / 16777216 : ℚ) * 2 := by norm_num
  have hp9 : (12 : ℚ) ^ 512 ≤ (23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 1835 := by
    calc (12 : ℚ) ^ 512 = ((12 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 917) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (28223643 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 1834 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((23739756 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 1834 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
      _ = (23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 1835 := by rw [mul_assoc, ← pow_succ']
  have hsq10 : (23739756 / 16777216 : ℚ) ^ 2 ≤ (16795875 / 16777216 : ℚ) * 2 := by norm_num
  have hp10 : (12 : ℚ) ^ 1024 ≤ (16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 3671 := by
    calc (12 : ℚ) ^ 1024 = ((12 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 1835) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (23739756 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 3670 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((16795875 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 3670 := mul_le_mul_of_nonneg_right hsq10 (by positivity)
      _ = (16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 3671 := by rw [mul_assoc, ← pow_succ']
  have hM : (16795875 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (12 : ℚ) ^ 1024
      ≤ (16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 3671 := hp10
    _ ≤ 2 * (2 : ℚ) ^ 3671 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 3672 := by rw [← pow_succ']

private theorem pow_18_1024 : (18 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 4271 := by
  have hp0 : (18 : ℚ) ^ 1 ≤ (18874368 / 16777216 : ℚ) * (2 : ℚ) ^ 4 := by norm_num
  have hsq1 : (18874368 / 16777216 : ℚ) ^ 2 ≤ (21233664 / 16777216 : ℚ) := by norm_num
  have hp1 : (18 : ℚ) ^ 2 ≤ (21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 8 := by
    calc (18 : ℚ) ^ 2 = ((18 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18874368 / 16777216 : ℚ) * (2 : ℚ) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (18874368 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 8 := by rw [mul_pow, ← pow_mul]
      _ ≤ (21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 8 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
  have hsq2 : (21233664 / 16777216 : ℚ) ^ 2 ≤ (26873856 / 16777216 : ℚ) := by norm_num
  have hp2 : (18 : ℚ) ^ 4 ≤ (26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 16 := by
    calc (18 : ℚ) ^ 4 = ((18 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21233664 / 16777216 : ℚ) * (2 : ℚ) ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (21233664 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 16 := by rw [mul_pow, ← pow_mul]
      _ ≤ (26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 16 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
  have hsq3 : (26873856 / 16777216 : ℚ) ^ 2 ≤ (21523361 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (18 : ℚ) ^ 8 ≤ (21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 33 := by
    calc (18 : ℚ) ^ 8 = ((18 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26873856 / 16777216 : ℚ) * (2 : ℚ) ^ 16) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (26873856 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 32 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((21523361 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 32 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 33 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (21523361 / 16777216 : ℚ) ^ 2 ≤ (27612154 / 16777216 : ℚ) := by norm_num
  have hp4 : (18 : ℚ) ^ 16 ≤ (27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 66 := by
    calc (18 : ℚ) ^ 16 = ((18 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21523361 / 16777216 : ℚ) * (2 : ℚ) ^ 33) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (21523361 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 66 := by rw [mul_pow, ← pow_mul]
      _ ≤ (27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 66 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
  have hsq5 : (27612154 / 16777216 : ℚ) ^ 2 ≤ (22722216 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (18 : ℚ) ^ 32 ≤ (22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 133 := by
    calc (18 : ℚ) ^ 32 = ((18 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27612154 / 16777216 : ℚ) * (2 : ℚ) ^ 66) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (27612154 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 132 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22722216 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 132 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 133 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (22722216 / 16777216 : ℚ) ^ 2 ≤ (30773825 / 16777216 : ℚ) := by norm_num
  have hp6 : (18 : ℚ) ^ 64 ≤ (30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 266 := by
    calc (18 : ℚ) ^ 64 = ((18 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22722216 / 16777216 : ℚ) * (2 : ℚ) ^ 133) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (22722216 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 266 := by rw [mul_pow, ← pow_mul]
      _ ≤ (30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 266 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
  have hsq7 : (30773825 / 16777216 : ℚ) ^ 2 ≤ (28223643 / 16777216 : ℚ) * 2 := by norm_num
  have hp7 : (18 : ℚ) ^ 128 ≤ (28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 533 := by
    calc (18 : ℚ) ^ 128 = ((18 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30773825 / 16777216 : ℚ) * (2 : ℚ) ^ 266) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (30773825 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 532 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((28223643 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 532 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
      _ = (28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 533 := by rw [mul_assoc, ← pow_succ']
  have hsq8 : (28223643 / 16777216 : ℚ) ^ 2 ≤ (23739756 / 16777216 : ℚ) * 2 := by norm_num
  have hp8 : (18 : ℚ) ^ 256 ≤ (23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 1067 := by
    calc (18 : ℚ) ^ 256 = ((18 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28223643 / 16777216 : ℚ) * (2 : ℚ) ^ 533) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (28223643 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 1066 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((23739756 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 1066 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
      _ = (23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 1067 := by rw [mul_assoc, ← pow_succ']
  have hsq9 : (23739756 / 16777216 : ℚ) ^ 2 ≤ (16795875 / 16777216 : ℚ) * 2 := by norm_num
  have hp9 : (18 : ℚ) ^ 512 ≤ (16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 2135 := by
    calc (18 : ℚ) ^ 512 = ((18 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23739756 / 16777216 : ℚ) * (2 : ℚ) ^ 1067) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (23739756 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2134 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((16795875 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2134 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
      _ = (16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 2135 := by rw [mul_assoc, ← pow_succ']
  have hsq10 : (16795875 / 16777216 : ℚ) ^ 2 ≤ (16814555 / 16777216 : ℚ) := by norm_num
  have hp10 : (18 : ℚ) ^ 1024 ≤ (16814555 / 16777216 : ℚ) * (2 : ℚ) ^ 4270 := by
    calc (18 : ℚ) ^ 1024 = ((18 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((16795875 / 16777216 : ℚ) * (2 : ℚ) ^ 2135) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (16795875 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 4270 := by rw [mul_pow, ← pow_mul]
      _ ≤ (16814555 / 16777216 : ℚ) * (2 : ℚ) ^ 4270 := mul_le_mul_of_nonneg_right hsq10 (by positivity)
  have hM : (16814555 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (18 : ℚ) ^ 1024
      ≤ (16814555 / 16777216 : ℚ) * (2 : ℚ) ^ 4270 := hp10
    _ ≤ 2 * (2 : ℚ) ^ 4270 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 4271 := by rw [← pow_succ']

private theorem pow_half_801_4 : 2 * 801 ^ 4 < 1000 ^ 4 := by decide

private theorem pow_pair_801_1731 : (801 / 1000 : ℚ) ^ 1731 < 1 / (2 : ℚ) ^ 554 := by
  have hp0 : (801 / 1000 : ℚ) ^ 1 ≤ (26877101 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by norm_num
  have hsq1 : (26877101 / 16777216 : ℚ) ^ 2 ≤ (21528559 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (801 / 1000 : ℚ) ^ 2 ≤ (21528559 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by
    calc (801 / 1000 : ℚ) ^ 2 = ((801 / 1000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26877101 / 16777216 : ℚ) / (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (26877101 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 2 := by rw [div_pow, ← pow_mul]
      _ ≤ ((21528559 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 2 := div_le_div_of_nonneg_right hsq1 (by positivity)
      _ = (21528559 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by rw [show (2 : ℚ) ^ 2 = (2 : ℚ) ^ 1 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq2 : (21528559 / 16777216 : ℚ) ^ 2 ≤ (27625493 / 16777216 : ℚ) := by norm_num
  have hp2 : (801 / 1000 : ℚ) ^ 4 ≤ (27625493 / 16777216 : ℚ) / (2 : ℚ) ^ 2 := by
    calc (801 / 1000 : ℚ) ^ 4 = ((801 / 1000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21528559 / 16777216 : ℚ) / (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (21528559 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 2 := by rw [div_pow, ← pow_mul]
      _ ≤ (27625493 / 16777216 : ℚ) / (2 : ℚ) ^ 2 := div_le_div_of_nonneg_right hsq2 (by positivity)
  have hsq3 : (27625493 / 16777216 : ℚ) ^ 2 ≤ (22744175 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (801 / 1000 : ℚ) ^ 8 ≤ (22744175 / 16777216 : ℚ) / (2 : ℚ) ^ 3 := by
    calc (801 / 1000 : ℚ) ^ 8 = ((801 / 1000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27625493 / 16777216 : ℚ) / (2 : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (27625493 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 4 := by rw [div_pow, ← pow_mul]
      _ ≤ ((22744175 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 4 := div_le_div_of_nonneg_right hsq3 (by positivity)
      _ = (22744175 / 16777216 : ℚ) / (2 : ℚ) ^ 3 := by rw [show (2 : ℚ) ^ 4 = (2 : ℚ) ^ 3 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq4 : (22744175 / 16777216 : ℚ) ^ 2 ≤ (30833334 / 16777216 : ℚ) := by norm_num
  have hp4 : (801 / 1000 : ℚ) ^ 16 ≤ (30833334 / 16777216 : ℚ) / (2 : ℚ) ^ 6 := by
    calc (801 / 1000 : ℚ) ^ 16 = ((801 / 1000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22744175 / 16777216 : ℚ) / (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (22744175 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 6 := by rw [div_pow, ← pow_mul]
      _ ≤ (30833334 / 16777216 : ℚ) / (2 : ℚ) ^ 6 := div_le_div_of_nonneg_right hsq4 (by positivity)
  have hsq5 : (30833334 / 16777216 : ℚ) ^ 2 ≤ (28332904 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (801 / 1000 : ℚ) ^ 32 ≤ (28332904 / 16777216 : ℚ) / (2 : ℚ) ^ 11 := by
    calc (801 / 1000 : ℚ) ^ 32 = ((801 / 1000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30833334 / 16777216 : ℚ) / (2 : ℚ) ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (30833334 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 12 := by rw [div_pow, ← pow_mul]
      _ ≤ ((28332904 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 12 := div_le_div_of_nonneg_right hsq5 (by positivity)
      _ = (28332904 / 16777216 : ℚ) / (2 : ℚ) ^ 11 := by rw [show (2 : ℚ) ^ 12 = (2 : ℚ) ^ 11 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq6 : (28332904 / 16777216 : ℚ) ^ 2 ≤ (23923918 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (801 / 1000 : ℚ) ^ 64 ≤ (23923918 / 16777216 : ℚ) / (2 : ℚ) ^ 21 := by
    calc (801 / 1000 : ℚ) ^ 64 = ((801 / 1000 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28332904 / 16777216 : ℚ) / (2 : ℚ) ^ 11) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (28332904 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 22 := by rw [div_pow, ← pow_mul]
      _ ≤ ((23923918 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 22 := div_le_div_of_nonneg_right hsq6 (by positivity)
      _ = (23923918 / 16777216 : ℚ) / (2 : ℚ) ^ 21 := by rw [show (2 : ℚ) ^ 22 = (2 : ℚ) ^ 21 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq7 : (23923918 / 16777216 : ℚ) ^ 2 ≤ (17057475 / 16777216 : ℚ) * 2 := by norm_num
  have hp7 : (801 / 1000 : ℚ) ^ 128 ≤ (17057475 / 16777216 : ℚ) / (2 : ℚ) ^ 41 := by
    calc (801 / 1000 : ℚ) ^ 128 = ((801 / 1000 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23923918 / 16777216 : ℚ) / (2 : ℚ) ^ 21) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (23923918 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 42 := by rw [div_pow, ← pow_mul]
      _ ≤ ((17057475 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 42 := div_le_div_of_nonneg_right hsq7 (by positivity)
      _ = (17057475 / 16777216 : ℚ) / (2 : ℚ) ^ 41 := by rw [show (2 : ℚ) ^ 42 = (2 : ℚ) ^ 41 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hsq8 : (17057475 / 16777216 : ℚ) ^ 2 ≤ (17342416 / 16777216 : ℚ) := by norm_num
  have hp8 : (801 / 1000 : ℚ) ^ 256 ≤ (17342416 / 16777216 : ℚ) / (2 : ℚ) ^ 82 := by
    calc (801 / 1000 : ℚ) ^ 256 = ((801 / 1000 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((17057475 / 16777216 : ℚ) / (2 : ℚ) ^ 41) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (17057475 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 82 := by rw [div_pow, ← pow_mul]
      _ ≤ (17342416 / 16777216 : ℚ) / (2 : ℚ) ^ 82 := div_le_div_of_nonneg_right hsq8 (by positivity)
  have hsq9 : (17342416 / 16777216 : ℚ) ^ 2 ≤ (17926657 / 16777216 : ℚ) := by norm_num
  have hp9 : (801 / 1000 : ℚ) ^ 512 ≤ (17926657 / 16777216 : ℚ) / (2 : ℚ) ^ 164 := by
    calc (801 / 1000 : ℚ) ^ 512 = ((801 / 1000 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((17342416 / 16777216 : ℚ) / (2 : ℚ) ^ 82) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (17342416 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 164 := by rw [div_pow, ← pow_mul]
      _ ≤ (17926657 / 16777216 : ℚ) / (2 : ℚ) ^ 164 := div_le_div_of_nonneg_right hsq9 (by positivity)
  have hsq10 : (17926657 / 16777216 : ℚ) ^ 2 ≤ (19154849 / 16777216 : ℚ) := by norm_num
  have hp10 : (801 / 1000 : ℚ) ^ 1024 ≤ (19154849 / 16777216 : ℚ) / (2 : ℚ) ^ 328 := by
    calc (801 / 1000 : ℚ) ^ 1024 = ((801 / 1000 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((17926657 / 16777216 : ℚ) / (2 : ℚ) ^ 164) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (17926657 / 16777216 : ℚ) ^ 2 / (2 : ℚ) ^ 328 := by rw [div_pow, ← pow_mul]
      _ ≤ (19154849 / 16777216 : ℚ) / (2 : ℚ) ^ 328 := div_le_div_of_nonneg_right hsq10 (by positivity)
  have hcm1 : (26877101 / 16777216 : ℚ) * (21528559 / 16777216 : ℚ) ≤ (17244377 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (801 / 1000 : ℚ) ^ 3 ≤ (17244377 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by
    calc (801 / 1000 : ℚ) ^ 3 = (801 / 1000 : ℚ) ^ 1 * (801 / 1000 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ ((26877101 / 16777216 : ℚ) / (2 : ℚ) ^ 1) * ((21528559 / 16777216 : ℚ) / (2 : ℚ) ^ 1) := mul_le_mul hp0 hp1 (by positivity) (by positivity)
      _ = ((26877101 / 16777216 : ℚ) * (21528559 / 16777216 : ℚ)) / (2 : ℚ) ^ 2 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ ((17244377 / 16777216 : ℚ) * 2) / (2 : ℚ) ^ 2 := div_le_div_of_nonneg_right hcm1 (by positivity)
      _ = (17244377 / 16777216 : ℚ) / (2 : ℚ) ^ 1 := by rw [show (2 : ℚ) ^ 2 = (2 : ℚ) ^ 1 * 2 by rw [← pow_succ], mul_div_mul_right _ _ (by norm_num)]
  have hcm2 : (17244377 / 16777216 : ℚ) * (23923918 / 16777216 : ℚ) ≤ (24590079 / 16777216 : ℚ) := by norm_num
  have hc2 : (801 / 1000 : ℚ) ^ 67 ≤ (24590079 / 16777216 : ℚ) / (2 : ℚ) ^ 22 := by
    calc (801 / 1000 : ℚ) ^ 67 = (801 / 1000 : ℚ) ^ 3 * (801 / 1000 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((17244377 / 16777216 : ℚ) / (2 : ℚ) ^ 1) * ((23923918 / 16777216 : ℚ) / (2 : ℚ) ^ 21) := mul_le_mul hc1 hp6 (by positivity) (by positivity)
      _ = ((17244377 / 16777216 : ℚ) * (23923918 / 16777216 : ℚ)) / (2 : ℚ) ^ 22 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ (24590079 / 16777216 : ℚ) / (2 : ℚ) ^ 22 := div_le_div_of_nonneg_right hcm2 (by positivity)
  have hcm3 : (24590079 / 16777216 : ℚ) * (17057475 / 16777216 : ℚ) ≤ (25000850 / 16777216 : ℚ) := by norm_num
  have hc3 : (801 / 1000 : ℚ) ^ 195 ≤ (25000850 / 16777216 : ℚ) / (2 : ℚ) ^ 63 := by
    calc (801 / 1000 : ℚ) ^ 195 = (801 / 1000 : ℚ) ^ 67 * (801 / 1000 : ℚ) ^ 128 := by rw [← pow_add]
      _ ≤ ((24590079 / 16777216 : ℚ) / (2 : ℚ) ^ 22) * ((17057475 / 16777216 : ℚ) / (2 : ℚ) ^ 41) := mul_le_mul hc2 hp7 (by positivity) (by positivity)
      _ = ((24590079 / 16777216 : ℚ) * (17057475 / 16777216 : ℚ)) / (2 : ℚ) ^ 63 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ (25000850 / 16777216 : ℚ) / (2 : ℚ) ^ 63 := div_le_div_of_nonneg_right hcm3 (by positivity)
  have hcm4 : (25000850 / 16777216 : ℚ) * (17926657 / 16777216 : ℚ) ≤ (26713709 / 16777216 : ℚ) := by norm_num
  have hc4 : (801 / 1000 : ℚ) ^ 707 ≤ (26713709 / 16777216 : ℚ) / (2 : ℚ) ^ 227 := by
    calc (801 / 1000 : ℚ) ^ 707 = (801 / 1000 : ℚ) ^ 195 * (801 / 1000 : ℚ) ^ 512 := by rw [← pow_add]
      _ ≤ ((25000850 / 16777216 : ℚ) / (2 : ℚ) ^ 63) * ((17926657 / 16777216 : ℚ) / (2 : ℚ) ^ 164) := mul_le_mul hc3 hp9 (by positivity) (by positivity)
      _ = ((25000850 / 16777216 : ℚ) * (17926657 / 16777216 : ℚ)) / (2 : ℚ) ^ 227 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ (26713709 / 16777216 : ℚ) / (2 : ℚ) ^ 227 := div_le_div_of_nonneg_right hcm4 (by positivity)
  have hcm5 : (26713709 / 16777216 : ℚ) * (19154849 / 16777216 : ℚ) ≤ (30499522 / 16777216 : ℚ) := by norm_num
  have hc5 : (801 / 1000 : ℚ) ^ 1731 ≤ (30499522 / 16777216 : ℚ) / (2 : ℚ) ^ 555 := by
    calc (801 / 1000 : ℚ) ^ 1731 = (801 / 1000 : ℚ) ^ 707 * (801 / 1000 : ℚ) ^ 1024 := by rw [← pow_add]
      _ ≤ ((26713709 / 16777216 : ℚ) / (2 : ℚ) ^ 227) * ((19154849 / 16777216 : ℚ) / (2 : ℚ) ^ 328) := mul_le_mul hc4 hp10 (by positivity) (by positivity)
      _ = ((26713709 / 16777216 : ℚ) * (19154849 / 16777216 : ℚ)) / (2 : ℚ) ^ 555 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ (30499522 / 16777216 : ℚ) / (2 : ℚ) ^ 555 := div_le_div_of_nonneg_right hcm5 (by positivity)
  have hMlt : (30499522 / 16777216 : ℚ) < 2 := by norm_num
  have h2le : (2 : ℚ) ^ (554 + 1) ≤ (2 : ℚ) ^ 555 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfin : (30499522 / 16777216 : ℚ) / (2 : ℚ) ^ 555 < 1 / (2 : ℚ) ^ 554 := by
    calc (30499522 / 16777216 : ℚ) / (2 : ℚ) ^ 555
        < 2 / (2 : ℚ) ^ 555 := div_lt_div_of_pos_right hMlt (by positivity)
      _ ≤ 2 / (2 : ℚ) ^ (554 + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2le
      _ = 1 / (2 : ℚ) ^ 554 := by rw [pow_succ', ← div_div, div_self (by norm_num)]
  exact lt_of_le_of_lt hc5 hfin

private theorem pow_m_801 : (2 : Int) ^ 554 * (801 : Int) ^ 1731 < (1000 : Int) ^ 1731 := by
  have h1 := pow_pair_801_1731
  have h2 : (2 : ℚ) ^ 554 * (801 / 1000 : ℚ) ^ 1731 < 1 := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ 554 := by positivity
    have hmul := mul_lt_mul_of_pos_left h1 hpos
    rwa [mul_one_div_cancel hpos.ne'] at hmul
  rw [div_pow] at h2
  have hden : (0 : ℚ) < (1000 : ℚ) ^ 1731 := by positivity
  have h3 : (2 : ℚ) ^ 554 * (801 : ℚ) ^ 1731 < (1000 : ℚ) ^ 1731 := by
    rwa [mul_div_assoc', div_lt_one hden] at h2
  exact_mod_cast h3

private theorem pow_alpha_1023 : (183 / 100 : ℚ) ^ 1023 ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := by
  have hp0 : (183 / 100 : ℚ) ^ 1 ≤ (30702306 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by norm_num
  have hsq1 : (30702306 / 16777216 : ℚ) ^ 2 ≤ (28092611 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (183 / 100 : ℚ) ^ 2 ≤ (28092611 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (183 / 100 : ℚ) ^ 2 = ((183 / 100 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30702306 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (30702306 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((28092611 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      _ = (28092611 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hsq2 : (28092611 / 16777216 : ℚ) ^ 2 ≤ (23519838 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (183 / 100 : ℚ) ^ 4 ≤ (23519838 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (183 / 100 : ℚ) ^ 4 = ((183 / 100 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28092611 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (28092611 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((23519838 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (23519838 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (23519838 / 16777216 : ℚ) ^ 2 ≤ (32972264 / 16777216 : ℚ) := by norm_num
  have hp3 : (183 / 100 : ℚ) ^ 8 ≤ (32972264 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (183 / 100 : ℚ) ^ 8 = ((183 / 100 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23519838 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (23519838 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ (32972264 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
  have hsq4 : (32972264 / 16777216 : ℚ) ^ 2 ≤ (32400197 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (183 / 100 : ℚ) ^ 16 ≤ (32400197 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by
    calc (183 / 100 : ℚ) ^ 16 = ((183 / 100 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((32972264 / 16777216 : ℚ) * (2 : ℚ) ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (32972264 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 12 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((32400197 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
      _ = (32400197 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by rw [mul_assoc, ← pow_succ']
  have hsq5 : (32400197 / 16777216 : ℚ) ^ 2 ≤ (31285667 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (183 / 100 : ℚ) ^ 32 ≤ (31285667 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by
    calc (183 / 100 : ℚ) ^ 32 = ((183 / 100 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((32400197 / 16777216 : ℚ) * (2 : ℚ) ^ 13) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (32400197 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 26 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((31285667 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (31285667 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (31285667 / 16777216 : ℚ) ^ 2 ≤ (29170304 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (183 / 100 : ℚ) ^ 64 ≤ (29170304 / 16777216 : ℚ) * (2 : ℚ) ^ 55 := by
    calc (183 / 100 : ℚ) ^ 64 = ((183 / 100 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31285667 / 16777216 : ℚ) * (2 : ℚ) ^ 27) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (31285667 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 54 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((29170304 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 54 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
      _ = (29170304 / 16777216 : ℚ) * (2 : ℚ) ^ 55 := by rw [mul_assoc, ← pow_succ']
  have hsq7 : (29170304 / 16777216 : ℚ) ^ 2 ≤ (25358994 / 16777216 : ℚ) * 2 := by norm_num
  have hp7 : (183 / 100 : ℚ) ^ 128 ≤ (25358994 / 16777216 : ℚ) * (2 : ℚ) ^ 111 := by
    calc (183 / 100 : ℚ) ^ 128 = ((183 / 100 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((29170304 / 16777216 : ℚ) * (2 : ℚ) ^ 55) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (29170304 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 110 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((25358994 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 110 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
      _ = (25358994 / 16777216 : ℚ) * (2 : ℚ) ^ 111 := by rw [mul_assoc, ← pow_succ']
  have hsq8 : (25358994 / 16777216 : ℚ) ^ 2 ≤ (19165236 / 16777216 : ℚ) * 2 := by norm_num
  have hp8 : (183 / 100 : ℚ) ^ 256 ≤ (19165236 / 16777216 : ℚ) * (2 : ℚ) ^ 223 := by
    calc (183 / 100 : ℚ) ^ 256 = ((183 / 100 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((25358994 / 16777216 : ℚ) * (2 : ℚ) ^ 111) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (25358994 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 222 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((19165236 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 222 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
      _ = (19165236 / 16777216 : ℚ) * (2 : ℚ) ^ 223 := by rw [mul_assoc, ← pow_succ']
  have hsq9 : (19165236 / 16777216 : ℚ) ^ 2 ≤ (21893160 / 16777216 : ℚ) := by norm_num
  have hp9 : (183 / 100 : ℚ) ^ 512 ≤ (21893160 / 16777216 : ℚ) * (2 : ℚ) ^ 446 := by
    calc (183 / 100 : ℚ) ^ 512 = ((183 / 100 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((19165236 / 16777216 : ℚ) * (2 : ℚ) ^ 223) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (19165236 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 446 := by rw [mul_pow, ← pow_mul]
      _ ≤ (21893160 / 16777216 : ℚ) * (2 : ℚ) ^ 446 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
  have hcm1 : (30702306 / 16777216 : ℚ) * (28092611 / 16777216 : ℚ) ≤ (25704740 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (183 / 100 : ℚ) ^ 3 ≤ (25704740 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := by
    calc (183 / 100 : ℚ) ^ 3 = (183 / 100 : ℚ) ^ 1 * (183 / 100 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ ((30702306 / 16777216 : ℚ) * (2 : ℚ) ^ 0) * ((28092611 / 16777216 : ℚ) * (2 : ℚ) ^ 1) := mul_le_mul hp0 hp1 (by positivity) (by positivity)
      _ = ((30702306 / 16777216 : ℚ) * (28092611 / 16777216 : ℚ)) * (2 : ℚ) ^ 1 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((25704740 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 1 := mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ = (25704740 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := by rw [mul_assoc, ← pow_succ']
  have hcm2 : (25704740 / 16777216 : ℚ) * (23519838 / 16777216 : ℚ) ≤ (18017630 / 16777216 : ℚ) * 2 := by norm_num
  have hc2 : (183 / 100 : ℚ) ^ 7 ≤ (18017630 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (183 / 100 : ℚ) ^ 7 = (183 / 100 : ℚ) ^ 3 * (183 / 100 : ℚ) ^ 4 := by rw [← pow_add]
      _ ≤ ((25704740 / 16777216 : ℚ) * (2 : ℚ) ^ 2) * ((23519838 / 16777216 : ℚ) * (2 : ℚ) ^ 3) := mul_le_mul hc1 hp2 (by positivity) (by positivity)
      _ = ((25704740 / 16777216 : ℚ) * (23519838 / 16777216 : ℚ)) * (2 : ℚ) ^ 5 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((18017630 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 5 := mul_le_mul_of_nonneg_right hcm2 (by positivity)
      _ = (18017630 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by rw [mul_assoc, ← pow_succ']
  have hcm3 : (18017630 / 16777216 : ℚ) * (32972264 / 16777216 : ℚ) ≤ (17705025 / 16777216 : ℚ) * 2 := by norm_num
  have hc3 : (183 / 100 : ℚ) ^ 15 ≤ (17705025 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by
    calc (183 / 100 : ℚ) ^ 15 = (183 / 100 : ℚ) ^ 7 * (183 / 100 : ℚ) ^ 8 := by rw [← pow_add]
      _ ≤ ((18017630 / 16777216 : ℚ) * (2 : ℚ) ^ 6) * ((32972264 / 16777216 : ℚ) * (2 : ℚ) ^ 6) := mul_le_mul hc2 hp3 (by positivity) (by positivity)
      _ = ((18017630 / 16777216 : ℚ) * (32972264 / 16777216 : ℚ)) * (2 : ℚ) ^ 12 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((17705025 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hcm3 (by positivity)
      _ = (17705025 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by rw [mul_assoc, ← pow_succ']
  have hcm4 : (17705025 / 16777216 : ℚ) * (32400197 / 16777216 : ℚ) ≤ (17095992 / 16777216 : ℚ) * 2 := by norm_num
  have hc4 : (183 / 100 : ℚ) ^ 31 ≤ (17095992 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by
    calc (183 / 100 : ℚ) ^ 31 = (183 / 100 : ℚ) ^ 15 * (183 / 100 : ℚ) ^ 16 := by rw [← pow_add]
      _ ≤ ((17705025 / 16777216 : ℚ) * (2 : ℚ) ^ 13) * ((32400197 / 16777216 : ℚ) * (2 : ℚ) ^ 13) := mul_le_mul hc3 hp4 (by positivity) (by positivity)
      _ = ((17705025 / 16777216 : ℚ) * (32400197 / 16777216 : ℚ)) * (2 : ℚ) ^ 26 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((17095992 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hcm4 (by positivity)
      _ = (17095992 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by rw [mul_assoc, ← pow_succ']
  have hcm5 : (17095992 / 16777216 : ℚ) * (31285667 / 16777216 : ℚ) ≤ (31880112 / 16777216 : ℚ) := by norm_num
  have hc5 : (183 / 100 : ℚ) ^ 63 ≤ (31880112 / 16777216 : ℚ) * (2 : ℚ) ^ 54 := by
    calc (183 / 100 : ℚ) ^ 63 = (183 / 100 : ℚ) ^ 31 * (183 / 100 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((17095992 / 16777216 : ℚ) * (2 : ℚ) ^ 27) * ((31285667 / 16777216 : ℚ) * (2 : ℚ) ^ 27) := mul_le_mul hc4 hp5 (by positivity) (by positivity)
      _ = ((17095992 / 16777216 : ℚ) * (31285667 / 16777216 : ℚ)) * (2 : ℚ) ^ 54 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (31880112 / 16777216 : ℚ) * (2 : ℚ) ^ 54 := mul_le_mul_of_nonneg_right hcm5 (by positivity)
  have hcm6 : (31880112 / 16777216 : ℚ) * (29170304 / 16777216 : ℚ) ≤ (27714746 / 16777216 : ℚ) * 2 := by norm_num
  have hc6 : (183 / 100 : ℚ) ^ 127 ≤ (27714746 / 16777216 : ℚ) * (2 : ℚ) ^ 110 := by
    calc (183 / 100 : ℚ) ^ 127 = (183 / 100 : ℚ) ^ 63 * (183 / 100 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((31880112 / 16777216 : ℚ) * (2 : ℚ) ^ 54) * ((29170304 / 16777216 : ℚ) * (2 : ℚ) ^ 55) := mul_le_mul hc5 hp6 (by positivity) (by positivity)
      _ = ((31880112 / 16777216 : ℚ) * (29170304 / 16777216 : ℚ)) * (2 : ℚ) ^ 109 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((27714746 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 109 := mul_le_mul_of_nonneg_right hcm6 (by positivity)
      _ = (27714746 / 16777216 : ℚ) * (2 : ℚ) ^ 110 := by rw [mul_assoc, ← pow_succ']
  have hcm7 : (27714746 / 16777216 : ℚ) * (25358994 / 16777216 : ℚ) ≤ (20945611 / 16777216 : ℚ) * 2 := by norm_num
  have hc7 : (183 / 100 : ℚ) ^ 255 ≤ (20945611 / 16777216 : ℚ) * (2 : ℚ) ^ 222 := by
    calc (183 / 100 : ℚ) ^ 255 = (183 / 100 : ℚ) ^ 127 * (183 / 100 : ℚ) ^ 128 := by rw [← pow_add]
      _ ≤ ((27714746 / 16777216 : ℚ) * (2 : ℚ) ^ 110) * ((25358994 / 16777216 : ℚ) * (2 : ℚ) ^ 111) := mul_le_mul hc6 hp7 (by positivity) (by positivity)
      _ = ((27714746 / 16777216 : ℚ) * (25358994 / 16777216 : ℚ)) * (2 : ℚ) ^ 221 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((20945611 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 221 := mul_le_mul_of_nonneg_right hcm7 (by positivity)
      _ = (20945611 / 16777216 : ℚ) * (2 : ℚ) ^ 222 := by rw [mul_assoc, ← pow_succ']
  have hcm8 : (20945611 / 16777216 : ℚ) * (19165236 / 16777216 : ℚ) ≤ (23926949 / 16777216 : ℚ) := by norm_num
  have hc8 : (183 / 100 : ℚ) ^ 511 ≤ (23926949 / 16777216 : ℚ) * (2 : ℚ) ^ 445 := by
    calc (183 / 100 : ℚ) ^ 511 = (183 / 100 : ℚ) ^ 255 * (183 / 100 : ℚ) ^ 256 := by rw [← pow_add]
      _ ≤ ((20945611 / 16777216 : ℚ) * (2 : ℚ) ^ 222) * ((19165236 / 16777216 : ℚ) * (2 : ℚ) ^ 223) := mul_le_mul hc7 hp8 (by positivity) (by positivity)
      _ = ((20945611 / 16777216 : ℚ) * (19165236 / 16777216 : ℚ)) * (2 : ℚ) ^ 445 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (23926949 / 16777216 : ℚ) * (2 : ℚ) ^ 445 := mul_le_mul_of_nonneg_right hcm8 (by positivity)
  have hcm9 : (23926949 / 16777216 : ℚ) * (21893160 / 16777216 : ℚ) ≤ (31223090 / 16777216 : ℚ) := by norm_num
  have hc9 : (183 / 100 : ℚ) ^ 1023 ≤ (31223090 / 16777216 : ℚ) * (2 : ℚ) ^ 891 := by
    calc (183 / 100 : ℚ) ^ 1023 = (183 / 100 : ℚ) ^ 511 * (183 / 100 : ℚ) ^ 512 := by rw [← pow_add]
      _ ≤ ((23926949 / 16777216 : ℚ) * (2 : ℚ) ^ 445) * ((21893160 / 16777216 : ℚ) * (2 : ℚ) ^ 446) := mul_le_mul hc8 hp9 (by positivity) (by positivity)
      _ = ((23926949 / 16777216 : ℚ) * (21893160 / 16777216 : ℚ)) * (2 : ℚ) ^ 891 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (31223090 / 16777216 : ℚ) * (2 : ℚ) ^ 891 := mul_le_mul_of_nonneg_right hcm9 (by positivity)
  have hcr4 : (31223090 / 16777216 : ℚ) * (2 : ℚ) ^ 3 ≤ (32955765 / 16777216 : ℚ) ^ 4 := by norm_num
  have h4 : (31223090 / 16777216 : ℚ) * (2 : ℚ) ^ 891 ≤ ((32955765 / 16777216 : ℚ) * (2 : ℚ) ^ 222) ^ 4 := by
    calc (31223090 / 16777216 : ℚ) * (2 : ℚ) ^ 891
        = ((31223090 / 16777216 : ℚ) * (2 : ℚ) ^ 3) * ((2 : ℚ) ^ 222) ^ 4 := by rw [mul_assoc, ← pow_mul, ← pow_add]
      _ ≤ (32955765 / 16777216 : ℚ) ^ 4 * ((2 : ℚ) ^ 222) ^ 4 := mul_le_mul_of_nonneg_right hcr4 (by positivity)
      _ = ((32955765 / 16777216 : ℚ) * (2 : ℚ) ^ 222) ^ 4 := by rw [← mul_pow]
  have hg : (32955765 / 16777216 : ℚ) * (2 : ℚ) ^ 222 ≤ (gammaNumerator : ℚ) / (gammaDenominator : ℚ) := by
    unfold gammaNumerator gammaDenominator
    have h2q : (2 : ℚ) ^ 222 = (2 : ℚ) ^ 30 * ((2 : ℚ) ^ 32) ^ 6 := by rw [← pow_mul, ← pow_add]
    rw [h2q]
    norm_num
  exact (hc9.trans h4).trans (pow_le_pow_left₀ (by positivity) hg 4)

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private def fpParams_n : FPParams where
  alpha := 183 / 100
  M_sq_0 := (2 : ℚ) ^ 554
  S1_nat := 2 ^ 283
  d_swap_num := 801
  d_swap_den := 1000
  e_half := 4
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
    change (1 + (1024 : ℚ)) * (2 : ℚ) ^ 554 ≤ ((2 ^ 283 : Nat) : ℚ) ^ 2
    push_cast
    calc (1 + (1024 : ℚ)) * (2 : ℚ) ^ 554
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 554 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 565 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 566 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 283) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (12 : ℚ) ^ 1024 * 10000 ≤ (2 : ℚ) ^ 4608
    calc (12 : ℚ) ^ 1024 * 10000
        ≤ (2 : ℚ) ^ 3672 * (2 : ℚ) ^ 14 := mul_le_mul pow_12_1024 (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 3686 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 4608 := q_pow2_le (by decide)
  hP_unred := by
    change 7000 * (18 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) ≤ (2 : ℚ) ^ 4608
    push_cast
    calc 7000 * (18 : ℚ) ^ 1024 * (2 : ℚ) ^ 283
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 4271 * (2 : ℚ) ^ 283 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_18_1024 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4567 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 4608 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_801_4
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
    rw [show 64 * (96 - 72) - 1 = 1535 by decide]
    have hnat : 1024 * (2 ^ 283) ^ 2 < 2 ^ 1535 := by
      calc 1024 * (2 ^ 283) ^ 2 ≤ 2 ^ 10 * (2 ^ 283) ^ 2 :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by rw [← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 1535 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 4608 < (2 : ℚ) ^ 6143
    push_cast
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 4608
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 4608 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 5187 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6143 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (56 / 25 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) < (2 : ℚ) ^ 1791
    push_cast
    calc 3 * (56 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 283
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 1192 * (2 : ℚ) ^ 283 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_56_25_1024 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1477 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1791 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (56 / 25 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 1791
    push_cast
    calc 6 * (56 / 25 : ℚ) ^ 1024 * ((2 : ℚ) ^ 283) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 1192 * (2 : ℚ) ^ 566 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_56_25_1024 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1761 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 1791 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (56 / 25 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) * (2 : ℚ) ^ 4608 < (2 : ℚ) ^ 6143
    push_cast
    calc 3 * (56 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 4608
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 1192 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 4608 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_56_25_1024 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 6085 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6143 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (56 / 25 : ℚ) ^ 1024 * ((2 ^ 283 : Nat) : ℚ) * (2 : ℚ) ^ 4608 < (2 : ℚ) ^ 6143
    push_cast
    calc 6 * (56 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 4608
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 1192 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 4608 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_56_25_1024 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 6086 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6143 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 4608 < (2 : ℚ) ^ 4671
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 283 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 4608 * (1000 : ℚ) < (2 : ℚ) ^ 6143
    push_cast
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 283) ^ 2 * (2 : ℚ) ^ 4608 * (1000 : ℚ)
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 4608 * (2 : ℚ) ^ 10 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 5197 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6143 := q_pow2_lt (by decide)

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
    outputLimbs p gammaNumerator gammaDenominator ≤ 8 := by
  have hb := entryBits_le_b hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 13240000000000000000000000000000000000000000000000000000000000000000 := by
    unfold gammaNumerator gammaDenominator; decide
  have hlog : (13240000000000000000000000000000000000000000000000000000000000000000 : Nat).log2 = 222 := by
    rw [Nat.log2_eq_iff (by decide)]
    constructor
    · have h : (2 : Nat) ^ 222 = 2 ^ 30 * (2 ^ 32) ^ 6 := by rw [← pow_mul, ← pow_add]
      rw [h]; norm_num
    · have h : (2 : Nat) ^ (222 + 1) = 2 ^ 31 * (2 ^ 32) ^ 6 := by rw [← pow_mul, ← pow_add]
      rw [h]; norm_num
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
  have hout_words : k * outL ≤ 1024 * 8 := Nat.mul_le_mul hkn houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (5624 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 8)) := by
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
        (33 * 64 + 8 * (5624 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 8))) ≤ spaceBound := by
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
-- 3. Pure lattice math bridges (Hadamard potential & Hermite factor)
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

private theorem hadamard_lllPhi_bound {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) (hk2 : 2 ≤ k) :
    (801 : Int) ^ (1731 * (k * (k - 1) / 2)) * lllPhi (gramMat B0) <
      (1000 : Int) ^ (1731 * (k * (k - 1) / 2)) := by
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
  have hphiI : lllPhi (gramMat B0) ≤ (2 : Int) ^ (554 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := k * (k - 1) / 2
  have hE_pos : 1 ≤ E := by
    have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
    dsimp only [E]; omega
  have hstep : (2 : Int) ^ 554 * (801 : Int) ^ 1731 < (1000 : Int) ^ 1731 := pow_m_801
  have hpow_lt : ((2 : Int) ^ 554 * (801 : Int) ^ 1731) ^ E < ((1000 : Int) ^ 1731) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (801 : Int) ^ (1731 * E) * (2 : Int) ^ (554 * E) = ((2 : Int) ^ 554 * (801 : Int) ^ 1731) ^ E := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hR : (1000 : Int) ^ (1731 * E) = ((1000 : Int) ^ 1731) ^ E := by rw [← pow_mul]
  have hmul : (801 : Int) ^ (1731 * E) * lllPhi (gramMat B0) ≤ (801 : Int) ^ (1731 * E) * (2 : Int) ^ (554 * E) :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  rw [hL] at hmul
  rw [hR]
  exact lt_of_le_of_lt hmul hpow_lt

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ 1024)
    (basis : Basis k) (hdet : basis.det ≠ 0) (Bf : Fin k → Fin k → Int)
    (hlat : SameRowLat Bf (fun r c => basis c r)) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams_n.alpha * gsSqQ Bf (a + 1) (by omega)) :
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
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 fpParams_n.halpha_ge hlov
  rw [hgs0] at hlll
  simp only [Rat.cast_intCast] at hlll
  rw [hdet_sq] at hlll
  have hsq2 : ((squaredNorm v : ℝ) ^ k) ^ 2 ≤
      (((fpParams_n.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hsq_nn k) hlll 2
  have h2even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have halpha_k : ((fpParams_n.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤
      (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k := by
    rw [← pow_mul, mul_comm (k * (k - 1) / 2) 2, h2even, mul_comm k (k - 1), pow_mul]
    have h1 : (fpParams_n.alpha : ℝ) ^ (k - 1) ≤ (fpParams_n.alpha : ℝ) ^ 1023 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams_n.halpha_ge) (by omega)
    have h2 : (fpParams_n.alpha : ℝ) ^ 1023 ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4 := by
      have hq := pow_alpha_1023
      have hR := Rat.cast_le (K := ℝ).mpr hq
      simpa [fpParams_n] using hR
    have halpha_nn : (0 : ℝ) ≤ (fpParams_n.alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (fpParams_n.alpha : ℝ) := by exact_mod_cast fpParams_n.halpha_ge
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
        ≤ (((fpParams_n.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 := hsq2
      _ = ((fpParams_n.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((|basis.det| : ℝ) ^ 2) ^ 2 := by rw [mul_pow]
      _ ≤ (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k * ((|basis.det| : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right halpha_k (by positivity)
  have h4k_ne : 4 * k ≠ 0 := by omega
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) h4k_ne).mp hpow4k

private theorem cyMain_le_cycleBound {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpn : p ≤ 1024) :
    cyMain k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator)
      (2 * (1731 * (k * (k - 1) / 2)) + k) + 1 ≤ cycleBound := by
  have hkn : k ≤ 1024 := hkp.trans hpn
  have hinB : inputLimbs p ≤ 5 := (inputLimbs_bounds hpn).2
  have houtB : outputLimbs p gammaNumerator gammaDenominator ≤ 8 := (outputLimbs_bounds hpn).2
  have htri : k * (k - 1) / 2 ≤ 1024 * 1023 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkn (by omega))
  have hIters : 2 * (1731 * (k * (k - 1) / 2)) + k ≤ 2 * (1731 * (1024 * 1023 / 2)) + 1024 := by omega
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
      (2 * (1731 * (k * (k - 1) / 2)) + k) ≤
      cyMain 1024 5 8 (2 * (1731 * (1024 * 1023 / 2)) + 1024) := by
    unfold cyMain cyFPLLL
    have h1 : max (inputLimbs p) FP_L_B ≤ max 5 FP_L_B := max_le_max_right _ hinB
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 8 := max_le_max_left _ houtB
    have h3 : k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B)) ≤ 1024 * (30 + (7 + 9 * max 5 FP_L_B)) :=
      Nat.mul_le_mul hkn (by omega)
    have h4 : k * (15 + k * (30 + (7 + 9 * max (inputLimbs p) FP_L_B))) ≤
        1024 * (15 + 1024 * (30 + (7 + 9 * max 5 FP_L_B))) := Nat.mul_le_mul hkn (by omega)
    have h5 : (2 * (1731 * (k * (k - 1) / 2)) + k) * cyIter k ≤
        (2 * (1731 * (1024 * 1023 / 2)) + 1024) * cyIter 1024 := Nat.mul_le_mul hIters hiter
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        1024 * (20 + (7 + 9 * max FP_L_B 8)) := Nat.mul_le_mul hkn (by omega)
    omega
  have hn_le : cyMain 1024 5 8 (2 * (1731 * (1024 * 1023 / 2)) + 1024) + 1 ≤ cycleBound := by
    unfold cyMain cyFPLLL cyIter cyLov cySwap cyPass cyFPSR cyFPUpdb cyFPUpdm cyFPLdtmp cyFPSttmp
      cyFPChol cyFPCholOuter cyFPCholInner cyFPGram cyFPGramStep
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
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams_n.M_sq_0 := by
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
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams_n.alpha * gsSqQ Bf (a + 1) (by omega)) →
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
    run_fplll_main lay fpParams_n B0 (s0 := s0) (maxSwaps := 1731 * (k * (k - 1) / 2))
      hdet0 hrows0 (hadamard_lllPhi_bound B0 hdet0 hrows0) hout_fit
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
