import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.GenFPLLL
import Submission.ProgLLLMath

/-!
# Certified RV64IM Ultra-Compact 2-Stage Progressive FP-LLL (`dim-128`, `P = 320`, `L_MU = 5`, `gamma = 10986`)

Implements and formally certifies ultra-compact word-aligned (`P = 320 = 5 × 64` bits, `L_B = 1`, `L_BTMP = 4`,
1-bit shifted `MU` storage `L_MU = 5`, `L_W = 8`, native `1×1` leaf Gram, native `4×1` `fl_updb` leaf,
register-held `8×8` Baugh-Wooley `bi_mul_s8`, in-place `reuse-io` transpose inside `regions.input`,
zero-drift `invD[j]` reciprocal cache with `S_INV = 2^448`, exact Swap-Cascade re-entry, and
Per-Index `bD(j)` Weighted Swap-Cascade cycle accounting) 2-stage Progressive FP-LLL:
- Stage 1: `delta_1 = 976/1000` (`alpha_1 = 13794/10000`, `d_swap = 97601/100000`)
- Stage 2: `delta_2 = 997/1000` (`alpha_2 = 134051/100000`, `d_swap = 99701/100000`, `gamma = 10986/1`)
across all `1 ≤ k ≤ p ≤ 128` and all eligible inputs `RiscvDimensionInput p basis`.
-/

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

open scoped BigOperators
open Gen Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 128

def cycleBound : Nat := 698679719784872

def spaceBound : Nat := 4032992

def gammaNumerator : Nat := 10986

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificates (`fpParams128_s1`, `fpParams128_s2`)
-- =====================================================================

private theorem pow_33_10_128 : (33 / 10 : ℚ) ^ 128 ≤ (2 : ℚ) ^ 221 := by
  have hp0 : (33 / 10 : ℚ) ^ 1 ≤ (27682407 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by norm_num
  have hsq1 : (27682407 / 16777216 : ℚ) ^ 2 ≤ (22837987 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (33 / 10 : ℚ) ^ 2 ≤ (22837987 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (33 / 10 : ℚ) ^ 2 = ((33 / 10 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27682407 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (27682407 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22837987 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      _ = (22837987 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq2 : (22837987 / 16777216 : ℚ) ^ 2 ≤ (31088213 / 16777216 : ℚ) := by norm_num
  have hp2 : (33 / 10 : ℚ) ^ 4 ≤ (31088213 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (33 / 10 : ℚ) ^ 4 = ((33 / 10 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22837987 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (22837987 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ (31088213 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
  have hsq3 : (31088213 / 16777216 : ℚ) ^ 2 ≤ (28803259 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (33 / 10 : ℚ) ^ 8 ≤ (28803259 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by
    calc (33 / 10 : ℚ) ^ 8 = ((33 / 10 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31088213 / 16777216 : ℚ) * (2 : ℚ) ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (31088213 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 12 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((28803259 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (28803259 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (28803259 / 16777216 : ℚ) ^ 2 ≤ (24724834 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (33 / 10 : ℚ) ^ 16 ≤ (24724834 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by
    calc (33 / 10 : ℚ) ^ 16 = ((33 / 10 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28803259 / 16777216 : ℚ) * (2 : ℚ) ^ 13) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (28803259 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 26 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((24724834 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
      _ = (24724834 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by rw [mul_assoc, ← pow_succ']
  have hsq5 : (24724834 / 16777216 : ℚ) ^ 2 ≤ (18218679 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (33 / 10 : ℚ) ^ 32 ≤ (18218679 / 16777216 : ℚ) * (2 : ℚ) ^ 55 := by
    calc (33 / 10 : ℚ) ^ 32 = ((33 / 10 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((24724834 / 16777216 : ℚ) * (2 : ℚ) ^ 27) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (24724834 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 54 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((18218679 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 54 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (18218679 / 16777216 : ℚ) * (2 : ℚ) ^ 55 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (18218679 / 16777216 : ℚ) ^ 2 ≤ (19783990 / 16777216 : ℚ) := by norm_num
  have hp6 : (33 / 10 : ℚ) ^ 64 ≤ (19783990 / 16777216 : ℚ) * (2 : ℚ) ^ 110 := by
    calc (33 / 10 : ℚ) ^ 64 = ((33 / 10 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18218679 / 16777216 : ℚ) * (2 : ℚ) ^ 55) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (18218679 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 110 := by rw [mul_pow, ← pow_mul]
      _ ≤ (19783990 / 16777216 : ℚ) * (2 : ℚ) ^ 110 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
  have hsq7 : (19783990 / 16777216 : ℚ) ^ 2 ≤ (23329632 / 16777216 : ℚ) := by norm_num
  have hp7 : (33 / 10 : ℚ) ^ 128 ≤ (23329632 / 16777216 : ℚ) * (2 : ℚ) ^ 220 := by
    calc (33 / 10 : ℚ) ^ 128 = ((33 / 10 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((19783990 / 16777216 : ℚ) * (2 : ℚ) ^ 110) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (19783990 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 220 := by rw [mul_pow, ← pow_mul]
      _ ≤ (23329632 / 16777216 : ℚ) * (2 : ℚ) ^ 220 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
  have hM : (23329632 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (33 / 10 : ℚ) ^ 128
      ≤ (23329632 / 16777216 : ℚ) * (2 : ℚ) ^ 220 := hp7
    _ ≤ 2 * (2 : ℚ) ^ 220 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 221 := by rw [← pow_succ']

private theorem pow_U_126 : (77517 / 20000 : ℚ) ^ 126 ≤ (20210636 / 16777216 : ℚ) * (2 : ℚ) ^ 246 := by
  have hp0 : (77517 / 20000 : ℚ) ^ 1 ≤ (32512987 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by norm_num
  have hsq1 : (32512987 / 16777216 : ℚ) ^ 2 ≤ (31503866 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (77517 / 20000 : ℚ) ^ 2 ≤ (31503866 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (77517 / 20000 : ℚ) ^ 2 = ((77517 / 20000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((32512987 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (32512987 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((31503866 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      _ = (31503866 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq2 : (31503866 / 16777216 : ℚ) ^ 2 ≤ (29578614 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (77517 / 20000 : ℚ) ^ 4 ≤ (29578614 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by
    calc (77517 / 20000 : ℚ) ^ 4 = ((77517 / 20000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31503866 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (31503866 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((29578614 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (29578614 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (29578614 / 16777216 : ℚ) ^ 2 ≤ (26073886 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (77517 / 20000 : ℚ) ^ 8 ≤ (26073886 / 16777216 : ℚ) * (2 : ℚ) ^ 15 := by
    calc (77517 / 20000 : ℚ) ^ 8 = ((77517 / 20000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((29578614 / 16777216 : ℚ) * (2 : ℚ) ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (29578614 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 14 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((26073886 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (26073886 / 16777216 : ℚ) * (2 : ℚ) ^ 15 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (26073886 / 16777216 : ℚ) ^ 2 ≤ (20261036 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (77517 / 20000 : ℚ) ^ 16 ≤ (20261036 / 16777216 : ℚ) * (2 : ℚ) ^ 31 := by
    calc (77517 / 20000 : ℚ) ^ 16 = ((77517 / 20000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26073886 / 16777216 : ℚ) * (2 : ℚ) ^ 15) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (26073886 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 30 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((20261036 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 30 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
      _ = (20261036 / 16777216 : ℚ) * (2 : ℚ) ^ 31 := by rw [mul_assoc, ← pow_succ']
  have hsq5 : (20261036 / 16777216 : ℚ) ^ 2 ≤ (24468278 / 16777216 : ℚ) := by norm_num
  have hp5 : (77517 / 20000 : ℚ) ^ 32 ≤ (24468278 / 16777216 : ℚ) * (2 : ℚ) ^ 62 := by
    calc (77517 / 20000 : ℚ) ^ 32 = ((77517 / 20000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((20261036 / 16777216 : ℚ) * (2 : ℚ) ^ 31) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (20261036 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 62 := by rw [mul_pow, ← pow_mul]
      _ ≤ (24468278 / 16777216 : ℚ) * (2 : ℚ) ^ 62 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
  have hsq6 : (24468278 / 16777216 : ℚ) ^ 2 ≤ (17842550 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (77517 / 20000 : ℚ) ^ 64 ≤ (17842550 / 16777216 : ℚ) * (2 : ℚ) ^ 125 := by
    calc (77517 / 20000 : ℚ) ^ 64 = ((77517 / 20000 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((24468278 / 16777216 : ℚ) * (2 : ℚ) ^ 62) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (24468278 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 124 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((17842550 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 124 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
      _ = (17842550 / 16777216 : ℚ) * (2 : ℚ) ^ 125 := by rw [mul_assoc, ← pow_succ']
  have hcm1 : (31503866 / 16777216 : ℚ) * (29578614 / 16777216 : ℚ) ≤ (27771017 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (77517 / 20000 : ℚ) ^ 6 ≤ (27771017 / 16777216 : ℚ) * (2 : ℚ) ^ 11 := by
    calc (77517 / 20000 : ℚ) ^ 6 = (77517 / 20000 : ℚ) ^ 2 * (77517 / 20000 : ℚ) ^ 4 := by rw [← pow_add]
      _ ≤ ((31503866 / 16777216 : ℚ) * (2 : ℚ) ^ 3) * ((29578614 / 16777216 : ℚ) * (2 : ℚ) ^ 7) := mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = ((31503866 / 16777216 : ℚ) * (29578614 / 16777216 : ℚ)) * (2 : ℚ) ^ 10 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((27771017 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 10 := mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ = (27771017 / 16777216 : ℚ) * (2 : ℚ) ^ 11 := by rw [mul_assoc, ← pow_succ']
  have hcm2 : (27771017 / 16777216 : ℚ) * (26073886 / 16777216 : ℚ) ≤ (21579812 / 16777216 : ℚ) * 2 := by norm_num
  have hc2 : (77517 / 20000 : ℚ) ^ 14 ≤ (21579812 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by
    calc (77517 / 20000 : ℚ) ^ 14 = (77517 / 20000 : ℚ) ^ 6 * (77517 / 20000 : ℚ) ^ 8 := by rw [← pow_add]
      _ ≤ ((27771017 / 16777216 : ℚ) * (2 : ℚ) ^ 11) * ((26073886 / 16777216 : ℚ) * (2 : ℚ) ^ 15) := mul_le_mul hc1 hp3 (by positivity) (by positivity)
      _ = ((27771017 / 16777216 : ℚ) * (26073886 / 16777216 : ℚ)) * (2 : ℚ) ^ 26 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((21579812 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hcm2 (by positivity)
      _ = (21579812 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by rw [mul_assoc, ← pow_succ']
  have hcm3 : (21579812 / 16777216 : ℚ) * (20261036 / 16777216 : ℚ) ≤ (26060900 / 16777216 : ℚ) := by norm_num
  have hc3 : (77517 / 20000 : ℚ) ^ 30 ≤ (26060900 / 16777216 : ℚ) * (2 : ℚ) ^ 58 := by
    calc (77517 / 20000 : ℚ) ^ 30 = (77517 / 20000 : ℚ) ^ 14 * (77517 / 20000 : ℚ) ^ 16 := by rw [← pow_add]
      _ ≤ ((21579812 / 16777216 : ℚ) * (2 : ℚ) ^ 27) * ((20261036 / 16777216 : ℚ) * (2 : ℚ) ^ 31) := mul_le_mul hc2 hp4 (by positivity) (by positivity)
      _ = ((21579812 / 16777216 : ℚ) * (20261036 / 16777216 : ℚ)) * (2 : ℚ) ^ 58 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (26060900 / 16777216 : ℚ) * (2 : ℚ) ^ 58 := mul_le_mul_of_nonneg_right hcm3 (by positivity)
  have hcm4 : (26060900 / 16777216 : ℚ) * (24468278 / 16777216 : ℚ) ≤ (19003909 / 16777216 : ℚ) * 2 := by norm_num
  have hc4 : (77517 / 20000 : ℚ) ^ 62 ≤ (19003909 / 16777216 : ℚ) * (2 : ℚ) ^ 121 := by
    calc (77517 / 20000 : ℚ) ^ 62 = (77517 / 20000 : ℚ) ^ 30 * (77517 / 20000 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((26060900 / 16777216 : ℚ) * (2 : ℚ) ^ 58) * ((24468278 / 16777216 : ℚ) * (2 : ℚ) ^ 62) := mul_le_mul hc3 hp5 (by positivity) (by positivity)
      _ = ((26060900 / 16777216 : ℚ) * (24468278 / 16777216 : ℚ)) * (2 : ℚ) ^ 120 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((19003909 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 120 := mul_le_mul_of_nonneg_right hcm4 (by positivity)
      _ = (19003909 / 16777216 : ℚ) * (2 : ℚ) ^ 121 := by rw [mul_assoc, ← pow_succ']
  have hcm5 : (19003909 / 16777216 : ℚ) * (17842550 / 16777216 : ℚ) ≤ (20210636 / 16777216 : ℚ) := by norm_num
  have hc5 : (77517 / 20000 : ℚ) ^ 126 ≤ (20210636 / 16777216 : ℚ) * (2 : ℚ) ^ 246 := by
    calc (77517 / 20000 : ℚ) ^ 126 = (77517 / 20000 : ℚ) ^ 62 * (77517 / 20000 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((19003909 / 16777216 : ℚ) * (2 : ℚ) ^ 121) * ((17842550 / 16777216 : ℚ) * (2 : ℚ) ^ 125) := mul_le_mul hc4 hp6 (by positivity) (by positivity)
      _ = ((19003909 / 16777216 : ℚ) * (17842550 / 16777216 : ℚ)) * (2 : ℚ) ^ 246 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (20210636 / 16777216 : ℚ) * (2 : ℚ) ^ 246 := mul_le_mul_of_nonneg_right hcm5 (by positivity)
  exact hc5

private theorem pow_amax_127 : (13794 / 10000 : ℚ) ^ 127 ≤ (2 : ℚ) ^ 60 := by
  have hp0 : (13794 / 10000 : ℚ) ^ 1 ≤ (23142492 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by norm_num
  have hsq1 : (23142492 / 16777216 : ℚ) ^ 2 ≤ (31922754 / 16777216 : ℚ) := by norm_num
  have hp1 : (13794 / 10000 : ℚ) ^ 2 ≤ (31922754 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by
    calc (13794 / 10000 : ℚ) ^ 2 = ((13794 / 10000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23142492 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (23142492 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ (31922754 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
  have hsq2 : (31922754 / 16777216 : ℚ) ^ 2 ≤ (30370421 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (13794 / 10000 : ℚ) ^ 4 ≤ (30370421 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (13794 / 10000 : ℚ) ^ 4 = ((13794 / 10000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31922754 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (31922754 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((30370421 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (30370421 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (30370421 / 16777216 : ℚ) ^ 2 ≤ (27488544 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (13794 / 10000 : ℚ) ^ 8 ≤ (27488544 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (13794 / 10000 : ℚ) ^ 8 = ((13794 / 10000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30370421 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (30370421 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27488544 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (27488544 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (27488544 / 16777216 : ℚ) ^ 2 ≤ (22519233 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (13794 / 10000 : ℚ) ^ 16 ≤ (22519233 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by
    calc (13794 / 10000 : ℚ) ^ 16 = ((13794 / 10000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27488544 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (27488544 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22519233 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
      _ = (22519233 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by rw [mul_assoc, ← pow_succ']
  have hsq5 : (22519233 / 16777216 : ℚ) ^ 2 ≤ (30226461 / 16777216 : ℚ) := by norm_num
  have hp5 : (13794 / 10000 : ℚ) ^ 32 ≤ (30226461 / 16777216 : ℚ) * (2 : ℚ) ^ 14 := by
    calc (13794 / 10000 : ℚ) ^ 32 = ((13794 / 10000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22519233 / 16777216 : ℚ) * (2 : ℚ) ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (22519233 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 14 := by rw [mul_pow, ← pow_mul]
      _ ≤ (30226461 / 16777216 : ℚ) * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
  have hsq6 : (30226461 / 16777216 : ℚ) ^ 2 ≤ (27228563 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (13794 / 10000 : ℚ) ^ 64 ≤ (27228563 / 16777216 : ℚ) * (2 : ℚ) ^ 29 := by
    calc (13794 / 10000 : ℚ) ^ 64 = ((13794 / 10000 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30226461 / 16777216 : ℚ) * (2 : ℚ) ^ 14) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (30226461 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 28 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27228563 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 28 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
      _ = (27228563 / 16777216 : ℚ) * (2 : ℚ) ^ 29 := by rw [mul_assoc, ← pow_succ']
  have hcm1 : (23142492 / 16777216 : ℚ) * (31922754 / 16777216 : ℚ) ≤ (22017124 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (13794 / 10000 : ℚ) ^ 3 ≤ (22017124 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (13794 / 10000 : ℚ) ^ 3 = (13794 / 10000 : ℚ) ^ 1 * (13794 / 10000 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ ((23142492 / 16777216 : ℚ) * (2 : ℚ) ^ 0) * ((31922754 / 16777216 : ℚ) * (2 : ℚ) ^ 0) := mul_le_mul hp0 hp1 (by positivity) (by positivity)
      _ = ((23142492 / 16777216 : ℚ) * (31922754 / 16777216 : ℚ)) * (2 : ℚ) ^ 0 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((22017124 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ = (22017124 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hcm2 : (22017124 / 16777216 : ℚ) * (30370421 / 16777216 : ℚ) ≤ (19927899 / 16777216 : ℚ) * 2 := by norm_num
  have hc2 : (13794 / 10000 : ℚ) ^ 7 ≤ (19927899 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (13794 / 10000 : ℚ) ^ 7 = (13794 / 10000 : ℚ) ^ 3 * (13794 / 10000 : ℚ) ^ 4 := by rw [← pow_add]
      _ ≤ ((22017124 / 16777216 : ℚ) * (2 : ℚ) ^ 1) * ((30370421 / 16777216 : ℚ) * (2 : ℚ) ^ 1) := mul_le_mul hc1 hp2 (by positivity) (by positivity)
      _ = ((22017124 / 16777216 : ℚ) * (30370421 / 16777216 : ℚ)) * (2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((19927899 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hcm2 (by positivity)
      _ = (19927899 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hcm3 : (19927899 / 16777216 : ℚ) * (27488544 / 16777216 : ℚ) ≤ (32650765 / 16777216 : ℚ) := by norm_num
  have hc3 : (13794 / 10000 : ℚ) ^ 15 ≤ (32650765 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (13794 / 10000 : ℚ) ^ 15 = (13794 / 10000 : ℚ) ^ 7 * (13794 / 10000 : ℚ) ^ 8 := by rw [← pow_add]
      _ ≤ ((19927899 / 16777216 : ℚ) * (2 : ℚ) ^ 3) * ((27488544 / 16777216 : ℚ) * (2 : ℚ) ^ 3) := mul_le_mul hc2 hp3 (by positivity) (by positivity)
      _ = ((19927899 / 16777216 : ℚ) * (27488544 / 16777216 : ℚ)) * (2 : ℚ) ^ 6 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (32650765 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hcm3 (by positivity)
  have hcm4 : (32650765 / 16777216 : ℚ) * (22519233 / 16777216 : ℚ) ≤ (21912760 / 16777216 : ℚ) * 2 := by norm_num
  have hc4 : (13794 / 10000 : ℚ) ^ 31 ≤ (21912760 / 16777216 : ℚ) * (2 : ℚ) ^ 14 := by
    calc (13794 / 10000 : ℚ) ^ 31 = (13794 / 10000 : ℚ) ^ 15 * (13794 / 10000 : ℚ) ^ 16 := by rw [← pow_add]
      _ ≤ ((32650765 / 16777216 : ℚ) * (2 : ℚ) ^ 6) * ((22519233 / 16777216 : ℚ) * (2 : ℚ) ^ 7) := mul_le_mul hc3 hp4 (by positivity) (by positivity)
      _ = ((32650765 / 16777216 : ℚ) * (22519233 / 16777216 : ℚ)) * (2 : ℚ) ^ 13 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((21912760 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 13 := mul_le_mul_of_nonneg_right hcm4 (by positivity)
      _ = (21912760 / 16777216 : ℚ) * (2 : ℚ) ^ 14 := by rw [mul_assoc, ← pow_succ']
  have hcm5 : (21912760 / 16777216 : ℚ) * (30226461 / 16777216 : ℚ) ≤ (19739425 / 16777216 : ℚ) * 2 := by norm_num
  have hc5 : (13794 / 10000 : ℚ) ^ 63 ≤ (19739425 / 16777216 : ℚ) * (2 : ℚ) ^ 29 := by
    calc (13794 / 10000 : ℚ) ^ 63 = (13794 / 10000 : ℚ) ^ 31 * (13794 / 10000 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((21912760 / 16777216 : ℚ) * (2 : ℚ) ^ 14) * ((30226461 / 16777216 : ℚ) * (2 : ℚ) ^ 14) := mul_le_mul hc4 hp5 (by positivity) (by positivity)
      _ = ((21912760 / 16777216 : ℚ) * (30226461 / 16777216 : ℚ)) * (2 : ℚ) ^ 28 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((19739425 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 28 := mul_le_mul_of_nonneg_right hcm5 (by positivity)
      _ = (19739425 / 16777216 : ℚ) * (2 : ℚ) ^ 29 := by rw [mul_assoc, ← pow_succ']
  have hcm6 : (19739425 / 16777216 : ℚ) * (27228563 / 16777216 : ℚ) ≤ (32036077 / 16777216 : ℚ) := by norm_num
  have hc6 : (13794 / 10000 : ℚ) ^ 127 ≤ (32036077 / 16777216 : ℚ) * (2 : ℚ) ^ 58 := by
    calc (13794 / 10000 : ℚ) ^ 127 = (13794 / 10000 : ℚ) ^ 63 * (13794 / 10000 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((19739425 / 16777216 : ℚ) * (2 : ℚ) ^ 29) * ((27228563 / 16777216 : ℚ) * (2 : ℚ) ^ 29) := mul_le_mul hc5 hp6 (by positivity) (by positivity)
      _ = ((19739425 / 16777216 : ℚ) * (27228563 / 16777216 : ℚ)) * (2 : ℚ) ^ 58 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (32036077 / 16777216 : ℚ) * (2 : ℚ) ^ 58 := mul_le_mul_of_nonneg_right hcm6 (by positivity)
  have hM : (32036077 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (13794 / 10000 : ℚ) ^ 127
      ≤ (32036077 / 16777216 : ℚ) * (2 : ℚ) ^ 58 := hc6
    _ ≤ 2 * (2 : ℚ) ^ 58 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 59 := by rw [← pow_succ']
    _ ≤ (2 : ℚ) ^ 60 := pow_le_pow_right₀ (by norm_num) (by decide)

private theorem pow_sr_126 : (2349 / 1250 : ℚ) ^ 126 ≤ (2 : ℚ) ^ 115 := by
  have hp0 : (2349 / 1250 : ℚ) ^ 1 ≤ (31527745 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by norm_num
  have hsq1 : (31527745 / 16777216 : ℚ) ^ 2 ≤ (29623470 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (2349 / 1250 : ℚ) ^ 2 ≤ (29623470 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (2349 / 1250 : ℚ) ^ 2 = ((2349 / 1250 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31527745 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (31527745 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((29623470 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      _ = (29623470 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hsq2 : (29623470 / 16777216 : ℚ) ^ 2 ≤ (26153028 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (2349 / 1250 : ℚ) ^ 4 ≤ (26153028 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (2349 / 1250 : ℚ) ^ 4 = ((2349 / 1250 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((29623470 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (29623470 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((26153028 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (26153028 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (26153028 / 16777216 : ℚ) ^ 2 ≤ (20384219 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (2349 / 1250 : ℚ) ^ 8 ≤ (20384219 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by
    calc (2349 / 1250 : ℚ) ^ 8 = ((2349 / 1250 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((26153028 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (26153028 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((20384219 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (20384219 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (20384219 / 16777216 : ℚ) ^ 2 ≤ (24766707 / 16777216 : ℚ) := by norm_num
  have hp4 : (2349 / 1250 : ℚ) ^ 16 ≤ (24766707 / 16777216 : ℚ) * (2 : ℚ) ^ 14 := by
    calc (2349 / 1250 : ℚ) ^ 16 = ((2349 / 1250 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((20384219 / 16777216 : ℚ) * (2 : ℚ) ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (20384219 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 14 := by rw [mul_pow, ← pow_mul]
      _ ≤ (24766707 / 16777216 : ℚ) * (2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
  have hsq5 : (24766707 / 16777216 : ℚ) ^ 2 ≤ (18280440 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (2349 / 1250 : ℚ) ^ 32 ≤ (18280440 / 16777216 : ℚ) * (2 : ℚ) ^ 29 := by
    calc (2349 / 1250 : ℚ) ^ 32 = ((2349 / 1250 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((24766707 / 16777216 : ℚ) * (2 : ℚ) ^ 14) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (24766707 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 28 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((18280440 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 28 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (18280440 / 16777216 : ℚ) * (2 : ℚ) ^ 29 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (18280440 / 16777216 : ℚ) ^ 2 ≤ (19918352 / 16777216 : ℚ) := by norm_num
  have hp6 : (2349 / 1250 : ℚ) ^ 64 ≤ (19918352 / 16777216 : ℚ) * (2 : ℚ) ^ 58 := by
    calc (2349 / 1250 : ℚ) ^ 64 = ((2349 / 1250 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18280440 / 16777216 : ℚ) * (2 : ℚ) ^ 29) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (18280440 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 58 := by rw [mul_pow, ← pow_mul]
      _ ≤ (19918352 / 16777216 : ℚ) * (2 : ℚ) ^ 58 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
  have hcm1 : (29623470 / 16777216 : ℚ) * (26153028 / 16777216 : ℚ) ≤ (23089154 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (2349 / 1250 : ℚ) ^ 6 ≤ (23089154 / 16777216 : ℚ) * (2 : ℚ) ^ 5 := by
    calc (2349 / 1250 : ℚ) ^ 6 = (2349 / 1250 : ℚ) ^ 2 * (2349 / 1250 : ℚ) ^ 4 := by rw [← pow_add]
      _ ≤ ((29623470 / 16777216 : ℚ) * (2 : ℚ) ^ 1) * ((26153028 / 16777216 : ℚ) * (2 : ℚ) ^ 3) := mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = ((29623470 / 16777216 : ℚ) * (26153028 / 16777216 : ℚ)) * (2 : ℚ) ^ 4 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((23089154 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 4 := mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ = (23089154 / 16777216 : ℚ) * (2 : ℚ) ^ 5 := by rw [mul_assoc, ← pow_succ']
  have hcm2 : (23089154 / 16777216 : ℚ) * (20384219 / 16777216 : ℚ) ≤ (28053187 / 16777216 : ℚ) := by norm_num
  have hc2 : (2349 / 1250 : ℚ) ^ 14 ≤ (28053187 / 16777216 : ℚ) * (2 : ℚ) ^ 12 := by
    calc (2349 / 1250 : ℚ) ^ 14 = (2349 / 1250 : ℚ) ^ 6 * (2349 / 1250 : ℚ) ^ 8 := by rw [← pow_add]
      _ ≤ ((23089154 / 16777216 : ℚ) * (2 : ℚ) ^ 5) * ((20384219 / 16777216 : ℚ) * (2 : ℚ) ^ 7) := mul_le_mul hc1 hp3 (by positivity) (by positivity)
      _ = ((23089154 / 16777216 : ℚ) * (20384219 / 16777216 : ℚ)) * (2 : ℚ) ^ 12 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (28053187 / 16777216 : ℚ) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hcm2 (by positivity)
  have hcm3 : (28053187 / 16777216 : ℚ) * (24766707 / 16777216 : ℚ) ≤ (20706209 / 16777216 : ℚ) * 2 := by norm_num
  have hc3 : (2349 / 1250 : ℚ) ^ 30 ≤ (20706209 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by
    calc (2349 / 1250 : ℚ) ^ 30 = (2349 / 1250 : ℚ) ^ 14 * (2349 / 1250 : ℚ) ^ 16 := by rw [← pow_add]
      _ ≤ ((28053187 / 16777216 : ℚ) * (2 : ℚ) ^ 12) * ((24766707 / 16777216 : ℚ) * (2 : ℚ) ^ 14) := mul_le_mul hc2 hp4 (by positivity) (by positivity)
      _ = ((28053187 / 16777216 : ℚ) * (24766707 / 16777216 : ℚ)) * (2 : ℚ) ^ 26 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((20706209 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hcm3 (by positivity)
      _ = (20706209 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by rw [mul_assoc, ← pow_succ']
  have hcm4 : (20706209 / 16777216 : ℚ) * (18280440 / 16777216 : ℚ) ≤ (22561468 / 16777216 : ℚ) := by norm_num
  have hc4 : (2349 / 1250 : ℚ) ^ 62 ≤ (22561468 / 16777216 : ℚ) * (2 : ℚ) ^ 56 := by
    calc (2349 / 1250 : ℚ) ^ 62 = (2349 / 1250 : ℚ) ^ 30 * (2349 / 1250 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((20706209 / 16777216 : ℚ) * (2 : ℚ) ^ 27) * ((18280440 / 16777216 : ℚ) * (2 : ℚ) ^ 29) := mul_le_mul hc3 hp5 (by positivity) (by positivity)
      _ = ((20706209 / 16777216 : ℚ) * (18280440 / 16777216 : ℚ)) * (2 : ℚ) ^ 56 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (22561468 / 16777216 : ℚ) * (2 : ℚ) ^ 56 := mul_le_mul_of_nonneg_right hcm4 (by positivity)
  have hcm5 : (22561468 / 16777216 : ℚ) * (19918352 / 16777216 : ℚ) ≤ (26785569 / 16777216 : ℚ) := by norm_num
  have hc5 : (2349 / 1250 : ℚ) ^ 126 ≤ (26785569 / 16777216 : ℚ) * (2 : ℚ) ^ 114 := by
    calc (2349 / 1250 : ℚ) ^ 126 = (2349 / 1250 : ℚ) ^ 62 * (2349 / 1250 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((22561468 / 16777216 : ℚ) * (2 : ℚ) ^ 56) * ((19918352 / 16777216 : ℚ) * (2 : ℚ) ^ 58) := mul_le_mul hc4 hp6 (by positivity) (by positivity)
      _ = ((22561468 / 16777216 : ℚ) * (19918352 / 16777216 : ℚ)) * (2 : ℚ) ^ 114 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (26785569 / 16777216 : ℚ) * (2 : ℚ) ^ 114 := mul_le_mul_of_nonneg_right hcm5 (by positivity)
  have hM : (26785569 / 16777216 : ℚ) ≤ 2 := by norm_num
  calc (2349 / 1250 : ℚ) ^ 126
      ≤ (26785569 / 16777216 : ℚ) * (2 : ℚ) ^ 114 := hc5
    _ ≤ 2 * (2 : ℚ) ^ 114 := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℚ) ^ 115 := by rw [← pow_succ']

private theorem pow_half_97601_29 : 2 * 97601 ^ 29 < 100000 ^ 29 := by norm_num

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

private theorem pow_103_97601_2941 : (2 : ℚ) ^ 103 * (97601 : ℚ) ^ 2941 < (100000 : ℚ) ^ 2941 := by
  have hp0 : (97601 / 100000 : ℚ) ^ 1 ≤ (32749462 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by norm_num
  have hsq1 : (32749462 / 16777216 : ℚ) ^ 2 ≤ (31963804 / 16777216 : ℚ) * 2 := by norm_num
  have hp1 : (97601 / 100000 : ℚ) ^ 2 ≤ (31963804 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (97601 / 100000 : ℚ) ^ 2 = ((97601 / 100000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((32749462 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (32749462 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((31963804 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
      _ = (31963804 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have hsq2 : (31963804 / 16777216 : ℚ) ^ 2 ≤ (30448579 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (97601 / 100000 : ℚ) ^ 4 ≤ (30448579 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (97601 / 100000 : ℚ) ^ 4 = ((97601 / 100000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31963804 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (31963804 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((30448579 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (30448579 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have hsq3 : (30448579 / 16777216 : ℚ) ^ 2 ≤ (27630209 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (97601 / 100000 : ℚ) ^ 8 ≤ (27630209 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (97601 / 100000 : ℚ) ^ 8 = ((97601 / 100000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30448579 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (30448579 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27630209 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (27630209 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have hsq4 : (27630209 / 16777216 : ℚ) ^ 2 ≤ (22751941 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (97601 / 100000 : ℚ) ^ 16 ≤ (22751941 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (97601 / 100000 : ℚ) ^ 16 = ((97601 / 100000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27630209 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (27630209 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22751941 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
      _ = (22751941 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have hsq5 : (22751941 / 16777216 : ℚ) ^ 2 ≤ (30854394 / 16777216 : ℚ) := by norm_num
  have hp5 : (97601 / 100000 : ℚ) ^ 32 ≤ (30854394 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2 := by
    calc (97601 / 100000 : ℚ) ^ 32 = ((97601 / 100000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22751941 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (22751941 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ (30854394 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
  have hsq6 : (30854394 / 16777216 : ℚ) ^ 2 ≤ (28371622 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (97601 / 100000 : ℚ) ^ 64 ≤ (28371622 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3 := by
    calc (97601 / 100000 : ℚ) ^ 64 = ((97601 / 100000 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30854394 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (30854394 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 4 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((28371622 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 4 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
      _ = (28371622 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3 := by rw [show (4 : Nat) = 3 + 1 by rfl, pow_succ]; ring
  have hsq7 : (28371622 / 16777216 : ℚ) ^ 2 ≤ (23989348 / 16777216 : ℚ) * 2 := by norm_num
  have hp7 : (97601 / 100000 : ℚ) ^ 128 ≤ (23989348 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5 := by
    calc (97601 / 100000 : ℚ) ^ 128 = ((97601 / 100000 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28371622 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp6 2
      _ = (28371622 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((23989348 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq7 (by positivity)
      _ = (23989348 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5 := by rw [show (6 : Nat) = 5 + 1 by rfl, pow_succ]; ring
  have hsq8 : (23989348 / 16777216 : ℚ) ^ 2 ≤ (17150904 / 16777216 : ℚ) * 2 := by norm_num
  have hp8 : (97601 / 100000 : ℚ) ^ 256 ≤ (17150904 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 9 := by
    calc (97601 / 100000 : ℚ) ^ 256 = ((97601 / 100000 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23989348 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hp7 2
      _ = (23989348 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 10 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((17150904 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 10 := mul_le_mul_of_nonneg_right hsq8 (by positivity)
      _ = (17150904 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 9 := by rw [show (10 : Nat) = 9 + 1 by rfl, pow_succ]; ring
  have hsq9 : (17150904 / 16777216 : ℚ) ^ 2 ≤ (17532916 / 16777216 : ℚ) := by norm_num
  have hp9 : (97601 / 100000 : ℚ) ^ 512 ≤ (17532916 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 18 := by
    calc (97601 / 100000 : ℚ) ^ 512 = ((97601 / 100000 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((17150904 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 9) ^ 2 := pow_le_pow_left₀ (by positivity) hp8 2
      _ = (17150904 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 18 := by rw [mul_pow, ← pow_mul]
      _ ≤ (17532916 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 18 := mul_le_mul_of_nonneg_right hsq9 (by positivity)
  have hsq10 : (17532916 / 16777216 : ℚ) ^ 2 ≤ (18322656 / 16777216 : ℚ) := by norm_num
  have hp10 : (97601 / 100000 : ℚ) ^ 1024 ≤ (18322656 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 36 := by
    calc (97601 / 100000 : ℚ) ^ 1024 = ((97601 / 100000 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((17532916 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 18) ^ 2 := pow_le_pow_left₀ (by positivity) hp9 2
      _ = (17532916 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 36 := by rw [mul_pow, ← pow_mul]
      _ ≤ (18322656 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 36 := mul_le_mul_of_nonneg_right hsq10 (by positivity)
  have hsq11 : (18322656 / 16777216 : ℚ) ^ 2 ≤ (20010455 / 16777216 : ℚ) := by norm_num
  have hp11 : (97601 / 100000 : ℚ) ^ 2048 ≤ (20010455 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 72 := by
    calc (97601 / 100000 : ℚ) ^ 2048 = ((97601 / 100000 : ℚ) ^ 1024) ^ 2 := by rw [← pow_mul]
      _ ≤ ((18322656 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 36) ^ 2 := pow_le_pow_left₀ (by positivity) hp10 2
      _ = (18322656 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 72 := by rw [mul_pow, ← pow_mul]
      _ ≤ (20010455 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 72 := mul_le_mul_of_nonneg_right hsq11 (by positivity)
  have hcm1 : (32749462 / 16777216 : ℚ) * (30448579 / 16777216 : ℚ) ≤ (29718119 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (97601 / 100000 : ℚ) ^ 5 ≤ (29718119 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (97601 / 100000 : ℚ) ^ 5 = (97601 / 100000 : ℚ) ^ 1 * (97601 / 100000 : ℚ) ^ 4 := by rw [← pow_add]
      _ ≤ ((32749462 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((30448579 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) := mul_le_mul hp0 hp2 (by positivity) (by positivity)
      _ = ((32749462 / 16777216 : ℚ) * (30448579 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((29718119 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ = (29718119 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have hcm2 : (29718119 / 16777216 : ℚ) * (27630209 / 16777216 : ℚ) ≤ (24471219 / 16777216 : ℚ) * 2 := by norm_num
  have hc2 : (97601 / 100000 : ℚ) ^ 13 ≤ (24471219 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (97601 / 100000 : ℚ) ^ 13 = (97601 / 100000 : ℚ) ^ 5 * (97601 / 100000 : ℚ) ^ 8 := by rw [← pow_add]
      _ ≤ ((29718119 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((27630209 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) := mul_le_mul hc1 hp3 (by positivity) (by positivity)
      _ = ((29718119 / 16777216 : ℚ) * (27630209 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((24471219 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hcm2 (by positivity)
      _ = (24471219 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have hcm3 : (24471219 / 16777216 : ℚ) * (22751941 / 16777216 : ℚ) ≤ (33185943 / 16777216 : ℚ) := by norm_num
  have hc3 : (97601 / 100000 : ℚ) ^ 29 ≤ (33185943 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2 := by
    calc (97601 / 100000 : ℚ) ^ 29 = (97601 / 100000 : ℚ) ^ 13 * (97601 / 100000 : ℚ) ^ 16 := by rw [← pow_add]
      _ ≤ ((24471219 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((22751941 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) := mul_le_mul hc2 hp4 (by positivity) (by positivity)
      _ = ((24471219 / 16777216 : ℚ) * (22751941 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (33185943 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hcm3 (by positivity)
  have hcm4 : (33185943 / 16777216 : ℚ) * (30854394 / 16777216 : ℚ) ≤ (30515557 / 16777216 : ℚ) * 2 := by norm_num
  have hc4 : (97601 / 100000 : ℚ) ^ 61 ≤ (30515557 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3 := by
    calc (97601 / 100000 : ℚ) ^ 61 = (97601 / 100000 : ℚ) ^ 29 * (97601 / 100000 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((33185943 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2) * ((30854394 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2) := mul_le_mul hc3 hp5 (by positivity) (by positivity)
      _ = ((33185943 / 16777216 : ℚ) * (30854394 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 4 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((30515557 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 4 := mul_le_mul_of_nonneg_right hcm4 (by positivity)
      _ = (30515557 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3 := by rw [show (4 : Nat) = 3 + 1 by rfl, pow_succ]; ring
  have hcm5 : (30515557 / 16777216 : ℚ) * (28371622 / 16777216 : ℚ) ≤ (25802131 / 16777216 : ℚ) * 2 := by norm_num
  have hc5 : (97601 / 100000 : ℚ) ^ 125 ≤ (25802131 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5 := by
    calc (97601 / 100000 : ℚ) ^ 125 = (97601 / 100000 : ℚ) ^ 61 * (97601 / 100000 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((30515557 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3) * ((28371622 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3) := mul_le_mul hc4 hp6 (by positivity) (by positivity)
      _ = ((30515557 / 16777216 : ℚ) * (28371622 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 6 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((25802131 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hcm5 (by positivity)
      _ = (25802131 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5 := by rw [show (6 : Nat) = 5 + 1 by rfl, pow_succ]; ring
  have hcm6 : (25802131 / 16777216 : ℚ) * (17150904 / 16777216 : ℚ) ≤ (26376836 / 16777216 : ℚ) := by norm_num
  have hc6 : (97601 / 100000 : ℚ) ^ 381 ≤ (26376836 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 14 := by
    calc (97601 / 100000 : ℚ) ^ 381 = (97601 / 100000 : ℚ) ^ 125 * (97601 / 100000 : ℚ) ^ 256 := by rw [← pow_add]
      _ ≤ ((25802131 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5) * ((17150904 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 9) := mul_le_mul hc5 hp8 (by positivity) (by positivity)
      _ = ((25802131 / 16777216 : ℚ) * (17150904 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 14 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (26376836 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 14 := mul_le_mul_of_nonneg_right hcm6 (by positivity)
  have hcm7 : (26376836 / 16777216 : ℚ) * (17532916 / 16777216 : ℚ) ≤ (27564934 / 16777216 : ℚ) := by norm_num
  have hc7 : (97601 / 100000 : ℚ) ^ 893 ≤ (27564934 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 32 := by
    calc (97601 / 100000 : ℚ) ^ 893 = (97601 / 100000 : ℚ) ^ 381 * (97601 / 100000 : ℚ) ^ 512 := by rw [← pow_add]
      _ ≤ ((26376836 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 14) * ((17532916 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 18) := mul_le_mul hc6 hp9 (by positivity) (by positivity)
      _ = ((26376836 / 16777216 : ℚ) * (17532916 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 32 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (27564934 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 32 := mul_le_mul_of_nonneg_right hcm7 (by positivity)
  have hcm8 : (27564934 / 16777216 : ℚ) * (20010455 / 16777216 : ℚ) ≤ (32877140 / 16777216 : ℚ) := by norm_num
  have hc8 : (97601 / 100000 : ℚ) ^ 2941 ≤ (32877140 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 104 := by
    calc (97601 / 100000 : ℚ) ^ 2941 = (97601 / 100000 : ℚ) ^ 893 * (97601 / 100000 : ℚ) ^ 2048 := by rw [← pow_add]
      _ ≤ ((27564934 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 32) * ((20010455 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 72) := mul_le_mul hc7 hp11 (by positivity) (by positivity)
      _ = ((27564934 / 16777216 : ℚ) * (20010455 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 104 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (32877140 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 104 := mul_le_mul_of_nonneg_right hcm8 (by positivity)
  have h4 : (2 : ℚ) ^ 103 * (97601 / 100000 : ℚ) ^ 2941 < 1 := by
    have hmul := mul_le_mul_of_nonneg_left hc8 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 103)
    have hcancel : (2 : ℚ) ^ 103 * ((32877140 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 104) = (32877140 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
      rw [show (104 : Nat) = 103 + 1 by rfl, pow_add]
      have h21 : (2 : ℚ) ^ 103 * (1 / 2 : ℚ) ^ 103 = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℚ) ^ 103 * ((32877140 / 16777216 : ℚ) * ((1 / 2 : ℚ) ^ 103 * (1 / 2 : ℚ) ^ 1))
          = (32877140 / 16777216 : ℚ) * ((2 : ℚ) ^ 103 * (1 / 2 : ℚ) ^ 103) * (1 / 2 : ℚ) ^ 1 := by ring
        _ = (32877140 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [h21]; ring
    have hnum : (32877140 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 < 1 := by norm_num
    exact lt_of_le_of_lt (hmul.trans_eq hcancel) hnum
  rw [div_pow] at h4
  have hden : (0 : ℚ) < (100000 : ℚ) ^ 2941 := by positivity
  rwa [mul_div_assoc', div_lt_one hden] at h4

private theorem pow_stage2_B : (13794 / 10000 : ℚ) ^ 16 * (99701 / 100000 : ℚ) ^ 1719 < 1 := by
  have hp0 : (13794 / 10000 : ℚ) ^ 1 ≤ (23142492 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by norm_num
  have hsq1 : (23142492 / 16777216 : ℚ) ^ 2 ≤ (31922754 / 16777216 : ℚ) := by norm_num
  have hp1 : (13794 / 10000 : ℚ) ^ 2 ≤ (31922754 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by
    calc (13794 / 10000 : ℚ) ^ 2 = ((13794 / 10000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((23142492 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (23142492 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ (31922754 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
  have hsq2 : (31922754 / 16777216 : ℚ) ^ 2 ≤ (30370421 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (13794 / 10000 : ℚ) ^ 4 ≤ (30370421 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (13794 / 10000 : ℚ) ^ 4 = ((13794 / 10000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31922754 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (31922754 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((30370421 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (30370421 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (30370421 / 16777216 : ℚ) ^ 2 ≤ (27488544 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (13794 / 10000 : ℚ) ^ 8 ≤ (27488544 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (13794 / 10000 : ℚ) ^ 8 = ((13794 / 10000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30370421 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (30370421 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27488544 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (27488544 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (27488544 / 16777216 : ℚ) ^ 2 ≤ (22519233 / 16777216 : ℚ) * 2 := by norm_num
  have hp4 : (13794 / 10000 : ℚ) ^ 16 ≤ (22519233 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by
    calc (13794 / 10000 : ℚ) ^ 16 = ((13794 / 10000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27488544 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (27488544 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22519233 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
      _ = (22519233 / 16777216 : ℚ) * (2 : ℚ) ^ 7 := by rw [mul_assoc, ← pow_succ']
  have bp0 : (99701 / 100000 : ℚ) ^ 1 ≤ (33454105 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by norm_num
  have bsq1 : (33454105 / 16777216 : ℚ) ^ 2 ≤ (33354078 / 16777216 : ℚ) * 2 := by norm_num
  have bp1 : (99701 / 100000 : ℚ) ^ 2 ≤ (33354078 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 2 = ((99701 / 100000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((33454105 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) bp0 2
      _ = (33454105 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((33354078 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bsq1 (by positivity)
      _ = (33354078 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bsq2 : (33354078 / 16777216 : ℚ) ^ 2 ≤ (33154921 / 16777216 : ℚ) * 2 := by norm_num
  have bp2 : (99701 / 100000 : ℚ) ^ 4 ≤ (33154921 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 4 = ((99701 / 100000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((33354078 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) bp1 2
      _ = (33354078 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((33154921 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bsq2 (by positivity)
      _ = (33154921 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bsq3 : (33154921 / 16777216 : ℚ) ^ 2 ≤ (32760167 / 16777216 : ℚ) * 2 := by norm_num
  have bp3 : (99701 / 100000 : ℚ) ^ 8 ≤ (32760167 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 8 = ((99701 / 100000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((33154921 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) bp2 2
      _ = (33154921 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((32760167 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bsq3 (by positivity)
      _ = (32760167 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bsq4 : (32760167 / 16777216 : ℚ) ^ 2 ≤ (31984704 / 16777216 : ℚ) * 2 := by norm_num
  have bp4 : (99701 / 100000 : ℚ) ^ 16 ≤ (31984704 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 16 = ((99701 / 100000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((32760167 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) bp3 2
      _ = (32760167 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((31984704 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bsq4 (by positivity)
      _ = (31984704 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bsq5 : (31984704 / 16777216 : ℚ) ^ 2 ≤ (30488411 / 16777216 : ℚ) * 2 := by norm_num
  have bp5 : (99701 / 100000 : ℚ) ^ 32 ≤ (30488411 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 32 = ((99701 / 100000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31984704 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) bp4 2
      _ = (31984704 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((30488411 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bsq5 (by positivity)
      _ = (30488411 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bsq6 : (30488411 / 16777216 : ℚ) ^ 2 ≤ (27702547 / 16777216 : ℚ) * 2 := by norm_num
  have bp6 : (99701 / 100000 : ℚ) ^ 64 ≤ (27702547 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 64 = ((99701 / 100000 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30488411 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) bp5 2
      _ = (30488411 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27702547 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bsq6 (by positivity)
      _ = (27702547 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bsq7 : (27702547 / 16777216 : ℚ) ^ 2 ≤ (22871230 / 16777216 : ℚ) * 2 := by norm_num
  have bp7 : (99701 / 100000 : ℚ) ^ 128 ≤ (22871230 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 128 = ((99701 / 100000 : ℚ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27702547 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) bp6 2
      _ = (27702547 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((22871230 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bsq7 (by positivity)
      _ = (22871230 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bsq8 : (22871230 / 16777216 : ℚ) ^ 2 ≤ (31178783 / 16777216 : ℚ) := by norm_num
  have bp8 : (99701 / 100000 : ℚ) ^ 256 ≤ (31178783 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2 := by
    calc (99701 / 100000 : ℚ) ^ 256 = ((99701 / 100000 : ℚ) ^ 128) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22871230 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) bp7 2
      _ = (22871230 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ (31178783 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bsq8 (by positivity)
  have bsq9 : (31178783 / 16777216 : ℚ) ^ 2 ≤ (28971330 / 16777216 : ℚ) * 2 := by norm_num
  have bp9 : (99701 / 100000 : ℚ) ^ 512 ≤ (28971330 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3 := by
    calc (99701 / 100000 : ℚ) ^ 512 = ((99701 / 100000 : ℚ) ^ 256) ^ 2 := by rw [← pow_mul]
      _ ≤ ((31178783 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) bp8 2
      _ = (31178783 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 4 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((28971330 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 4 := mul_le_mul_of_nonneg_right bsq9 (by positivity)
      _ = (28971330 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3 := by rw [show (4 : Nat) = 3 + 1 by rfl, pow_succ]; ring
  have bsq10 : (28971330 / 16777216 : ℚ) ^ 2 ≤ (25014221 / 16777216 : ℚ) * 2 := by norm_num
  have bp10 : (99701 / 100000 : ℚ) ^ 1024 ≤ (25014221 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5 := by
    calc (99701 / 100000 : ℚ) ^ 1024 = ((99701 / 100000 : ℚ) ^ 512) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28971330 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) bp9 2
      _ = (28971330 / 16777216 : ℚ) ^ 2 * (1 / 2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((25014221 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right bsq10 (by positivity)
      _ = (25014221 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5 := by rw [show (6 : Nat) = 5 + 1 by rfl, pow_succ]; ring
  have bcm1 : (33454105 / 16777216 : ℚ) * (33354078 / 16777216 : ℚ) ≤ (33254351 / 16777216 : ℚ) * 2 := by norm_num
  have bc1 : (99701 / 100000 : ℚ) ^ 3 ≤ (33254351 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 3 = (99701 / 100000 : ℚ) ^ 1 * (99701 / 100000 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ ((33454105 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((33354078 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) := mul_le_mul bp0 bp1 (by positivity) (by positivity)
      _ = ((33454105 / 16777216 : ℚ) * (33354078 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((33254351 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bcm1 (by positivity)
      _ = (33254351 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bcm2 : (33254351 / 16777216 : ℚ) * (33154921 / 16777216 : ℚ) ≤ (32858413 / 16777216 : ℚ) * 2 := by norm_num
  have bc2 : (99701 / 100000 : ℚ) ^ 7 ≤ (32858413 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 7 = (99701 / 100000 : ℚ) ^ 3 * (99701 / 100000 : ℚ) ^ 4 := by rw [← pow_add]
      _ ≤ ((33254351 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((33154921 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) := mul_le_mul bc1 bp2 (by positivity) (by positivity)
      _ = ((33254351 / 16777216 : ℚ) * (33154921 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((32858413 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bcm2 (by positivity)
      _ = (32858413 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bcm3 : (32858413 / 16777216 : ℚ) * (31984704 / 16777216 : ℚ) ≤ (31321246 / 16777216 : ℚ) * 2 := by norm_num
  have bc3 : (99701 / 100000 : ℚ) ^ 23 ≤ (31321246 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 23 = (99701 / 100000 : ℚ) ^ 7 * (99701 / 100000 : ℚ) ^ 16 := by rw [← pow_add]
      _ ≤ ((32858413 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((31984704 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) := mul_le_mul bc2 bp4 (by positivity) (by positivity)
      _ = ((32858413 / 16777216 : ℚ) * (31984704 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((31321246 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bcm3 (by positivity)
      _ = (31321246 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bcm4 : (31321246 / 16777216 : ℚ) * (30488411 / 16777216 : ℚ) ≤ (28459282 / 16777216 : ℚ) * 2 := by norm_num
  have bc4 : (99701 / 100000 : ℚ) ^ 55 ≤ (28459282 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 55 = (99701 / 100000 : ℚ) ^ 23 * (99701 / 100000 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((31321246 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((30488411 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) := mul_le_mul bc3 bp5 (by positivity) (by positivity)
      _ = ((31321246 / 16777216 : ℚ) * (30488411 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((28459282 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bcm4 (by positivity)
      _ = (28459282 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bcm5 : (28459282 / 16777216 : ℚ) * (22871230 / 16777216 : ℚ) ≤ (19398296 / 16777216 : ℚ) * 2 := by norm_num
  have bc5 : (99701 / 100000 : ℚ) ^ 183 ≤ (19398296 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    calc (99701 / 100000 : ℚ) ^ 183 = (99701 / 100000 : ℚ) ^ 55 * (99701 / 100000 : ℚ) ^ 128 := by rw [← pow_add]
      _ ≤ ((28459282 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((22871230 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) := mul_le_mul bc4 bp7 (by positivity) (by positivity)
      _ = ((28459282 / 16777216 : ℚ) * (22871230 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((19398296 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right bcm5 (by positivity)
      _ = (19398296 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [show (2 : Nat) = 1 + 1 by rfl, pow_succ]; ring
  have bcm6 : (19398296 / 16777216 : ℚ) * (28971330 / 16777216 : ℚ) ≤ (33497479 / 16777216 : ℚ) := by norm_num
  have bc6 : (99701 / 100000 : ℚ) ^ 695 ≤ (33497479 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 4 := by
    calc (99701 / 100000 : ℚ) ^ 695 = (99701 / 100000 : ℚ) ^ 183 * (99701 / 100000 : ℚ) ^ 512 := by rw [← pow_add]
      _ ≤ ((19398296 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1) * ((28971330 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 3) := mul_le_mul bc5 bp9 (by positivity) (by positivity)
      _ = ((19398296 / 16777216 : ℚ) * (28971330 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 4 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (33497479 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 4 := mul_le_mul_of_nonneg_right bcm6 (by positivity)
  have bcm7 : (33497479 / 16777216 : ℚ) * (25014221 / 16777216 : ℚ) ≤ (24971764 / 16777216 : ℚ) * 2 := by norm_num
  have bc7 : (99701 / 100000 : ℚ) ^ 1719 ≤ (24971764 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 8 := by
    calc (99701 / 100000 : ℚ) ^ 1719 = (99701 / 100000 : ℚ) ^ 695 * (99701 / 100000 : ℚ) ^ 1024 := by rw [← pow_add]
      _ ≤ ((33497479 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 4) * ((25014221 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 5) := mul_le_mul bc6 bp10 (by positivity) (by positivity)
      _ = ((33497479 / 16777216 : ℚ) * (25014221 / 16777216 : ℚ)) * (1 / 2 : ℚ) ^ 9 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((24971764 / 16777216 : ℚ) * 2) * (1 / 2 : ℚ) ^ 9 := mul_le_mul_of_nonneg_right bcm7 (by positivity)
      _ = (24971764 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 8 := by rw [show (9 : Nat) = 8 + 1 by rfl, pow_succ]; ring
  have hmul := mul_le_mul hp4 bc7 (by positivity) (by positivity)
  have hcancel : ((22519233 / 16777216 : ℚ) * (2 : ℚ) ^ 7) * ((24971764 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 8) = (22519233 / 16777216 : ℚ) * (24971764 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by
    rw [show (8 : Nat) = 7 + 1 by rfl, pow_add]
    have h21 : (2 : ℚ) ^ 7 * (1 / 2 : ℚ) ^ 7 = 1 := by rw [← mul_pow]; norm_num
    calc ((22519233 / 16777216 : ℚ) * (2 : ℚ) ^ 7) * ((24971764 / 16777216 : ℚ) * ((1 / 2 : ℚ) ^ 7 * (1 / 2 : ℚ) ^ 1))
        = (22519233 / 16777216 : ℚ) * (24971764 / 16777216 : ℚ) * ((2 : ℚ) ^ 7 * (1 / 2 : ℚ) ^ 7) * (1 / 2 : ℚ) ^ 1 := by ring
      _ = (22519233 / 16777216 : ℚ) * (24971764 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 := by rw [h21]; ring
  have hnum : (22519233 / 16777216 : ℚ) * (24971764 / 16777216 : ℚ) * (1 / 2 : ℚ) ^ 1 < 1 := by norm_num
  exact lt_of_le_of_lt (hmul.trans_eq hcancel) hnum

private theorem pow_alpha_127 : (134051 / 100000 : ℚ) ^ 127 ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := by
  have hp0 : (134051 / 100000 : ℚ) ^ 1 ≤ (22490026 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by norm_num
  have hsq1 : (22490026 / 16777216 : ℚ) ^ 2 ≤ (30148105 / 16777216 : ℚ) := by norm_num
  have hp1 : (134051 / 100000 : ℚ) ^ 2 ≤ (30148105 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := by
    calc (134051 / 100000 : ℚ) ^ 2 = ((134051 / 100000 : ℚ) ^ 1) ^ 2 := by rw [← pow_mul]
      _ ≤ ((22490026 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp0 2
      _ = (22490026 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ (30148105 / 16777216 : ℚ) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq1 (by positivity)
  have hsq2 : (30148105 / 16777216 : ℚ) ^ 2 ≤ (27087577 / 16777216 : ℚ) * 2 := by norm_num
  have hp2 : (134051 / 100000 : ℚ) ^ 4 ≤ (27087577 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (134051 / 100000 : ℚ) ^ 4 = ((134051 / 100000 : ℚ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ ((30148105 / 16777216 : ℚ) * (2 : ℚ) ^ 0) ^ 2 := pow_le_pow_left₀ (by positivity) hp1 2
      _ = (30148105 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 0 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((27087577 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (27087577 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hsq3 : (27087577 / 16777216 : ℚ) ^ 2 ≤ (21867062 / 16777216 : ℚ) * 2 := by norm_num
  have hp3 : (134051 / 100000 : ℚ) ^ 8 ≤ (21867062 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by
    calc (134051 / 100000 : ℚ) ^ 8 = ((134051 / 100000 : ℚ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ ((27087577 / 16777216 : ℚ) * (2 : ℚ) ^ 1) ^ 2 := pow_le_pow_left₀ (by positivity) hp2 2
      _ = (27087577 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((21867062 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hsq3 (by positivity)
      _ = (21867062 / 16777216 : ℚ) * (2 : ℚ) ^ 3 := by rw [mul_assoc, ← pow_succ']
  have hsq4 : (21867062 / 16777216 : ℚ) ^ 2 ≤ (28501058 / 16777216 : ℚ) := by norm_num
  have hp4 : (134051 / 100000 : ℚ) ^ 16 ≤ (28501058 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (134051 / 100000 : ℚ) ^ 16 = ((134051 / 100000 : ℚ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ ((21867062 / 16777216 : ℚ) * (2 : ℚ) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hp3 2
      _ = (21867062 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 6 := by rw [mul_pow, ← pow_mul]
      _ ≤ (28501058 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hsq4 (by positivity)
  have hsq5 : (28501058 / 16777216 : ℚ) ^ 2 ≤ (24208734 / 16777216 : ℚ) * 2 := by norm_num
  have hp5 : (134051 / 100000 : ℚ) ^ 32 ≤ (24208734 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by
    calc (134051 / 100000 : ℚ) ^ 32 = ((134051 / 100000 : ℚ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ ((28501058 / 16777216 : ℚ) * (2 : ℚ) ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) hp4 2
      _ = (28501058 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 12 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((24208734 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hsq5 (by positivity)
      _ = (24208734 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by rw [mul_assoc, ← pow_succ']
  have hsq6 : (24208734 / 16777216 : ℚ) ^ 2 ≤ (17466033 / 16777216 : ℚ) * 2 := by norm_num
  have hp6 : (134051 / 100000 : ℚ) ^ 64 ≤ (17466033 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by
    calc (134051 / 100000 : ℚ) ^ 64 = ((134051 / 100000 : ℚ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ ((24208734 / 16777216 : ℚ) * (2 : ℚ) ^ 13) ^ 2 := pow_le_pow_left₀ (by positivity) hp5 2
      _ = (24208734 / 16777216 : ℚ) ^ 2 * (2 : ℚ) ^ 26 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((17466033 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hsq6 (by positivity)
      _ = (17466033 / 16777216 : ℚ) * (2 : ℚ) ^ 27 := by rw [mul_assoc, ← pow_succ']
  have hcm1 : (22490026 / 16777216 : ℚ) * (30148105 / 16777216 : ℚ) ≤ (20206919 / 16777216 : ℚ) * 2 := by norm_num
  have hc1 : (134051 / 100000 : ℚ) ^ 3 ≤ (20206919 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by
    calc (134051 / 100000 : ℚ) ^ 3 = (134051 / 100000 : ℚ) ^ 1 * (134051 / 100000 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ ((22490026 / 16777216 : ℚ) * (2 : ℚ) ^ 0) * ((30148105 / 16777216 : ℚ) * (2 : ℚ) ^ 0) := mul_le_mul hp0 hp1 (by positivity) (by positivity)
      _ = ((22490026 / 16777216 : ℚ) * (30148105 / 16777216 : ℚ)) * (2 : ℚ) ^ 0 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((20206919 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 0 := mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ = (20206919 / 16777216 : ℚ) * (2 : ℚ) ^ 1 := by rw [mul_assoc, ← pow_succ']
  have hcm2 : (20206919 / 16777216 : ℚ) * (27087577 / 16777216 : ℚ) ≤ (32624989 / 16777216 : ℚ) := by norm_num
  have hc2 : (134051 / 100000 : ℚ) ^ 7 ≤ (32624989 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := by
    calc (134051 / 100000 : ℚ) ^ 7 = (134051 / 100000 : ℚ) ^ 3 * (134051 / 100000 : ℚ) ^ 4 := by rw [← pow_add]
      _ ≤ ((20206919 / 16777216 : ℚ) * (2 : ℚ) ^ 1) * ((27087577 / 16777216 : ℚ) * (2 : ℚ) ^ 1) := mul_le_mul hc1 hp2 (by positivity) (by positivity)
      _ = ((20206919 / 16777216 : ℚ) * (27087577 / 16777216 : ℚ)) * (2 : ℚ) ^ 2 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (32624989 / 16777216 : ℚ) * (2 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hcm2 (by positivity)
  have hcm3 : (32624989 / 16777216 : ℚ) * (21867062 / 16777216 : ℚ) ≤ (21261355 / 16777216 : ℚ) * 2 := by norm_num
  have hc3 : (134051 / 100000 : ℚ) ^ 15 ≤ (21261355 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by
    calc (134051 / 100000 : ℚ) ^ 15 = (134051 / 100000 : ℚ) ^ 7 * (134051 / 100000 : ℚ) ^ 8 := by rw [← pow_add]
      _ ≤ ((32624989 / 16777216 : ℚ) * (2 : ℚ) ^ 2) * ((21867062 / 16777216 : ℚ) * (2 : ℚ) ^ 3) := mul_le_mul hc2 hp3 (by positivity) (by positivity)
      _ = ((32624989 / 16777216 : ℚ) * (21867062 / 16777216 : ℚ)) * (2 : ℚ) ^ 5 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((21261355 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 5 := mul_le_mul_of_nonneg_right hcm3 (by positivity)
      _ = (21261355 / 16777216 : ℚ) * (2 : ℚ) ^ 6 := by rw [mul_assoc, ← pow_succ']
  have hcm4 : (21261355 / 16777216 : ℚ) * (28501058 / 16777216 : ℚ) ≤ (18059347 / 16777216 : ℚ) * 2 := by norm_num
  have hc4 : (134051 / 100000 : ℚ) ^ 31 ≤ (18059347 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by
    calc (134051 / 100000 : ℚ) ^ 31 = (134051 / 100000 : ℚ) ^ 15 * (134051 / 100000 : ℚ) ^ 16 := by rw [← pow_add]
      _ ≤ ((21261355 / 16777216 : ℚ) * (2 : ℚ) ^ 6) * ((28501058 / 16777216 : ℚ) * (2 : ℚ) ^ 6) := mul_le_mul hc3 hp4 (by positivity) (by positivity)
      _ = ((21261355 / 16777216 : ℚ) * (28501058 / 16777216 : ℚ)) * (2 : ℚ) ^ 12 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ ((18059347 / 16777216 : ℚ) * 2) * (2 : ℚ) ^ 12 := mul_le_mul_of_nonneg_right hcm4 (by positivity)
      _ = (18059347 / 16777216 : ℚ) * (2 : ℚ) ^ 13 := by rw [mul_assoc, ← pow_succ']
  have hcm5 : (18059347 / 16777216 : ℚ) * (24208734 / 16777216 : ℚ) ≤ (26058789 / 16777216 : ℚ) := by norm_num
  have hc5 : (134051 / 100000 : ℚ) ^ 63 ≤ (26058789 / 16777216 : ℚ) * (2 : ℚ) ^ 26 := by
    calc (134051 / 100000 : ℚ) ^ 63 = (134051 / 100000 : ℚ) ^ 31 * (134051 / 100000 : ℚ) ^ 32 := by rw [← pow_add]
      _ ≤ ((18059347 / 16777216 : ℚ) * (2 : ℚ) ^ 13) * ((24208734 / 16777216 : ℚ) * (2 : ℚ) ^ 13) := mul_le_mul hc4 hp5 (by positivity) (by positivity)
      _ = ((18059347 / 16777216 : ℚ) * (24208734 / 16777216 : ℚ)) * (2 : ℚ) ^ 26 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (26058789 / 16777216 : ℚ) * (2 : ℚ) ^ 26 := mul_le_mul_of_nonneg_right hcm5 (by positivity)
  have hcm6 : (26058789 / 16777216 : ℚ) * (17466033 / 16777216 : ℚ) ≤ (27128677 / 16777216 : ℚ) := by norm_num
  have hc6 : (134051 / 100000 : ℚ) ^ 127 ≤ (27128677 / 16777216 : ℚ) * (2 : ℚ) ^ 53 := by
    calc (134051 / 100000 : ℚ) ^ 127 = (134051 / 100000 : ℚ) ^ 63 * (134051 / 100000 : ℚ) ^ 64 := by rw [← pow_add]
      _ ≤ ((26058789 / 16777216 : ℚ) * (2 : ℚ) ^ 26) * ((17466033 / 16777216 : ℚ) * (2 : ℚ) ^ 27) := mul_le_mul hc5 hp6 (by positivity) (by positivity)
      _ = ((26058789 / 16777216 : ℚ) * (17466033 / 16777216 : ℚ)) * (2 : ℚ) ^ 53 := by rw [mul_mul_mul_comm, ← pow_add]
      _ ≤ (27128677 / 16777216 : ℚ) * (2 : ℚ) ^ 53 := mul_le_mul_of_nonneg_right hcm6 (by positivity)
  have hM : (27128677 / 16777216 : ℚ) * (2 : ℚ) ^ 53 ≤ ((gammaNumerator : ℚ) / (gammaDenominator : ℚ)) ^ 4 := by
    unfold gammaNumerator gammaDenominator; norm_num
  exact hc6.trans hM

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem hP_big_128 : (33 / 10 : ℚ) ^ 128 * 45000000 ≤ (2 : ℚ) ^ 320 := by
  calc (33 / 10 : ℚ) ^ 128 * 45000000
      ≤ (2 : ℚ) ^ 221 * (2 : ℚ) ^ 26 := mul_le_mul pow_33_10_128 (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 247 := by rw [← pow_add]
    _ ≤ (2 : ℚ) ^ 320 := q_pow2_le (by decide)

private theorem cast_S1_128 : ((65 * 2 ^ 48 : Nat) : ℚ) = 65 * (2 : ℚ) ^ 48 := by norm_num

private theorem h65_le_128 : 65 * (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ 55 := by
  calc 65 * (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 48 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 : ℚ) ^ 55 := by rw [← pow_add]

private theorem h65_sq_le_128 : (65 * (2 : ℚ) ^ 48) ^ 2 ≤ (2 : ℚ) ^ 109 := by
  have hsq : (65 : ℚ) ^ 2 ≤ (2 : ℚ) ^ 13 := by norm_num
  calc (65 * (2 : ℚ) ^ 48) ^ 2 = (65 : ℚ) ^ 2 * (2 : ℚ) ^ 96 := by rw [mul_pow, ← pow_mul]
    _ ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 96 := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (2 : ℚ) ^ 109 := by rw [← pow_add]

private theorem hP_unred_128 : 287000 * (77517 / 20000 : ℚ) ^ 126 * ((65 * 2 ^ 48 : Nat) : ℚ) ≤ (2 : ℚ) ^ 320 := by
  rw [cast_S1_128]
  have hc : (287000 : ℚ) * (20210636 / 16777216 : ℚ) * 65 ≤ (2 : ℚ) ^ 26 := by norm_num
  calc 287000 * (77517 / 20000 : ℚ) ^ 126 * (65 * (2 : ℚ) ^ 48)
      ≤ 287000 * ((20210636 / 16777216 : ℚ) * (2 : ℚ) ^ 246) * (65 * (2 : ℚ) ^ 48) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow_U_126 (by norm_num)) (by positivity)
    _ = ((287000 : ℚ) * (20210636 / 16777216 : ℚ) * 65) * ((2 : ℚ) ^ 246 * (2 : ℚ) ^ 48) := by ring
    _ ≤ (2 : ℚ) ^ 26 * ((2 : ℚ) ^ 246 * (2 : ℚ) ^ 48) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2 : ℚ) ^ 320 := by rw [← pow_add, ← pow_add]

private theorem hS1_shr_128 :
    2 * (65 * (2 : ℚ) ^ 48) ^ 2 * (2 : ℚ) ^ FP_P ≤ (1 / 20 : ℚ) * (2 : ℚ) ^ 448 := by
  dsimp only [FP_P]
  have h1 : 2 * (65 * (2 : ℚ) ^ 48) ^ 2 = 8450 * (2 : ℚ) ^ 96 := by ring
  rw [h1, mul_assoc, ← pow_add]
  have h2 : (8450 : ℚ) ≤ (1 / 20 : ℚ) * (2 : ℚ) ^ 32 := by norm_num
  calc (8450 : ℚ) * (2 : ℚ) ^ (96 + 320)
      ≤ ((1 / 20 : ℚ) * (2 : ℚ) ^ 32) * (2 : ℚ) ^ (96 + 320) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (1 / 20 : ℚ) * (2 : ℚ) ^ 448 := by rw [mul_assoc, ← pow_add]

private theorem hInvD_gt256_128 :
    (2 : ℚ) ^ 256 * (13794 / 10000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) < (2 : ℚ) ^ FP_P := by
  dsimp only [FP_N, FP_P]
  rw [show (128 - 1 : Nat) = 127 by decide]
  calc (2 : ℚ) ^ 256 * (13794 / 10000 : ℚ) ^ 127 * (1000 / 999 : ℚ)
      ≤ (2 : ℚ) ^ 256 * (2 : ℚ) ^ 60 * (2 : ℚ) ^ 1 := by
        have := mul_le_mul_of_nonneg_left pow_amax_127 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 256)
        exact mul_le_mul this (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 317 := by rw [← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 320 := q_pow2_lt (by decide)

private theorem hInvD_lt511_128 :
    (13794 / 10000 : ℚ) ^ (FP_N - 1) * (1000 / 999 : ℚ) * (2 : ℚ) ^ 448 < (2 : ℚ) ^ 511 := by
  dsimp only [FP_N]
  rw [show (128 - 1 : Nat) = 127 by decide]
  calc (13794 / 10000 : ℚ) ^ 127 * (1000 / 999 : ℚ) * (2 : ℚ) ^ 448
      ≤ (2 : ℚ) ^ 60 * (2 : ℚ) ^ 1 * (2 : ℚ) ^ 448 :=
        mul_le_mul_of_nonneg_right (mul_le_mul pow_amax_127 (by norm_num) (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 509 := by rw [← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)

private theorem hSR_MU_fit_128 :
    2 * (2349 / 1250 : ℚ) ^ (FP_N - 2) * ((65 * 2 ^ 48 : Nat) : ℚ) * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
  dsimp only [FP_N, FP_P, FP_L_W]
  rw [show (128 - 2 : Nat) = 126 by decide, show 64 * 8 - 1 = 511 by decide, cast_S1_128]
  calc 2 * (2349 / 1250 : ℚ) ^ 126 * (65 * (2 : ℚ) ^ 48) * (2 : ℚ) ^ 320
      ≤ 2 * (2 : ℚ) ^ 115 * (2 : ℚ) ^ 55 * (2 : ℚ) ^ 320 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left pow_sr_126 (by norm_num)) h65_le_128 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 491 := by rw [← pow_succ', ← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)

private theorem hSR_prod_fit_128 :
    4 * (2349 / 1250 : ℚ) ^ (FP_N - 2) * ((65 * 2 ^ 48 : Nat) : ℚ) * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
  dsimp only [FP_N, FP_P, FP_L_W]
  rw [show (128 - 2 : Nat) = 126 by decide, show 64 * 8 - 1 = 511 by decide, cast_S1_128]
  calc 4 * (2349 / 1250 : ℚ) ^ 126 * (65 * (2 : ℚ) ^ 48) * (2 : ℚ) ^ 320
      ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 115 * (2 : ℚ) ^ 55 * (2 : ℚ) ^ 320 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (by norm_num) pow_sr_126 (by positivity) (by positivity)) h65_le_128 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 492 := by rw [← pow_add, ← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)

private theorem hLov_fit_128 :
    (4 * (FP_N : ℚ) + 2) * ((65 * 2 ^ 48 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ FP_P * (FP_DELTA_DEN : ℚ) < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
  dsimp only [FP_N, FP_P, FP_L_W, FP_DELTA_DEN]
  rw [show 64 * 8 - 1 = 511 by decide, cast_S1_128, show ((128 : Nat) : ℚ) = 128 by norm_num,
      show ((1000 : Nat) : ℚ) = 1000 by norm_num]
  calc (4 * (128 : ℚ) + 2) * (65 * (2 : ℚ) ^ 48) ^ 2 * (2 : ℚ) ^ 320 * (1000 : ℚ)
      ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 109 * (2 : ℚ) ^ 320 * (2 : ℚ) ^ 10 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h65_sq_le_128 (by positivity) (by positivity)) (by positivity))
          (by norm_num) (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 449 := by rw [← pow_add, ← pow_add, ← pow_add]
    _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)

private def fpParams128_s1 : FPParams where
  delta_num := 976
  alpha := 13794 / 10000
  M_sq_0 := (2 : ℚ) ^ 103
  S1_nat := 65 * 2 ^ 48
  d_swap_num := 97601
  d_swap_den := 100000
  e_half := 29
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  hLMU_le_W := by decide
  hP_le_LMU := by decide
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
    rw [show (128 - 1 : Nat) = 127 by decide, cast_S1_128, show ((127 : Nat) : ℚ) = 127 by norm_num]
    have hc : (1 + (127 : ℚ) * (501 / 1000 : ℚ) ^ 2) * (2 : ℚ) ^ 7 ≤ (65 : ℚ) ^ 2 := by norm_num
    calc (1 + (127 : ℚ) * (501 / 1000 : ℚ) ^ 2) * (2 : ℚ) ^ 103
        = ((1 + (127 : ℚ) * (501 / 1000 : ℚ) ^ 2) * (2 : ℚ) ^ 7) * (2 : ℚ) ^ 96 := by rw [mul_assoc, ← pow_add]
      _ ≤ (65 : ℚ) ^ 2 * (2 : ℚ) ^ 96 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (65 * (2 : ℚ) ^ 48) ^ 2 := by rw [mul_pow, ← pow_mul]
  hP_big := hP_big_128
  hP_unred := hP_unred_128
  halpha_def := by unfold FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_97601_29
  hS1_fit_B := by
    dsimp only [FP_L_B]
    rw [show 64 * 1 - 1 = 63 by decide]
    have hnat : 65 * 2 ^ 48 < 2 ^ 63 := by
      calc 65 * 2 ^ 48 ≤ 2 ^ 7 * 2 ^ 48 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 55 := by rw [← pow_add]
        _ < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 1) - 1 = 127 by decide]
    have hnat : 128 * (65 * 2 ^ 48) ^ 2 < 2 ^ 127 := by
      have h65 : 65 * 2 ^ 48 ≤ 2 ^ 55 := by
        calc 65 * 2 ^ 48 ≤ 2 ^ 7 * 2 ^ 48 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 55 := by rw [← pow_add]
      calc 128 * (65 * 2 ^ 48) ^ 2 ≤ 2 ^ 7 * (2 ^ 55) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h65 2)
        _ = 2 ^ 117 := by rw [← pow_mul, ← pow_add]
        _ < 2 ^ 127 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_W, FP_P_WORDS]
    rw [show 64 * (8 - 5) - 1 = 191 by decide]
    have hnat : 128 * (65 * 2 ^ 48) ^ 2 < 2 ^ 191 := by
      have h65 : 65 * 2 ^ 48 ≤ 2 ^ 55 := by
        calc 65 * 2 ^ 48 ≤ 2 ^ 7 * 2 ^ 48 := Nat.mul_le_mul_right _ (by decide)
          _ = 2 ^ 55 := by rw [← pow_add]
      calc 128 * (65 * 2 ^ 48) ^ 2 ≤ 2 ^ 7 * (2 ^ 55) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h65 2)
        _ = 2 ^ 117 := by rw [← pow_mul, ← pow_add]
        _ < 2 ^ 191 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hS1_shr := by rw [cast_S1_128]; exact hS1_shr_128
  hInvD_gt256 := hInvD_gt256_128
  hInvD_lt511 := hInvD_lt511_128
  hChol_R_fit := by
    dsimp only [FP_N, FP_P, FP_L_W]
    rw [show 64 * 8 - 1 = 511 by decide, cast_S1_128, show ((128 : Nat) : ℚ) = 128 by norm_num]
    calc (4 * (128 : ℚ) + 2) * (65 * (2 : ℚ) ^ 48) ^ 2 * (2 : ℚ) ^ 320
        ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 109 * (2 : ℚ) ^ 320 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h65_sq_le_128 (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 439 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 511 := q_pow2_lt (by decide)
  hSR_q_fit := by
    dsimp only [FP_N, FP_L_BTMP]
    rw [show (128 - 2 : Nat) = 126 by decide, show 64 * 4 - 1 = 255 by decide, cast_S1_128]
    calc 2 * (2349 / 1250 : ℚ) ^ 126 * (65 * (2 : ℚ) ^ 48)
        ≤ (2 : ℚ) ^ 1 * (2 : ℚ) ^ 115 * (2 : ℚ) ^ 55 :=
          mul_le_mul (mul_le_mul_of_nonneg_left pow_sr_126 (by norm_num)) h65_le_128 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 171 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 255 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    dsimp only [FP_N, FP_L_BTMP]
    rw [show (128 - 2 : Nat) = 126 by decide, show 64 * 4 - 1 = 255 by decide, cast_S1_128]
    calc 4 * (2349 / 1250 : ℚ) ^ 126 * (65 * (2 : ℚ) ^ 48) ^ 2
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 115 * (2 : ℚ) ^ 109 :=
          mul_le_mul (mul_le_mul (by norm_num) pow_sr_126 (by positivity) (by positivity)) h65_sq_le_128 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 226 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 255 := q_pow2_lt (by decide)
  hSR_MU_fit := hSR_MU_fit_128
  hSR_prod_fit := hSR_prod_fit_128
  hMU_store_fit := by
    dsimp only [FP_P, FP_L_MU]
    rw [show 64 * 5 = 320 by decide]
  hLov_fit := hLov_fit_128

private def fpParams128_s2 : FPParams :=
  { fpParams128_s1 with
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

private theorem entryBits_le_48 {p : Nat} (hp : p ≤ 128) : riscvDimensionEntryBits p ≤ 48 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h1 : p ⌈/⌉ 4 ≤ 32 := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)
  omega

private theorem inputLimbs_bounds {p : Nat} (hp : p ≤ 128) : 1 ≤ inputLimbs p ∧ inputLimbs p ≤ 1 := by
  have hb := entryBits_le_48 hp
  constructor
  · by_contra h0
    have hz : inputLimbs p = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : inputLimbs p ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold inputLimbs SIGN_BIT_COUNT WORD_BITS
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem outputLimbs_bounds {p : Nat} (hp : p ≤ 128) :
    1 ≤ outputLimbs p gammaNumerator gammaDenominator ∧
    outputLimbs p gammaNumerator gammaDenominator ≤ 2 := by
  have hb := entryBits_le_48 hp
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 10986 := by
    unfold gammaNumerator gammaDenominator; decide
  have hlog : (10986 : Nat).log2 = 13 := by decide
  constructor
  · by_contra h0
    have hz : outputLimbs p gammaNumerator gammaDenominator = 0 := by omega
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).1 (by rw [← hz] : outputLimbs p gammaNumerator gammaDenominator ≤ 0)
    unfold SIGN_BIT_COUNT WORD_BITS at this; omega
  · unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2 (by omega)

private theorem image_byteSize_eq : Gen.image.byteSize = 7148 := by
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

private theorem mkFPLayout {p k : Nat} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp128 : p ≤ 128) :
    let regions := dimensionRegions p k Gen.image spaceBound gammaNumerator gammaDenominator
    let inL := inputLimbs p
    let outL := outputLimbs p gammaNumerator gammaDenominator
    DimensionLayoutValid p k Gen.image spaceBound gammaNumerator gammaDenominator ∧
    ∃ lay : FPLayout regions k inL outL,
      lay.inBase = DIMENSION_INPUT_BASE ∧
      lay.outBase = regions.output.1 ∧
      lay.sb = regions.scratch.1 := by
  intro regions inL outL
  have hk128 : k ≤ 128 := hkp.trans hp128
  have hinB := inputLimbs_bounds hp128
  have houtB := outputLimbs_bounds hp128
  have hbyte := image_byteSize_eq
  have hk_sq : k * k ≤ 128 * 128 := Nat.mul_le_mul hk128 hk128
  have htri : k * (k - 1) / 2 ≤ 128 * 127 / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hk128 (by omega))
  have hin_words : k * k * inL ≤ 128 * 128 * 1 := Nat.mul_le_mul hk_sq hinB.2
  have hout_words : k * outL ≤ 128 * 2 := Nat.mul_le_mul hk128 houtB.2
  have hin_eq : inputBytes p k = 8 * (1 + k * k * inL) := rfl
  have hout_eq : outputBytes p k gammaNumerator gammaDenominator = 8 * (k * outL) := by
    unfold outputBytes; dsimp only [outL]; ring
  have hfixed : fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator ≤
      33 * 64 + 8 * (7148 + 8 * (1 + 128 * 128 * 1) + 8 * (128 * 2)) := by
    unfold fixedSpaceBits WORD_BITS
    rw [hbyte, hin_eq, hout_eq]; omega
  let scrWords := 32 + 21 * FP_L_W + k * FP_L_BTMP +
    3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU + k * FP_L_W
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 128 * FP_L_BTMP +
      3 * 128 * FP_L_W + (128 * 127 / 2) * FP_L_MU + 128 * FP_L_W := by
    dsimp only [scrWords]
    have h2 := Nat.mul_le_mul_right FP_L_BTMP hk128
    have h3 := Nat.mul_le_mul_right FP_L_W (show 3 * k ≤ 3 * 128 by omega)
    have h4 := Nat.mul_le_mul_right FP_L_MU htri
    have h5 := Nat.mul_le_mul_right FP_L_W hk128
    omega
  have hscr_bytes : 8 * scrWords ≤ (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (32 + 21 * FP_L_W + 128 * FP_L_BTMP +
        3 * 128 * FP_L_W + (128 * 127 / 2) * FP_L_MU + 128 * FP_L_W) +
        (33 * 64 + 8 * (7148 + 8 * (1 + 128 * 128 * 1) + 8 * (128 * 2))) ≤ spaceBound := by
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
    hkN := hk128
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
-- 3. Pure lattice math bridges (Per-Index Stages & Hermite)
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

private def sw1Of (j : Nat) : Nat := 2941 * j
private def sw2Of (k j : Nat) : Nat := (j * (k - j) * 1719 + 15) / 16

private theorem hadamard_stage1_per_idx {k : Nat} (B0 : Fin k → Fin k → Int)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103) (_hk2 : 2 ≤ k) :
    ∀ j, 1 ≤ j → j < k →
      (97601 : ℚ) ^ sw1Of j * (bD (gramMat B0) j : ℚ) < (100000 : ℚ) ^ sw1Of j := by
  intro j hj1 hjk
  have hbD_le : (bD (gramMat B0) j : ℚ) ≤ ((2 : ℚ) ^ 103) ^ j := by
    rw [bD_eq_prod_gsSqQ B0 hdet0 (by omega)]
    have hprod : ∏ t : Fin j, gsSqQ B0 t.val (by omega) ≤ ∏ _t : Fin j, (2 : ℚ) ^ 103 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun t _ => (bStar_props B0 hdet0 t.val (by omega)).2.1.le) (fun t _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 (show t.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin t.val, (gsMuQ B0 t.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B0 t.val (by omega) ≤ rowSqQ B0 t.val (by omega)).trans (hrows0 t.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hpow_lt : ((2 : ℚ) ^ 103 * (97601 : ℚ) ^ 2941) ^ j < ((100000 : ℚ) ^ 2941) ^ j :=
    pow_lt_pow_left₀ pow_103_97601_2941 (by positivity) (by omega)
  have hL : (97601 : ℚ) ^ (2941 * j) * ((2 : ℚ) ^ 103) ^ j = ((2 : ℚ) ^ 103 * (97601 : ℚ) ^ 2941) ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm]
    congr 1; rw [pow_mul]
  have hR : (100000 : ℚ) ^ (2941 * j) = ((100000 : ℚ) ^ 2941) ^ j := by rw [← pow_mul]
  have hmul : (97601 : ℚ) ^ (2941 * j) * (bD (gramMat B0) j : ℚ) ≤
      (97601 : ℚ) ^ (2941 * j) * ((2 : ℚ) ^ 103) ^ j :=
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

private theorem hermite_bound_from_lll {k : Nat} (hk1 : 1 ≤ k) (hk128 : k ≤ 128)
    (basis : Basis k) (hdet : basis.det ≠ 0) (Bf : Fin k → Fin k → Int)
    (hlat : SameRowLat Bf (fun r c => basis c r)) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams128_s2.alpha * gsSqQ Bf (a + 1) (by omega)) :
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
  have hlll := fp_lll_hermite_sq Bf hdetf hk1 fpParams128_s2.halpha_ge hlov
  rw [hgs0] at hlll
  simp only [Rat.cast_intCast] at hlll
  rw [hdet_sq] at hlll
  have hsq2 : ((squaredNorm v : ℝ) ^ k) ^ 2 ≤
      (((fpParams128_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hsq_nn k) hlll 2
  have h2even : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' heven.two_dvd
  have halpha_k : ((fpParams128_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤
      (((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4) ^ k := by
    rw [← pow_mul, mul_comm (k * (k - 1) / 2) 2, h2even, mul_comm k (k - 1), pow_mul]
    have h1 : (fpParams128_s2.alpha : ℝ) ^ (k - 1) ≤ (fpParams128_s2.alpha : ℝ) ^ 127 :=
      pow_le_pow_right₀ (by exact_mod_cast fpParams128_s2.halpha_ge) (by omega)
    have h2 : (fpParams128_s2.alpha : ℝ) ^ 127 ≤ ((gammaNumerator : ℝ) / (gammaDenominator : ℝ)) ^ 4 := by
      have halpha_eq : fpParams128_s2.alpha = 134051 / 100000 := rfl
      rw [halpha_eq, ← Rat.cast_pow, ← Rat.cast_natCast (α := ℝ) gammaNumerator,
          ← Rat.cast_natCast (α := ℝ) gammaDenominator, ← Rat.cast_div, ← Rat.cast_pow]
      exact Rat.cast_le.mpr pow_alpha_127
    have halpha_nn : (0 : ℝ) ≤ (fpParams128_s2.alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (fpParams128_s2.alpha : ℝ) := by exact_mod_cast fpParams128_s2.halpha_ge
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
        ≤ (((fpParams128_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) * (|basis.det| : ℝ) ^ 2) ^ 2 := hsq2
      _ = ((fpParams128_s2.alpha : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((|basis.det| : ℝ) ^ 2) ^ 2 := by rw [mul_pow]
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

private theorem cyMain2_le_cycleBound {p k : Nat} (_hk1 : 1 ≤ k) (hkp : k ≤ p) (hp128 : p ≤ 128) :
    cyMain2 k (outputLimbs p gammaNumerator gammaDenominator)
      sw1Of (sw2Of k) + 1 ≤ cycleBound := by
  have hk128 : k ≤ 128 := hkp.trans hp128
  have hout2 : outputLimbs p gammaNumerator gammaDenominator ≤ 2 := (outputLimbs_bounds hp128).2
  have hgram : cyFPGram k ≤ cyFPGram 128 := by unfold cyFPGram; omega
  have hphi1 : cyPhi k 1 false sw1Of ≤ cyPhi 128 1 false sw1Of := cyPhi_mono hk128 (fun _ _ => le_rfl)
  have hphi2 : cyPhi k 1 false (sw2Of k) ≤ cyPhi 128 1 false (sw2Of 128) :=
    cyPhi_mono hk128 (fun j _ => by
      unfold sw2Of
      exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left j (by omega))) _))
  have hmain_mono : cyMain2 k (outputLimbs p gammaNumerator gammaDenominator)
      sw1Of (sw2Of k) ≤
      cyMain2 128 2 sw1Of (sw2Of 128) := by
    unfold cyMain2 cyFPLLLAt
    have h2 : max FP_L_B (outputLimbs p gammaNumerator gammaDenominator) ≤ max FP_L_B 2 := max_le_max_left _ hout2
    have hswap : k * (5 + 17 * k) ≤ 128 * (5 + 17 * 128) := Nat.mul_le_mul hk128 (by omega)
    have h6 : k * (20 + (7 + 9 * max FP_L_B (outputLimbs p gammaNumerator gammaDenominator))) ≤
        128 * (20 + (7 + 9 * max FP_L_B 2)) := Nat.mul_le_mul hk128 (by omega)
    omega
  have h128_le : cyMain2 128 2 sw1Of (sw2Of 128) + 1 ≤ cycleBound := by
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
  have hk128 : k ≤ 128 := hkp.trans hpn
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
  have hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ fpParams128_s1.M_sq_0 := by
    intro r hr
    rw [rowSqQ_eq_sum]
    have hbits := entryBits_le_48 hpn
    have hsum : ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 48) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hmag : (basis c ⟨r, hr⟩).natAbs < 2 ^ 48 :=
        (hfit c ⟨r, hr⟩).trans_le (Nat.pow_le_pow_right (by decide) hbits)
      have habs : |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 48 := by
        dsimp only [B0]
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast hmag.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hkQ : (k : ℚ) ≤ (2 : ℚ) ^ 7 := by
      have : k ≤ 2 ^ 7 := hk128
      exact_mod_cast this
    calc ∑ c : Fin k, (B0 ⟨r, hr⟩ c : ℚ) ^ 2
        ≤ (k : ℚ) * ((2 : ℚ) ^ 48) ^ 2 := hsum
      _ ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 96 := by
          rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hkQ (by positivity)
      _ = (2 : ℚ) ^ 103 := by rw [← pow_add]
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
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ fpParams128_s2.alpha * gsSqQ Bf (a + 1) (by omega)) →
      ∀ c : Fin k, -(2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) : Int) ≤ Bf ⟨0, by omega⟩ c ∧
        Bf ⟨0, by omega⟩ c < 2 ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
    intro Bf hlat hdetf hlov c
    have hhb := hermite_bound_from_lll hk hk128 basis hdet Bf hlat hdetf hlov
    have hfits := hermite_output_fits hk hkp (by omega : p ≤ 1024) (by unfold gammaDenominator; decide)
      ⟨hdet, hfit⟩ hhb c
    have habs : |Bf ⟨0, by omega⟩ c| < (2 : Int) ^ (64 * outputLimbs p gammaNumerator gammaDenominator - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hfits
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
  obtain ⟨sf, Bf, rMain, hfetch, hx5, hx10, hlatf, hdetf, hlovf, hout_f⟩ :=
    run_fplll_main lay fpParams128_s1 fpParams128_s2 B0 (s0 := s0)
      (sw1 := sw1Of) (sw2 := sw2Of k)
      rfl rfl rfl rfl
      hdet0 hrows0
      (hadamard_stage1_per_idx B0 hdet0 hrows0)
      (stage_progressive_per_idx B0 fpParams128_s1 fpParams128_s2 16 1719 (by decide) pow_stage2_B)
      hout_fit
      rfl
      (by rw [hinBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [houtBase_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      (by rw [hsb_eq]; simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne])
      hin_mem
  have hcy := cyMain2_le_cycleBound hk hkp hpn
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
  refine ⟨?_, ?_, hermite_bound_from_lll hk hk128 basis hdet Bf hlatf hdetf hlovf⟩
  · intro hv0
    have hrow0 : Matrix.of Bf ⟨0, by omega⟩ = 0 := hv0
    exact hdetf (Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun j => congrFun hrow0 j))
  · obtain ⟨c, hc⟩ := hlatf.2 ⟨0, by omega⟩
    exact ⟨c, fun r => (hc r).trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
