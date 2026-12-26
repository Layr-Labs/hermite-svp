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

def cycleBound : Nat := 626860414669311648455107

def spaceBound : Nat := 1515805408

def gammaNumerator : Nat := 90867877115911888243549680674489

def gammaDenominator : Nat := 1

-- =====================================================================
-- 1. Track-level numeric certificate (`fpParams1012_stage1`, `fpParams1012_stage2`) & Hermite bound
-- =====================================================================

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem pow_half_ds : 2 * 4999851 ^ 23265 < 5000000 ^ 23265 := by
  have h1 : ((4999851 : ℚ) / 5000000) ^ 2 ≤ (9999404009 / 10000000000 : ℚ) := by norm_num
  have h4 : (9999404009 / 10000000000 : ℚ) ^ 2 ≤ (4999404027 / 5000000000 : ℚ) := by norm_num
  have h8 : (4999404027 / 5000000000 : ℚ) ^ 2 ≤ (9997616251 / 10000000000 : ℚ) := by norm_num
  have h16 : (9997616251 / 10000000000 : ℚ) ^ 2 ≤ (9995233071 / 10000000000 : ℚ) := by norm_num
  have h32 : (9995233071 / 10000000000 : ℚ) ^ 2 ≤ (1998093683 / 2000000000 : ℚ) := by norm_num
  have h64 : (1998093683 / 2000000000 : ℚ) ^ 2 ≤ (2495236479 / 2500000000 : ℚ) := by norm_num
  have h128 : (2495236479 / 2500000000 : ℚ) ^ 2 ≤ (4980964069 / 5000000000 : ℚ) := by norm_num
  have h256 : (4980964069 / 5000000000 : ℚ) ^ 2 ≤ (9924001223 / 10000000000 : ℚ) := by norm_num
  have h512 : (9924001223 / 10000000000 : ℚ) ^ 2 ≤ (2462145007 / 2500000000 : ℚ) := by norm_num
  have h1024 : (2462145007 / 2500000000 : ℚ) ^ 2 ≤ (9699452857 / 10000000000 : ℚ) := by norm_num
  have h2048 : (9699452857 / 10000000000 : ℚ) ^ 2 ≤ (9407938573 / 10000000000 : ℚ) := by norm_num
  have h4096 : (9407938573 / 10000000000 : ℚ) ^ 2 ≤ (442546541 / 500000000 : ℚ) := by norm_num
  have h8192 : (442546541 / 500000000 : ℚ) ^ 2 ≤ (7833897639 / 10000000000 : ℚ) := by norm_num
  have h16384 : (7833897639 / 10000000000 : ℚ) ^ 2 ≤ (3068497611 / 5000000000 : ℚ) := by norm_num
  have hd2 : ((4999851 : ℚ) / 5000000) ^ 2 ≤ (9999404009 / 10000000000 : ℚ) := h1
  have hd4 : ((4999851 : ℚ) / 5000000) ^ 4 ≤ (4999404027 / 5000000000 : ℚ) := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd2 2).trans h4
  have hd8 : ((4999851 : ℚ) / 5000000) ^ 8 ≤ (9997616251 / 10000000000 : ℚ) := by
    rw [show 8 = 4 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd4 2).trans h8
  have hd16 : ((4999851 : ℚ) / 5000000) ^ 16 ≤ (9995233071 / 10000000000 : ℚ) := by
    rw [show 16 = 8 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd8 2).trans h16
  have hd32 : ((4999851 : ℚ) / 5000000) ^ 32 ≤ (1998093683 / 2000000000 : ℚ) := by
    rw [show 32 = 16 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd16 2).trans h32
  have hd64 : ((4999851 : ℚ) / 5000000) ^ 64 ≤ (2495236479 / 2500000000 : ℚ) := by
    rw [show 64 = 32 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd32 2).trans h64
  have hd128 : ((4999851 : ℚ) / 5000000) ^ 128 ≤ (4980964069 / 5000000000 : ℚ) := by
    rw [show 128 = 64 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd64 2).trans h128
  have hd256 : ((4999851 : ℚ) / 5000000) ^ 256 ≤ (9924001223 / 10000000000 : ℚ) := by
    rw [show 256 = 128 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd128 2).trans h256
  have hd512 : ((4999851 : ℚ) / 5000000) ^ 512 ≤ (2462145007 / 2500000000 : ℚ) := by
    rw [show 512 = 256 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd256 2).trans h512
  have hd1024 : ((4999851 : ℚ) / 5000000) ^ 1024 ≤ (9699452857 / 10000000000 : ℚ) := by
    rw [show 1024 = 512 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd512 2).trans h1024
  have hd2048 : ((4999851 : ℚ) / 5000000) ^ 2048 ≤ (9407938573 / 10000000000 : ℚ) := by
    rw [show 2048 = 1024 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd1024 2).trans h2048
  have hd4096 : ((4999851 : ℚ) / 5000000) ^ 4096 ≤ (442546541 / 500000000 : ℚ) := by
    rw [show 4096 = 2048 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd2048 2).trans h4096
  have hd8192 : ((4999851 : ℚ) / 5000000) ^ 8192 ≤ (7833897639 / 10000000000 : ℚ) := by
    rw [show 8192 = 4096 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd4096 2).trans h8192
  have hd16384 : ((4999851 : ℚ) / 5000000) ^ 16384 ≤ (3068497611 / 5000000000 : ℚ) := by
    rw [show 16384 = 8192 * 2 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hd8192 2).trans h16384
  have hdecomp : ((4999851 : ℚ) / 5000000) ^ 23265 =
      ((4999851 : ℚ) / 5000000) ^ 16384 * ((4999851 : ℚ) / 5000000) ^ 4096 * ((4999851 : ℚ) / 5000000) ^ 2048 * ((4999851 : ℚ) / 5000000) ^ 512 * ((4999851 : ℚ) / 5000000) ^ 128 * ((4999851 : ℚ) / 5000000) ^ 64 * ((4999851 : ℚ) / 5000000) ^ 32 * ((4999851 : ℚ) / 5000000) ^ 1 := by
    rw [show 23265 = 16384 + 4096 + 2048 + 512 + 128 + 64 + 32 + 1 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  have hp0 : ((4999851 : ℚ) / 5000000) ^ 16384 ≤ (3068497611 / 5000000000 : ℚ) := hd16384
  have hp1 : (((4999851 : ℚ) / 5000000) ^ 16384 * ((4999851 : ℚ) / 5000000) ^ 4096) ≤ ((3068497611 / 5000000000 : ℚ) * (442546541 / 500000000 : ℚ)) :=
    mul_le_mul hp0 hd4096 (by positivity) (by positivity)
  have hp2 : ((((4999851 : ℚ) / 5000000) ^ 16384 * ((4999851 : ℚ) / 5000000) ^ 4096) * ((4999851 : ℚ) / 5000000) ^ 2048) ≤ (((3068497611 / 5000000000 : ℚ) * (442546541 / 500000000 : ℚ)) * (9407938573 / 10000000000 : ℚ)) :=
    mul_le_mul hp1 hd2048 (by positivity) (by positivity)
  have hp3 : (((((4999851 : ℚ) / 5000000) ^ 16384 * ((4999851 : ℚ) / 5000000) ^ 4096) * ((4999851 : ℚ) / 5000000) ^ 2048) * ((4999851 : ℚ) / 5000000) ^ 512) ≤ ((((3068497611 / 5000000000 : ℚ) * (442546541 / 500000000 : ℚ)) * (9407938573 / 10000000000 : ℚ)) * (2462145007 / 2500000000 : ℚ)) :=
    mul_le_mul hp2 hd512 (by positivity) (by positivity)
  have hp4 : ((((((4999851 : ℚ) / 5000000) ^ 16384 * ((4999851 : ℚ) / 5000000) ^ 4096) * ((4999851 : ℚ) / 5000000) ^ 2048) * ((4999851 : ℚ) / 5000000) ^ 512) * ((4999851 : ℚ) / 5000000) ^ 128) ≤ (((((3068497611 / 5000000000 : ℚ) * (442546541 / 500000000 : ℚ)) * (9407938573 / 10000000000 : ℚ)) * (2462145007 / 2500000000 : ℚ)) * (4980964069 / 5000000000 : ℚ)) :=
    mul_le_mul hp3 hd128 (by positivity) (by positivity)
  have hp5 : (((((((4999851 : ℚ) / 5000000) ^ 16384 * ((4999851 : ℚ) / 5000000) ^ 4096) * ((4999851 : ℚ) / 5000000) ^ 2048) * ((4999851 : ℚ) / 5000000) ^ 512) * ((4999851 : ℚ) / 5000000) ^ 128) * ((4999851 : ℚ) / 5000000) ^ 64) ≤ ((((((3068497611 / 5000000000 : ℚ) * (442546541 / 500000000 : ℚ)) * (9407938573 / 10000000000 : ℚ)) * (2462145007 / 2500000000 : ℚ)) * (4980964069 / 5000000000 : ℚ)) * (2495236479 / 2500000000 : ℚ)) :=
    mul_le_mul hp4 hd64 (by positivity) (by positivity)
  have hp6 : ((((((((4999851 : ℚ) / 5000000) ^ 16384 * ((4999851 : ℚ) / 5000000) ^ 4096) * ((4999851 : ℚ) / 5000000) ^ 2048) * ((4999851 : ℚ) / 5000000) ^ 512) * ((4999851 : ℚ) / 5000000) ^ 128) * ((4999851 : ℚ) / 5000000) ^ 64) * ((4999851 : ℚ) / 5000000) ^ 32) ≤ (((((((3068497611 / 5000000000 : ℚ) * (442546541 / 500000000 : ℚ)) * (9407938573 / 10000000000 : ℚ)) * (2462145007 / 2500000000 : ℚ)) * (4980964069 / 5000000000 : ℚ)) * (2495236479 / 2500000000 : ℚ)) * (1998093683 / 2000000000 : ℚ)) :=
    mul_le_mul hp5 hd32 (by positivity) (by positivity)
  have hp7 : (((((((((4999851 : ℚ) / 5000000) ^ 16384 * ((4999851 : ℚ) / 5000000) ^ 4096) * ((4999851 : ℚ) / 5000000) ^ 2048) * ((4999851 : ℚ) / 5000000) ^ 512) * ((4999851 : ℚ) / 5000000) ^ 128) * ((4999851 : ℚ) / 5000000) ^ 64) * ((4999851 : ℚ) / 5000000) ^ 32) * ((4999851 : ℚ) / 5000000) ^ 1) ≤ ((((((((3068497611 / 5000000000 : ℚ) * (442546541 / 500000000 : ℚ)) * (9407938573 / 10000000000 : ℚ)) * (2462145007 / 2500000000 : ℚ)) * (4980964069 / 5000000000 : ℚ)) * (2495236479 / 2500000000 : ℚ)) * (1998093683 / 2000000000 : ℚ)) * ((4999851 / 5000000 : ℚ))) :=
    mul_le_mul hp6 (by rw [pow_one]) (by positivity) (by positivity)
  have hh : ((4999851 : ℚ) / 5000000) ^ 23265 < (1 : ℚ) / 2 := by
    rw [hdecomp]; exact hp7.trans_lt (by norm_num)
  have hdiv : ((4999851 : ℚ) ^ 23265) / ((5000000 : ℚ) ^ 23265) < 1 / 2 := by
    simpa [div_pow] using hh
  have hpos : (0 : ℚ) < (5000000 : ℚ) ^ 23265 := by positivity
  have hmul : ((4999851 : ℚ) ^ 23265) < (1 / 2) * ((5000000 : ℚ) ^ 23265) := (div_lt_iff₀ hpos).mp hdiv
  have hfin : (2 : ℚ) * (4999851 : ℚ) ^ 23265 < (5000000 : ℚ) ^ 23265 := by
    calc (2 : ℚ) * (4999851 : ℚ) ^ 23265
        < 2 * ((1 / 2) * (5000000 : ℚ) ^ 23265) := mul_lt_mul_of_pos_left hmul (by norm_num)
      _ = (5000000 : ℚ) ^ 23265 := by ring
  exact_mod_cast hfin

private theorem pow_U_1024 :
    (7044097 / 2000000 : ℚ) ^ 1024 * 10000000000 * ((33 * 2 ^ 277 : Nat) : ℚ) ≤ (2 : ℚ) ^ 2176 := by
  have hstep : (7044097 / 2000000 : ℚ) ^ 256 ≤ (1002 / 1000 : ℚ) * (2 : ℚ) ^ 465 := by norm_num
  have hstep4 := pow_le_pow_left₀ (by positivity) hstep 4
  have hpow : (7044097 / 2000000 : ℚ) ^ 1024 ≤ (1002 / 1000 : ℚ) ^ 4 * (2 : ℚ) ^ 1860 := by
    calc (7044097 / 2000000 : ℚ) ^ 1024 = ((7044097 / 2000000 : ℚ) ^ 256) ^ 4 := by rw [← pow_mul]
      _ ≤ ((1002 / 1000 : ℚ) * (2 : ℚ) ^ 465) ^ 4 := hstep4
      _ = (1002 / 1000 : ℚ) ^ 4 * ((2 : ℚ) ^ 465) ^ 4 := by rw [mul_pow]
      _ = (1002 / 1000 : ℚ) ^ 4 * (2 : ℚ) ^ 1860 := by rw [← pow_mul]
  have hS1eq : ((33 * 2 ^ 277 : Nat) : ℚ) = 33 * (2 : ℚ) ^ 277 := by norm_num
  have hc : (1002 / 1000 : ℚ) ^ 4 * 10000000000 * 33 ≤ (2 : ℚ) ^ 39 := by norm_num
  have hmul : (7044097 / 2000000 : ℚ) ^ 1024 * 10000000000 * ((33 * 2 ^ 277 : Nat) : ℚ) ≤
      ((1002 / 1000 : ℚ) ^ 4 * (2 : ℚ) ^ 1860) * 10000000000 * (33 * (2 : ℚ) ^ 277) := by
    rw [hS1eq]
    have h1 : (7044097 / 2000000 : ℚ) ^ 1024 * 10000000000 * (33 * (2 : ℚ) ^ 277) ≤
        ((1002 / 1000 : ℚ) ^ 4 * (2 : ℚ) ^ 1860) * 10000000000 * (33 * (2 : ℚ) ^ 277) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by norm_num)) (by positivity)
    linarith
  have hfin : ((1002 / 1000 : ℚ) ^ 4 * (2 : ℚ) ^ 1860) * 10000000000 * (33 * (2 : ℚ) ^ 277) ≤ (2 : ℚ) ^ 2176 := by
    have hre : ((1002 / 1000 : ℚ) ^ 4 * (2 : ℚ) ^ 1860) * 10000000000 * (33 * (2 : ℚ) ^ 277) =
        ((1002 / 1000 : ℚ) ^ 4 * 10000000000 * 33) * ((2 : ℚ) ^ 1860 * (2 : ℚ) ^ 277) := by ring
    rw [hre]
    calc ((1002 / 1000 : ℚ) ^ 4 * 10000000000 * 33) * ((2 : ℚ) ^ 1860 * (2 : ℚ) ^ 277)
        ≤ (2 : ℚ) ^ 39 * ((2 : ℚ) ^ 1860 * (2 : ℚ) ^ 277) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (2 : ℚ) ^ 2176 := by rw [← pow_add, ← pow_add]
  exact hmul.trans hfin

private theorem pow_Bsr_1024 : (438957 / 250000 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 832 := by
  have hstep : (438957 / 250000 : ℚ) ^ 256 ≤ (2 : ℚ) * (2 : ℚ) ^ 207 := by norm_num
  have hstep4 := pow_le_pow_left₀ (by positivity) hstep 4
  calc (438957 / 250000 : ℚ) ^ 1024 = ((438957 / 250000 : ℚ) ^ 256) ^ 4 := by rw [← pow_mul]
    _ ≤ ((2 : ℚ) * (2 : ℚ) ^ 207) ^ 4 := hstep4
    _ = (2 : ℚ) ^ 4 * (2 : ℚ) ^ 828 := by rw [mul_pow, ← pow_mul]
    _ = (2 : ℚ) ^ 832 := by rw [← pow_add]

private theorem pow_S0_1024 : (115477 / 100000 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 223 := by
  have hstep : (115477 / 100000 : ℚ) ^ 256 ≤ (5 / 3 : ℚ) * (2 : ℚ) ^ 55 := by norm_num
  have hstep4 := pow_le_pow_left₀ (by positivity) hstep 4
  calc (115477 / 100000 : ℚ) ^ 1024 = ((115477 / 100000 : ℚ) ^ 256) ^ 4 := by rw [← pow_mul]
    _ ≤ ((5 / 3 : ℚ) * (2 : ℚ) ^ 55) ^ 4 := hstep4
    _ = (5 / 3 : ℚ) ^ 4 * (2 : ℚ) ^ 220 := by rw [mul_pow, ← pow_mul]
    _ ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 220 := by
        have hc : (5 / 3 : ℚ) ^ 4 ≤ (2 : ℚ) ^ 3 := by norm_num
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2 : ℚ) ^ 223 := by rw [← pow_add]

private theorem pow_alpha_1011 : (13333973 / 10000000 : ℚ) ^ 1023 ≤ (gammaNumerator : ℚ) ^ 4 := by
  unfold gammaNumerator
  norm_num

private def maxSwaps1_1012 : Nat := 23265 * (554 * (1024 * 1023 / 2))
private def maxSwaps2_1012 : Nat := 0

private theorem S1q : ((33 * 2 ^ 277 : Nat) : ℚ) = 33 * (2 : ℚ) ^ 277 := by norm_num

private theorem S1q_le : ((33 * 2 ^ 277 : Nat) : ℚ) ≤ (2 : ℚ) ^ 283 := by
  rw [S1q]
  have h : (33 : ℚ) ≤ (2 : ℚ) ^ 6 := by norm_num
  calc 33 * (2 : ℚ) ^ 277 ≤ (2 : ℚ) ^ 6 * (2 : ℚ) ^ 277 :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = (2 : ℚ) ^ 283 := by rw [← pow_add]

private theorem S1sq_le : ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 ≤ (2 : ℚ) ^ 566 := by
  have hn : (0 : ℚ) ≤ ((33 * 2 ^ 277 : Nat) : ℚ) := by positivity
  calc ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2
      ≤ ((2 : ℚ) ^ 283) ^ 2 := pow_le_pow_left₀ hn S1q_le 2
    _ = (2 : ℚ) ^ 566 := by rw [← pow_mul]

private theorem big_pow_le :
    10000000000 * (7044097 / 2000000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) ≤ (2 : ℚ) ^ 2176 := by
  calc 10000000000 * (7044097 / 2000000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ)
      = (7044097 / 2000000 : ℚ) ^ 1024 * 10000000000 * ((33 * 2 ^ 277 : Nat) : ℚ) := by ring
    _ ≤ (2 : ℚ) ^ 2176 := pow_U_1024

private theorem bs_rpow_fit_coeff (c : Nat) (hc : c ≤ 2 ^ 14) :
    (c : ℚ) * (438957 / 250000 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 846 := by
  have hp : (438957 / 250000 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 832 := pow_Bsr_1024
  have hcQ : (c : ℚ) ≤ (2 : ℚ) ^ 14 := by exact_mod_cast hc
  calc (c : ℚ) * (438957 / 250000 : ℚ) ^ 1024
      ≤ (2 : ℚ) ^ 14 * (2 : ℚ) ^ 832 := mul_le_mul hcQ hp (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 846 := by rw [← pow_add]

private def fpParams1012 : FPParams where
  alpha := 13333973 / 10000000
  M_sq_0 := (2 : ℚ) ^ 554
  S1_nat := 33 * 2 ^ 277
  d_swap_num := 4999851
  d_swap_den := 5000000
  e_half := 23265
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
  hS1_pos := by
    have h0 : (0 : Nat) < 33 * 2 ^ 277 := by positivity
    exact_mod_cast h0
  hM_S1 := by
    change (1 + (1024 : ℚ)) * (2 : ℚ) ^ 554 ≤ ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2
    rw [S1q]
    have h1 : (1 + (1024 : ℚ)) ≤ (33 : ℚ) ^ 2 := by norm_num
    have hsq : ((2 : ℚ) ^ 277) ^ 2 = (2 : ℚ) ^ 554 := by rw [← pow_mul]
    calc (1 + (1024 : ℚ)) * (2 : ℚ) ^ 554
        ≤ (33 : ℚ) ^ 2 * (2 : ℚ) ^ 554 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (33 : ℚ) ^ 2 * ((2 : ℚ) ^ 277) ^ 2 := by rw [hsq]
      _ = ((33 : ℚ) * (2 : ℚ) ^ 277) ^ 2 := by ring
  hP_big := by
    change (61 / 20 : ℚ) ^ 1024 * 1000000000 ≤ (2 : ℚ) ^ 2176
    have hK : (61 / 20 : ℚ) ^ 1024 ≤ (4 : ℚ) ^ 1024 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 1024
    have h1 : (61 / 20 : ℚ) ^ 1024 * 1000000000 ≤ (4 : ℚ) ^ 1024 * (2 : ℚ) ^ 30 :=
      mul_le_mul hK (by norm_num) (by norm_num) (by positivity)
    calc (61 / 20 : ℚ) ^ 1024 * 1000000000
        ≤ (4 : ℚ) ^ 1024 * (2 : ℚ) ^ 30 := h1
      _ = (2 : ℚ) ^ (2 * 1024) * (2 : ℚ) ^ 30 := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
      _ = (2 : ℚ) ^ 2078 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 2176 := q_pow2_le (by decide)
  hP_unred := by
    change 10000000000 * (7044097 / 2000000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) ≤ (2 : ℚ) ^ 2176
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
    have hle : 33 * 2 ^ 277 ≤ 2 ^ 283 := by
      calc 33 * 2 ^ 277 ≤ 2 ^ 6 * 2 ^ 277 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 283 := by rw [← pow_add]
    exact_mod_cast (lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 283 < 319)))
  hGram_fit_sum := by
    dsimp only [FP_N, FP_L_B]
    rw [show 64 * (2 * 5 + 1) - 1 = 703 by decide]
    have hle : 33 * 2 ^ 277 ≤ 2 ^ 283 := by
      calc 33 * 2 ^ 277 ≤ 2 ^ 6 * 2 ^ 277 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 283 := by rw [← pow_add]
    have hnat : 1024 * (33 * 2 ^ 277) ^ 2 < 2 ^ 703 := by
      calc 1024 * (33 * 2 ^ 277) ^ 2 ≤ 1024 * (2 ^ 283) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by
            rw [show (1024 : Nat) = 2 ^ 10 by decide, ← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 703 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hGram_fit_shift := by
    dsimp only [FP_N, FP_L_R, FP_P_WORDS]
    rw [show 64 * (44 - 34) - 1 = 639 by decide]
    have hle : 33 * 2 ^ 277 ≤ 2 ^ 283 := by
      calc 33 * 2 ^ 277 ≤ 2 ^ 6 * 2 ^ 277 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 283 := by rw [← pow_add]
    have hnat : 1024 * (33 * 2 ^ 277) ^ 2 < 2 ^ 639 := by
      calc 1024 * (33 * 2 ^ 277) ^ 2 ≤ 1024 * (2 ^ 283) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
        _ = 2 ^ 10 * 2 ^ (283 * 2) := by
            rw [show (1024 : Nat) = 2 ^ 10 by decide, ← pow_mul]
        _ = 2 ^ (10 + 283 * 2) := by rw [← pow_add]
        _ < 2 ^ 639 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast hnat
  hChol_R_fit := by
    change (4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176 < (2 : ℚ) ^ (64 * FP_L_W - 1)
    rw [show 64 * FP_L_W - 1 = 3327 by decide]
    have hA : (4 * (1024 : ℚ) + 2) ≤ (2 : ℚ) ^ 13 := by norm_num
    have hsq := S1sq_le
    calc (4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2176 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul hA hsq (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2755 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3327 := q_pow2_lt (by decide)
  hChol_L_fit := by
    change (4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176 < (2 : ℚ) ^ (64 * FP_L_MUL_CHOL - 1)
    rw [show 64 * FP_L_MUL_CHOL - 1 = 2815 by decide]
    have hA : (4 * (1024 : ℚ) + 2) ≤ (2 : ℚ) ^ 13 := by norm_num
    have hsq := S1sq_le
    calc (4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2176 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul hA hsq (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2755 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2815 := q_pow2_lt (by decide)
  hD_div_fit := by
    change 2 * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176 < (2 : ℚ) ^ (64 * FP_L_DIV - 1)
    rw [show 64 * FP_L_DIV - 1 = 2751 by decide]
    have hsq := S1sq_le
    calc 2 * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176
        ≤ (2 : ℚ) ^ 1 * (2 : ℚ) ^ 566 * (2 : ℚ) ^ 2176 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num : (2 : ℚ) ≤ (2 : ℚ) ^ 1) hsq (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2743 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2751 := q_pow2_lt (by decide)
  hMU_L_fit := by
    change (2 : ℚ) ^ 2176 * (((33 * 2 ^ 277 : Nat) : ℚ) * (115477 / 100000 : ℚ) ^ 1024 + 1) < (2 : ℚ) ^ (64 * FP_L_MUL_CHOL - 1)
    rw [show 64 * FP_L_MUL_CHOL - 1 = 2815 by decide]
    have hprod : ((33 * 2 ^ 277 : Nat) : ℚ) * (115477 / 100000 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 506 := by
      calc ((33 * 2 ^ 277 : Nat) : ℚ) * (115477 / 100000 : ℚ) ^ 1024
          ≤ (2 : ℚ) ^ 283 * (2 : ℚ) ^ 223 :=
            mul_le_mul S1q_le pow_S0_1024 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 506 := by rw [← pow_add]
    have h2 : ((33 * 2 ^ 277 : Nat) : ℚ) * (115477 / 100000 : ℚ) ^ 1024 + 1 ≤ (2 : ℚ) ^ 507 := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 506 := one_le_pow₀ (by norm_num)
      linarith
    calc (2 : ℚ) ^ 2176 * (((33 * 2 ^ 277 : Nat) : ℚ) * (115477 / 100000 : ℚ) ^ 1024 + 1)
        ≤ (2 : ℚ) ^ 2176 * (2 : ℚ) ^ 507 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℚ) ^ 2683 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 2815 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (438957 / 250000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) < (2 : ℚ) ^ (64 * FP_L_BQ - 1)
    rw [show 64 * FP_L_BQ - 1 = 1151 by decide]
    calc 3 * (438957 / 250000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ)
        ≤ (2 : ℚ) ^ 846 * (2 : ℚ) ^ 283 := by
          exact mul_le_mul (bs_rpow_fit_coeff 3 (by decide : 3 ≤ 2 ^ 14)) S1q_le (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1129 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 1151 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 7 * (438957 / 250000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ (64 * FP_L_BTMP - 1)
    rw [show 64 * FP_L_BTMP - 1 = 1407 by decide]
    have hcoef : 7 * (438957 / 250000 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 835 := by
      have h7 : (7 : ℚ) ≤ (2 : ℚ) ^ 3 := by norm_num
      calc 7 * (438957 / 250000 : ℚ) ^ 1024
          ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 832 := mul_le_mul h7 pow_Bsr_1024 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 835 := by rw [← pow_add]
    calc 7 * (438957 / 250000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2
        ≤ (2 : ℚ) ^ 835 * (2 : ℚ) ^ 566 :=
          mul_le_mul hcoef S1sq_le (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 1401 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 1407 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (438957 / 250000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) * (2 : ℚ) ^ 2176 < (2 : ℚ) ^ (64 * FP_L_W - 1)
    rw [show 64 * FP_L_W - 1 = 3327 by decide]
    calc 3 * (438957 / 250000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) * (2 : ℚ) ^ 2176
        ≤ (2 : ℚ) ^ 846 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2176 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (bs_rpow_fit_coeff 3 (by decide : 3 ≤ 2 ^ 14)) S1q_le (by positivity) (by positivity))
            (by positivity)
      _ = (2 : ℚ) ^ 3305 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3327 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 7 * (438957 / 250000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) * (2 : ℚ) ^ 2176 < (2 : ℚ) ^ (64 * FP_L_W - 1)
    rw [show 64 * FP_L_W - 1 = 3327 by decide]
    calc 7 * (438957 / 250000 : ℚ) ^ 1024 * ((33 * 2 ^ 277 : Nat) : ℚ) * (2 : ℚ) ^ 2176
        ≤ (2 : ℚ) ^ 846 * (2 : ℚ) ^ 283 * (2 : ℚ) ^ 2176 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (bs_rpow_fit_coeff 7 (by decide : 7 ≤ 2 ^ 14)) S1q_le (by positivity) (by positivity))
            (by positivity)
      _ = (2 : ℚ) ^ 3305 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 3327 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 2176 < (2 : ℚ) ^ (64 * FP_L_MU - 1)
    dsimp only [FP_L_MU]
    rw [show 64 * 35 - 1 = 2239 by decide, ← pow_succ']
    exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176 * (212992 : ℚ) < (2 : ℚ) ^ (64 * FP_L_W - 1)
    rw [show 64 * FP_L_W - 1 = 3327 by decide]
    have hA : (4 * (1024 : ℚ) + 2) ≤ (2 : ℚ) ^ 13 := by norm_num
    have hC : (212992 : ℚ) ≤ (2 : ℚ) ^ 18 := by norm_num
    have hsq := S1sq_le
    have h1 : (4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 566 :=
      mul_le_mul hA hsq (by positivity) (by positivity)
    have h2 : (2 : ℚ) ^ 2176 * (212992 : ℚ) ≤ (2 : ℚ) ^ 2176 * (2 : ℚ) ^ 18 :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    have h3 : (4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176 * (212992 : ℚ)
        = ((4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2) * ((2 : ℚ) ^ 2176 * (212992 : ℚ)) := by ring
    have h5 : ((4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2) * ((2 : ℚ) ^ 2176 * (212992 : ℚ)) ≤
        ((2 : ℚ) ^ 13 * (2 : ℚ) ^ 566) * ((2 : ℚ) ^ 2176 * (2 : ℚ) ^ 18) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h6 : ((2 : ℚ) ^ 13 * (2 : ℚ) ^ 566) * ((2 : ℚ) ^ 2176 * (2 : ℚ) ^ 18) = (2 : ℚ) ^ 2773 := by
      rw [← pow_add, ← pow_add, ← pow_add]
    have h7 : (2 : ℚ) ^ 2773 < (2 : ℚ) ^ 3327 := q_pow2_lt (by decide)
    calc (4 * (1024 : ℚ) + 2) * ((33 * 2 ^ 277 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 2176 * (212992 : ℚ)
        = _ := h3
      _ ≤ _ := h5
      _ = (2 : ℚ) ^ 2773 := h6
      _ < (2 : ℚ) ^ 3327 := h7

private def fpParams1012_stage1 : FPParams := fpParams1012
private def fpParams1012_stage2 : FPParams := fpParams1012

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
  have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 90867877115911888243549680674489 := by decide
  have hlog : (90867877115911888243549680674489 : Nat).log2 = 106 := by decide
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
    k * (k - 1) * 35 ≤ 2 * (k * k * (I : ℚ) + k * (O : ℚ) + 13082211) := by
  have hIcases : I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 := by omega
  have hOcases : O = 1 ∨ O = 2 ∨ O = 3 ∨ O = 4 ∨ O = 5 ∨ O = 6 ∨ O = 7 := by omega
  rcases hIcases with rfl | rfl | rfl | rfl | rfl <;>
    rcases hOcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hkI hkO ⊢
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 33) (b := -41) (c := -26164422) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 33) (b := -43) (c := -26164422) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 33) (b := -45) (c := -26164422) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 33) (b := -47) (c := -26164422) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 33) (b := -49) (c := -26164422) (k := k) (K := 188)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 31) (b := -41) (c := -26164422) (k := k) (K := 232)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 31) (b := -43) (c := -26164422) (k := k) (K := 444)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 31) (b := -45) (c := -26164422) (k := k) (K := 444)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 31) (b := -47) (c := -26164422) (k := k) (K := 444)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 31) (b := -49) (c := -26164422) (k := k) (K := 444)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 29) (b := -41) (c := -26164422) (k := k) (K := 232)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 29) (b := -43) (c := -26164422) (k := k) (K := 488)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 29) (b := -45) (c := -26164422) (k := k) (K := 700)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 29) (b := -47) (c := -26164422) (k := k) (K := 700)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 29) (b := -49) (c := -26164422) (k := k) (K := 700)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 27) (b := -41) (c := -26164422) (k := k) (K := 232)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 27) (b := -43) (c := -26164422) (k := k) (K := 488)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 27) (b := -45) (c := -26164422) (k := k) (K := 744)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 27) (b := -47) (c := -26164422) (k := k) (K := 956)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 27) (b := -49) (c := -26164422) (k := k) (K := 956)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · exfalso; linarith [hk1, hk1024, hkI, hkO]
  · have hq := quad_le_zero (a := 25) (b := -41) (c := -26164422) (k := k) (K := 232)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 25) (b := -43) (c := -26164422) (k := k) (K := 488)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 25) (b := -45) (c := -26164422) (k := k) (K := 744)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 25) (b := -47) (c := -26164422) (k := k) (K := 1000)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]
  · have hq := quad_le_zero (a := 25) (b := -49) (c := -26164422) (k := k) (K := 1024)
      (by norm_num) hk0 (by linarith [hk1024, hkI, hkO]) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [hq]

private theorem concave_quad_nonneg {a b c k K : ℚ} (hK : 0 < K) (hk0 : 0 ≤ k) (hkK : k ≤ K)
    (ha : a < 0) (h0 : 0 ≤ c) (hKv : 0 ≤ a * K * K + b * K + c) :
    0 ≤ a * k * k + b * k + c := by
  have hid : K * (a * k * k + b * k + c) =
      (K - k) * c + k * (a * K * K + b * K + c) + (-a) * (k * (K - k)) * K := by ring
  have h1 : 0 ≤ (K - k) * c := mul_nonneg (by linarith) h0
  have h2 : 0 ≤ k * (a * K * K + b * K + c) := mul_nonneg hk0 hKv
  have h3 : 0 ≤ (-a) * (k * (K - k)) * K :=
    mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hk0 (by linarith))) hK.le
  have hsum : 0 ≤ K * (a * k * k + b * k + c) := by rw [hid]; linarith
  nlinarith [hsum, hK]

private theorem mu_spill_le {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 1024) (hk1 : 1 ≤ k) :
    ((k - 1) * (k - 2) / 2) * FP_L_MU ≤ k * k * inputLimbs p +
      k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS := by
  have hk1024 : k ≤ 1024 := hkp.trans hp
  have hinB := inputLimbs_bounds hp
  have houtB := outputLimbs_bounds hp
  have hroom : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p := by
    have h := (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l (riscvDimensionEntryBits p + SIGN_BIT_COUNT)
    have hs : SIGN_BIT_COUNT = 1 := rfl
    simpa [inputLimbs, WORD_BITS, hs] using h
  have hp4 : p ≤ 4 * (p ⌈/⌉ 4) := (gc_mul_ceilDiv (by decide : 0 < 4)).le_u_l p
  have hp68 : p + 68 ≤ 256 * inputLimbs p := by
    have hr := hroom
    simp only [riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS, SIGN_BIT_COUNT] at hr
    omega
  have hk68 : k + 68 ≤ 256 * inputLimbs p := by omega
  have hO64 : riscvDimensionEntryBits p + 118 ≤ 64 * outputLimbs p gammaNumerator gammaDenominator := by
    have hceil : gammaNumerator ⌈/⌉ gammaDenominator = 90867877115911888243549680674489 := by decide
    have hlog : (90867877115911888243549680674489 : Nat).log2 = 106 := by decide
    unfold outputLimbs OUTPUT_DIMENSION_BITS SIGN_BIT_COUNT WORD_BITS
    rw [hceil]; dsimp only; rw [hlog]
    refine le_trans ?_ ((gc_mul_ceilDiv (by decide : 0 < 64)).le_u_l
      (riscvDimensionEntryBits p + 10 + (106 + 1) + 1))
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
  have heven : 2 ∣ (k - 1) * (k - 2) := by
    rcases Nat.even_or_odd (k - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (k - 2), by rw [hm]; ring⟩
    · have hk2 : k - 2 = 2 * m := by omega
      exact ⟨(k - 1) * m, by rw [hk2]; ring⟩
  have hL : 2 * (((k - 1) * (k - 2) / 2) * FP_L_MU) = (k - 1) * (k - 2) * FP_L_MU := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 ((k - 1) * (k - 2) / 2), Nat.div_mul_cancel heven]
  have hkeyQ : (0 : ℚ) ≤ 2 * ((k : ℚ) * (k : ℚ) * (inputLimbs p : ℚ) +
      (k : ℚ) * (outputLimbs p gammaNumerator gammaDenominator : ℚ) + (FP_ENTRY_WORDS : ℚ)) -
      35 * ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
    have hENT : (FP_ENTRY_WORDS : ℚ) = 13046307 := by unfold FP_ENTRY_WORDS; norm_num
    have hIcases : inputLimbs p = 1 ∨ inputLimbs p = 2 ∨ inputLimbs p = 3 ∨ inputLimbs p = 4 ∨ inputLimbs p = 5 := by omega
    have hOcases : outputLimbs p gammaNumerator gammaDenominator = 3 ∨ outputLimbs p gammaNumerator gammaDenominator = 4 ∨ outputLimbs p gammaNumerator gammaDenominator = 5 ∨ outputLimbs p gammaNumerator gammaDenominator = 6 ∨ outputLimbs p gammaNumerator gammaDenominator = 7 := by omega
    rcases hIcases with hI | hI | hI | hI | hI
    · rcases hOcases with hO | hO | hO | hO | hO
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 188 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (188 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-33 : ℚ)) (b := (111 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (188 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 188 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (188 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-33 : ℚ)) (b := (113 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (188 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 188 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (188 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-33 : ℚ)) (b := (115 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (188 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 188 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (188 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-33 : ℚ)) (b := (117 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (188 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 188 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (188 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-33 : ℚ)) (b := (119 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (188 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
    · rcases hOcases with hO | hO | hO | hO | hO
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 232 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (232 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-31 : ℚ)) (b := (111 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (232 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 444 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (444 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-31 : ℚ)) (b := (113 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (444 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 444 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (444 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-31 : ℚ)) (b := (115 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (444 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 444 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (444 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-31 : ℚ)) (b := (117 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (444 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 444 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (444 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-31 : ℚ)) (b := (119 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (444 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
    · rcases hOcases with hO | hO | hO | hO | hO
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 232 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (232 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-29 : ℚ)) (b := (111 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (232 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 488 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (488 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-29 : ℚ)) (b := (113 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (488 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 700 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (700 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-29 : ℚ)) (b := (115 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (700 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 700 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (700 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-29 : ℚ)) (b := (117 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (700 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 700 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (700 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-29 : ℚ)) (b := (119 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (700 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
    · rcases hOcases with hO | hO | hO | hO | hO
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 232 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (232 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-27 : ℚ)) (b := (111 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (232 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 488 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (488 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-27 : ℚ)) (b := (113 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (488 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 744 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (744 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-27 : ℚ)) (b := (115 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (744 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 956 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (956 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-27 : ℚ)) (b := (117 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (956 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 956 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (956 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-27 : ℚ)) (b := (119 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (956 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
    · rcases hOcases with hO | hO | hO | hO | hO
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 232 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (232 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-25 : ℚ)) (b := (111 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (232 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 488 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (488 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-25 : ℚ)) (b := (113 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (488 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 744 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (744 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-25 : ℚ)) (b := (115 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (744 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 1000 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (1000 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-25 : ℚ)) (b := (117 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (1000 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
      · rw [hI] at hk68 ⊢
        rw [hO] at hkO ⊢
        have hK : k ≤ 1024 := by omega
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hkK : (k : ℚ) ≤ (1024 : ℚ) := by exact_mod_cast hK
        have hnonneg := concave_quad_nonneg (a := (-25 : ℚ)) (b := (119 : ℚ)) (c := (26092544 : ℚ))
          (k := (k : ℚ)) (K := (1024 : ℚ)) (by norm_num) hk0 hkK (by norm_num) (by norm_num) (by norm_num)
        rw [hENT]
        push_cast
        linarith [hnonneg]
  have hquad : (k - 1) * (k - 2) * FP_L_MU ≤
      2 * (k * k * inputLimbs p + k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS) := by
    by_cases hk2 : 2 ≤ k
    · have hLHScast : (((k - 1) * (k - 2) * FP_L_MU : Nat) : ℚ) =
          ((k : ℚ) - 1) * ((k : ℚ) - 2) * (FP_L_MU : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_mul]
        have hk1c : ((k - 1 : Nat) : ℚ) = (k : ℚ) - 1 := by
          rw [Nat.cast_sub hk1]; norm_num
        have hk2c : ((k - 2 : Nat) : ℚ) = (k : ℚ) - 2 := by
          rw [Nat.cast_sub hk2]; norm_num
        rw [hk1c, hk2c]
      have hq2 : ((k : ℚ) - 1) * ((k : ℚ) - 2) * (FP_L_MU : ℚ) ≤
          2 * ((k * k * inputLimbs p + k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS : Nat) : ℚ) := by
        unfold FP_L_MU
        push_cast
        unfold FP_ENTRY_WORDS at hkeyQ ⊢
        linarith [hkeyQ]
      have hq2' : (((k - 1) * (k - 2) * FP_L_MU : Nat) : ℚ) ≤
          2 * ((k * k * inputLimbs p + k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS : Nat) : ℚ) := by
        rw [hLHScast]; exact hq2
      exact_mod_cast hq2'
    · have hk1eq : k = 1 := by omega
      subst hk1eq
      simp [Nat.sub_self]
  have h2 : 2 * (((k - 1) * (k - 2) / 2) * FP_L_MU) ≤
      2 * (k * k * inputLimbs p + k * outputLimbs p gammaNumerator gammaDenominator + FP_ENTRY_WORDS) := by
    rw [hL]; exact hquad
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
  let scrWords := 32 + 21 * FP_L_W + k * k * FP_L_B + 2 * k * FP_L_R + k * FP_L_W
  have hscr_le : scrWords ≤ 32 + 21 * FP_L_W + 1024 * 1024 * FP_L_B +
      2 * 1024 * FP_L_R + 1024 * FP_L_W := by
    dsimp only [scrWords]
    have h1 := Nat.mul_le_mul_right FP_L_B hk_sq
    have h2 := Nat.mul_le_mul_right FP_L_R (show 2 * k ≤ 2 * 1024 by omega)
    have h3 := Nat.mul_le_mul_right FP_L_W (show k ≤ 1024 by omega)
    omega
  have hscr_bytes : 8 * (FP_ENTRY_WORDS + scrWords) ≤
      (spaceBound - fixedSpaceBits p k Gen.image gammaNumerator gammaDenominator) / 8 := by
    have hnum : 64 * (FP_ENTRY_WORDS + 32 + 21 * FP_L_W + 1024 * 1024 * FP_L_B +
        2 * 1024 * FP_L_R + 1024 * FP_L_W) +
        (33 * 64 + 8 * (5652 + 8 * (1 + 1024 * 1024 * 5) + 8 * (1024 * 7))) ≤ spaceBound := by
      unfold FP_ENTRY_WORDS FP_L_W FP_L_B FP_L_R spaceBound; decide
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
    unfold FP_L_W FP_L_B FP_L_R at hscr_le ⊢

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
      ((k - 1) * (k - 2) / 2) * (8 * FP_L_MU) ≤ regions.scratch.1 + FP_ENTRY_BYTES := by
    rw [hsb_def]
    have hspill := mu_spill_le hkp hp1012 hk1
    have hout1 : 1 ≤ outL := houtB.1
    have hkout1 : k ≤ k * outL := by
      calc k = k * 1 := by ring
        _ ≤ k * outL := Nat.mul_le_mul_left k hout1
    have hsp8 : ((k - 1) * (k - 2) / 2) * (8 * FP_L_MU) ≤
        8 * (k * k * inL) + 8 * (k * outL) + 8 * FP_ENTRY_WORDS := by
      have h := Nat.mul_le_mul_left 8 hspill
      have hmul : 8 * (((k - 1) * (k - 2) / 2) * FP_L_MU) = ((k - 1) * (k - 2) / 2) * (8 * FP_L_MU) := by ring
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
      (((k - 1) * (k - 2) / 2) * FP_L_MU) true := by
    refine ⟨by decide, by
      have h1 := hmu_end_le
      have h2 := hsb_le_end
      have h3 := hvalid.2.2
      have hdata : Riscv.dataBase Gen.image = MEMORY_BYTES := by
        simp [Riscv.dataBase, MEMORY_BYTES, Gen.image_data_empty]
      unfold MEMORY_BYTES at hdata ⊢
      have hmul : 8 * (((k - 1) * (k - 2) / 2) * FP_L_MU) = ((k - 1) * (k - 2) / 2) * (8 * FP_L_MU) := by ring
      omega, fun t ht => ?_⟩
    have hmal : (DIMENSION_INPUT_BASE + 8 + 8 * t) % 8 = 0 := by
      unfold DIMENSION_INPUT_BASE; omega
    have hmin : regions.input.1 ≤ DIMENSION_INPUT_BASE + 8 + 8 * t := by
      simp only [regions, dimensionRegions, DIMENSION_INPUT_BASE]; omega
    have hmend : DIMENSION_INPUT_BASE + 8 + 8 * t + 8 ≤ regions.scratch.1 + FP_ENTRY_BYTES := by
      have htri1 : t + 1 ≤ ((k - 1) * (k - 2) / 2) * FP_L_MU := by omega
      have h := Nat.mul_le_mul_left 8 htri1
      rw [Nat.mul_add, Nat.mul_one] at h
      have hmul : 8 * (((k - 1) * (k - 2) / 2) * FP_L_MU) = ((k - 1) * (k - 2) / 2) * (8 * FP_L_MU) := by ring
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
    (4999851 : ℚ) ^ maxSwaps1_1012 * (lllPhi (gramMat B0) : ℚ) < (5000000 : ℚ) ^ maxSwaps1_1012 * 1 := by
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
  have hstepQ : ((4999851 : ℚ) ^ 23265 * 2) < (5000000 : ℚ) ^ 23265 := by
    have h : (2 : ℚ) * 4999851 ^ 23265 < 5000000 ^ 23265 := by exact_mod_cast pow_half_ds
    simpa [mul_comm] using h
  have hpow : ((4999851 : ℚ) ^ 23265 * 2) ^ E < ((5000000 : ℚ) ^ 23265) ^ E :=
    pow_lt_pow_left₀ hstepQ (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) hE_neq
  have hL : (4999851 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ E = ((4999851 : ℚ) ^ 23265 * 2) ^ E := by
    have h1 : (4999851 : ℚ) ^ maxSwaps1_1012 = ((4999851 : ℚ) ^ 23265) ^ E := by
      unfold maxSwaps1_1012 E
      rw [pow_mul]
    rw [h1, mul_pow]
  have hR : (5000000 : ℚ) ^ maxSwaps1_1012 = ((5000000 : ℚ) ^ 23265) ^ E := by
    unfold maxSwaps1_1012 E
    rw [pow_mul]
  rw [mul_one]
  calc (4999851 : ℚ) ^ maxSwaps1_1012 * (lllPhi (gramMat B0) : ℚ)
      ≤ (4999851 : ℚ) ^ maxSwaps1_1012 * (2 : ℚ) ^ E :=
        mul_le_mul_of_nonneg_left hphi_le (pow_nonneg (by norm_num) _)
    _ < (5000000 : ℚ) ^ maxSwaps1_1012 := by rw [hL, hR]; exact hpow

private theorem stage1_swap_budget_bound {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk1012 : k ≤ 1024)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 554) :
    ∀ j, 1 ≤ j → j < k →
      (4999851 : ℚ) ^ (swapBudget j) * (bD (gramMat B0) j : ℚ) <
        (5000000 : ℚ) ^ (swapBudget j) := by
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
  have hstepQ : ((4999851 : ℚ) ^ 23265 * 2) < (5000000 : ℚ) ^ 23265 := by
    have h : (2 : ℚ) * 4999851 ^ 23265 < 5000000 ^ 23265 := by exact_mod_cast pow_half_ds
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
  have hpow : ((4999851 : ℚ) ^ 23265 * 2) ^ E < ((5000000 : ℚ) ^ 23265) ^ E :=
    pow_lt_pow_left₀ hstepQ (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) hEpos
  have hSwap : swapBudget j = 23265 * E := by
    unfold swapBudget
    dsimp only [E]
    ring
  have hL : (4999851 : ℚ) ^ (swapBudget j) * (2 : ℚ) ^ E =
      ((4999851 : ℚ) ^ 23265 * 2) ^ E := by
    rw [hSwap, pow_mul, mul_pow]
  have hR : (5000000 : ℚ) ^ (swapBudget j) = ((5000000 : ℚ) ^ 23265) ^ E := by
    rw [hSwap, pow_mul]
  calc (4999851 : ℚ) ^ (swapBudget j) * (bD (gramMat B0) j : ℚ)
      ≤ (4999851 : ℚ) ^ (swapBudget j) * (2 : ℚ) ^ E :=
        mul_le_mul_of_nonneg_left hb2 (pow_nonneg (by norm_num) _)
    _ = ((4999851 : ℚ) ^ 23265 * 2) ^ E := hL
    _ < ((5000000 : ℚ) ^ 23265) ^ E := hpow
    _ = (5000000 : ℚ) ^ (swapBudget j) := by rw [hR]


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
      simpa [fpParams1012_stage2, fpParams1012] using hR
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
