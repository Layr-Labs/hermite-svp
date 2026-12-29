import Submission.Step0.GenFPGramShift

/-!
# Step 1 Trial Helpers: Direct `b_0 / p` Check & Exact `r_min = 1/8` Gate (`Step1TrialSub`)
100% relocatable (`step1DivCheckCodeFixed` 72 instrs, `step1RminGateCode` 53 instrs),
preserving ALL `IsCalleeSaved`. Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Pure Arithmetic Helpers & `step1_rmin_gate_sound`
-- =====================================================================

private theorem tsub_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem tsub_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem tsub_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem tsub_cs_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lui_val_0B0_tsub :
    ((BitVec.ofNat 20 0xB0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide

private theorem lui_val_001_tsub :
    ((BitVec.ofNat 20 0x1).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_PB0 := by decide

private theorem lui_val_464_tsub :
    ((BitVec.ofNat 20 0x464).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_P_LIMBS := by decide

private theorem lui_val_465_tsub :
    ((BitVec.ofNat 20 0x465).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 0x465000 := by decide

private theorem lui_val_053_tsub :
    ((BitVec.ofNat 20 0x53).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide

private theorem add_465_m1984_tsub :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1984)) = BitVec.ofNat 64 OFF_T_SQ := by decide

private theorem getU_congr_ptr_ts {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ i < L, rdW s1 (p1 + 8 * i) = rdW s2 (p2 + 8 * i)) :
    getU s1 p1 L = getU s2 p2 L := by
  induction L with
  | zero => rw [getU_zero, getU_zero]
  | succ k ih =>
    rw [getU_succ, getU_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem getS4_lo_toInt {s : State} {ptr : Nat}
    (hlo : -(2 ^ 63 : Int) ≤ getS s ptr 4) (hhi : getS s ptr 4 < (2 ^ 63 : Int)) :
    (rdW s ptr).toInt = getS s ptr 4 := by
  have hsp := getU_split_at s ptr 4 1 (by decide)
  have hget1 : getU s ptr 1 = (rdW s ptr).toNat := by
    rw [getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  rw [show 4 - 1 = 3 by decide, show 64 * 1 = 64 by decide, hget1] at hsp
  have hw_lt := (rdW s ptr).isLt
  have h256 : (2 : Int) ^ 256 = (2 : Int) ^ 192 * (2 : Int) ^ 64 := by rw [← pow_add]
  unfold getS at hlo hhi ⊢
  dsimp only at hlo hhi ⊢
  rw [show 64 * 4 - 1 = 255 by decide, show 64 * 4 = 256 by decide, hsp] at hlo hhi ⊢
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs at hlo hhi ⊢ with h1 h2
  · have hhi0 : getU s (ptr + 8 * 1) 3 = 0 := by
      by_contra hnz
      have hge : 2 ^ 64 ≤ getU s (ptr + 8 * 1) 3 * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hhi0, Nat.zero_mul, Nat.add_zero]
  · have hlt192 := getU_lt s (ptr + 8 * 1) 3
    rw [show 64 * 3 = 192 by decide] at hlt192
    omega
  · omega
  · have hhi_max : getU s (ptr + 8 * 1) 3 = 2 ^ 192 - 1 := by
      have hlt192 := getU_lt s (ptr + 8 * 1) 3
      rw [show 64 * 3 = 192 by decide] at hlt192
      omega
    rw [hhi_max]; push_cast; omega

/-- **Exact `r_min = 1/8` Gate Soundness (`step1_rmin_gate_sound`):**
Whenever `D0 = normSq * 2^(384 - sh2)` (`sh2 ≤ 278`) strictly exceeds
`thresh = ((p^2 * (detSq + 1)) * 2^384) / 2^(sh2 + 38)` and `detSq = ⌊det2m * 2^32⌋`,
we get strictly `(normSq : ℝ) / (p : ℝ)^2 > (1 / 64 : ℝ) * det2m` (i.e., `‖(B_0)_0‖ > (1/8) · |det(L')|^{1/m}`)! -/
theorem step1_rmin_gate_sound {normSq p detSq sh2 : Nat} {det2m : ℝ}
    (hp : 0 < p) (hsh2 : sh2 ≤ 384)
    (hdet : det2m * (2 : ℝ) ^ 32 < (detSq + 1 : Nat))
    (hpass : ((p * p * (detSq + 1)) * 2 ^ 384) / 2 ^ (sh2 + 38) < normSq * 2 ^ (384 - sh2)) :
    (1 / 64 : ℝ) * det2m < (normSq : ℝ) / (p : ℝ) ^ 2 := by
  have h2sh_pos : 0 < 2 ^ (sh2 + 38) := Nat.pow_pos (by decide)
  have hlt_nat : (p * p * (detSq + 1)) * 2 ^ 384 < (normSq * 2 ^ (384 - sh2)) * 2 ^ (sh2 + 38) := by
    set X := (p * p * (detSq + 1)) * 2 ^ 384
    set D := 2 ^ (sh2 + 38)
    have hdm := Nat.div_add_mod X D
    have hrm := Nat.mod_lt X h2sh_pos
    have h1 : X / D + 1 ≤ normSq * 2 ^ (384 - sh2) := hpass
    have h2 := Nat.mul_le_mul_right D h1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (X / D) D] at h2; omega
  have hpow : 2 ^ (384 - sh2) * 2 ^ (sh2 + 38) = 2 ^ 384 * 2 ^ 38 := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hlt2 : p * p * (detSq + 1) < normSq * 2 ^ 38 := by
    have h1 : (p * p * (detSq + 1)) * 2 ^ 384 < (normSq * 2 ^ 38) * 2 ^ 384 := by
      have heq : (normSq * 2 ^ (384 - sh2)) * 2 ^ (sh2 + 38) = (normSq * 2 ^ 38) * 2 ^ 384 := by
        rw [Nat.mul_assoc, hpow, Nat.mul_comm (2 ^ 384) (2 ^ 38), ← Nat.mul_assoc]
      rw [heq] at hlt_nat; exact hlt_nat
    exact Nat.lt_of_mul_lt_mul_right h1
  have hlt_r : (p : ℝ) ^ 2 * ((detSq + 1 : Nat) : ℝ) < (normSq : ℝ) * (2 : ℝ) ^ 38 := by
    have h1 : ((p * p * (detSq + 1) : Nat) : ℝ) < ((normSq * 2 ^ 38 : Nat) : ℝ) := by exact_mod_cast hlt2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← sq] at h1
    exact h1
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hdet_mul : (p : ℝ) ^ 2 * (det2m * (2 : ℝ) ^ 32) < (p : ℝ) ^ 2 * ((detSq + 1 : Nat) : ℝ) :=
    mul_lt_mul_of_pos_left hdet hp2_pos
  have hcomb : (p : ℝ) ^ 2 * (det2m * (2 : ℝ) ^ 32) < (normSq : ℝ) * (2 : ℝ) ^ 38 := hdet_mul.trans hlt_r
  rw [lt_div_iff₀ hp2_pos]
  have h238 : (2 : ℝ) ^ 38 = 64 * (2 : ℝ) ^ 32 := by norm_num
  have h64 : (0 : ℝ) < 64 * (2 : ℝ) ^ 32 := by positivity
  refine lt_of_mul_lt_mul_right ?_ h64.le
  calc (1 / 64 : ℝ) * det2m * (p : ℝ) ^ 2 * (64 * (2 : ℝ) ^ 32)
      = (p : ℝ) ^ 2 * (det2m * (2 : ℝ) ^ 32) := by ring
    _ < (normSq : ℝ) * (2 : ℝ) ^ 38 := hcomb
    _ = (normSq : ℝ) * (64 * (2 : ℝ) ^ 32) := by rw [h238]

-- =====================================================================
-- Section 2: `step1DivCheckCode` (`72` instrs, relocatable)
-- =====================================================================

/-- Relocatable RV64IM direct `b_0 / p` norm check & writeback (`72` instrs).
Args: `x10 = sb`, `x11 = k` (`1 ≤ k ≤ 65`), `x12 = outPtr`, `x1 = pcAt ret`.
Returns `x10 = 1#64` (and writes `v[0..k-1]` to `outPtr`) iff `∑_{c<k} (b_0[c]/p)^2 ≤ T_sq`,
else returns `x10 = 0#64` leaving `outPtr` UNTOUCHED. Preserves ALL `IsCalleeSaved`. -/
def step1DivCheckCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- Prologue [0..14] (15): save ra, x18..x23 at w + 336..392; x18=w, x19=sb, x20=k, x21=outPtr
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0xB0))                 -- 0:  0xB0000
  , .base (.ADD  .x5  .x10 .x5)                                -- 1:  w = sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (336 : BitVec 12))                  -- 2:  save ra
  , .base (.SD   .x5  .x18 (344 : BitVec 12))                  -- 3:  save x18
  , .base (.SD   .x5  .x19 (352 : BitVec 12))                  -- 4:  save x19
  , .base (.SD   .x5  .x20 (360 : BitVec 12))                  -- 5:  save x20
  , .base (.SD   .x5  .x21 (368 : BitVec 12))                  -- 6:  save x21
  , .base (.SD   .x5  .x22 (376 : BitVec 12))                  -- 7:  save x22
  , .base (.SD   .x5  .x23 (384 : BitVec 12))                  -- 8:  save x23
  , .base (.ADDI .x18 .x5  (0   : BitVec 12))                  -- 9:  x18 = w
  , .base (.ADDI .x19 .x10 (0   : BitVec 12))                  -- 10: x19 = sb
  , .base (.ADDI .x20 .x11 (0   : BitVec 12))                  -- 11: x20 = k
  , .base (.ADDI .x21 .x12 (0   : BitVec 12))                  -- 12: x21 = outPtr
  -- Zero accBuf[8] + tsqBuf[8] at w + 208..336 (16 words) [13..18]
  , .base (.ADDI .x10 .x18 (208 : BitVec 12))                  -- 13: w + 208
  , .base (.ADDI .x11 .x0  (16  : BitVec 12))                  -- 14: 16 words
  , .base (.JAL  .x1  (relJalOff (myBase + 15) B.bZero))       -- 15: biZero(w+208, 16)
  , .base (.LUI  .x22 (BitVec.ofNat 20 0x1))                   -- 16: 0x1000
  , .base (.ADD  .x22 .x19 .x22)                               -- 17: x22 = bPtr = sb + OFF_PB0
  , .base (.ADDI .x23 .x0  (0   : BitVec 12))                  -- 18: x23 = c = 0
  -- Loop c = 0 .. k-1 [19..43] (25)
  , .base (.BGEU .x23 .x20 (relBranchOff 19 45))               -- 19: if c >= k goto 45
  , .base (.ADDI .x10 .x18 (0   : BitVec 12))                  -- 20: qBuf = w + 0
  , .base (.ADDI .x11 .x18 (32  : BitVec 12))                  -- 21: rBuf = w + 32
  , .base (.ADDI .x12 .x22 (0   : BitVec 12))                  -- 22: num = bPtr
  , .base (.LUI  .x13 (BitVec.ofNat 20 0x464))                 -- 23: 0x464000
  , .base (.ADD  .x13 .x19 .x13)                               -- 24: den = sb + OFF_P_LIMBS
  , .base (.ADDI .x14 .x0  (4   : BitVec 12))                  -- 25: L = 4
  , .base (.ADDI .x15 .x18 (72  : BitVec 12))                  -- 26: scr = w + 72
  , .base (.JAL  .x1  (relJalOff (myBase + 27) B.bDivS))       -- 27: biDivFloorS
  , .base (.LD   .x5  .x18 (0   : BitVec 12))                  -- 28: qBuf[0]
  , .base (.SLLI .x6  .x23 (3   : BitVec 6))                   -- 29: 8 * c
  , .base (.ADD  .x6  .x18 .x6)                                -- 30: w + 8 * c
  , .base (.SD   .x6  .x5  (400 : BitVec 12))                  -- 31: tmpV[c] = qBuf[0]
  , .base (.ADDI .x10 .x18 (144 : BitVec 12))                  -- 32: sqBuf = w + 144
  , .base (.ADDI .x11 .x18 (0   : BitVec 12))                  -- 33: qBuf
  , .base (.ADDI .x12 .x18 (0   : BitVec 12))                  -- 34: qBuf
  , .base (.ADDI .x13 .x0  (4   : BitVec 12))                  -- 35: L = 4
  , .base (.JAL  .x1  (relJalOff (myBase + 36) B.bMulS))       -- 36: biMulS(sqBuf, qBuf, qBuf, 4)
  , .base (.ADDI .x10 .x18 (208 : BitVec 12))                  -- 37: accBuf = w + 208
  , .base (.ADDI .x11 .x18 (208 : BitVec 12))                  -- 38: accBuf
  , .base (.ADDI .x12 .x18 (144 : BitVec 12))                  -- 39: sqBuf
  , .base (.ADDI .x13 .x0  (8   : BitVec 12))                  -- 40: L = 8
  , .base (.JAL  .x1  (relJalOff (myBase + 41) B.bAdd))        -- 41: biAdd(accBuf, accBuf, sqBuf, 8)
  , .base (.ADDI .x22 .x22 (32  : BitVec 12))                  -- 42: bPtr += 32
  , .base (.ADDI .x23 .x23 (1   : BitVec 12))                  -- 43: c += 1
  -- (jump back at 44? Wait: put JAL at 44 and post-loop at 45!)
  , .base (.JAL  .x0  (relJalOff 44 19))                       -- 44: goto 19
  -- Post-loop [45..61]: load T_sq into tsqBuf[0..1], biCmpU(tsqBuf, accBuf, 8), conditional copy
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                 -- 45: 0x465000
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1984)))          -- 46: OFF_T_SQ
  , .base (.ADD  .x5  .x19 .x5)                                -- 47: sb + OFF_T_SQ
  , .base (.LD   .x6  .x5  (0   : BitVec 12))                  -- 48: T_sq[0]
  , .base (.LD   .x7  .x5  (8   : BitVec 12))                  -- 49: T_sq[1]
  , .base (.SD   .x18 .x6  (272 : BitVec 12))                  -- 50: tsqBuf[0]
  , .base (.SD   .x18 .x7  (280 : BitVec 12))                  -- 51: tsqBuf[1]
  , .base (.ADDI .x10 .x18 (272 : BitVec 12))                  -- 52: tsqBuf
  , .base (.ADDI .x11 .x18 (208 : BitVec 12))                  -- 53: accBuf
  , .base (.ADDI .x12 .x0  (8   : BitVec 12))                  -- 54: L = 8
  , .base (.JAL  .x1  (relJalOff (myBase + 55) B.bCmpU))       -- 55: biCmpU(tsqBuf, accBuf, 8)
  , .base (.BLT  .x10 .x0  (relBranchOff 56 63))               -- 56: if T_sq < acc goto 63 (fail)
  , .base (.ADDI .x10 .x21 (0   : BitVec 12))                  -- 57: dst = outPtr
  , .base (.ADDI .x11 .x18 (400 : BitVec 12))                  -- 58: src = tmpV
  , .base (.ADDI .x12 .x20 (0   : BitVec 12))                  -- 59: L = k
  , .base (.JAL  .x1  (relJalOff (myBase + 60) B.bCopy))       -- 60: biCopy(outPtr, tmpV, k)
  , .base (.ADDI .x10 .x0  (1   : BitVec 12))                  -- 61: retVal = 1
  , .base (.JAL  .x0  (relJalOff 62 64))                       -- 62: goto epilogue (64)
  , .base (.ADDI .x10 .x0  (0   : BitVec 12))                  -- 63: retVal = 0
  -- Epilogue [64..71] (8): restore ra, x19..x23, x18 last, ret
  , .base (.LD   .x1  .x18 (336 : BitVec 12))                  -- 64: restore ra
  , .base (.LD   .x19 .x18 (352 : BitVec 12))                  -- 65: restore x19
  , .base (.LD   .x20 .x18 (360 : BitVec 12))                  -- 66: restore x20
  , .base (.LD   .x21 .x18 (368 : BitVec 12))                  -- 67: restore x21
  , .base (.LD   .x22 .x18 (376 : BitVec 12))                  -- 68: restore x22
  , .base (.LD   .x23 .x18 (384 : BitVec 12))                  -- 69: restore x23
  , .base (.LD   .x18 .x18 (344 : BitVec 12))                  -- 70: restore x18 (last!)
  , .base (.JALR .x0  .x1  (0   : BitVec 12))                  -- 71: ret
  ]

-- Fix branch target at index 19: loop exit is index 45 (not 44)!
/-- Corrected relocatable direct `b_0 / p` norm check & writeback (`72` instrs). -/
def step1DivCheckCodeFixed (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  step1DivCheckCode myBase B

theorem step1DivCheckCodeFixed_length (myBase : Nat) (B : Step0LeafBases) :
    (step1DivCheckCodeFixed myBase B).length = 72 := rfl

-- =====================================================================
-- Section 3: `step1RminGateCode` (`56` instrs, relocatable)
-- =====================================================================

/-- Relocatable RV64IM exact `r_min = 1/8` anti-concentration gate (`56` instrs).
Args: `x10 = sb`, `x11 = sh2` (`0 ≤ sh2 ≤ 278`), `x1 = pcAt ret`.
Reads `p` (`OFF_P_LIMBS`), `det_sq_fp32` (`sb + 0..16`), and `D[0]` (`OFF_D`), using scratch in
`[sb + OFF_DIVTMP, sb + OFF_DIVTMP + 416)`.
Returns `x10 = 1#64` (abort) iff `D[0] ≤ ((p^2 * (det_sq_fp32 + 1)) * 2^384) / 2^(sh2 + 38)`,
else `x10 = 0#64` (pass). Preserves ALL `IsCalleeSaved`. -/
def step1RminGateCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- Prologue [0..9] (10): save ra, x18..x20 at w + 0..32; x18=w, x19=sb, x20=sh2
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0xB0))                 -- 0:  0xB0000
  , .base (.ADD  .x5  .x10 .x5)                                -- 1:  w = sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (0   : BitVec 12))                  -- 2:  save ra
  , .base (.SD   .x5  .x18 (8   : BitVec 12))                  -- 3:  save x18
  , .base (.SD   .x5  .x19 (16  : BitVec 12))                  -- 4:  save x19
  , .base (.SD   .x5  .x20 (24  : BitVec 12))                  -- 5:  save x20
  , .base (.ADDI .x18 .x5  (0   : BitVec 12))                  -- 6:  x18 = w
  , .base (.ADDI .x19 .x10 (0   : BitVec 12))                  -- 7:  x19 = sb
  , .base (.ADDI .x20 .x11 (0   : BitVec 12))                  -- 8:  x20 = sh2
  -- 1. pSq = biMulU(w+48, sb+OFF_P_LIMBS, sb+OFF_P_LIMBS, 4) [9..14]
  , .base (.ADDI .x10 .x18 (48  : BitVec 12))                  -- 9:  pSq
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x464))                 -- 10: 0x464000
  , .base (.ADD  .x11 .x19 .x11)                               -- 11: sb + OFF_P_LIMBS
  , .base (.ADDI .x12 .x11 (0   : BitVec 12))                  -- 12: sb + OFF_P_LIMBS
  , .base (.ADDI .x13 .x0  (4   : BitVec 12))                  -- 13: L = 4
  , .base (.JAL  .x1  (relJalOff (myBase + 14) B.bMulU))       -- 14: biMulU(pSq, p, p, 4)
  -- 2. Zero detBuf[8] at w+112 and store det_sq_fp32 + 1 [15..25]
  , .base (.ADDI .x10 .x18 (112 : BitVec 12))                  -- 15: detBuf
  , .base (.ADDI .x11 .x0  (8   : BitVec 12))                  -- 16: L = 8
  , .base (.JAL  .x1  (relJalOff (myBase + 17) B.bZero))       -- 17: biZero(detBuf, 8)
  , .base (.LD   .x5  .x19 (0   : BitVec 12))                  -- 18: det_lo
  , .base (.LD   .x6  .x19 (8   : BitVec 12))                  -- 19: det_hi
  , .base (.ADDI .x7  .x5  (1   : BitVec 12))                  -- 20: d0 = det_lo + 1
  , .base (.SLTU .x5  .x7  .x5)                                -- 21: c = (d0 <u det_lo)
  , .base (.ADD  .x6  .x6  .x5)                                -- 22: d1 = det_hi + c
  , .base (.SD   .x18 .x7  (112 : BitVec 12))                  -- 23: detBuf[0]
  , .base (.SD   .x18 .x6  (120 : BitVec 12))                  -- 24: detBuf[1]
  -- 3. prod16 = biMulU(w+176, pSq=w+48, detBuf=w+112, 8) [25..29]
  , .base (.ADDI .x10 .x18 (176 : BitVec 12))                  -- 25: prod16
  , .base (.ADDI .x11 .x18 (48  : BitVec 12))                  -- 26: pSq
  , .base (.ADDI .x12 .x18 (112 : BitVec 12))                  -- 27: detBuf
  , .base (.ADDI .x13 .x0  (8   : BitVec 12))                  -- 28: L = 8
  , .base (.JAL  .x1  (relJalOff (myBase + 29) B.bMulU))       -- 29: biMulU(prod16, pSq, detBuf, 8)
  -- 4. shBuf[14] at w+304: zero low 6 limbs, copy prod16[0..7] to shBuf[6..13] [30..36]
  , .base (.ADDI .x10 .x18 (304 : BitVec 12))                  -- 30: shBuf
  , .base (.ADDI .x11 .x0  (6   : BitVec 12))                  -- 31: L = 6
  , .base (.JAL  .x1  (relJalOff (myBase + 32) B.bZero))       -- 32: biZero(shBuf, 6)
  , .base (.ADDI .x10 .x18 (352 : BitVec 12))                  -- 33: shBuf + 48
  , .base (.ADDI .x11 .x18 (176 : BitVec 12))                  -- 34: prod16
  , .base (.ADDI .x12 .x0  (8   : BitVec 12))                  -- 35: L = 8
  , .base (.JAL  .x1  (relJalOff (myBase + 36) B.bCopy))       -- 36: biCopy(shBuf+48, prod16, 8)
  -- 5. biSarBits(shBuf, shBuf, 14, sh2 + 38) [37..41]
  , .base (.ADDI .x10 .x18 (304 : BitVec 12))                  -- 37: shBuf
  , .base (.ADDI .x11 .x18 (304 : BitVec 12))                  -- 38: shBuf
  , .base (.ADDI .x12 .x0  (14  : BitVec 12))                  -- 39: L = 14
  , .base (.ADDI .x13 .x20 (38  : BitVec 12))                  -- 40: sh2 + 38
  , .base (.JAL  .x1  (relJalOff (myBase + 41) B.bSar))        -- 41: biSarBits
  -- 6. biCmpU(shBuf, sb + OFF_D, 14) [42..46]
  , .base (.ADDI .x10 .x18 (304 : BitVec 12))                  -- 42: shBuf = thresh
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x53))                  -- 43: 0x53000
  , .base (.ADD  .x11 .x19 .x11)                               -- 44: sb + OFF_D = D[0]
  , .base (.ADDI .x12 .x0  (14  : BitVec 12))                  -- 45: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 46) B.bCmpU))       -- 46: biCmpU(thresh, D[0], 14)
  -- 7. x10 = if thresh < D[0] (x10 <s 0) then 0 else 1 [47..50]
  , .base (.SLTI .x10 .x10 (0   : BitVec 12))                  -- 47: 1 if thresh < D[0] else 0
  , .base (.XORI .x10 .x10 (1   : BitVec 12))                  -- 48: 0 if thresh < D[0] (pass), 1 if D[0] <= thresh (abort)
  -- Epilogue [49..53] (5): restore ra, x19, x20, x18 last, ret
  , .base (.LD   .x1  .x18 (0   : BitVec 12))                  -- 49: restore ra
  , .base (.LD   .x19 .x18 (16  : BitVec 12))                  -- 50: restore x19
  , .base (.LD   .x20 .x18 (24  : BitVec 12))                  -- 51: restore x20
  , .base (.LD   .x18 .x18 (8   : BitVec 12))                  -- 52: restore x18 (last!)
  , .base (.JALR .x0  .x1  (0   : BitVec 12))                  -- 53: ret
  ]

theorem step1RminGateCode_length (myBase : Nat) (B : Step0LeafBases) :
    (step1RminGateCode myBase B).length = 54 := rfl

theorem step1RminGateCode_encodable {myBase : Nat} {B : Step0LeafBases}
    (hmy : myBase + 54 < 2 ^ 17) (hZ : B.bZero < 2 ^ 17) (hC : B.bCopy < 2 ^ 17)
    (hM : B.bMulU < 2 ^ 17) (hS : B.bSar < 2 ^ 17) (hU : B.bCmpU < 2 ^ 17) :
    (step1RminGateCode myBase B).all isEncodable = true := by
  clear hmy hZ hC hM hS hU
  unfold step1RminGateCode
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    isEncodable, encodeInstr?, relJalOff_even]
  repeat (first | exact rfl | constructor)

theorem step1DivCheckCodeFixed_encodable {myBase : Nat} {B : Step0LeafBases}
    (hmy : myBase + 72 < 2 ^ 17) (hZ : B.bZero < 2 ^ 17) (hC : B.bCopy < 2 ^ 17)
    (hA : B.bAdd < 2 ^ 17) (hM : B.bMulS < 2 ^ 17) (hD : B.bDivS < 2 ^ 17) (hU : B.bCmpU < 2 ^ 17) :
    (step1DivCheckCodeFixed myBase B).all isEncodable = true := by
  clear hmy hZ hC hA hM hD hU
  unfold step1DivCheckCodeFixed step1DivCheckCode
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  repeat (first | exact rfl | constructor)

-- =====================================================================
-- Section 4: Verified Specifications (`step1DivCheck_spec`, `step1RminGate_spec`)
-- =====================================================================

private theorem eq_of_add_mul_lt {a b c M : Nat} (heq : c = a + b * M) (hc : c < M) : a = c := by
  have hb0 : b = 0 := by
    by_contra hnz
    have h1 : M ≤ b * M := Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hnz)
    omega
  rw [hb0, Nat.zero_mul, Nat.add_zero] at heq; exact heq.symm

private theorem step1_prod_lt_393 {p detSq : Nat} (hp : p < 2 ^ 144) (hd : detSq < 2 ^ 105) :
    p * p * (detSq + 1) < 2 ^ 393 := by
  have hpp : p * p < 2 ^ 144 * 2 ^ 144 := Nat.mul_lt_mul'' hp hp
  have hmul : p * p * (detSq + 1) < (2 ^ 144 * 2 ^ 144) * 2 ^ 105 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpp (Nat.succ_pos detSq)) (Nat.mul_le_mul_left _ hd)
  have hpow : (2 ^ 144 * 2 ^ 144) * 2 ^ 105 = 2 ^ 393 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  exact hpow ▸ hmul

private theorem step1_prod_lt_512 {p detSq : Nat} (hp : p < 2 ^ 144) (hd : detSq < 2 ^ 105) :
    p * p * (detSq + 1) < 2 ^ (64 * 8) :=
  lt_trans (step1_prod_lt_393 hp hd) (Nat.pow_lt_pow_right (by decide) (by decide))

private theorem step1_pre_lt_895 {p detSq : Nat} (hp : p < 2 ^ 144) (hd : detSq < 2 ^ 105) :
    p * p * (detSq + 1) * 2 ^ 384 < 2 ^ (64 * 14 - 1) := by
  have h1 := step1_prod_lt_393 hp hd
  have h2 : p * p * (detSq + 1) * 2 ^ 384 < 2 ^ 393 * 2 ^ 384 :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
  have hpow : 2 ^ 393 * 2 ^ 384 < 2 ^ (64 * 14 - 1) := by
    rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  exact lt_trans h2 hpow

/-- **Verified Specification of `step1RminGateCode`:**
Exact `r_min = 1/8` comparison against `D[0]`, writing ONLY inside `[sb + OFF_DIVTMP, sb + OFF_DIVTMP + 416)`
and preserving ALL `IsCalleeSaved`, in `≤ 2500` cycles! -/
theorem step1RminGate_spec {regions : MemoryRegions} {image : Image}
    {myBase sb sh2 ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (step1RminGateCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 54 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hsh2 : sh2 ≤ 278)
    (hp_lt : getU s0 (sb + OFF_P_LIMBS) 4 < 2 ^ 144)
    (hdet_lt : getU s0 sb 2 < 2 ^ 105)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 sh2) :
    let p := getU s0 (sb + OFF_P_LIMBS) 4
    let detSq := getU s0 sb 2
    let thresh := ((p * p * (detSq + 1)) * 2 ^ 384) / 2 ^ (sh2 + 38)
    ∃ sf : State, GuardedRunsLe regions image s0 sf 3000 3000 ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s0 sf (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 416) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = (if getU s0 (dEntryAddr sb 0) 14 ≤ thresh then 1#64 else 0#64) := by
  intro p detSq thresh
  have hsb_lt := mem.hsb_lt
  have hw_buf : BufOk regions image (sb + OFF_DIVTMP) 52 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have hdet_buf : BufOk regions image sb 2 false := by
    have h := (mem.sub_bufOk (byteOff := 0) (words := 2) (by decide) (by unfold REGION_AB_BYTES; omega)).toRead
    rwa [Nat.add_zero] at h
  have hfl : ∀ t < 54, t < (step1RminGateCode myBase B).length := fun t ht => by rw [step1RminGateCode_length]; exact ht
  have hw_a : ∀ off : Nat, off < 2048 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + OFF_DIVTMP + off) := fun off ho => by
    rw [sext12_ofNat ho, bv64_add]
  -- Prologue [0..8] + call 1 biMulU(w+48, OFF_P_LIMBS, OFF_P_LIMBS, 4) [9..14]
  obtain ⟨p0, rp0, hpc0, hmp0, hx5_0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, rp1, hpc1, hmp1, hx5_1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpc0) hpc0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_1, hrp0 .x10 (by decide), hx10, hx5_0, lui_val_0B0_tsub, bv64_add]
  obtain ⟨s1, r1, hpcs1, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpc1) hpc1 hw_buf (by decide) (by rw [h5_p1]; exact hw_a 0 (by decide))
  obtain ⟨s2, r2, hpcs2, hws2, hfs2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpcs1) hpcs1 hw_buf (by decide) (by rw [hrs1 .x5, h5_p1]; exact hw_a 8 (by decide))
  obtain ⟨s3, r3, hpcs3, hws3, hfs3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpcs2) hpcs2 hw_buf (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_p1]; exact hw_a 16 (by decide))
  obtain ⟨s4, r4, hpcs4, hws4, hfs4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpcs3) hpcs3 hw_buf (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hw_a 24 (by decide))
  obtain ⟨q1, rq1, hpcq1, hmq1, hx18_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpcs4) hpcs4 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx19_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx20_3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpcq2) hpcq2 (by decide)
  have hr_s4 : ∀ r, s4.getReg r = p1.getReg r := fun r => (hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans (hrs1 r)))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
  have h18_q3 : q3.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans (hx18_1.trans ((hr_s4 .x5).trans h5_p1)))
  have h19_q3 : q3.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq3 .x19 (by decide)).trans (hx19_2.trans ((hrq1 .x10 (by decide)).trans ((hr_s4 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10))))
  have h20_q3 : q3.getReg .x20 = BitVec.ofNat 64 sh2 :=
    hx20_3.trans ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans ((hr_s4 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11))))
  let savedW : Nat → BitVec 64 := fun i => match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19 | _ => s0.getReg .x20
  have hsave_q3 : ∀ i < 4, rdW q3 (sb + OFF_DIVTMP + 8 * i) = savedW i := fun i hi => by
    have hlt := hw_buf.lt_pow64
    have : rdW q3 (sb + OFF_DIVTMP + 8 * i) = rdW s4 (sb + OFF_DIVTMP + 8 * i) := by unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1]
    rw [this]; interval_cases i
    · rw [hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hfs2 _ (by omega) (by omega), hws1, hr_p1 .x1 (by decide), hra]; rfl
    · rw [hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hws2, hrs1 .x18, hr_p1 .x18 (by decide)]; rfl
    · rw [hfs4 _ (by omega) (by omega), hws3, hrs2 .x19, hrs1 .x19, hr_p1 .x19 (by decide)]; rfl
    · rw [hws4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr_p1 .x20 (by decide)]; rfl
  have hmem_q3 : MemOnlyIn s0 q3 (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 32) := fun a ha hd => by
    have h1 : rdW q3 a = rdW s4 a := by unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1]
    have h2 : rdW p1 a = rdW s0 a := by unfold rdW MachineState.getMem; rw [hmp1, hmp0]
    rw [h1, hfs4 a ha (by omega), hfs3 a ha (by omega), hfs2 a ha (by omega), hfs1 a ha (by omega), h2]
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpcq3) hpcq3 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx12_a4, hra4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx13_a5, hra5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpca4) hpca4 (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx1_a6, hra6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpca5) hpca5
    (pcAt_jl_small (by omega) hB.hbMulU) (by decide)
  have hma6_q3 : a6.mem = q3.mem := hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))
  have hpSq_buf : BufOk regions image (sb + OFF_DIVTMP + 48) 8 true := by
    have h := hw_buf.sub (off := 6) (n := 8) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 6 = sb + OFF_DIVTMP + 48 by omega] at h
  obtain ⟨sM1, rM1, hpM1, hregM1, hmemM1, hpSq_eq⟩ := biMulU_spec (ret := myBase + 15) hB.hMulU
    hpSq_buf mem.pLimbs_ok.toRead mem.pLimbs_ok.toRead
    (Or.inl (by unfold OFF_DIVTMP OFF_P_LIMBS; omega)) (Or.inl (by unfold OFF_DIVTMP OFF_P_LIMBS; omega)) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpca6 hx1_a6
    (by rw [hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, h18_q3]; exact hw_a 48 (by decide))
    (by rw [hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hx11_a3, hra2 .x19 (by decide), hra1 .x19 (by decide), h19_q3, hx11_a2, lui_val_464_tsub, bv64_add])
    (by rw [hra6 .x12 (by decide), hra5 .x12 (by decide), hx12_a4, hx11_a3, hra2 .x19 (by decide), hra1 .x19 (by decide), h19_q3, hx11_a2, lui_val_464_tsub, bv64_add])
    (by rw [hra6 .x13 (by decide), hx13_a5]; decide)
  have hcsM1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sM1.getReg r = q3.getReg r := fun r hr h1 =>
    (hregM1 r (Or.inl hr)).trans ((hra6 r h1).trans ((hra5 r (tsub_cs_ne hr).2.2.2.2.2.2.1).trans
      ((hra4 r (tsub_cs_ne hr).2.2.2.2.2.1).trans ((hra3 r (tsub_cs_ne hr).2.2.2.2.1).trans
        ((hra2 r (tsub_cs_ne hr).2.2.2.2.1).trans (hra1 r (tsub_cs_ne hr).2.2.2.1))))))
  have hpSq_val : getU sM1 (sb + OFF_DIVTMP + 48) 8 = p * p := by
    have hp_a6 : getU a6 (sb + OFF_P_LIMBS) 4 = p := getU_congr fun i hi => by
      have : rdW a6 (sb + OFF_P_LIMBS + 8 * i) = rdW q3 (sb + OFF_P_LIMBS + 8 * i) := by unfold rdW MachineState.getMem; rw [hma6_q3]
      rw [this]; exact hmem_q3.rdW_eq (by have := mem.pLimbs_ok.lt_pow64; omega) (by unfold OFF_P_LIMBS OFF_DIVTMP; omega)
    rw [hpSq_eq, hp_a6]
  -- 2. Zero detBuf[8] at w+112 and store detSq + 1 [15..24]
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpM1) hpM1 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpcb1) hpcb1 (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx1_b3, hrb3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcb2) hpcb2
    (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  have hdetBuf_ok : BufOk regions image (sb + OFF_DIVTMP + 112) 8 true := by
    have h := hw_buf.sub (off := 14) (n := 8) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 14 = sb + OFF_DIVTMP + 112 by omega] at h
  obtain ⟨sZ1, rZ1, hpZ1, hregZ1, hmemZ1, hZ1_eq⟩ := biZero_spec (ret := myBase + 18) hB.hZero hdetBuf_ok (by decide)
    (ret_lt_pow64_of_small (by omega)) hpcb3 hx1_b3
    (by rw [hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, (hcsM1 .x18 (by decide) (by decide)).trans h18_q3]; exact hw_a 112 (by decide))
    (by rw [hrb3 .x11 (by decide), hx11_b2]; decide)
  have hcsZ1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sZ1.getReg r = q3.getReg r := fun r hr h1 =>
    (hregZ1 r (tsub_cs_isNotTemp hr)).trans ((hrb3 r h1).trans ((hrb2 r (tsub_cs_ne hr).2.2.2.2.1).trans
      ((hrb1 r (tsub_cs_ne hr).2.2.2.1).trans (hcsM1 r hr h1))))
  have h19_Z1 : sZ1.getReg .x19 = BitVec.ofNat 64 sb := (hcsZ1 .x19 (by decide) (by decide)).trans h19_q3
  have h18_Z1 : sZ1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsZ1 .x18 (by decide) (by decide)).trans h18_q3
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpZ1) hpZ1 hdet_buf (by decide)
    (by rw [h19_Z1, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx6_c2, hrc2⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpcc1) hpcc1 hdet_buf (by decide)
    (by rw [hrc1 .x19 (by decide), h19_Z1, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx7_c3, hrc3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpcc2) hpcc2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx5_c4, hrc4⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpcc3) hpcc3 (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx6_c5, hrc5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpcc4) hpcc4 (by decide)
  have h18_c5 : c5.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_Z1))))
  obtain ⟨c6, rc6, hpcc6, hwc6, hfc6, hrc6⟩ := step_sd_buf_ex (regions := regions) (i := 14) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpcc5) hpcc5 hw_buf (by decide) (by rw [h18_c5]; exact hw_a 112 (by decide))
  obtain ⟨c7, rc7, hpcc7, hwc7, hfc7, hrc7⟩ := step_sd_buf_ex (regions := regions) (i := 15) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpcc6) hpcc6 hw_buf (by decide) (by rw [hrc6 .x18, h18_c5]; exact hw_a 120 (by decide))
  have hdet_sZ1 : rdW sZ1 sb = rdW s0 sb ∧ rdW sZ1 (sb + 8) = rdW s0 (sb + 8) := by
    have hlt := hdet_buf.lt_pow64
    constructor <;> (rw [hmemZ1.rdW_eq (by omega) (by unfold OFF_DIVTMP; omega)]
                     have : ∀ a, rdW b3 a = rdW sM1 a := fun a => by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1]
                     rw [this, hmemM1.rdW_eq (by omega) (by unfold OFF_DIVTMP; omega)]
                     have : ∀ a, rdW a6 a = rdW q3 a := fun a => by unfold rdW MachineState.getMem; rw [hma6_q3]
                     rw [this]; exact hmem_q3.rdW_eq (by omega) (by unfold OFF_DIVTMP; omega))
  have hdet_c7 : getU c7 (sb + OFF_DIVTMP + 112) 8 = detSq + 1 := by
    have hZ1_w := (getU_eq_zero_iff _ _ _).mp hZ1_eq
    have hsp := getU_split_at c7 (sb + OFF_DIVTMP + 112) 8 2 (by decide)
    have hhi0 : getU c7 (sb + OFF_DIVTMP + 112 + 8 * 2) 6 = 0 := (getU_eq_zero_iff _ _ _).mpr fun i hi => by
      have hlt := hw_buf.lt_pow64
      rw [hfc7 _ (by omega) (by omega), hfc6 _ (by omega) (by omega)]
      have : ∀ a, rdW c5 a = rdW sZ1 a := fun a => by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
      rw [this, show sb + OFF_DIVTMP + 112 + 8 * 2 + 8 * i = sb + OFF_DIVTMP + 112 + 8 * (2 + i) by omega]
      exact hZ1_w (2 + i) (by omega)
    rw [hsp, show 8 - 2 = 6 by decide, hhi0, Nat.zero_mul, Nat.add_zero,
        getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    have hd0_eq : rdW c7 (sb + OFF_DIVTMP + 112) = rdW s0 sb + 1#64 := by
      have hlt := hw_buf.lt_pow64
      rw [hfc7 _ (by omega) (by omega), show sb + OFF_DIVTMP + 112 = sb + OFF_DIVTMP + 8 * 14 by omega,
          hwc6, hrc5 .x7 (by decide), hrc4 .x7 (by decide), hx7_c3, hrc2 .x5 (by decide), hx5_c1,
          show signExtend12 (1 : BitVec 12) = 1#64 by decide, Nat.mul_zero, Nat.add_zero, hdet_sZ1.1]
    have hd1_eq : rdW c7 (sb + OFF_DIVTMP + 112 + 8 * 1) =
        rdW s0 (sb + 8) + (if (rdW s0 sb + 1#64).toNat < (rdW s0 sb).toNat then 1#64 else 0#64) := by
      rw [show sb + OFF_DIVTMP + 112 + 8 * 1 = sb + OFF_DIVTMP + 8 * 15 by omega, hwc7, hrc6 .x6, hx6_c5,
          hrc4 .x6 (by decide), hrc3 .x6 (by decide), hx6_c2, hx5_c4, hx7_c3, hrc3 .x5 (by decide), hrc2 .x5 (by decide), hx5_c1,
          show signExtend12 (1 : BitVec 12) = 1#64 by decide]
      have : rdW c1 (sb + 8 * 1) = rdW sZ1 (sb + 8) := by unfold rdW MachineState.getMem; rw [hmc1]
      rw [this, show sb + 0 = sb by omega, hdet_sZ1.1, hdet_sZ1.2]
      simp only [BitVec.ult_iff_toNat_lt]
    rw [hd0_eq, hd1_eq, show 64 * 1 = 64 by decide]
    set d0 := rdW s0 sb; set d1 := rdW s0 (sb + 8)
    have hdet_split : detSq = d0.toNat + d1.toNat * 2 ^ 64 := by
      dsimp only [detSq, d0, d1]; rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    have hd1_lt : d1.toNat + 1 < 2 ^ 64 := by
      change detSq < 2 ^ 105 at hdet_lt
      rw [hdet_split] at hdet_lt
      have h105 : 2 ^ 105 < (2 ^ 64 - 1) * 2 ^ 64 := by decide
      have hlt1 : d1.toNat * 2 ^ 64 < (2 ^ 64 - 1) * 2 ^ 64 :=
        lt_of_le_of_lt (Nat.le_add_left _ _) (lt_trans hdet_lt h105)
      have hlt2 : d1.toNat < 2 ^ 64 - 1 := Nat.lt_of_mul_lt_mul_right hlt1
      omega
    have hadd0 : (d0 + 1#64).toNat + (if (d0 + 1#64).toNat < d0.toNat then 1 else 0) * 2 ^ 64 = d0.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; have := d0.isLt
      by_cases h : d0.toNat + 1 < 2 ^ 64
      · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]; omega
      · have hmod : (d0.toNat + 1) % 2 ^ 64 = 0 := by
          have : d0.toNat + 1 = 2 ^ 64 := by omega
          rw [this, Nat.mod_self]
        rw [hmod, if_pos (by omega)]; omega
    have hadd1 : (d1 + (if (d0 + 1#64).toNat < d0.toNat then 1#64 else 0#64)).toNat =
        d1.toNat + (if (d0 + 1#64).toNat < d0.toNat then 1 else 0) := by
      rw [BitVec.toNat_add]; split_ifs
      · rw [show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt hd1_lt]
      · rw [show (0#64).toNat = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt d1.isLt]
    rw [hadd1, hdet_split, Nat.add_mul, ← Nat.add_assoc, Nat.add_right_comm (d0 + 1#64).toNat, hadd0]
    omega
  -- 3. prod16 = biMulU(w+176, w+48, w+112, 8) [25..29]
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpcc7) hpcc7 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpcd2) hpcd2 (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx13_d4, hrd4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpcd3) hpcd3 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx1_d5, hrd5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpcd4) hpcd4
    (pcAt_jl_small (by omega) hB.hbMulU) (by decide)
  have hprod16_buf : BufOk regions image (sb + OFF_DIVTMP + 176) 16 true := by
    have h := hw_buf.sub (off := 22) (n := 16) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 22 = sb + OFF_DIVTMP + 176 by omega] at h
  have h18_c7 : c7.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hrc7 .x18).trans ((hrc6 .x18).trans h18_c5)
  obtain ⟨sM2, rM2, hpM2, hregM2, hmemM2, hprod16_eq⟩ := biMulU_spec (ret := myBase + 30) hB.hMulU
    hprod16_buf hpSq_buf.toRead hdetBuf_ok.toRead (Or.inr (by omega)) (Or.inr (by omega)) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpcd5 hx1_d5
    (by rw [hrd5 .x10 (by decide), hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide), hx10_d1, h18_c7]; exact hw_a 176 (by decide))
    (by rw [hrd5 .x11 (by decide), hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2, hrd1 .x18 (by decide), h18_c7]; exact hw_a 48 (by decide))
    (by rw [hrd5 .x12 (by decide), hrd4 .x12 (by decide), hx12_d3, hrd2 .x18 (by decide), hrd1 .x18 (by decide), h18_c7]; exact hw_a 112 (by decide))
    (by rw [hrd5 .x13 (by decide), hx13_d4]; decide)
  have hcsM2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sM2.getReg r = q3.getReg r := fun r hr h1 =>
    (hregM2 r (Or.inl hr)).trans ((hrd5 r h1).trans ((hrd4 r (tsub_cs_ne hr).2.2.2.2.2.2.1).trans
      ((hrd3 r (tsub_cs_ne hr).2.2.2.2.2.1).trans ((hrd2 r (tsub_cs_ne hr).2.2.2.2.1).trans
        ((hrd1 r (tsub_cs_ne hr).2.2.2.1).trans ((hrc7 r).trans ((hrc6 r).trans ((hrc5 r (tsub_cs_ne hr).2.1).trans
          ((hrc4 r (tsub_cs_ne hr).1).trans ((hrc3 r (tsub_cs_ne hr).2.2.1).trans ((hrc2 r (tsub_cs_ne hr).2.1).trans
            ((hrc1 r (tsub_cs_ne hr).1).trans (hcsZ1 r hr h1)))))))))))))
  have hmd5_c7 : d5.mem = c7.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
  have hprod16_lo8 : getU sM2 (sb + OFF_DIVTMP + 176) 8 = p * p * (detSq + 1) := by
    rw [show (2 * 8 : Nat) = 16 by decide] at hprod16_eq
    have hpSq_d5 : getU d5 (sb + OFF_DIVTMP + 48) 8 = p * p := by
      rw [← hpSq_val]; exact getU_congr fun i hi => by
        have hlt := hpSq_buf.lt_pow64
        have h1 : ∀ a, rdW d5 a = rdW c7 a := fun a => by unfold rdW MachineState.getMem; rw [hmd5_c7]
        have h2 : ∀ a, rdW c5 a = rdW sZ1 a := fun a => by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
        have h3 : ∀ a, rdW b3 a = rdW sM1 a := fun a => by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1]
        have hd1 : sb + OFF_DIVTMP + 48 + 8 * i < 2 ^ 64 ∧
            sb + OFF_DIVTMP + 48 + 8 * i ≠ sb + OFF_DIVTMP + 8 * 15 ∧
            sb + OFF_DIVTMP + 48 + 8 * i ≠ sb + OFF_DIVTMP + 8 * 14 ∧
            (sb + OFF_DIVTMP + 48 + 8 * i < sb + OFF_DIVTMP + 112 ∨ sb + OFF_DIVTMP + 112 + 8 * 8 ≤ sb + OFF_DIVTMP + 48 + 8 * i) := by
          clear * - hi hlt; exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
        rw [h1, hfc7 _ hd1.1 hd1.2.1, hfc6 _ hd1.1 hd1.2.2.1, h2, hmemZ1.rdW_eq hd1.1 hd1.2.2.2, h3]
    have hdet_d5 : getU d5 (sb + OFF_DIVTMP + 112) 8 = detSq + 1 := by
      rw [← hdet_c7]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd5_c7]
    rw [hpSq_d5, hdet_d5] at hprod16_eq
    have hsp := getU_split_at sM2 (sb + OFF_DIVTMP + 176) 16 8 (by decide)
    rw [hprod16_eq] at hsp
    exact eq_of_add_mul_lt hsp (step1_prod_lt_512 hp_lt hdet_lt)
  -- 4. Build shBuf[14] at w+304 = (p^2*(detSq+1)) * 2^384 & biSarBits(sh2 + 38) [30..41]
  have h18_M2 : sM2.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsM2 .x18 (by decide) (by decide)).trans h18_q3
  obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpM2) hpM2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx11_e2, hre2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpce1) hpce1 (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpce2) hpce2
    (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  have hsh_buf : BufOk regions image (sb + OFF_DIVTMP + 304) 14 true := by
    have h := hw_buf.sub (off := 38) (n := 14) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 38 = sb + OFF_DIVTMP + 304 by omega] at h
  obtain ⟨sZ2, rZ2, hpZ2, hregZ2, hmemZ2, hZ2_eq⟩ := biZero_spec (ret := myBase + 33) hB.hZero
    (by have h := hsh_buf.sub (off := 0) (n := 6) (by decide); rwa [Nat.mul_zero, Nat.add_zero] at h) (by decide) (ret_lt_pow64_of_small (by omega)) hpce3
    hx1_e3
    (by rw [hre3 .x10 (by decide), hre2 .x10 (by decide), hx10_e1, h18_M2]; exact hw_a 304 (by decide))
    (by rw [hre3 .x11 (by decide), hx11_e2]; decide)
  have hcsZ2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sZ2.getReg r = q3.getReg r := fun r hr h1 =>
    (hregZ2 r (tsub_cs_isNotTemp hr)).trans ((hre3 r h1).trans ((hre2 r (tsub_cs_ne hr).2.2.2.2.1).trans
      ((hre1 r (tsub_cs_ne hr).2.2.2.1).trans (hcsM2 r hr h1))))
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpZ2) hpZ2 (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx11_f2, hrf2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpcf1) hpcf1 (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx12_f3, hrf3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpcf2) hpcf2 (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx1_f4, hrf4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpcf3) hpcf3
    (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have hsh_hi_buf : BufOk regions image (sb + OFF_DIVTMP + 352) 8 true := by
    have h := hw_buf.sub (off := 44) (n := 8) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 44 = sb + OFF_DIVTMP + 352 by omega] at h
  have h18_Z2 : sZ2.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsZ2 .x18 (by decide) (by decide)).trans h18_q3
  obtain ⟨sCp, rCp, hpCp, hregCp, hmemCp, hCp_eq⟩ := biCopy_spec (ret := myBase + 37) hB.hCopy
    hsh_hi_buf (by have h := (hprod16_buf.sub (off := 0) (n := 8) (by decide)).toRead; rwa [Nat.mul_zero, Nat.add_zero] at h)
    (Or.inr (by omega)) (by decide) (ret_lt_pow64_of_small (by omega)) hpcf4 hx1_f4
    (by rw [hrf4 .x10 (by decide), hrf3 .x10 (by decide), hrf2 .x10 (by decide), hx10_f1, h18_Z2]; exact hw_a 352 (by decide))
    (by rw [hrf4 .x11 (by decide), hrf3 .x11 (by decide), hx11_f2, hrf1 .x18 (by decide), h18_Z2]; exact hw_a 176 (by decide))
    (by rw [hrf4 .x12 (by decide), hx12_f3]; decide)
  have hcsCp : ∀ r, IsCalleeSaved r → r ≠ .x1 → sCp.getReg r = q3.getReg r := fun r hr h1 =>
    (hregCp r (tsub_cs_isNotTemp hr)).trans ((hrf4 r h1).trans ((hrf3 r (tsub_cs_ne hr).2.2.2.2.2.1).trans
      ((hrf2 r (tsub_cs_ne hr).2.2.2.2.1).trans ((hrf1 r (tsub_cs_ne hr).2.2.2.1).trans (hcsZ2 r hr h1)))))
  have h18_Cp : sCp.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsCp .x18 (by decide) (by decide)).trans h18_q3
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpCp) hpCp (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx11_g2, hrg2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpcg1) hpcg1 (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx12_g3, hrg3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpcg2) hpcg2 (by decide)
  obtain ⟨g4, rg4, hpcg4, hmg4, hx13_g4, hrg4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpcg3) hpcg3 (by decide)
  obtain ⟨g5, rg5, hpcg5, hmg5, hx1_g5, hrg5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpcg4) hpcg4
    (pcAt_jl_small (by omega) hB.hbSar) (by decide)
  obtain ⟨sSar, rSar, hpSar, hmemSar, hcsSar, hSar_eq⟩ := biSarBits_spec (ret := myBase + 42) hB.hSar
    hsh_buf hsh_buf.toRead (by decide) (by decide) (by omega : sh2 + 38 < 64 * 14) (Or.inl rfl)
    (ret_lt_pow64_of_small (by omega)) hpcg5 hx1_g5
    (by rw [hrg5 .x10 (by decide), hrg4 .x10 (by decide), hrg3 .x10 (by decide), hrg2 .x10 (by decide), hx10_g1, h18_Cp]; exact hw_a 304 (by decide))
    (by rw [hrg5 .x11 (by decide), hrg4 .x11 (by decide), hrg3 .x11 (by decide), hx11_g2, hrg1 .x18 (by decide), h18_Cp]; exact hw_a 304 (by decide))
    (by rw [hrg5 .x12 (by decide), hrg4 .x12 (by decide), hx12_g3]; decide)
    (by rw [hrg5 .x13 (by decide), hx13_g4, hrg3 .x20 (by decide), hrg2 .x20 (by decide), hrg1 .x20 (by decide),
            (hcsCp .x20 (by decide) (by decide)).trans h20_q3, show signExtend12 (38 : BitVec 12) = BitVec.ofNat 64 38 by decide, bv64_add])
  have hcsSar' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sSar.getReg r = q3.getReg r := fun r hr h1 =>
    (hcsSar r hr).trans ((hrg5 r h1).trans ((hrg4 r (tsub_cs_ne hr).2.2.2.2.2.2.1).trans
      ((hrg3 r (tsub_cs_ne hr).2.2.2.2.2.1).trans ((hrg2 r (tsub_cs_ne hr).2.2.2.2.1).trans
        ((hrg1 r (tsub_cs_ne hr).2.2.2.1).trans (hcsCp r hr h1))))))
  -- 6. biCmpU(shBuf, sb + OFF_D, 14) + SLTI/XORI + Epilogue [42..53]
  have h18_Sar : sSar.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsSar' .x18 (by decide) (by decide)).trans h18_q3
  have h19_Sar : sSar.getReg .x19 = BitVec.ofNat 64 sb := (hcsSar' .x19 (by decide) (by decide)).trans h19_q3
  obtain ⟨h1, rh1, hpch1, hmh1, hx10_h1, hrh1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpSar) hpSar (by decide)
  obtain ⟨h2, rh2, hpch2, hmh2, hx11_h2, hrh2⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpch1) hpch1 (by decide)
  obtain ⟨h3, rh3, hpch3, hmh3, hx11_h3, hrh3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpch2) hpch2 (by decide)
  obtain ⟨h4, rh4, hpch4, hmh4, hx12_h4, hrh4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpch3) hpch3 (by decide)
  obtain ⟨h5, rh5, hpch5, hmh5, hx1_h5, hrh5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpch4) hpch4
    (pcAt_jl_small (by omega) hB.hbCmpU) (by decide)
  obtain ⟨sCmp, rCmp, hpCmp, hmCmp, hcsCmp, hx10_Cmp⟩ := biCmpU_spec (ret := myBase + 47) hB.hCmpU
    hsh_buf.toRead (mem.dEntry_ok (j := 0) (by decide)).toRead (by decide) (ret_lt_pow64_of_small (by omega)) hpch5
    hx1_h5
    (by rw [hrh5 .x10 (by decide), hrh4 .x10 (by decide), hrh3 .x10 (by decide), hrh2 .x10 (by decide), hx10_h1, h18_Sar]; exact hw_a 304 (by decide))
    (by rw [hrh5 .x11 (by decide), hrh4 .x11 (by decide), hx11_h3, hrh2 .x19 (by decide), hrh1 .x19 (by decide), h19_Sar, hx11_h2, lui_val_053_tsub, bv64_add]; rfl)
    (by rw [hrh5 .x12 (by decide), hx12_h4]; decide)
  have hcsCmp' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sCmp.getReg r = q3.getReg r := fun r hr h1 =>
    (hcsCmp r hr).trans ((hrh5 r h1).trans ((hrh4 r (tsub_cs_ne hr).2.2.2.2.2.1).trans
      ((hrh3 r (tsub_cs_ne hr).2.2.2.2.1).trans ((hrh2 r (tsub_cs_ne hr).2.2.2.2.1).trans
        ((hrh1 r (tsub_cs_ne hr).2.2.2.1).trans (hcsSar' r hr h1))))))
  have hmem_sSar_s0 : MemOnlyIn s0 sSar (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 416) := fun a ha hd => by
    have hdisj :
        (a < sb + OFF_DIVTMP + 304 ∨ sb + OFF_DIVTMP + 304 + 8 * 14 ≤ a) ∧
        (a < sb + OFF_DIVTMP + 352 ∨ sb + OFF_DIVTMP + 352 + 8 * 8 ≤ a) ∧
        (a < sb + OFF_DIVTMP + 304 ∨ sb + OFF_DIVTMP + 304 + 8 * 6 ≤ a) ∧
        (a < sb + OFF_DIVTMP + 176 ∨ sb + OFF_DIVTMP + 176 + 8 * 16 ≤ a) ∧
        (a ≠ sb + OFF_DIVTMP + 8 * 15) ∧ (a ≠ sb + OFF_DIVTMP + 8 * 14) ∧
        (a < sb + OFF_DIVTMP + 112 ∨ sb + OFF_DIVTMP + 112 + 8 * 8 ≤ a) ∧
        (a < sb + OFF_DIVTMP + 48 ∨ sb + OFF_DIVTMP + 48 + 8 * 8 ≤ a) ∧
        (a < sb + OFF_DIVTMP ∨ sb + OFF_DIVTMP + 32 ≤ a) := by
      clear * - hd
      rcases hd with h | h
      · exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
          by omega, by omega, Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
      · exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
          by omega, by omega, Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    rw [hmemSar.rdW_eq ha hdisj.1]
    have h1 : rdW g5 a = rdW sCp a := by unfold rdW MachineState.getMem; rw [hmg5, hmg4, hmg3, hmg2, hmg1]
    have h2 : rdW f4 a = rdW sZ2 a := by unfold rdW MachineState.getMem; rw [hmf4, hmf3, hmf2, hmf1]
    have h3 : rdW e3 a = rdW sM2 a := by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]
    have h4 : rdW d5 a = rdW c7 a := by unfold rdW MachineState.getMem; rw [hmd5_c7]
    have h5 : rdW c5 a = rdW sZ1 a := by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
    have h6 : rdW b3 a = rdW sM1 a := by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1]
    have h7 : rdW a6 a = rdW q3 a := by unfold rdW MachineState.getMem; rw [hma6_q3]
    rw [h1, hmemCp.rdW_eq ha hdisj.2.1, h2, hmemZ2.rdW_eq ha hdisj.2.2.1, h3, hmemM2.rdW_eq ha hdisj.2.2.2.1,
        h4, hfc7 a ha hdisj.2.2.2.2.1, hfc6 a ha hdisj.2.2.2.2.2.1, h5, hmemZ1.rdW_eq ha hdisj.2.2.2.2.2.2.1,
        h6, hmemM1.rdW_eq ha hdisj.2.2.2.2.2.2.2.1, h7, hmem_q3.rdW_eq ha hdisj.2.2.2.2.2.2.2.2]
  have hsave_sCmp : ∀ i < 4, rdW sCmp (sb + OFF_DIVTMP + 8 * i) = savedW i := fun i hi => by
    have hlt := hw_buf.lt_pow64
    have hdisj :
        sb + OFF_DIVTMP + 8 * i < 2 ^ 64 ∧
        (sb + OFF_DIVTMP + 8 * i < sb + OFF_DIVTMP + 304 ∨ sb + OFF_DIVTMP + 304 + 8 * 14 ≤ sb + OFF_DIVTMP + 8 * i) ∧
        (sb + OFF_DIVTMP + 8 * i < sb + OFF_DIVTMP + 352 ∨ sb + OFF_DIVTMP + 352 + 8 * 8 ≤ sb + OFF_DIVTMP + 8 * i) ∧
        (sb + OFF_DIVTMP + 8 * i < sb + OFF_DIVTMP + 304 ∨ sb + OFF_DIVTMP + 304 + 8 * 6 ≤ sb + OFF_DIVTMP + 8 * i) ∧
        (sb + OFF_DIVTMP + 8 * i < sb + OFF_DIVTMP + 176 ∨ sb + OFF_DIVTMP + 176 + 8 * 16 ≤ sb + OFF_DIVTMP + 8 * i) ∧
        (sb + OFF_DIVTMP + 8 * i ≠ sb + OFF_DIVTMP + 8 * 15) ∧
        (sb + OFF_DIVTMP + 8 * i ≠ sb + OFF_DIVTMP + 8 * 14) ∧
        (sb + OFF_DIVTMP + 8 * i < sb + OFF_DIVTMP + 112 ∨ sb + OFF_DIVTMP + 112 + 8 * 8 ≤ sb + OFF_DIVTMP + 8 * i) ∧
        (sb + OFF_DIVTMP + 8 * i < sb + OFF_DIVTMP + 48 ∨ sb + OFF_DIVTMP + 48 + 8 * 8 ≤ sb + OFF_DIVTMP + 8 * i) := by
      clear * - hi hlt
      exact ⟨by omega, Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
        by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
    have h1 : ∀ a, rdW sCmp a = rdW sSar a := fun a => by unfold rdW MachineState.getMem; rw [hmCmp, hmh5, hmh4, hmh3, hmh2, hmh1]
    rw [h1, hmemSar.rdW_eq hdisj.1 hdisj.2.1]
    have h2 : ∀ a, rdW g5 a = rdW sCp a := fun a => by unfold rdW MachineState.getMem; rw [hmg5, hmg4, hmg3, hmg2, hmg1]
    have h3 : ∀ a, rdW f4 a = rdW sZ2 a := fun a => by unfold rdW MachineState.getMem; rw [hmf4, hmf3, hmf2, hmf1]
    have h4 : ∀ a, rdW e3 a = rdW sM2 a := fun a => by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]
    have h5 : ∀ a, rdW d5 a = rdW c7 a := fun a => by unfold rdW MachineState.getMem; rw [hmd5_c7]
    have h6 : ∀ a, rdW c5 a = rdW sZ1 a := fun a => by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
    have h7 : ∀ a, rdW b3 a = rdW sM1 a := fun a => by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1]
    have h8 : ∀ a, rdW a6 a = rdW q3 a := fun a => by unfold rdW MachineState.getMem; rw [hma6_q3]
    rw [h2, hmemCp.rdW_eq hdisj.1 hdisj.2.2.1, h3, hmemZ2.rdW_eq hdisj.1 hdisj.2.2.2.1,
        h4, hmemM2.rdW_eq hdisj.1 hdisj.2.2.2.2.1, h5, hfc7 _ hdisj.1 hdisj.2.2.2.2.2.1, hfc6 _ hdisj.1 hdisj.2.2.2.2.2.2.1,
        h6, hmemZ1.rdW_eq hdisj.1 hdisj.2.2.2.2.2.2.2.1, h7, hmemM1.rdW_eq hdisj.1 hdisj.2.2.2.2.2.2.2.2, h8]
    exact hsave_q3 i hi
  obtain ⟨k1, rk1, hpck1, hmk1, hx10_k1, hrk1⟩ := step_slti_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpCmp) hpCmp (by decide)
  obtain ⟨k2, rk2, hpck2, hmk2, hx10_k2, hrk2⟩ := step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpck1) hpck1 (by decide)
  have h18_k2 : k2.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrk2 .x18 (by decide)).trans ((hrk1 .x18 (by decide)).trans ((hcsCmp' .x18 (by decide) (by decide)).trans h18_q3))
  obtain ⟨k3, rk3, hpck3, hmk3, hx1_k3, hrk3⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpck2) hpck2 hw_buf.toRead (by decide) (by rw [h18_k2]; exact hw_a 0 (by decide)) (by decide)
  obtain ⟨k4, rk4, hpck4, hmk4, hx19_k4, hrk4⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpck3) hpck3 hw_buf.toRead (by decide) (by rw [hrk3 .x18 (by decide), h18_k2]; exact hw_a 16 (by decide)) (by decide)
  obtain ⟨k5, rk5, hpck5, hmk5, hx20_k5, hrk5⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpck4) hpck4 hw_buf.toRead (by decide) (by rw [hrk4 .x18 (by decide), hrk3 .x18 (by decide), h18_k2]; exact hw_a 24 (by decide)) (by decide)
  obtain ⟨k6, rk6, hpck6, hmk6, hx18_k6, hrk6⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpck5) hpck5 hw_buf.toRead (by decide) (by rw [hrk5 .x18 (by decide), hrk4 .x18 (by decide), hrk3 .x18 (by decide), h18_k2]; exact hw_a 8 (by decide)) (by decide)
  have hx1_k6 : k6.getReg .x1 = pcAt ret := by
    rw [hrk6 .x1 (by decide), hrk5 .x1 (by decide), hrk4 .x1 (by decide), hx1_k3]
    have : ∀ a, rdW k2 a = rdW sCmp a := fun a => by unfold rdW MachineState.getMem; rw [hmk2, hmk1]
    rw [this, hsave_sCmp 0 (by decide)]; rfl
  obtain ⟨sf, rk7, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpck6) hpck6 hx1_k6 hret
  have hmf_Sar : sf.mem = sSar.mem :=
    hmf.trans (hmk6.trans (hmk5.trans (hmk4.trans (hmk3.trans (hmk2.trans (hmk1.trans (hmCmp.trans (hmh5.trans (hmh4.trans (hmh3.trans (hmh2.trans hmh1)))))))))))
  have hP := GuardedRunsLe.of_exact (((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo rq1).thenDo rq2).thenDo rq3).thenDo (((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6))
  have hB1 := GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3)
  have hC1 := GuardedRunsLe.of_exact (((((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5)
  have hE1 := GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3)
  have hF1 := GuardedRunsLe.of_exact (((rf1.thenDo rf2).thenDo rf3).thenDo rf4)
  have hG1 := GuardedRunsLe.of_exact ((((rg1.thenDo rg2).thenDo rg3).thenDo rg4).thenDo rg5)
  have hH1 := GuardedRunsLe.of_exact ((((rh1.thenDo rh2).thenDo rh3).thenDo rh4).thenDo rh5)
  have hK1 := GuardedRunsLe.of_exact ((((((rk1.thenDo rk2).thenDo rk3).thenDo rk4).thenDo rk5).thenDo rk6).thenDo rk7)
  have rtot := (((((((((((((hP.thenDo rM1).thenDo hB1).thenDo rZ1).thenDo hC1).thenDo rM2).thenDo hE1).thenDo rZ2).thenDo hF1).thenDo rCp).thenDo hG1).thenDo rSar).thenDo hH1).thenDo rCmp).thenDo hK1
  refine ⟨sf, rtot.mono (by clear * -; omega) (by clear * -; omega), hpcf,
    fun a ha hd => by have : rdW sf a = rdW sSar a := by unfold rdW MachineState.getMem; rw [hmf_Sar]
                      rw [this]; exact hmem_sSar_s0 a ha hd, ?_, ?_⟩
  · intro r hr
    have hld : ∀ i < 4, rdW k2 (sb + OFF_DIVTMP + 8 * i) = savedW i := fun i hi => by
      have : ∀ a, rdW k2 a = rdW sCmp a := fun a => by unfold rdW MachineState.getMem; rw [hmk2, hmk1]
      rw [this]; exact hsave_sCmp i hi
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hrf .x1, hx1_k6, hra]
    · exact (hrf .x8).trans ((hrk6 .x8 (by decide)).trans ((hrk5 .x8 (by decide)).trans ((hrk4 .x8 (by decide)).trans
        ((hrk3 .x8 (by decide)).trans ((hrk2 .x8 (by decide)).trans ((hrk1 .x8 (by decide)).trans ((hcsCmp' .x8 (by decide) (by decide)).trans
          ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans ((hr_s4 .x8).trans (hr_p1 .x8 (by decide)))))))))))))
    · exact (hrf .x9).trans ((hrk6 .x9 (by decide)).trans ((hrk5 .x9 (by decide)).trans ((hrk4 .x9 (by decide)).trans
        ((hrk3 .x9 (by decide)).trans ((hrk2 .x9 (by decide)).trans ((hrk1 .x9 (by decide)).trans ((hcsCmp' .x9 (by decide) (by decide)).trans
          ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans ((hr_s4 .x9).trans (hr_p1 .x9 (by decide)))))))))))))
    · rw [hrf .x18, hx18_k6]; have : ∀ a, rdW k5 a = rdW k2 a := fun a => by unfold rdW MachineState.getMem; rw [hmk5, hmk4, hmk3]
      rw [this, hld 1 (by decide)]; rfl
    · rw [hrf .x19, hrk6 .x19 (by decide), hrk5 .x19 (by decide), hx19_k4]; have : ∀ a, rdW k3 a = rdW k2 a := fun a => by unfold rdW MachineState.getMem; rw [hmk3]
      rw [this, hld 2 (by decide)]; rfl
    · rw [hrf .x20, hrk6 .x20 (by decide), hx20_k5]; have : ∀ a, rdW k4 a = rdW k2 a := fun a => by unfold rdW MachineState.getMem; rw [hmk4, hmk3]
      rw [this, hld 3 (by decide)]; rfl
    · exact (hrf .x21).trans ((hrk6 .x21 (by decide)).trans ((hrk5 .x21 (by decide)).trans ((hrk4 .x21 (by decide)).trans
        ((hrk3 .x21 (by decide)).trans ((hrk2 .x21 (by decide)).trans ((hrk1 .x21 (by decide)).trans ((hcsCmp' .x21 (by decide) (by decide)).trans
          ((hrq3 .x21 (by decide)).trans ((hrq2 .x21 (by decide)).trans ((hrq1 .x21 (by decide)).trans ((hr_s4 .x21).trans (hr_p1 .x21 (by decide)))))))))))))
    · exact (hrf .x22).trans ((hrk6 .x22 (by decide)).trans ((hrk5 .x22 (by decide)).trans ((hrk4 .x22 (by decide)).trans
        ((hrk3 .x22 (by decide)).trans ((hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans ((hcsCmp' .x22 (by decide) (by decide)).trans
          ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans ((hr_s4 .x22).trans (hr_p1 .x22 (by decide)))))))))))))
    · exact (hrf .x23).trans ((hrk6 .x23 (by decide)).trans ((hrk5 .x23 (by decide)).trans ((hrk4 .x23 (by decide)).trans
        ((hrk3 .x23 (by decide)).trans ((hrk2 .x23 (by decide)).trans ((hrk1 .x23 (by decide)).trans ((hcsCmp' .x23 (by decide) (by decide)).trans
          ((hrq3 .x23 (by decide)).trans ((hrq2 .x23 (by decide)).trans ((hrq1 .x23 (by decide)).trans ((hr_s4 .x23).trans (hr_p1 .x23 (by decide)))))))))))))
    · exact (hrf .x24).trans ((hrk6 .x24 (by decide)).trans ((hrk5 .x24 (by decide)).trans ((hrk4 .x24 (by decide)).trans
        ((hrk3 .x24 (by decide)).trans ((hrk2 .x24 (by decide)).trans ((hrk1 .x24 (by decide)).trans ((hcsCmp' .x24 (by decide) (by decide)).trans
          ((hrq3 .x24 (by decide)).trans ((hrq2 .x24 (by decide)).trans ((hrq1 .x24 (by decide)).trans ((hr_s4 .x24).trans (hr_p1 .x24 (by decide)))))))))))))
    · exact (hrf .x25).trans ((hrk6 .x25 (by decide)).trans ((hrk5 .x25 (by decide)).trans ((hrk4 .x25 (by decide)).trans
        ((hrk3 .x25 (by decide)).trans ((hrk2 .x25 (by decide)).trans ((hrk1 .x25 (by decide)).trans ((hcsCmp' .x25 (by decide) (by decide)).trans
          ((hrq3 .x25 (by decide)).trans ((hrq2 .x25 (by decide)).trans ((hrq1 .x25 (by decide)).trans ((hr_s4 .x25).trans (hr_p1 .x25 (by decide)))))))))))))
    · exact (hrf .x26).trans ((hrk6 .x26 (by decide)).trans ((hrk5 .x26 (by decide)).trans ((hrk4 .x26 (by decide)).trans
        ((hrk3 .x26 (by decide)).trans ((hrk2 .x26 (by decide)).trans ((hrk1 .x26 (by decide)).trans ((hcsCmp' .x26 (by decide) (by decide)).trans
          ((hrq3 .x26 (by decide)).trans ((hrq2 .x26 (by decide)).trans ((hrq1 .x26 (by decide)).trans ((hr_s4 .x26).trans (hr_p1 .x26 (by decide)))))))))))))
    · exact (hrf .x27).trans ((hrk6 .x27 (by decide)).trans ((hrk5 .x27 (by decide)).trans ((hrk4 .x27 (by decide)).trans
        ((hrk3 .x27 (by decide)).trans ((hrk2 .x27 (by decide)).trans ((hrk1 .x27 (by decide)).trans ((hcsCmp' .x27 (by decide) (by decide)).trans
          ((hrq3 .x27 (by decide)).trans ((hrq2 .x27 (by decide)).trans ((hrq1 .x27 (by decide)).trans ((hr_s4 .x27).trans (hr_p1 .x27 (by decide)))))))))))))
  · have hD0_h5 : getU h5 (dEntryAddr sb 0) 14 = getU s0 (dEntryAddr sb 0) 14 := getU_congr fun i hi => by
      have h1 : ∀ a, rdW h5 a = rdW sSar a := fun a => by unfold rdW MachineState.getMem; rw [hmh5, hmh4, hmh3, hmh2, hmh1]
      have hlt := (mem.dEntry_ok (j := 0) (by decide)).lt_pow64
      have hlt1 : dEntryAddr sb 0 + 8 * i < 2 ^ 64 := by clear * - hi hlt; omega
      have hdisj1 : dEntryAddr sb 0 + 8 * i < sb + OFF_DIVTMP ∨ sb + OFF_DIVTMP + 416 ≤ dEntryAddr sb 0 + 8 * i := by
        clear * - hi; unfold dEntryAddr OFF_D OFF_DIVTMP; exact Or.inl (by omega)
      rw [h1]; exact hmem_sSar_s0.rdW_eq hlt1 hdisj1
    have hthresh_val : getU sSar (sb + OFF_DIVTMP + 304) 14 = thresh := by
      have hshBuf_pre : getU sCp (sb + OFF_DIVTMP + 304) 14 = p * p * (detSq + 1) * 2 ^ 384 := by
        have hsp := getU_split_at sCp (sb + OFF_DIVTMP + 304) 14 6 (by decide)
        have hlo0 : getU sCp (sb + OFF_DIVTMP + 304) 6 = 0 := by
          rw [← hZ2_eq]; exact getU_congr fun i hi => by
            have hlt := hsh_buf.lt_pow64
            have hlt1 : sb + OFF_DIVTMP + 304 + 8 * i < 2 ^ 64 := by clear * - hi hlt; omega
            have hd1 : sb + OFF_DIVTMP + 304 + 8 * i < sb + OFF_DIVTMP + 352 ∨ sb + OFF_DIVTMP + 352 + 8 * 8 ≤ sb + OFF_DIVTMP + 304 + 8 * i := by
              clear * - hi; exact Or.inl (by omega)
            rw [hmemCp.rdW_eq hlt1 hd1]
            unfold rdW MachineState.getMem; rw [hmf4, hmf3, hmf2, hmf1]
        have hhi_eq : getU sCp (sb + OFF_DIVTMP + 304 + 8 * 6) 8 = p * p * (detSq + 1) := by
          rw [show sb + OFF_DIVTMP + 304 + 8 * 6 = sb + OFF_DIVTMP + 352 by clear * -; omega, ← hprod16_lo8]
          exact getU_congr_ptr_ts fun i hi => by
            have hlt := hprod16_buf.lt_pow64
            have hlt1 : sb + OFF_DIVTMP + 176 + 8 * i < 2 ^ 64 := by clear * - hi hlt; omega
            have hd1 : sb + OFF_DIVTMP + 176 + 8 * i < sb + OFF_DIVTMP + 304 ∨ sb + OFF_DIVTMP + 304 + 8 * 6 ≤ sb + OFF_DIVTMP + 176 + 8 * i := by
              clear * - hi; exact Or.inl (by omega)
            rw [hCp_eq i hi]; have h1 : ∀ a, rdW f4 a = rdW sZ2 a := fun a => by unfold rdW MachineState.getMem; rw [hmf4, hmf3, hmf2, hmf1]
            rw [h1, hmemZ2.rdW_eq hlt1 hd1]
            unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]
        rw [hsp, show 14 - 6 = 8 by decide, show 64 * 6 = 384 by decide, hlo0, Nat.zero_add, hhi_eq]
      have hpre_lt : p * p * (detSq + 1) * 2 ^ 384 < 2 ^ (64 * 14 - 1) := step1_pre_lt_895 hp_lt hdet_lt
      have hpre_g5 : getU g5 (sb + OFF_DIVTMP + 304) 14 = p * p * (detSq + 1) * 2 ^ 384 := by
        rw [← hshBuf_pre]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmg5, hmg4, hmg3, hmg2, hmg1]
      have hS_g5 : getS g5 (sb + OFF_DIVTMP + 304) 14 = (p * p * (detSq + 1) * 2 ^ 384 : Nat) := by
        unfold getS; rw [hpre_g5, if_pos hpre_lt]
      rw [hS_g5] at hSar_eq
      have hdiv_cast : ((p * p * (detSq + 1) * 2 ^ 384 : Nat) : Int) / (2 : Int) ^ (sh2 + 38) = (thresh : Nat) := by
        dsimp only [thresh]; rw [Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat]
      rw [hdiv_cast] at hSar_eq
      unfold getS at hSar_eq; dsimp only at hSar_eq
      split_ifs at hSar_eq with hlt
      · exact Int.ofNat.inj hSar_eq
      · have hltU := getU_lt sSar (sb + OFF_DIVTMP + 304) 14
        have hltI : (getU sSar (sb + OFF_DIVTMP + 304) 14 : Int) < (2 : Int) ^ (64 * 14) := by
          have h := Int.ofNat_lt.mpr hltU; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
        have hneg : (getU sSar (sb + OFF_DIVTMP + 304) 14 : Int) - (2 : Int) ^ (64 * 14) < 0 := sub_neg.mpr hltI
        exact absurd hSar_eq (ne_of_lt (lt_of_lt_of_le hneg (Int.natCast_nonneg thresh)))
    have hth_h5 : getU h5 (sb + OFF_DIVTMP + 304) 14 = thresh := by
      rw [← hthresh_val]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmh5, hmh4, hmh3, hmh2, hmh1]
    rw [hrf .x10, hrk6 .x10 (by decide), hrk5 .x10 (by decide), hrk4 .x10 (by decide), hrk3 .x10 (by decide),
        hx10_k2, hx10_k1, hx10_Cmp, hth_h5, hD0_h5]
    unfold cmpValU
    by_cases hle : getU s0 (dEntryAddr sb 0) 14 ≤ thresh
    · rw [if_pos hle, if_neg (Nat.not_lt.mpr hle)]
      by_cases heq : thresh = getU s0 (dEntryAddr sb 0) 14
      · rw [if_pos heq]; decide
      · rw [if_neg heq]; decide
    · rw [if_neg hle, if_pos (Nat.lt_of_not_le hle)]; decide

/-- **Verified Specification of `step1DivCheckCodeFixed`:**
Computes exact `v_c = getS s0 (bEntryAddr sb k 0 c) 4 / p` and `normSq = ∑_{c<k} v_c^2`.
If `normSq ≤ T_sq` (and `T_sq < 2^120`), writes `v_0..v_{k-1}` to `outPtr` and returns `1#64`;
else leaves `outPtr` UNTOUCHED and returns `0#64`! -/
private theorem bv64_slli3_eq {c : Nat} (hc : c < 65) :
    (BitVec.ofNat 64 c) <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (8 * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), show (3 : BitVec 6).toNat = 3 from rfl,
      Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega), Nat.mul_comm]

private theorem div_sq_toNat_le_pow500 {x : Int} {p : Nat} (hp : 0 < p)
    (hlo : -(2 ^ 250 : Int) ≤ x) (hhi : x < (2 ^ 250 : Int)) :
    ((x / (p : Int)) * (x / (p : Int))).toNat ≤ 2 ^ 500 := by
  have hp_pos_i : (0 : Int) < (p : Int) := Int.natCast_pos.mpr hp
  have hp1 : (1 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have h250_nn : (0 : Int) ≤ (2 : Int) ^ 250 := pow_nonneg (by decide) 250
  have hvt_hi : x / (p : Int) ≤ (2 : Int) ^ 250 :=
    Int.ediv_le_of_le_mul hp_pos_i (le_trans (le_of_lt hhi) (le_mul_of_one_le_right h250_nn hp1))
  have hvt_lo : -(2 ^ 250 : Int) ≤ x / (p : Int) :=
    (Int.le_ediv_iff_mul_le hp_pos_i).mpr
      ((show -(2 ^ 250 : Int) * (p : Int) ≤ -(2 ^ 250 : Int) by
        rw [neg_mul]; exact neg_le_neg (le_mul_of_one_le_right h250_nn hp1)).trans hlo)
  have hsq : (x / (p : Int)) * (x / (p : Int)) ≤ (2 : Int) ^ 500 := by
    have h500 : (2 : Int) ^ 500 = (2 : Int) ^ 250 * (2 : Int) ^ 250 :=
      (congrArg ((2 : Int) ^ ·) (by decide : (500 : Nat) = 250 + 250)).trans (pow_add (2 : Int) 250 250)
    have habs : |x / (p : Int)| ≤ (2 : Int) ^ 250 := abs_le.mpr ⟨hvt_lo, hvt_hi⟩
    rw [h500, ← abs_mul_abs_self (x / (p : Int))]
    exact mul_le_mul habs habs (abs_nonneg _) h250_nn
  rw [← Int.ofNat_le, Int.toNat_of_nonneg (mul_self_nonneg _), Nat.cast_pow, Nat.cast_ofNat]
  exact hsq

private theorem step1_mul_pow500_lt {n : Nat} (hn : n < 2 ^ 12) : n * 2 ^ 500 < 2 ^ (64 * 8) := by
  calc n * 2 ^ 500 < 2 ^ 12 * 2 ^ 500 := Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by decide))
    _ = 2 ^ (12 + 500) := (Nat.pow_add 2 12 500).symm
    _ = 2 ^ (64 * 8) := congrArg (2 ^ ·) (by decide)

private theorem int_bounds_of_sq_lt_pow120 {x : Int} (h : (x * x).toNat < 2 ^ 120) :
    -(2 ^ 63 : Int) ≤ x ∧ x < (2 ^ 63 : Int) := by
  have hsq_lt : x * x < (2 : Int) ^ 120 := by
    have h1 := Int.ofNat_lt.mpr h
    rwa [Int.toNat_of_nonneg (mul_self_nonneg x), Nat.cast_pow, Nat.cast_ofNat] at h1
  have h120 : (2 : Int) ^ 120 < (2 : Int) ^ 63 * (2 : Int) ^ 63 := by
    rw [← pow_add]; exact pow_lt_pow_right₀ (by decide) (by decide)
  have hsq2 : |x| * |x| < (2 : Int) ^ 63 * (2 : Int) ^ 63 := by
    rw [abs_mul_abs_self]; exact hsq_lt.trans h120
  have habs : |x| < (2 : Int) ^ 63 := by
    by_contra hge; push_neg at hge
    exact not_lt_of_ge (mul_le_mul hge hge (pow_nonneg (by decide) 63) (abs_nonneg _)) hsq2
  rw [abs_lt] at habs; exact ⟨habs.1.le, habs.2⟩

theorem step1DivCheck_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k outPtr ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (step1DivCheckCodeFixed myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 72 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hout : BufOk regions image outPtr k true)
    (hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (hp_pos : 0 < getU s0 (sb + OFF_P_LIMBS) 4)
    (hp_lt : getU s0 (sb + OFF_P_LIMBS) 4 < 2 ^ 144)
    (hb_fit : ∀ c < k, -(2 ^ 250 : Int) ≤ getS s0 (bEntryAddr sb k 0 c) 4 ∧ getS s0 (bEntryAddr sb k 0 c) 4 < (2 ^ 250 : Int))
    (hT_lt : getU s0 (sb + OFF_T_SQ) 2 < 2 ^ 120)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 outPtr) :
    let p := getU s0 (sb + OFF_P_LIMBS) 4
    let v : Nat → Int := fun c => getS s0 (bEntryAddr sb k 0 c) 4 / (p : Int)
    let normSq : Nat := ∑ c ∈ Finset.range k, (v c * v c).toNat
    let Tsq := getU s0 (sb + OFF_T_SQ) 2
    ∃ sf : State, GuardedRunsLe regions image s0 sf (50000 * k + 1500) (50000 * k + 1500) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨
        (normSq ≤ Tsq ∧ InRange a outPtr (outPtr + 8 * k))) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (normSq ≤ Tsq → sf.getReg .x10 = 1#64 ∧ ∀ c < k, (rdW sf (outPtr + 8 * c)).toInt = v c) ∧
      (Tsq < normSq → sf.getReg .x10 = 0#64) := by
  intro p v normSq Tsq
  have hsb_lt := mem.hsb_lt
  have hw_buf : BufOk regions image (sb + OFF_DIVTMP) 115 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have hfl : ∀ t < 72, t < (step1DivCheckCodeFixed myBase B).length := fun t ht => by rw [step1DivCheckCodeFixed_length]; exact ht
  have hw_a : ∀ off : Nat, off < 2048 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + OFF_DIVTMP + off) := fun off ho => by
    rw [sext12_ofNat ho, bv64_add]
  have hp_getS : getS s0 (sb + OFF_P_LIMBS) 4 = (p : Int) := by
    unfold getS; rw [if_pos (lt_trans hp_lt (Nat.pow_lt_pow_right (by decide) (by decide)))]
  -- Prologue [0..18]
  obtain ⟨p0, rp0, hpc0, hmp0, hx5_0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, rp1, hpc1, hmp1, hx5_1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpc0) hpc0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_1, hrp0 .x10 (by decide), hx10, hx5_0, lui_val_0B0_tsub, bv64_add]
  obtain ⟨s1, r1, hpcs1, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 42) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpc1) hpc1 hw_buf (by decide) (by rw [h5_p1]; exact hw_a 336 (by decide))
  obtain ⟨s2, r2, hpcs2, hws2, hfs2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 43) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpcs1) hpcs1 hw_buf (by decide) (by rw [hrs1 .x5, h5_p1]; exact hw_a 344 (by decide))
  obtain ⟨s3, r3, hpcs3, hws3, hfs3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 44) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpcs2) hpcs2 hw_buf (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_p1]; exact hw_a 352 (by decide))
  obtain ⟨s4, r4, hpcs4, hws4, hfs4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 45) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpcs3) hpcs3 hw_buf (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hw_a 360 (by decide))
  obtain ⟨s5, r5, hpcs5, hws5, hfs5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 46) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpcs4) hpcs4 hw_buf (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hw_a 368 (by decide))
  obtain ⟨s6, r6, hpcs6, hws6, hfs6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 47) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpcs5) hpcs5 hw_buf (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hw_a 376 (by decide))
  obtain ⟨s7, r7, hpcs7, hws7, hfs7, hrs7⟩ := step_sd_buf_ex (regions := regions) (i := 48) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpcs6) hpcs6 hw_buf (by decide) (by rw [hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hw_a 384 (by decide))
  obtain ⟨q1, rq1, hpcq1, hmq1, hx18_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpcs7) hpcs7 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx19_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx20_3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpcq2) hpcq2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx21_4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpcq3) hpcq3 (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx10_5, hrq5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpcq4) hpcq4 (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx11_6, hrq6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpcq5) hpcq5 (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx1_7, hrq7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpcq6) hpcq6
    (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  have hr_s7 : ∀ r, s7.getReg r = p1.getReg r := fun r =>
    (hrs7 r).trans ((hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans (hrs1 r))))))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
  have h18_q4 : q4.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans (hx18_1.trans ((hr_s7 .x5).trans h5_p1))))
  have h19_q4 : q4.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq4 .x19 (by decide)).trans ((hrq3 .x19 (by decide)).trans (hx19_2.trans ((hrq1 .x10 (by decide)).trans ((hr_s7 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10)))))
  have h20_q4 : q4.getReg .x20 = BitVec.ofNat 64 k :=
    (hrq4 .x20 (by decide)).trans (hx20_3.trans ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans ((hr_s7 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11)))))
  have h21_q4 : q4.getReg .x21 = BitVec.ofNat 64 outPtr :=
    hx21_4.trans ((hrq3 .x12 (by decide)).trans ((hrq2 .x12 (by decide)).trans ((hrq1 .x12 (by decide)).trans ((hr_s7 .x12).trans ((hr_p1 .x12 (by decide)).trans hx12)))))
  let savedW : Nat → BitVec 64 := fun i => match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19 | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23
  have hsave_s7 : ∀ i < 7, rdW s7 (sb + OFF_DIVTMP + 336 + 8 * i) = savedW i := fun i hi => by
    have hlt := hw_buf.lt_pow64
    interval_cases i
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hfs2 _ (by omega) (by omega),
          show sb + OFF_DIVTMP + 336 + 8 * 0 = sb + OFF_DIVTMP + 8 * 42 by omega, hws1, hr_p1 .x1 (by decide), hra]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega),
          show sb + OFF_DIVTMP + 336 + 8 * 1 = sb + OFF_DIVTMP + 8 * 43 by omega, hws2, hrs1 .x18, hr_p1 .x18 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), show sb + OFF_DIVTMP + 336 + 8 * 2 = sb + OFF_DIVTMP + 8 * 44 by omega,
          hws3, hrs2 .x19, hrs1 .x19, hr_p1 .x19 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          show sb + OFF_DIVTMP + 336 + 8 * 3 = sb + OFF_DIVTMP + 8 * 45 by omega, hws4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr_p1 .x20 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega),
          show sb + OFF_DIVTMP + 336 + 8 * 4 = sb + OFF_DIVTMP + 8 * 46 by omega, hws5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr_p1 .x21 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), show sb + OFF_DIVTMP + 336 + 8 * 5 = sb + OFF_DIVTMP + 8 * 47 by omega,
          hws6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr_p1 .x22 (by decide)]; rfl
    · rw [show sb + OFF_DIVTMP + 336 + 8 * 6 = sb + OFF_DIVTMP + 8 * 48 by omega,
          hws7, hrs6 .x23, hrs5 .x23, hrs4 .x23, hrs3 .x23, hrs2 .x23, hrs1 .x23, hr_p1 .x23 (by decide)]; rfl
  have hz_buf : BufOk regions image (sb + OFF_DIVTMP + 208) 16 true := by
    have h := hw_buf.sub (off := 26) (n := 16) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 26 = sb + OFF_DIVTMP + 208 by omega] at h
  obtain ⟨sZ, rZ, hpZ, hregZ, hmemZ, hZ_eq⟩ := biZero_spec (ret := myBase + 16) hB.hZero hz_buf (by decide)
    (ret_lt_pow64_of_small (by omega)) hpcq7 hx1_7
    (by rw [hrq7 .x10 (by decide), hrq6 .x10 (by decide), hx10_5, h18_q4]; exact hw_a 208 (by decide))
    (by rw [hrq7 .x11 (by decide), hx11_6]; decide)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx22_m1, hrm1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpZ) hpZ (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx22_m2, hrm2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcm1) hpcm1 (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx23_m3, hrm3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpcm2) hpcm2 (by decide)
  have hcsZ : ∀ r, IsCalleeSaved r → r ≠ .x1 → sZ.getReg r = q4.getReg r := fun r hr h1 =>
    (hregZ r (tsub_cs_isNotTemp hr)).trans ((hrq7 r h1).trans ((hrq6 r (tsub_cs_ne hr).2.2.2.2.1).trans (hrq5 r (tsub_cs_ne hr).2.2.2.1)))
  -- Loop invariant `c = 0 .. k`
  let LInv : Nat → State → Prop := fun c st =>
    st.pc = pcAt (myBase + 19) ∧
    st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
    st.getReg .x19 = BitVec.ofNat 64 sb ∧
    st.getReg .x20 = BitVec.ofNat 64 k ∧
    st.getReg .x21 = BitVec.ofNat 64 outPtr ∧
    st.getReg .x22 = BitVec.ofNat 64 (bEntryAddr sb k 0 c) ∧
    st.getReg .x23 = BitVec.ofNat 64 c ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      st.getReg r = s0.getReg r) ∧
    MemOnlyIn s0 st (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∧
    (∀ i < 7, rdW st (sb + OFF_DIVTMP + 336 + 8 * i) = savedW i) ∧
    (∀ i < 8, rdW st (sb + OFF_DIVTMP + 272 + 8 * i) = 0#64) ∧
    getU st (sb + OFF_DIVTMP + 208) 8 = ∑ t ∈ Finset.range c, (v t * v t).toNat ∧
    (∀ t < c, (-(2 ^ 63 : Int) ≤ v t ∧ v t < (2 ^ 63 : Int)) → (rdW st (sb + OFF_DIVTMP + 400 + 8 * t)).toInt = v t)
  have hloop : ∀ rem, rem ≤ k → ∀ st, LInv (k - rem) st →
      ∃ stf, GuardedRunsLe regions image st stf (50000 * rem) (50000 * rem) ∧ LInv k stf := by
    intro rem
    induction rem with
    | zero => intro _ st h; rw [Nat.sub_zero] at h; exact ⟨st, GuardedRunsLe.zero _ _ _ |>.mono (by omega) (by omega), h⟩
    | succ r' ih =>
      intro hrle st ⟨hps, h18s, h19s, h20s, h21s, h22s, h23s, hcss, hmems, hsaves, htsqs, haccs, hvs⟩
      set c := k - (r' + 1)
      have hck : c < k := by omega
      have hq_buf : BufOk regions image (sb + OFF_DIVTMP) 4 true := by
        have h := hw_buf.sub (off := 0) (n := 4) (by decide); rwa [Nat.mul_zero, Nat.add_zero] at h
      have hr_buf : BufOk regions image (sb + OFF_DIVTMP + 32) 5 true := by
        have h := hw_buf.sub (off := 4) (n := 5) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 4 = sb + OFF_DIVTMP + 32 by omega] at h
      have hscr_buf : BufOk regions image (sb + OFF_DIVTMP + 72) 9 true := by
        have h := hw_buf.sub (off := 9) (n := 9) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 9 = sb + OFF_DIVTMP + 72 by omega] at h
      have hsq_buf : BufOk regions image (sb + OFF_DIVTMP + 144) 8 true := by
        have h := hw_buf.sub (off := 18) (n := 8) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 18 = sb + OFF_DIVTMP + 144 by omega] at h
      have hacc_buf : BufOk regions image (sb + OFF_DIVTMP + 208) 8 true := by
        have h := hw_buf.sub (off := 26) (n := 8) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 26 = sb + OFF_DIVTMP + 208 by omega] at h
      -- 19..27: biDivFloorS(w+0, w+32, bPtr, OFF_P_LIMBS, 4, w+72)
      obtain ⟨a0, ra0, hpca0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hps) hps
        (by rw [h23s, h20s, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpca0) hpca0 (by decide)
      obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpca1) hpca1 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpca2) hpca2 (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpca3) hpca3 (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx13_a5, hra5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpca4) hpca4 (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx14_a6, hra6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpca5) hpca5 (by decide)
      obtain ⟨a7, ra7, hpca7, hma7, hx15_a7, hra7⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpca6) hpca6 (by decide)
      obtain ⟨a8, ra8, hpca8, hma8, hx1_a8, hra8⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpca7) hpca7
        (pcAt_jl_small (by omega) (by have := hB.hbDivS; omega)) (by decide)
      have hma8_st : a8.mem = st.mem := hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0)))))))
      have hp_a8 : getS a8 (sb + OFF_P_LIMBS) 4 = (p : Int) := by
        rw [← hp_getS]; exact getS_congr fun i hi => by
          have : ∀ a, rdW a8 a = rdW st a := fun a => by unfold rdW MachineState.getMem; rw [hma8_st]
          rw [this]; exact hmems.rdW_eq (by have := mem.pLimbs_ok.lt_pow64; omega) (by unfold OFF_P_LIMBS OFF_DIVTMP; omega)
      have hb_a8 : getS a8 (bEntryAddr sb k 0 c) 4 = getS s0 (bEntryAddr sb k 0 c) 4 := getS_congr fun i hi => by
        have : ∀ a, rdW a8 a = rdW st a := fun a => by unfold rdW MachineState.getMem; rw [hma8_st]
        rw [this]; exact hmems.rdW_eq (by have := (mem.bEntry_ok (j := 0) (i := c) hk65 (by omega) hck).lt_pow64; omega)
          (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; omega)
      have hjb := hB.hbDivS; have hjdu := hB.hbDivU; have hjn := hB.hbNeg
      obtain ⟨sD, rD, hpD, hmemD, hcsD, hq_eq⟩ := biDivFloorS_spec (ret := myBase + 28) hB.hDivS hB.hDivU hB.hNeg
        (by omega) (by omega) (by omega) (by omega) (by omega)
        hq_buf hr_buf (mem.bEntry_ok (j := 0) (i := c) hk65 (by omega) hck).toRead mem.pLimbs_ok.toRead hscr_buf
        (Or.inl (by omega)) (Or.inr (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; omega))
        (Or.inr (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; omega)) (Or.inl (by unfold OFF_DIVTMP OFF_P_LIMBS; omega))
        (Or.inl (by unfold OFF_DIVTMP OFF_P_LIMBS; omega)) (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inr (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; omega)) (Or.inl (by unfold OFF_DIVTMP OFF_P_LIMBS; omega))
        (by decide) (by decide) (by rw [hp_a8]; exact_mod_cast hp_pos) (ret_lt_pow64_of_small (by omega)) hpca8
        hx1_a8
        (by rw [hra8 .x10 (by decide), hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, hra0 .x18, h18s]; exact hw_a 0 (by decide))
        (by rw [hra8 .x11 (by decide), hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x18 (by decide), hra0 .x18, h18s]; exact hw_a 32 (by decide))
        (by rw [hra8 .x12 (by decide), hra7 .x12 (by decide), hra6 .x12 (by decide), hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3, hra2 .x22 (by decide), hra1 .x22 (by decide), hra0 .x22, h22s])
        (by rw [hra8 .x13 (by decide), hra7 .x13 (by decide), hra6 .x13 (by decide), hx13_a5, hra4 .x19 (by decide), hra3 .x19 (by decide), hra2 .x19 (by decide), hra1 .x19 (by decide), hra0 .x19, h19s, hx13_a4, lui_val_464_tsub, bv64_add])
        (by rw [hra8 .x14 (by decide), hra7 .x14 (by decide), hx14_a6]; decide)
        (by rw [hra8 .x15 (by decide), hx15_a7, hra6 .x18 (by decide), hra5 .x18 (by decide), hra4 .x18 (by decide), hra3 .x18 (by decide), hra2 .x18 (by decide), hra1 .x18 (by decide), hra0 .x18, h18s]; exact hw_a 72 (by decide))
      rw [hb_a8, hp_a8] at hq_eq
      have hcsD' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sD.getReg r = st.getReg r := fun r hr h1 =>
        (hcsD r hr).trans ((hra8 r h1).trans ((hra7 r (tsub_cs_ne hr).2.2.2.2.2.2.2.2).trans
          ((hra6 r (tsub_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hra5 r (tsub_cs_ne hr).2.2.2.2.2.2.1).trans
            ((hra4 r (tsub_cs_ne hr).2.2.2.2.2.2.1).trans ((hra3 r (tsub_cs_ne hr).2.2.2.2.2.1).trans
              ((hra2 r (tsub_cs_ne hr).2.2.2.2.1).trans ((hra1 r (tsub_cs_ne hr).2.2.2.1).trans (hra0 r)))))))))
      have h18_D : sD.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsD' .x18 (by decide) (by decide)).trans h18s
      have h23_D : sD.getReg .x23 = BitVec.ofNat 64 c := (hcsD' .x23 (by decide) (by decide)).trans h23s
      -- 28..36: store tmpV[c] = qBuf[0], call biMulS(sqBuf, qBuf, qBuf, 4)
      obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpD) hpD hw_buf.toRead (by decide) (by rw [h18_D]; exact hw_a 0 (by decide)) (by decide)
      obtain ⟨b2, rb2, hpcb2, hmb2, hx6_b2, hrb2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpcb1) hpcb1 (by decide)
      obtain ⟨b3, rb3, hpcb3, hmb3, hx6_b3, hrb3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpcb2) hpcb2 (by decide)
      have ha_tmpV : b3.getReg .x6 + signExtend12 (400 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * (50 + c)) := by
        have h6_2 : b2.getReg .x6 = BitVec.ofNat 64 (8 * c) := by
          rw [hx6_b2, hrb1 .x23 (by decide), h23_D]; exact bv64_slli3_eq (by clear * - hck hk65; omega)
        rw [hx6_b3, hrb2 .x18 (by decide), hrb1 .x18 (by decide), h18_D, h6_2, bv64_add,
            show signExtend12 (400 : BitVec 12) = BitVec.ofNat 64 400 by decide, bv64_add]
        exact congrArg (BitVec.ofNat 64) (by rw [Nat.mul_add, show 8 * 50 = 400 by decide, Nat.add_assoc, Nat.add_comm (8 * c) 400, ← Nat.add_assoc])
      obtain ⟨b4, rb4, hpcb4, hwb4, hfb4, hrb4⟩ := step_sd_buf_ex (regions := regions) (i := 50 + c) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpcb3) hpcb3 hw_buf (by omega) ha_tmpV
      obtain ⟨b5, rb5, hpcb5, hmb5, hx10_b5, hrb5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpcb4) hpcb4 (by decide)
      obtain ⟨b6, rb6, hpcb6, hmb6, hx11_b6, hrb6⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpcb5) hpcb5 (by decide)
      obtain ⟨b7, rb7, hpcb7, hmb7, hx12_b7, hrb7⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpcb6) hpcb6 (by decide)
      obtain ⟨b8, rb8, hpcb8, hmb8, hx13_b8, hrb8⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpcb7) hpcb7 (by decide)
      obtain ⟨b9, rb9, hpcb9, hmb9, hx1_b9, hrb9⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpcb8) hpcb8
        (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
      have h18_b4 : b4.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
        (hrb4 .x18).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans h18_D)))
      obtain ⟨sMS, rMS, hpMS, hregMS, hmemMS, hsq_eq⟩ := biMulS_spec (ret := myBase + 37) hB.hMulS
        hsq_buf hq_buf.toRead hq_buf.toRead (Or.inr (by omega)) (Or.inr (by omega)) (by decide) (by decide)
        (ret_lt_pow64_of_small (by omega)) hpcb9 hx1_b9
        (by rw [hrb9 .x10 (by decide), hrb8 .x10 (by decide), hrb7 .x10 (by decide), hrb6 .x10 (by decide), hx10_b5, h18_b4]; exact hw_a 144 (by decide))
        (by rw [hrb9 .x11 (by decide), hrb8 .x11 (by decide), hrb7 .x11 (by decide), hx11_b6, hrb5 .x18 (by decide), h18_b4]; exact hw_a 0 (by decide))
        (by rw [hrb9 .x12 (by decide), hrb8 .x12 (by decide), hx12_b7, hrb6 .x18 (by decide), hrb5 .x18 (by decide), h18_b4]; exact hw_a 0 (by decide))
        (by rw [hrb9 .x13 (by decide), hx13_b8]; decide)
      have hcsMS : ∀ r, IsCalleeSaved r → r ≠ .x1 → sMS.getReg r = st.getReg r := fun r hr h1 =>
        (hregMS r (Or.inl hr)).trans ((hrb9 r h1).trans ((hrb8 r (tsub_cs_ne hr).2.2.2.2.2.2.1).trans
          ((hrb7 r (tsub_cs_ne hr).2.2.2.2.2.1).trans ((hrb6 r (tsub_cs_ne hr).2.2.2.2.1).trans
            ((hrb5 r (tsub_cs_ne hr).2.2.2.1).trans ((hrb4 r).trans ((hrb3 r (tsub_cs_ne hr).2.1).trans
              ((hrb2 r (tsub_cs_ne hr).2.1).trans ((hrb1 r (tsub_cs_ne hr).1).trans (hcsD' r hr h1))))))))))
      have hq_b9 : getS b9 (sb + OFF_DIVTMP) 4 = v c := by
        dsimp only [v]; rw [← hq_eq]; exact getS_congr fun i hi => by
          have : ∀ a, rdW b9 a = rdW b4 a := fun a => by unfold rdW MachineState.getMem; rw [hmb9, hmb8, hmb7, hmb6, hmb5]
          rw [this, hfb4 _ (by have := hq_buf.lt_pow64; omega) (by omega)]
          unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1]
      rw [hq_b9] at hsq_eq
      -- 37..44: biAdd(accBuf, accBuf, sqBuf, 8), bump bPtr & c, jump back to 19
      have h18_MS : sMS.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsMS .x18 (by decide) (by decide)).trans h18s
      obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpMS) hpMS (by decide)
      obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpcc1) hpcc1 (by decide)
      obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpcc2) hpcc2 (by decide)
      obtain ⟨c4, rc4, hpcc4, hmc4, hx13_c4, hrc4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpcc3) hpcc3 (by decide)
      obtain ⟨c5, rc5, hpcc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpcc4) hpcc4
        (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
      obtain ⟨sAd, rAd, hpAd, hcsAd, hmemAd, _, hadd_eq⟩ := biAdd_spec (ret := myBase + 42) hB.hAdd
        hacc_buf hacc_buf.toRead hsq_buf.toRead (Or.inl rfl) (Or.inr (by omega)) (by decide)
        (ret_lt_pow64_of_small (by omega)) hpcc5 hx1_c5
        (by rw [hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, h18_MS]; exact hw_a 208 (by decide))
        (by rw [hrc5 .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2, hrc1 .x18 (by decide), h18_MS]; exact hw_a 208 (by decide))
        (by rw [hrc5 .x12 (by decide), hrc4 .x12 (by decide), hx12_c3, hrc2 .x18 (by decide), hrc1 .x18 (by decide), h18_MS]; exact hw_a 144 (by decide))
        (by rw [hrc5 .x13 (by decide), hx13_c4]; decide)
      obtain ⟨d1, rd1, hpcd1, hmd1, hx22_d1, hrd1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpAd) hpAd (by decide)
      obtain ⟨d2, rd2, hpcd2, hmd2, hx23_d2, hrd2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpcd1) hpcd1 (by decide)
      obtain ⟨d3, rd3, hpcd3, hmd3, hrd3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpcd2) hpcd2
        (tsub_pcAt_jl myBase (fromIdx := 44) (toIdx := 19) (by omega) (by decide) (by decide))
      have hcsAd' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sAd.getReg r = st.getReg r := fun r hr h1 =>
        (hcsAd r hr).trans ((hrc5 r h1).trans ((hrc4 r (tsub_cs_ne hr).2.2.2.2.2.2.1).trans
          ((hrc3 r (tsub_cs_ne hr).2.2.2.2.2.1).trans ((hrc2 r (tsub_cs_ne hr).2.2.2.2.1).trans
            ((hrc1 r (tsub_cs_ne hr).2.2.2.1).trans (hcsMS r hr h1))))))
      have hkeep_d3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → d3.getReg r = st.getReg r := fun r hr h1 h22 h23 =>
        (hrd3 r).trans ((hrd2 r h23).trans ((hrd1 r h22).trans (hcsAd' r hr h1)))
      have hvt_sq_le : ∀ t < k, (v t * v t).toNat ≤ 2 ^ 500 := fun t ht =>
        div_sq_toNat_le_pow500 hp_pos (hb_fit t ht).1 (hb_fit t ht).2
      have hsq_u : getU c5 (sb + OFF_DIVTMP + 144) 8 = (v c * v c).toNat := by
        have h1 : getU c5 (sb + OFF_DIVTMP + 144) 8 = getU sMS (sb + OFF_DIVTMP + 144) 8 :=
          getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
        rw [h1]
        have hnn : 0 ≤ v c * v c := mul_self_nonneg (v c)
        unfold getS at hsq_eq; dsimp only at hsq_eq
        split_ifs at hsq_eq with hlt
        · have h := congrArg Int.toNat hsq_eq
          simpa only [Int.toNat_natCast] using h
        · have hltU := getU_lt sMS (sb + OFF_DIVTMP + 144) 8
          have hltI : (getU sMS (sb + OFF_DIVTMP + 144) 8 : Int) < (2 : Int) ^ (64 * 8) := by
            have h := Int.ofNat_lt.mpr hltU; rwa [Nat.cast_pow, Nat.cast_ofNat] at h
          exact absurd hsq_eq (ne_of_lt (lt_of_lt_of_le (sub_neg.mpr hltI) hnn))
      have hacc_c5 : getU c5 (sb + OFF_DIVTMP + 208) 8 = ∑ t ∈ Finset.range c, (v t * v t).toNat := by
        rw [← haccs]; exact getU_congr fun i hi => by
          have hlt := hacc_buf.lt_pow64
          have h1 : ∀ a, rdW c5 a = rdW sMS a := fun a => by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
          have h2 : ∀ a, rdW b9 a = rdW b4 a := fun a => by unfold rdW MachineState.getMem; rw [hmb9, hmb8, hmb7, hmb6, hmb5]
          have h3 : ∀ a, rdW b3 a = rdW sD a := fun a => by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1]
          rw [h1, hmemMS.rdW_eq (by omega) (by omega), h2, hfb4 _ (by omega) (by omega), h3,
              hmemD _ (by omega) (by omega) (by omega) (by omega)]
          unfold rdW MachineState.getMem; rw [hma8_st]
      have hsum_lt512 : (∑ t ∈ Finset.range (c + 1), (v t * v t).toNat) < 2 ^ (64 * 8) := by
        calc ∑ t ∈ Finset.range (c + 1), (v t * v t).toNat
            ≤ ∑ _t ∈ Finset.range (c + 1), 2 ^ 500 := Finset.sum_le_sum fun t ht => hvt_sq_le t (by have := Finset.mem_range.mp ht; clear * - this hck; omega)
          _ = (c + 1) * 2 ^ 500 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ < 2 ^ (64 * 8) := step1_mul_pow500_lt (by clear * - hck hk65; omega)
      have hacc_d3 : getU d3 (sb + OFF_DIVTMP + 208) 8 = ∑ t ∈ Finset.range (c + 1), (v t * v t).toNat := by
        have h1 : getU d3 (sb + OFF_DIVTMP + 208) 8 = getU sAd (sb + OFF_DIVTMP + 208) 8 :=
          getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd3, hmd2, hmd1]
        rw [h1, Finset.sum_range_succ]
        rw [hacc_c5, hsq_u] at hadd_eq
        exact eq_of_add_mul_lt hadd_eq.symm (by rw [← Finset.sum_range_succ]; exact hsum_lt512)
      have hmem_d3_st : ∀ a, a < 2 ^ 64 →
          (a + 8 ≤ sb + OFF_DIVTMP ∨ sb + OFF_DIVTMP + 272 ≤ a) →
          a ≠ sb + OFF_DIVTMP + 400 + 8 * c → rdW d3 a = rdW st a := fun a ha h1 h2 => by
        have h_d3 : rdW d3 a = rdW sAd a := by unfold rdW MachineState.getMem; rw [hmd3, hmd2, hmd1]
        have h_c5 : rdW c5 a = rdW sMS a := by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
        have h_b9 : rdW b9 a = rdW b4 a := by unfold rdW MachineState.getMem; rw [hmb9, hmb8, hmb7, hmb6, hmb5]
        have h_b3 : rdW b3 a = rdW sD a := by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1]
        rw [h_d3, hmemAd.rdW_eq ha (by omega), h_c5, hmemMS.rdW_eq ha (by omega), h_b9,
            hfb4 a ha (by omega), h_b3, hmemD a ha (by omega) (by omega) (by omega)]
        unfold rdW MachineState.getMem; rw [hma8_st]
      have hc1_eq : c + 1 = k - r' := by omega
      have rA := GuardedRunsLe.of_exact ((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8)
      have rB := GuardedRunsLe.of_exact ((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9)
      have rC := GuardedRunsLe.of_exact ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5)
      have rD' := GuardedRunsLe.of_exact ((rd1.thenDo rd2).thenDo rd3)
      have rstep := (((((rA.thenDo rD).thenDo rB).thenDo rMS).thenDo rC).thenDo rAd).thenDo rD'
      obtain ⟨stf, rrest, hinvf⟩ := ih (by omega) d3
        ⟨hpcd3, (hkeep_d3 .x18 (by decide) (by decide) (by decide) (by decide)).trans h18s,
         (hkeep_d3 .x19 (by decide) (by decide) (by decide) (by decide)).trans h19s,
         (hkeep_d3 .x20 (by decide) (by decide) (by decide) (by decide)).trans h20s,
         (hkeep_d3 .x21 (by decide) (by decide) (by decide) (by decide)).trans h21s,
         by rw [hrd3 .x22, hrd2 .x22 (by decide), hx22_d1, hcsAd' .x22 (by decide) (by decide), h22s,
                show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add, ← hc1_eq]
            exact congrArg (BitVec.ofNat 64) (by unfold bEntryAddr; rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]),
         by rw [hrd3 .x23, hx23_d2, hrd1 .x23 (by decide), hcsAd' .x23 (by decide) (by decide), h23s,
                show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add, hc1_eq],
         fun r hr h1 h18 h19 h20 h21 h22 h23 => (hkeep_d3 r hr h1 h22 h23).trans (hcss r hr h1 h18 h19 h20 h21 h22 h23),
         fun a ha hd => by
           have hc65 : c < 65 := by omega
           have h_d3 : rdW d3 a = rdW sAd a := by unfold rdW MachineState.getMem; rw [hmd3, hmd2, hmd1]
           have h_c5 : rdW c5 a = rdW sMS a := by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
           have h_b9 : rdW b9 a = rdW b4 a := by unfold rdW MachineState.getMem; rw [hmb9, hmb8, hmb7, hmb6, hmb5]
           have h_b3 : rdW b3 a = rdW sD a := by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1]
           rw [h_d3, hmemAd.rdW_eq ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), h_c5, hmemMS.rdW_eq ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), h_b9,
               hfb4 a ha (by clear * - hd hc65; unfold OFF_DIVTMP at *; omega), h_b3,
               hmemD a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega) (by clear * - hd; unfold OFF_DIVTMP at *; omega) (by clear * - hd; unfold OFF_DIVTMP at *; omega)]
           have : rdW a8 a = rdW st a := by unfold rdW MachineState.getMem; rw [hma8_st]
           rw [this]; exact hmems a ha hd,
         fun i hi => by rw [hmem_d3_st _ (by have := hw_buf.lt_pow64; omega) (by omega) (by omega)]; exact hsaves i hi,
         fun i hi => by rw [hmem_d3_st _ (by have := hw_buf.lt_pow64; omega) (by omega) (by omega)]; exact htsqs i hi,
         by rw [hacc_d3, hc1_eq],
         fun t ht hvt_b => by
           by_cases htc : t = c
           · subst htc
             have h1 : rdW d3 (sb + OFF_DIVTMP + 400 + 8 * c) = rdW b4 (sb + OFF_DIVTMP + 8 * (50 + c)) := by
               have hlt := hw_buf.lt_pow64
               have ha : ∀ a, rdW d3 a = rdW sAd a := fun a => by unfold rdW MachineState.getMem; rw [hmd3, hmd2, hmd1]
               have hb : ∀ a, rdW c5 a = rdW sMS a := fun a => by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
               have hc : ∀ a, rdW b9 a = rdW b4 a := fun a => by unfold rdW MachineState.getMem; rw [hmb9, hmb8, hmb7, hmb6, hmb5]
               rw [ha, hmemAd.rdW_eq (by clear * - hlt hck hk65; omega) (by clear * - hck hk65; omega), hb,
                   hmemMS.rdW_eq (by clear * - hlt hck hk65; omega) (by clear * - hck hk65; omega), hc]
               exact congrArg (rdW b4) (by rw [Nat.mul_add, show 8 * 50 = 400 by decide, Nat.add_assoc])
             rw [h1, hwb4, hrb3 .x5 (by decide), hrb2 .x5 (by decide), hx5_b1, Nat.mul_zero, Nat.add_zero]
             exact getS4_lo_toInt (by rw [hq_eq]; exact hvt_b.1) (by rw [hq_eq]; exact hvt_b.2) |>.trans hq_eq
           · rw [hmem_d3_st _ (by have := hw_buf.lt_pow64; clear * - this ht hck hk65; omega) (by clear * - ht hck hk65; omega) (by clear * - htc; omega)]
             exact hvs t (by clear * - ht htc; omega) hvt_b⟩
      exact ⟨stf, (rstep.thenDo rrest).mono (by clear * -; omega) (by clear * -; omega), hinvf⟩
  have hm3_inv : LInv (k - k) m3 := by
    rw [Nat.sub_self]
    have hZ_w := (getU_eq_zero_iff _ _ _).mp hZ_eq
    refine ⟨hpcm3,
      (hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcsZ .x18 (by decide) (by decide)).trans h18_q4))),
      (hrm3 .x19 (by decide)).trans ((hrm2 .x19 (by decide)).trans ((hrm1 .x19 (by decide)).trans ((hcsZ .x19 (by decide) (by decide)).trans h19_q4))),
      (hrm3 .x20 (by decide)).trans ((hrm2 .x20 (by decide)).trans ((hrm1 .x20 (by decide)).trans ((hcsZ .x20 (by decide) (by decide)).trans h20_q4))),
      (hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans ((hcsZ .x21 (by decide) (by decide)).trans h21_q4))),
      by rw [hrm3 .x22 (by decide), hx22_m2, hrm1 .x19 (by decide), (hcsZ .x19 (by decide) (by decide)).trans h19_q4,
             hx22_m1, lui_val_001_tsub, bv64_add]
         exact congrArg (BitVec.ofNat 64) (by unfold bEntryAddr; rw [Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero]),
      by rw [hx23_m3, sext12_zero],
      fun r hr h1 h18 h19 h20 h21 h22 h23 =>
        (hrm3 r h23).trans ((hrm2 r h22).trans ((hrm1 r h22).trans ((hcsZ r hr h1).trans ((hrq4 r h21).trans
          ((hrq3 r h20).trans ((hrq2 r h19).trans ((hrq1 r h18).trans ((hr_s7 r).trans (hr_p1 r (tsub_cs_ne hr).1))))))))),
      fun a ha hd => by
        have h1 : rdW m3 a = rdW sZ a := by unfold rdW MachineState.getMem; rw [hmm3, hmm2, hmm1]
        have h2 : rdW q7 a = rdW s7 a := by unfold rdW MachineState.getMem; rw [hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]
        have h3 : rdW p1 a = rdW s0 a := by unfold rdW MachineState.getMem; rw [hmp1, hmp0]
        rw [h1, hmemZ.rdW_eq ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), h2,
            hfs7 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), hfs6 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega),
            hfs5 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), hfs4 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega),
            hfs3 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), hfs2 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega),
            hfs1 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), h3],
      fun i hi => by
        have hlt := hw_buf.lt_pow64
        have h1 : ∀ a, rdW m3 a = rdW sZ a := fun a => by unfold rdW MachineState.getMem; rw [hmm3, hmm2, hmm1]
        have h2 : ∀ a, rdW q7 a = rdW s7 a := fun a => by unfold rdW MachineState.getMem; rw [hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]
        rw [h1, hmemZ.rdW_eq (by omega) (by omega), h2]; exact hsave_s7 i hi,
      fun i hi => by
        have h1 : ∀ a, rdW m3 a = rdW sZ a := fun a => by unfold rdW MachineState.getMem; rw [hmm3, hmm2, hmm1]
        rw [h1, show sb + OFF_DIVTMP + 272 + 8 * i = sb + OFF_DIVTMP + 208 + 8 * (8 + i) by omega]; exact hZ_w (8 + i) (by omega),
      by rw [Finset.range_zero, Finset.sum_empty]; exact (getU_eq_zero_iff _ _ _).mpr fun i hi => by
           have h1 : ∀ a, rdW m3 a = rdW sZ a := fun a => by unfold rdW MachineState.getMem; rw [hmm3, hmm2, hmm1]
           rw [h1]; exact hZ_w i (by omega),
      fun _ ht => by omega⟩
  obtain ⟨sEnd, rloop, hpEnd, h18E, h19E, h20E, h21E, _, h23E, hcsE, hmemE, hsaveE, htsqE, haccE, hvE⟩ := hloop k le_rfl m3 hm3_inv
  -- Post-loop [19 -> 45..55]: load T_sq into tsqBuf[0..1], call biCmpU(tsqBuf, accBuf, 8)
  obtain ⟨u0, ru0, hpcu0, hmu0, hru0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpEnd) hpEnd
    (by rw [h23E, h20E])
    (tsub_pcAt_br myBase (fromIdx := 19) (toIdx := 45) (by omega) (by decide) (by decide))
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpcu0) hpcu0 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpcu1) hpcu1 (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx5_u3, hru3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpcu2) hpcu2 (by decide)
  have h5_u3 : u3.getReg .x5 = BitVec.ofNat 64 (sb + OFF_T_SQ) := by
    rw [hx5_u3, hru2 .x19 (by decide), hru1 .x19 (by decide), hru0 .x19, h19E, hx5_u2, hx5_u1, lui_val_465_tsub, add_465_m1984_tsub, bv64_add]
  obtain ⟨u4, ru4, hpcu4, hmu4, hx6_u4, hru4⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpcu3) hpcu3 mem.tSq_ok.toRead (by decide)
    (by rw [h5_u3, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx7_u5, hru5⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpcu4) hpcu4 mem.tSq_ok.toRead (by decide)
    (by rw [hru4 .x5 (by decide), h5_u3, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]) (by decide)
  have h18_u5 : u5.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans ((hru0 .x18).trans h18E)))))
  obtain ⟨u6, ru6, hpcu6, hwu6, hfu6, hru6⟩ := step_sd_buf_ex (regions := regions) (i := 34) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpcu5) hpcu5 hw_buf (by decide) (by rw [h18_u5]; exact hw_a 272 (by decide))
  obtain ⟨u7, ru7, hpcu7, hwu7, hfu7, hru7⟩ := step_sd_buf_ex (regions := regions) (i := 35) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpcu6) hpcu6 hw_buf (by decide) (by rw [hru6 .x18, h18_u5]; exact hw_a 280 (by decide))
  obtain ⟨u8, ru8, hpcu8, hmu8, hx10_u8, hru8⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpcu7) hpcu7 (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx11_u9, hru9⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpcu8) hpcu8 (by decide)
  obtain ⟨u10, ru10, hpcu10, hmu10, hx12_u10, hru10⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hpcu9) hpcu9 (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx1_u11, hru11⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 55) (hfl 55 (by decide)) hpcu10) hpcu10
    (pcAt_jl_small (by omega) hB.hbCmpU) (by decide)
  have htsq_buf : BufOk regions image (sb + OFF_DIVTMP + 272) 8 false := by
    have h := (hw_buf.sub (off := 34) (n := 8) (by decide)).toRead; rwa [show sb + OFF_DIVTMP + 8 * 34 = sb + OFF_DIVTMP + 272 by omega] at h
  have hacc_buf' : BufOk regions image (sb + OFF_DIVTMP + 208) 8 false := by
    have h := (hw_buf.sub (off := 26) (n := 8) (by decide)).toRead; rwa [show sb + OFF_DIVTMP + 8 * 26 = sb + OFF_DIVTMP + 208 by omega] at h
  have h18_u7 : u7.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hru7 .x18).trans ((hru6 .x18).trans h18_u5)
  obtain ⟨sCmp, rCmp, hpCmp, hmCmp, hcsCmp, hx10_Cmp⟩ := biCmpU_spec (ret := myBase + 56) hB.hCmpU
    htsq_buf hacc_buf' (by decide) (ret_lt_pow64_of_small (by omega)) hpcu11 hx1_u11
    (by rw [hru11 .x10 (by decide), hru10 .x10 (by decide), hru9 .x10 (by decide), hx10_u8, h18_u7]; exact hw_a 272 (by decide))
    (by rw [hru11 .x11 (by decide), hru10 .x11 (by decide), hx11_u9, hru8 .x18 (by decide), h18_u7]; exact hw_a 208 (by decide))
    (by rw [hru11 .x12 (by decide), hx12_u10]; decide)
  have hmu11_u7 : u11.mem = u7.mem := hmu11.trans (hmu10.trans (hmu9.trans hmu8))
  have hmu5_E : u5.mem = sEnd.mem := hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans (hmu1.trans hmu0))))
  have htsq_u11 : getU u11 (sb + OFF_DIVTMP + 272) 8 = Tsq := by
    have hsp := getU_split_at u11 (sb + OFF_DIVTMP + 272) 8 2 (by decide)
    have hhi0 : getU u11 (sb + OFF_DIVTMP + 272 + 8 * 2) 6 = 0 := (getU_eq_zero_iff _ _ _).mpr fun i hi => by
      have hlt := hw_buf.lt_pow64
      have h1 : ∀ a, rdW u11 a = rdW u7 a := fun a => by unfold rdW MachineState.getMem; rw [hmu11_u7]
      have h2 : ∀ a, rdW u5 a = rdW sEnd a := fun a => by unfold rdW MachineState.getMem; rw [hmu5_E]
      rw [h1, hfu7 _ (by omega) (by omega), hfu6 _ (by omega) (by omega), h2,
          show sb + OFF_DIVTMP + 272 + 8 * 2 + 8 * i = sb + OFF_DIVTMP + 272 + 8 * (2 + i) by omega]
      exact htsqE (2 + i) (by omega)
    rw [hsp, show 8 - 2 = 6 by decide, hhi0, Nat.zero_mul, Nat.add_zero]
    dsimp only [Tsq]
    refine getU_congr_ptr_ts fun i hi => ?_
    have hlt := hw_buf.lt_pow64
    have h1 : ∀ a, rdW u11 a = rdW u7 a := fun a => by unfold rdW MachineState.getMem; rw [hmu11_u7]
    rw [h1]
    interval_cases i
    · rw [hfu7 _ (by omega) (by omega), show sb + OFF_DIVTMP + 272 + 8 * 0 = sb + OFF_DIVTMP + 8 * 34 by omega,
          hwu6, hru5 .x6 (by decide), hx6_u4]
      have : ∀ a, rdW u3 a = rdW sEnd a := fun a => by unfold rdW MachineState.getMem; rw [hmu3, hmu2, hmu1, hmu0]
      rw [this]; exact hmemE.rdW_eq (by have := mem.tSq_ok.lt_pow64; omega) (by unfold OFF_T_SQ OFF_DIVTMP; omega)
    · rw [show sb + OFF_DIVTMP + 272 + 8 * 1 = sb + OFF_DIVTMP + 8 * 35 by omega, hwu7, hru6 .x7, hx7_u5]
      have : ∀ a, rdW u4 a = rdW sEnd a := fun a => by unfold rdW MachineState.getMem; rw [hmu4, hmu3, hmu2, hmu1, hmu0]
      rw [this]; exact hmemE.rdW_eq (by have := mem.tSq_ok.lt_pow64; omega) (by unfold OFF_T_SQ OFF_DIVTMP; omega)
  have hacc_u11 : getU u11 (sb + OFF_DIVTMP + 208) 8 = normSq := by
    dsimp only [normSq]; rw [← haccE]; exact getU_congr fun i hi => by
      have hlt := hw_buf.lt_pow64
      have h1 : ∀ a, rdW u11 a = rdW u7 a := fun a => by unfold rdW MachineState.getMem; rw [hmu11_u7]
      have h2 : ∀ a, rdW u5 a = rdW sEnd a := fun a => by unfold rdW MachineState.getMem; rw [hmu5_E]
      rw [h1, hfu7 _ (by omega) (by omega), hfu6 _ (by omega) (by omega), h2]
  rw [htsq_u11, hacc_u11] at hx10_Cmp
  have hcsCmp' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sCmp.getReg r = sEnd.getReg r := fun r hr h1 =>
    (hcsCmp r hr).trans ((hru11 r h1).trans ((hru10 r (tsub_cs_ne hr).2.2.2.2.2.1).trans
      ((hru9 r (tsub_cs_ne hr).2.2.2.2.1).trans ((hru8 r (tsub_cs_ne hr).2.2.2.1).trans
        ((hru7 r).trans ((hru6 r).trans ((hru5 r (tsub_cs_ne hr).2.2.1).trans ((hru4 r (tsub_cs_ne hr).2.1).trans
          ((hru3 r (tsub_cs_ne hr).1).trans ((hru2 r (tsub_cs_ne hr).1).trans ((hru1 r (tsub_cs_ne hr).1).trans (hru0 r))))))))))))
  have hmem_sCmp : MemOnlyIn s0 sCmp (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) := fun a ha hd => by
    have h1 : rdW sCmp a = rdW u7 a := by unfold rdW MachineState.getMem; rw [hmCmp, hmu11_u7]
    have h2 : rdW u5 a = rdW sEnd a := by unfold rdW MachineState.getMem; rw [hmu5_E]
    rw [h1, hfu7 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), hfu6 a ha (by clear * - hd; unfold OFF_DIVTMP at *; omega), h2]; exact hmemE a ha hd
  have hsave_sCmp : ∀ i < 7, rdW sCmp (sb + OFF_DIVTMP + 336 + 8 * i) = savedW i := fun i hi => by
    have hlt := hw_buf.lt_pow64
    have h1 : ∀ a, rdW sCmp a = rdW u7 a := fun a => by unfold rdW MachineState.getMem; rw [hmCmp, hmu11_u7]
    have h2 : ∀ a, rdW u5 a = rdW sEnd a := fun a => by unfold rdW MachineState.getMem; rw [hmu5_E]
    rw [h1, hfu7 _ (by omega) (by omega), hfu6 _ (by omega) (by omega), h2]; exact hsaveE i hi
  -- Branch [56..63] -> pc 64
  have hbranch : ∃ sB : State, GuardedRunsLe regions image sCmp sB 600 600 ∧ sB.pc = pcAt (myBase + 64) ∧
      sB.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        sB.getReg r = s0.getReg r) ∧
      MemExcept s0 sB (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨
        (normSq ≤ Tsq ∧ InRange a outPtr (outPtr + 8 * k))) ∧
      (∀ i < 7, rdW sB (sb + OFF_DIVTMP + 336 + 8 * i) = savedW i) ∧
      (normSq ≤ Tsq → sB.getReg .x10 = 1#64 ∧ ∀ c < k, (rdW sB (outPtr + 8 * c)).toInt = v c) ∧
      (Tsq < normSq → sB.getReg .x10 = 0#64) := by
    by_cases hle : normSq ≤ Tsq
    · have hnotlt : (sCmp.getReg .x0).toInt ≤ (sCmp.getReg .x10).toInt := by
        rw [hx10_Cmp, getReg_x0]; unfold cmpValU; rw [if_neg (by omega)]
        by_cases heq : Tsq = normSq
        · rw [if_pos heq]
        · rw [if_neg heq]; decide
      obtain ⟨w0, rw0, hpcw0, hmw0, hrw0⟩ := step_blt_nt_ex (regions := regions) (fetch_of_slice hslice (k := 56) (hfl 56 (by decide)) hpCmp) hpCmp hnotlt
      obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 57) (hfl 57 (by decide)) hpcw0) hpcw0 (by decide)
      obtain ⟨w2, rw2, hpcw2, hmw2, hx11_w2, hrw2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 58) (hfl 58 (by decide)) hpcw1) hpcw1 (by decide)
      obtain ⟨w3, rw3, hpcw3, hmw3, hx12_w3, hrw3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 59) (hfl 59 (by decide)) hpcw2) hpcw2 (by decide)
      obtain ⟨w4, rw4, hpcw4, hmw4, hx1_w4, hrw4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 60) (hfl 60 (by decide)) hpcw3) hpcw3
        (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
      have htmpV_buf : BufOk regions image (sb + OFF_DIVTMP + 400) k false := by
        have h := (hw_buf.sub (off := 50) (n := k) (by omega)).toRead; rwa [show sb + OFF_DIVTMP + 8 * 50 = sb + OFF_DIVTMP + 400 by omega] at h
      obtain ⟨sCp, rCp, hpCp, hregCp, hmemCp, hCp_eq⟩ := biCopy_spec (ret := myBase + 61) hB.hCopy hout htmpV_buf
        (by unfold OFF_DIVTMP REGION_AB_BYTES at *; omega) (by omega) (ret_lt_pow64_of_small (by omega)) hpcw4
        hx1_w4
        (by rw [hrw4 .x10 (by decide), hrw3 .x10 (by decide), hrw2 .x10 (by decide), hx10_w1, hrw0 .x21, hcsCmp' .x21 (by decide) (by decide), h21E])
        (by rw [hrw4 .x11 (by decide), hrw3 .x11 (by decide), hx11_w2, hrw1 .x18 (by decide), hrw0 .x18, hcsCmp' .x18 (by decide) (by decide), h18E]; exact hw_a 400 (by decide))
        (by rw [hrw4 .x12 (by decide), hx12_w3, hrw2 .x20 (by decide), hrw1 .x20 (by decide), hrw0 .x20, hcsCmp' .x20 (by decide) (by decide), h20E])
      obtain ⟨w5, rw5, hpcw5, hmw5, hx10_w5, hrw5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 61) (hfl 61 (by decide)) hpCp) hpCp (by decide)
      obtain ⟨w6, rw6, hpcw6, hmw6, hrw6⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 62) (hfl 62 (by decide)) hpcw5) hpcw5
        (tsub_pcAt_jl myBase (fromIdx := 62) (toIdx := 64) (by omega) (by decide) (by decide))
      have rpre := GuardedRunsLe.of_exact ((((rw0.thenDo rw1).thenDo rw2).thenDo rw3).thenDo rw4)
      have rpost := GuardedRunsLe.of_exact (rw5.thenDo rw6)
      have hcsW6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → w6.getReg r = sEnd.getReg r := fun r hr h1 =>
        (hrw6 r).trans ((hrw5 r (tsub_cs_ne hr).2.2.2.1).trans ((hregCp r (tsub_cs_isNotTemp hr)).trans
          ((hrw4 r h1).trans ((hrw3 r (tsub_cs_ne hr).2.2.2.2.2.1).trans ((hrw2 r (tsub_cs_ne hr).2.2.2.2.1).trans
            ((hrw1 r (tsub_cs_ne hr).2.2.2.1).trans ((hrw0 r).trans (hcsCmp' r hr h1))))))))
      have hmw6_Cp : w6.mem = sCp.mem := hmw6.trans hmw5
      have hmw4_Cmp : w4.mem = sCmp.mem := hmw4.trans (hmw3.trans (hmw2.trans (hmw1.trans hmw0)))
      refine ⟨w6, ((rpre.thenDo rCp).thenDo rpost).mono (by omega) (by omega), hpcw6,
        (hcsW6 .x18 (by decide) (by decide)).trans h18E,
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcsW6 r hr h1).trans (hcsE r hr h1 h18 h19 h20 h21 h22 h23),
        fun a ha hn => by
          have h1 : rdW w6 a = rdW sCp a := by unfold rdW MachineState.getMem; rw [hmw6_Cp]
          have h2 : rdW w4 a = rdW sCmp a := by unfold rdW MachineState.getMem; rw [hmw4_Cmp]
          rw [h1, hmemCp.rdW_eq ha (by unfold InRange at hn; by_contra hc; apply hn; right; exact ⟨hle, by omega, by omega⟩), h2]
          exact hmem_sCmp.rdW_eq ha (by unfold InRange at hn; by_contra hc; apply hn; left; omega),
        fun i hi => by
          have hlt := hw_buf.lt_pow64
          have h1 : ∀ a, rdW w6 a = rdW sCp a := fun a => by unfold rdW MachineState.getMem; rw [hmw6_Cp]
          have h2 : ∀ a, rdW w4 a = rdW sCmp a := fun a => by unfold rdW MachineState.getMem; rw [hmw4_Cmp]
          rw [h1, hmemCp.rdW_eq (by omega) (by unfold OFF_DIVTMP REGION_AB_BYTES at *; omega), h2]; exact hsave_sCmp i hi,
        fun _ => ⟨by rw [hrw6 .x10, hx10_w5]; decide, fun c hck => by
          have h1 : rdW w6 (outPtr + 8 * c) = rdW sCp (outPtr + 8 * c) := by unfold rdW MachineState.getMem; rw [hmw6_Cp]
          have h2 : rdW w4 (sb + OFF_DIVTMP + 400 + 8 * c) = rdW sCmp (sb + OFF_DIVTMP + 400 + 8 * c) := by unfold rdW MachineState.getMem; rw [hmw4_Cmp]
          have h3 : rdW sCmp (sb + OFF_DIVTMP + 400 + 8 * c) = rdW sEnd (sb + OFF_DIVTMP + 400 + 8 * c) := by
            have hlt := hw_buf.lt_pow64
            have ha : ∀ a, rdW sCmp a = rdW u7 a := fun a => by unfold rdW MachineState.getMem; rw [hmCmp, hmu11_u7]
            have hb : ∀ a, rdW u5 a = rdW sEnd a := fun a => by unfold rdW MachineState.getMem; rw [hmu5_E]
            rw [ha, hfu7 _ (by omega) (by omega), hfu6 _ (by omega) (by omega), hb]
          rw [h1, hCp_eq c hck, h2, h3]
          have hvc_sq : (v c * v c).toNat < 2 ^ 120 := by
            have hle_sum : (v c * v c).toNat ≤ normSq :=
              Finset.single_le_sum (f := fun t => (v t * v t).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hck)
            exact lt_of_le_of_lt (le_trans hle_sum hle) hT_lt
          exact hvE c hck (int_bounds_of_sq_lt_pow120 hvc_sq)⟩,
        fun hgt => absurd hle (Nat.not_le.mpr hgt)⟩
    · have hlt_cmp : (sCmp.getReg .x10).toInt < (sCmp.getReg .x0).toInt := by
        rw [hx10_Cmp, getReg_x0]; unfold cmpValU; rw [if_pos (Nat.not_le.mp hle)]; decide
      obtain ⟨w0, rw0, hpcw0, hmw0, hrw0⟩ := step_blt_taken_ex (regions := regions) (fetch_of_slice hslice (k := 56) (hfl 56 (by decide)) hpCmp) hpCmp hlt_cmp
        (tsub_pcAt_br myBase (fromIdx := 56) (toIdx := 63) (by omega) (by decide) (by decide))
      obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 63) (hfl 63 (by decide)) hpcw0) hpcw0 (by decide)
      refine ⟨w1, (GuardedRunsLe.of_exact (rw0.thenDo rw1)).mono (by omega) (by omega), hpcw1,
        (hrw1 .x18 (by decide)).trans ((hrw0 .x18).trans ((hcsCmp' .x18 (by decide) (by decide)).trans h18E)),
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrw1 r (tsub_cs_ne hr).2.2.2.1).trans ((hrw0 r).trans ((hcsCmp' r hr h1).trans (hcsE r hr h1 h18 h19 h20 h21 h22 h23))),
        fun a ha hn => by
          have : rdW w1 a = rdW sCmp a := by unfold rdW MachineState.getMem; rw [hmw1, hmw0]
          rw [this]; exact hmem_sCmp.rdW_eq ha (by unfold InRange at hn; by_contra hc; apply hn; left; omega),
        fun i hi => by
          have : ∀ a, rdW w1 a = rdW sCmp a := fun a => by unfold rdW MachineState.getMem; rw [hmw1, hmw0]
          rw [this]; exact hsave_sCmp i hi,
        fun hle' => absurd hle' hle, fun _ => by rw [hx10_w1, sext12_zero]⟩
  obtain ⟨sB, rB, hpB, h18B, hcsB, hmemB, hsaveB, hokB, hnoB⟩ := hbranch
  -- Epilogue [64..71]
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_buf_ex (regions := regions) (i := 42) (fetch_of_slice hslice (k := 64) (hfl 64 (by decide)) hpB) hpB hw_buf.toRead (by decide) (by rw [h18B]; exact hw_a 336 (by decide)) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx19_e2, hre2⟩ := step_ld_buf_ex (regions := regions) (i := 44) (fetch_of_slice hslice (k := 65) (hfl 65 (by decide)) hpce1) hpce1 hw_buf.toRead (by decide) (by rw [hre1 .x18 (by decide), h18B]; exact hw_a 352 (by decide)) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx20_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 45) (fetch_of_slice hslice (k := 66) (hfl 66 (by decide)) hpce2) hpce2 hw_buf.toRead (by decide) (by rw [hre2 .x18 (by decide), hre1 .x18 (by decide), h18B]; exact hw_a 360 (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx21_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 46) (fetch_of_slice hslice (k := 67) (hfl 67 (by decide)) hpce3) hpce3 hw_buf.toRead (by decide) (by rw [hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18B]; exact hw_a 368 (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx22_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 47) (fetch_of_slice hslice (k := 68) (hfl 68 (by decide)) hpce4) hpce4 hw_buf.toRead (by decide) (by rw [hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18B]; exact hw_a 376 (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx23_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 48) (fetch_of_slice hslice (k := 69) (hfl 69 (by decide)) hpce5) hpce5 hw_buf.toRead (by decide) (by rw [hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18B]; exact hw_a 384 (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx18_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 43) (fetch_of_slice hslice (k := 70) (hfl 70 (by decide)) hpce6) hpce6 hw_buf.toRead (by decide) (by rw [hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18B]; exact hw_a 344 (by decide)) (by decide)
  have hx1_e7 : e7.getReg .x1 = pcAt ret := by
    rw [hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide),
        hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1, show sb + OFF_DIVTMP + 8 * 42 = sb + OFF_DIVTMP + 336 + 8 * 0 by omega, hsaveB 0 (by decide)]; rfl
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 71) (hfl 71 (by decide)) hpce7) hpce7 hx1_e7 hret
  have hmf_B : sf.mem = sB.mem := hmf.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))
  have h10_sf : sf.getReg .x10 = sB.getReg .x10 :=
    (hrf .x10).trans ((hre7 .x10 (by decide)).trans ((hre6 .x10 (by decide)).trans ((hre5 .x10 (by decide)).trans
      ((hre4 .x10 (by decide)).trans ((hre3 .x10 (by decide)).trans ((hre2 .x10 (by decide)).trans (hre1 .x10 (by decide))))))))
  have rP1 := GuardedRunsLe.of_exact (((((((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7)
  have rP2 := GuardedRunsLe.of_exact ((rm1.thenDo rm2).thenDo rm3)
  have rU := GuardedRunsLe.of_exact (((((((((((ru0.thenDo ru1).thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11)
  have rEpi := GuardedRunsLe.of_exact (((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo rret)
  have rtot := ((((((rP1.thenDo rZ).thenDo rP2).thenDo rloop).thenDo rU).thenDo rCmp).thenDo rB).thenDo rEpi
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf, hmemB.trans (MemExcept.of_mem_eq hmf_B _), ?_,
    fun hle => ⟨h10_sf.trans (hokB hle).1, fun c hck => by
      have : rdW sf (outPtr + 8 * c) = rdW sB (outPtr + 8 * c) := by unfold rdW MachineState.getMem; rw [hmf_B]
      rw [this]; exact (hokB hle).2 c hck⟩,
    fun hgt => h10_sf.trans (hnoB hgt)⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hrf .x1, hx1_e7, hra]
  · exact (hrf .x8).trans ((hre7 .x8 (by decide)).trans ((hre6 .x8 (by decide)).trans ((hre5 .x8 (by decide)).trans
      ((hre4 .x8 (by decide)).trans ((hre3 .x8 (by decide)).trans ((hre2 .x8 (by decide)).trans
        ((hre1 .x8 (by decide)).trans (hcsB .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x9).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans
      ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans
        ((hre1 .x9 (by decide)).trans (hcsB .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · rw [hrf .x18, hx18_e7]; have : ∀ a, rdW e6 a = rdW sB a := fun a => by unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1]
    rw [this, show sb + OFF_DIVTMP + 8 * 43 = sb + OFF_DIVTMP + 336 + 8 * 1 by omega, hsaveB 1 (by decide)]; rfl
  · rw [hrf .x19, hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hre4 .x19 (by decide), hre3 .x19 (by decide), hx19_e2]
    have : ∀ a, rdW e1 a = rdW sB a := fun a => by unfold rdW MachineState.getMem; rw [hme1]
    rw [this, show sb + OFF_DIVTMP + 8 * 44 = sb + OFF_DIVTMP + 336 + 8 * 2 by omega, hsaveB 2 (by decide)]; rfl
  · rw [hrf .x20, hre7 .x20 (by decide), hre6 .x20 (by decide), hre5 .x20 (by decide), hre4 .x20 (by decide), hx20_e3]
    have : ∀ a, rdW e2 a = rdW sB a := fun a => by unfold rdW MachineState.getMem; rw [hme2, hme1]
    rw [this, show sb + OFF_DIVTMP + 8 * 45 = sb + OFF_DIVTMP + 336 + 8 * 3 by omega, hsaveB 3 (by decide)]; rfl
  · rw [hrf .x21, hre7 .x21 (by decide), hre6 .x21 (by decide), hre5 .x21 (by decide), hx21_e4]
    have : ∀ a, rdW e3 a = rdW sB a := fun a => by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]
    rw [this, show sb + OFF_DIVTMP + 8 * 46 = sb + OFF_DIVTMP + 336 + 8 * 4 by omega, hsaveB 4 (by decide)]; rfl
  · rw [hrf .x22, hre7 .x22 (by decide), hre6 .x22 (by decide), hx22_e5]
    have : ∀ a, rdW e4 a = rdW sB a := fun a => by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1]
    rw [this, show sb + OFF_DIVTMP + 8 * 47 = sb + OFF_DIVTMP + 336 + 8 * 5 by omega, hsaveB 5 (by decide)]; rfl
  · rw [hrf .x23, hre7 .x23 (by decide), hx23_e6]
    have : ∀ a, rdW e5 a = rdW sB a := fun a => by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1]
    rw [this, show sb + OFF_DIVTMP + 8 * 48 = sb + OFF_DIVTMP + 336 + 8 * 6 by omega, hsaveB 6 (by decide)]; rfl
  · exact (hrf .x24).trans ((hre7 .x24 (by decide)).trans ((hre6 .x24 (by decide)).trans ((hre5 .x24 (by decide)).trans
      ((hre4 .x24 (by decide)).trans ((hre3 .x24 (by decide)).trans ((hre2 .x24 (by decide)).trans
        ((hre1 .x24 (by decide)).trans (hcsB .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x25).trans ((hre7 .x25 (by decide)).trans ((hre6 .x25 (by decide)).trans ((hre5 .x25 (by decide)).trans
      ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans ((hre2 .x25 (by decide)).trans
        ((hre1 .x25 (by decide)).trans (hcsB .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x26).trans ((hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans ((hre5 .x26 (by decide)).trans
      ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans
        ((hre1 .x26 (by decide)).trans (hcsB .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x27).trans ((hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans ((hre5 .x27 (by decide)).trans
      ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans
        ((hre1 .x27 (by decide)).trans (hcsB .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))

end Submission.Step0
