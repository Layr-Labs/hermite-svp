import Submission.Step0.Step0Exp2

/-!
# Verified Relocatable `B9` Certified `T_sq` Computer (`Step0CertTSq`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
preserving ALL `IsCalleeSaved`, zero hardcoded PCs, zero `.rodata`, zero bare `by simp`:
- **`biCertTSqCode`** (`82` instrs): computes `certifiedTSq m 384 D` directly from 14-limb
  `FPCholesky` diagonals `D[0..m-1]` at `OFF_D` into `uint128` at `OFF_T_SQ` (`sb + 0x464840`),
  including the exact unimodular `|det| = 1` fallback (`T_sq = 8`, `#136`)!
- Uses `biLog2FpCode`, `biExp2Frac32Code`, `biZeroCode`, and `biDivUCode`.
- Works unconditionally for ALL 14-limb positive `D[i] < 2^896` (`E < 512`), writing ONLY inside
  `[sb + OFF_T_SQ, sb + OFF_T_SQ + 16)` and `[sb + OFF_DIVTMP, sb + OFF_DIVTMP + 432)`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

private theorem tsq_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem tsq_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem tsq_pcAt_jl_small {a src tgt : Nat} (ha : a = src) (hsrc : src < 2 ^ 17) (htgt : tgt < 2 ^ 17) :
    pcAt a + signExtend21 (relJalOff src tgt) = pcAt tgt := by
  rw [ha]
  simpa only [Nat.zero_add] using
    pcAt_add_signExtend21_rel (base := 0) (fromIdx := src) (toIdx := tgt) (by omega) (by omega)

private theorem tsq_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    True ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 :=
  ⟨trivial, by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

private theorem tsq_cs_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem tsq_cs_isDivPres {r : Reg} (h : IsCalleeSaved r) : IsDivPreserved r :=
  ⟨tsq_cs_isNotTemp h, (tsq_cs_ne h).2.2.2.2.2.2.2.2.2, by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

-- =====================================================================
-- Section 1: Pure Bit-Shift & Constant Helpers
-- =====================================================================

private theorem tsq_lui_0B0 : ((0x0B0 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide
private theorem tsq_lui_053 : ((0x053 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide
private theorem tsq_lui_465 :
    ((0x465 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofInt 12 (-1984)) =
      BitVec.ofNat 64 OFF_T_SQ := by decide
private theorem tsq_gamma_num_sq :
    let g := ((720 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (2015 : BitVec 12)
    g * g = BitVec.ofNat 64 (GAMMA_NUM * GAMMA_NUM) := by decide
private theorem tsq_den500g :
    let a := ((244 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (576 : BitVec 12)
    let b := ((122 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (288 : BitVec 12)
    a * b = BitVec.ofNat 64 500000000000 := by decide

private theorem gamma_den_sq_pow63 :
    GAMMA_DEN * GAMMA_DEN * 2 ^ 63 = 2 ^ 64 * 500000000000 := by
  unfold GAMMA_DEN; decide

private theorem log2Fp32_lt_896 {x : Nat} (hx : x < 2 ^ 896) :
    log2Fp32 x < 896 * 2 ^ 32 := by
  unfold log2Fp32
  have he : Nat.log2 x < 896 := by
    by_cases h0 : x = 0
    · rw [h0]; decide
    · exact (Nat.log2_lt h0).mpr hx
  have hf : ∀ k m acc, acc < 2 ^ (32 - k) → k ≤ 32 → log2FracIter k m acc < 2 ^ 32 := by
    intro k; induction k with
    | zero => intro m acc h _; simpa only [log2FracIter, Nat.sub_zero] using h
    | succ k ih =>
      intro m acc h hk; unfold log2FracIter; dsimp only
      have hp : 2 ^ (32 - k) = 2 * 2 ^ (32 - (k + 1)) := by
        rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      split_ifs <;> exact ih _ _ (by omega) (by omega)
  have hf32 := hf 32 (if 63 ≤ Nat.log2 x then x / 2 ^ (Nat.log2 x - 63) else x * 2 ^ (63 - Nat.log2 x)) 0 (by decide) le_rfl
  dsimp only
  omega

private theorem two_limb_shift_arith {lo hi : BitVec 64} {b : Nat} (hb1 : 1 ≤ b) (hb63 : b < 64) :
    let w0 := lo <<< ((BitVec.ofNat 64 b).toNat % 64)
    let w1 := (hi <<< ((BitVec.ofNat 64 b).toNat % 64)) ||| (lo >>> ((BitVec.ofNat 64 (64 - b)).toNat % 64))
    let w2 := hi >>> ((BitVec.ofNat 64 (64 - b)).toNat % 64)
    w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 = (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ b := by
  dsimp only
  have hmb : (BitVec.ofNat 64 b).toNat % 64 = b := by rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hb63]
  have hmr : (BitVec.ofNat 64 (64 - b)).toNat % 64 = 64 - b := by
    rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmb, hmr]
  have hw0 : (lo <<< b).toNat = (lo.toNat * 2 ^ b) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hw2 : (hi >>> (64 - b)).toNat = hi.toNat / 2 ^ (64 - b) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlo_shr : (lo >>> (64 - b)).toNat = lo.toNat / 2 ^ (64 - b) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi_shl : (hi <<< b).toNat = (hi.toNat * 2 ^ b) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h64 : (2 ^ 64 : Nat) = 2 ^ (64 - b) * 2 ^ b := by rw [← Nat.pow_add, show 64 - b + b = 64 by omega]
  have hlo_div_lt : lo.toNat / 2 ^ (64 - b) < 2 ^ b := by
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr (by rw [Nat.mul_comm, ← h64]; exact lo.isLt)
  have hw1 : ((hi <<< b) ||| (lo >>> (64 - b))).toNat = (hi.toNat * 2 ^ b) % 2 ^ 64 + lo.toNat / 2 ^ (64 - b) := by
    rw [BitVec.toNat_or, hhi_shl, hlo_shr]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_or]
    have hmul_b : (hi.toNat * 2 ^ b) % 2 ^ 64 = (hi.toNat % 2 ^ (64 - b)) * 2 ^ b := by
      conv_lhs => rw [h64, Nat.mul_mod_mul_right]
    rw [hmul_b]
    by_cases ht : t < b
    · have h0 : ((hi.toNat % 2 ^ (64 - b)) * 2 ^ b).testBit t = false := by
        rw [Nat.testBit_mul_two_pow]; simp only [show ¬(b ≤ t) by omega, decide_false, Bool.false_and]
      have hsum : ((hi.toNat % 2 ^ (64 - b)) * 2 ^ b + lo.toNat / 2 ^ (64 - b)).testBit t =
          (lo.toNat / 2 ^ (64 - b)).testBit t := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hp : 2 ^ b = 2 ^ (b - t) * 2 ^ t := by rw [← Nat.pow_add, show b - t + t = b by omega]
        rw [Nat.add_comm, hp, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
        have hev : 2 ∣ 2 ^ (b - t) := by
          rw [show b - t = (b - t - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        obtain ⟨k, hk⟩ := hev
        rw [hk, show (hi.toNat % 2 ^ (64 - b)) * (2 * k) = 2 * ((hi.toNat % 2 ^ (64 - b)) * k) by ring,
            Nat.add_mul_mod_self_left]
      rw [h0, Bool.false_or, hsum]
    · have h0 : (lo.toNat / 2 ^ (64 - b)).testBit t = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlo_div_lt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]; decide
      have hsum : ((hi.toNat % 2 ^ (64 - b)) * 2 ^ b + lo.toNat / 2 ^ (64 - b)).testBit t =
          ((hi.toNat % 2 ^ (64 - b)) * 2 ^ b).testBit t := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hp : 2 ^ t = 2 ^ b * 2 ^ (t - b) := by rw [← Nat.pow_add, show b + (t - b) = t by omega]
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_comm,
            Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
            Nat.div_eq_of_lt hlo_div_lt, Nat.zero_add, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [h0, Bool.or_false, hsum]
  rw [hw0, hw1, hw2]
  have hlo_dm : lo.toNat * 2 ^ b = 2 ^ 64 * (lo.toNat / 2 ^ (64 - b)) + (lo.toNat * 2 ^ b) % 2 ^ 64 := by
    have h1 := Nat.div_add_mod (lo.toNat * 2 ^ b) (2 ^ 64)
    have h2 : (lo.toNat * 2 ^ b) / 2 ^ 64 = lo.toNat / 2 ^ (64 - b) := by
      rw [h64, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    rw [h2] at h1; exact h1.symm
  have hhi_dm : hi.toNat * 2 ^ b = 2 ^ 64 * (hi.toNat / 2 ^ (64 - b)) + (hi.toNat * 2 ^ b) % 2 ^ 64 := by
    have h1 := Nat.div_add_mod (hi.toNat * 2 ^ b) (2 ^ 64)
    have h2 : (hi.toNat * 2 ^ b) / 2 ^ 64 = hi.toNat / 2 ^ (64 - b) := by
      rw [h64, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    rw [h2] at h1; exact h1.symm
  have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  rw [h128]; nlinarith

-- =====================================================================
-- Section 2: Relocatable `biCertTSqCode` (82 instrs)
-- =====================================================================

/-- Relocatable 82-instruction `B9` certified `T_sq` computer:
reads 14-limb positive `D[0..m-1]` from `sb + OFF_D`, writes exact `uint128` `certifiedTSq m 384 D`
to `sb + OFF_T_SQ` (`+0`, `+8`), including `T_sq = 8` fallback on unimodular lattices!
Args: `x10 = sb`, `x11 = m` (`1 ≤ m ≤ 65`), `ra = pcAt ret`. Preserves ALL `IsCalleeSaved`! -/
def biCertTSqCode (myBase : Nat) (B : Step0LeafBases) (bLog2 bExp2 : Nat) : List Instruction :=
  -- Prologue: w = sb + OFF_DIVTMP, save ra & x18..x22 (0..12)
  [ .base (.LUI  .x5  (0x0B0 : BitVec 20))           -- 0:  OFF_DIVTMP
  , .base (.ADD  .x5  .x10 .x5)                      -- 1:  w = sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (0 : BitVec 12))          -- 2:  w[0] = ra
  , .base (.SD   .x5  .x18 (8 : BitVec 12))          -- 3:  w[1] = x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))         -- 4:  w[2] = x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))         -- 5:  w[3] = x20
  , .base (.SD   .x5  .x21 (32 : BitVec 12))         -- 6:  w[4] = x21
  , .base (.SD   .x5  .x22 (40 : BitVec 12))         -- 7:  w[5] = x22
  , .base (.ADDI .x18 .x5  (0 : BitVec 12))          -- 8:  x18 = w
  , .base (.ADDI .x19 .x10 (0 : BitVec 12))          -- 9:  x19 = sb
  , .base (.ADDI .x20 .x11 (0 : BitVec 12))          -- 10: x20 = m
  , .base (.ADDI .x21 .x0  (0 : BitVec 12))          -- 11: i = 0
  , .base (.ADDI .x22 .x0  (0 : BitVec 12))          -- 12: S = 0
  -- Sum loop i = 0 .. m - 1 (13..23)
  , .base (.BGEU .x21 .x20 (relBranchOff 13 24))     -- 13: if i >= m goto 24
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 14: 112
  , .base (.MUL  .x5  .x21 .x5)                      -- 15: 112 * i
  , .base (.LUI  .x6  (0x053 : BitVec 20))           -- 16: OFF_D
  , .base (.ADD  .x6  .x19 .x6)                      -- 17: sb + OFF_D
  , .base (.ADD  .x10 .x6  .x5)                      -- 18: dEntryAddr sb i
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))         -- 19: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 20) bLog2)) -- 20: biLog2Fp
  , .base (.ADD  .x22 .x22 .x10)                     -- 21: S += log2Fp32 (D i)
  , .base (.ADDI .x21 .x21 (1 : BitVec 12))          -- 22: i++
  , .base (.JAL  .x0  (relJalOff 23 13))             -- 23: goto 13
  -- Threshold check: avg = S / m vs 384 * 2^32 + 1 (24..34)
  , .base (.DIVU .x5  .x22 .x20)                     -- 24: avg = S / m (4 cyc)
  , .base (.ADDI .x6  .x0  (384 : BitVec 12))        -- 25: 384
  , .base (.SLLI .x6  .x6  (32 : BitVec 6))          -- 26: 384 * 2^32
  , .base (.ADDI .x6  .x6  (1 : BitVec 12))          -- 27: thresh = 384 * 2^32 + 1
  , .base (.BGEU .x5  .x6  (relBranchOff 28 36))     -- 28: if avg >= thresh goto 36
  -- Unimodular fallback: OFF_T_SQ = (8, 0) (29..35)
  , .base (.LUI  .x5  (0x465 : BitVec 20))           -- 29: 0x465000
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1984))) -- 30: OFF_T_SQ = 0x464840
  , .base (.ADD  .x5  .x19 .x5)                      -- 31: sb + OFF_T_SQ
  , .base (.ADDI .x6  .x0  (8 : BitVec 12))          -- 32: 8
  , .base (.SD   .x5  .x6  (0 : BitVec 12))          -- 33: T_sq[0] = 8
  , .base (.SD   .x5  .x0  (8 : BitVec 12))          -- 34: T_sq[1] = 0
  , .base (.JAL  .x0  (relJalOff 35 89))             -- 35: goto epilogue (89)
  -- Main branch: adj = avg - thresh, E = adj >>> 32, F = adj mod 2^32 (36..42)
  , .base (.SUB  .x5  .x5  .x6)                      -- 36: adj
  , .base (.SRLI .x21 .x5  (32 : BitVec 6))          -- 37: x21 = E (< 512)
  , .base (.SLLI .x10 .x5  (32 : BitVec 6))          -- 38: F << 32
  , .base (.SRLI .x10 .x10 (32 : BitVec 6))          -- 39: x10 = F (< 2^32)
  , .base (.ADDI .x11 .x18 (48 : BitVec 12))         -- 40: expWork = w + 48
  , .base (.JAL  .x1  (relJalOff (myBase + 41) bExp2)) -- 41: x10 = exp2Frac32 F
  , .base (.ADDI .x22 .x10 (0 : BitVec 12))          -- 42: x22 = exp2Frac32 F
  -- Zero buf[0..9] (w + 128) and den[0..8] (w + 208) together = 19 words via biZero(w + 128, 19) (43..45)
  , .base (.ADDI .x10 .x18 (128 : BitVec 12))        -- 43: buf = w + 128
  , .base (.ADDI .x11 .x0  (19 : BitVec 12))         -- 44: 19 words (buf[0..9] ++ den[0..8])
  , .base (.JAL  .x1  (relJalOff (myBase + 45) B.bZero)) -- 45: biZero
  -- num0 = (GAMMA_NUM^2) * exp2Frac32 F into (x5=lo, x6=hi) (46..50)
  , .base (.LUI  .x7  (720 : BitVec 20))             -- 46: 720 * 4096
  , .base (.ADDI .x7  .x7  (2015 : BitVec 12))       -- 47: GAMMA_NUM = 2951135
  , .base (.MUL  .x7  .x7  .x7)                      -- 48: GAMMA_NUM^2
  , .base (.MUL  .x5  .x7  .x22)                     -- 49: lo = num0 mod 2^64
  , .base (.MULHU .x6 .x7  .x22)                     -- 50: hi = num0 / 2^64
  -- Place num0 * 2^E into buf[0..9] (51..64)
  , .base (.SRLI .x7  .x21 (6 : BitVec 6))           -- 51: w_sh = E / 64 (< 8)
  , .base (.SLLI .x7  .x7  (3 : BitVec 6))           -- 52: 8 * w_sh
  , .base (.ADDI .x10 .x18 (128 : BitVec 12))        -- 53: buf = w + 128
  , .base (.ADD  .x7  .x10 .x7)                      -- 54: dst = buf + 8 * w_sh
  , .base (.ANDI .x12 .x21 (63 : BitVec 12))         -- 55: b_sh = E % 64
  , .base (.BNE  .x12 .x0  (relBranchOff 56 60))     -- 56: if b_sh != 0 goto 60
  , .base (.SD   .x7  .x5  (0 : BitVec 12))          -- 57: dst[0] = lo
  , .base (.SD   .x7  .x6  (8 : BitVec 12))          -- 58: dst[1] = hi
  , .base (.JAL  .x0  (relJalOff 59 70))             -- 59: goto 70
  , .base (.ADDI .x13 .x0  (64 : BitVec 12))         -- 60: 64
  , .base (.SUB  .x13 .x13 .x12)                     -- 61: r_sh = 64 - b_sh
  , .base (.SLL  .x14 .x5  .x12)                     -- 62: w0 = lo << b_sh
  , .base (.SD   .x7  .x14 (0 : BitVec 12))          -- 63: dst[0] = w0
  , .base (.SLL  .x14 .x6  .x12)                     -- 64: hi << b_sh
  , .base (.SRL  .x15 .x5  .x13)                     -- 65: lo >>> r_sh
  , .base (.OR   .x14 .x14 .x15)                     -- 66: w1 = (hi << b_sh) | (lo >>> r_sh)
  , .base (.SD   .x7  .x14 (8 : BitVec 12))          -- 67: dst[1] = w1
  , .base (.SRL  .x14 .x6  .x13)                     -- 68: w2 = hi >>> r_sh
  , .base (.SD   .x7  .x14 (16 : BitVec 12))         -- 69: dst[2] = w2
  -- Store den[0] = 500000000000 at w + 208 and call biDivU(quot, rem, buf+8, den, 9) (70..81)
  , .base (.LUI  .x5  (244 : BitVec 20))             -- 70: 244 * 4096
  , .base (.ADDI .x5  .x5  (576 : BitVec 12))        -- 71: 1000000
  , .base (.LUI  .x6  (122 : BitVec 20))             -- 72: 122 * 4096
  , .base (.ADDI .x6  .x6  (288 : BitVec 12))        -- 73: 500000
  , .base (.MUL  .x5  .x5  .x6)                      -- 74: 500000000000
  , .base (.SD   .x18 .x5  (208 : BitVec 12))        -- 75: den[0] = 500000000000
  , .base (.ADDI .x10 .x18 (280 : BitVec 12))        -- 76: quot = w + 280
  , .base (.ADDI .x11 .x18 (352 : BitVec 12))        -- 77: rem = w + 352
  , .base (.ADDI .x12 .x18 (136 : BitVec 12))        -- 78: num = buf + 8 = w + 136
  , .base (.ADDI .x13 .x18 (208 : BitVec 12))        -- 79: den = w + 208
  , .base (.ADDI .x14 .x0  (9 : BitVec 12))          -- 80: L = 9
  , .base (.JAL  .x1  (relJalOff (myBase + 81) B.bDivU)) -- 81: biDivU
  -- Copy quot[0..1] to sb + OFF_T_SQ (82..88)
  , .base (.LUI  .x5  (0x465 : BitVec 20))           -- 82: 0x465000
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1984))) -- 83: OFF_T_SQ
  , .base (.ADD  .x5  .x19 .x5)                      -- 84: sb + OFF_T_SQ
  , .base (.LD   .x6  .x18 (280 : BitVec 12))        -- 85: quot[0]
  , .base (.LD   .x7  .x18 (288 : BitVec 12))        -- 86: quot[1]
  , .base (.SD   .x5  .x6  (0 : BitVec 12))          -- 87: T_sq[0] = quot[0]
  , .base (.SD   .x5  .x7  (8 : BitVec 12))          -- 88: T_sq[1] = quot[1]
  -- Epilogue (89..95)
  , .base (.LD   .x1  .x18 (0 : BitVec 12))          -- 89: ra
  , .base (.LD   .x22 .x18 (40 : BitVec 12))         -- 90: x22
  , .base (.LD   .x21 .x18 (32 : BitVec 12))         -- 91: x21
  , .base (.LD   .x20 .x18 (24 : BitVec 12))         -- 92: x20
  , .base (.LD   .x19 .x18 (16 : BitVec 12))         -- 93: x19
  , .base (.LD   .x18 .x18 (8 : BitVec 12))          -- 94: x18
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 95: ret
  ]

theorem biCertTSqCode_length (myBase : Nat) (B : Step0LeafBases) (bLog2 bExp2 : Nat) :
    (biCertTSqCode myBase B bLog2 bExp2).length = 96 := rfl

/-- Memory range predicate modified by `biCertTSqCode` (`OFF_T_SQ[0..1]` and `OFF_DIVTMP[0..53]`). -/
def CertTSqMod (sb a : Nat) : Prop :=
  InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨
  InRange a (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 432)

-- =====================================================================
-- Section 3: Sub-Block & Headline Specifications (≤ 25 steps each!)
-- =====================================================================

/-- Sub-block `51..69`: writes `(lo + hi * 2^64) * 2^E` (`E < 512`, `hi < 2^44`) into zeroed
10-limb `buf = sb + OFF_DIVTMP + 128`. -/
private theorem tsq_shift_place_spec {regions : MemoryRegions} {image : Image}
    {myBase bLog2 bExp2 sb E : Nat} {B : Step0LeafBases} {lo hi : BitVec 64} {s : State}
    (hslice : SliceAt image myBase (biCertTSqCode myBase B bLog2 bExp2))
    (mem : Step0Mem regions image sb)
    (hE : E < 512) (hhi : hi.toNat < 2 ^ 44)
    (hzero : ∀ j < 10, rdW s (sb + OFF_DIVTMP + 128 + 8 * j) = 0#64)
    (hpc : s.pc = pcAt (myBase + 51))
    (hx5 : s.getReg .x5 = lo) (hx6 : s.getReg .x6 = hi)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 E) :
    ∃ s' : State, GuardedRunsLe regions image s s' 20 20 ∧
      s'.pc = pcAt (myBase + 70) ∧
      MemOnlyIn s s' (sb + OFF_DIVTMP + 128) (sb + OFF_DIVTMP + 208) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      getU s' (sb + OFF_DIVTMP + 128) 10 = (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ E := by
  have hbuf : BufOk regions image (sb + OFF_DIVTMP + 128) 10 true := by
    have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 128) (words := 10)
      (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
    rwa [show sb + (OFF_DIVTMP + 128) = sb + OFF_DIVTMP + 128 by omega] at h
  obtain ⟨t1, r1, hpct1, hmt1, hx7_1, hrt1⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by rw [biCertTSqCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpct2, hmt2, hx7_2, hrt2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by rw [biCertTSqCode_length]; decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, r3, hpct3, hmt3, hx10_3, hrt3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by rw [biCertTSqCode_length]; decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, r4, hpct4, hmt4, hx7_4, hrt4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by rw [biCertTSqCode_length]; decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, r5, hpct5, hmt5, hx12_5, hrt5⟩ := step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by rw [biCertTSqCode_length]; decide) hpct4) hpct4 (by decide)
  set wsh := E / 64
  set bsh := E % 64
  have hwsh_lt : wsh < 8 := by omega
  have h7_1 : t1.getReg .x7 = BitVec.ofNat 64 wsh := by rw [hx7_1, hx21]; exact bv64_srli6_div64 (by omega)
  have h7_2 : t2.getReg .x7 = BitVec.ofNat 64 (8 * wsh) := by rw [hx7_2, h7_1]; exact slli3_eq_mul8 (by omega)
  have h7_5 : t5.getReg .x7 = BitVec.ofNat 64 (sb + OFF_DIVTMP + 128 + 8 * wsh) := by
    rw [hrt5 .x7 (by decide), hx7_4, hx10_3, hrt2 .x18 (by decide), hrt1 .x18 (by decide), hx18,
        show signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 128 by decide, bv64_add,
        hrt3 .x7 (by decide), h7_2, bv64_add]
  have h12_5 : t5.getReg .x12 = BitVec.ofNat 64 bsh := by
    rw [hx12_5, hrt4 .x21 (by decide), hrt3 .x21 (by decide), hrt2 .x21 (by decide), hrt1 .x21 (by decide),
        hx21, bv64_andi63_mod64 (by omega)]
  have h5_5 : t5.getReg .x5 = lo := (hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans
    ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5 (by decide)).trans hx5))))
  have h6_5 : t5.getReg .x6 = hi := (hrt5 .x6 (by decide)).trans ((hrt4 .x6 (by decide)).trans
    ((hrt3 .x6 (by decide)).trans ((hrt2 .x6 (by decide)).trans ((hrt1 .x6 (by decide)).trans hx6))))
  have hm5 : t5.mem = s.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
  have hcs5 : ∀ r, IsCalleeSaved r → t5.getReg r = s.getReg r := fun r hr =>
    (hrt5 r (tsq_cs_ne hr).2.2.2.2.2.2.1).trans ((hrt4 r (tsq_cs_ne hr).2.2.2.1).trans
      ((hrt3 r (tsq_cs_ne hr).2.2.2.2.1).trans ((hrt2 r (tsq_cs_ne hr).2.2.2.1).trans (hrt1 r (tsq_cs_ne hr).2.2.2.1))))
  have r15 := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
  have hbuf_lt := hbuf.lt_pow64
  by_cases hb0 : bsh = 0
  · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_bne_nt_ex (regions := regions)
      (fetch_of_slice hslice (k := 56) (by rw [biCertTSqCode_length]; decide) hpct5) hpct5 (by rw [h12_5, hb0, getReg_x0])
    have ha0 : u1.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 128 + 8 * wsh) := by
      rw [sext12_zero, BitVec.add_zero, hru1 .x7, h7_5]
    obtain ⟨u2, ru2, hpcu2, hw2, hf2, hru2⟩ := step_sd_buf_ex (regions := regions)
      (fetch_of_slice hslice (k := 57) (by rw [biCertTSqCode_length]; decide) hpcu1) hpcu1 hbuf (by omega) ha0
    have ha1 : u2.getReg .x7 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 128 + 8 * (wsh + 1)) := by
      rw [hru2 .x7, hru1 .x7, h7_5, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]; congr 1
    obtain ⟨u3, ru3, hpcu3, hw3, hf3, hru3⟩ := step_sd_buf_ex (regions := regions)
      (fetch_of_slice hslice (k := 58) (by rw [biCertTSqCode_length]; decide) hpcu2) hpcu2 hbuf (by omega) ha1
    obtain ⟨sf, ru4, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions)
      (fetch_of_slice hslice (k := 59) (by rw [biCertTSqCode_length]; decide) hpcu3) hpcu3 (tsq_pcAt_jl myBase (by omega) (by decide) (by decide))
    have hget : getU sf (sb + OFF_DIVTMP + 128) 10 = (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ E := by
      have hE_eq : E = 64 * wsh := by omega
      have hsp1 := getU_split_at sf (sb + OFF_DIVTMP + 128) 10 wsh (by omega)
      have hsp2 := getU_split_at sf (sb + OFF_DIVTMP + 128 + 8 * wsh) (10 - wsh) 2 (by omega)
      have hlo0 : getU sf (sb + OFF_DIVTMP + 128) wsh = 0 :=
        (getU_eq_zero_iff _ _ _).mpr fun j hj => by
          have : rdW sf (sb + OFF_DIVTMP + 128 + 8 * j) = rdW u3 (sb + OFF_DIVTMP + 128 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmf]
          rw [this, hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega)]
          have : rdW u1 (sb + OFF_DIVTMP + 128 + 8 * j) = rdW s (sb + OFF_DIVTMP + 128 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmu1, hm5]
          rw [this, hzero j (by omega)]
      have hhi0 : getU sf (sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 2) (10 - wsh - 2) = 0 :=
        (getU_eq_zero_iff _ _ _).mpr fun j hj => by
          have heq : sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 2 + 8 * j = sb + OFF_DIVTMP + 128 + 8 * (wsh + 2 + j) := by omega
          rw [heq]
          have : rdW sf (sb + OFF_DIVTMP + 128 + 8 * (wsh + 2 + j)) = rdW u3 (sb + OFF_DIVTMP + 128 + 8 * (wsh + 2 + j)) := by unfold rdW MachineState.getMem; rw [hmf]
          rw [this, hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega)]
          have : rdW u1 (sb + OFF_DIVTMP + 128 + 8 * (wsh + 2 + j)) = rdW s (sb + OFF_DIVTMP + 128 + 8 * (wsh + 2 + j)) := by unfold rdW MachineState.getMem; rw [hmu1, hm5]
          rw [this, hzero (wsh + 2 + j) (by omega)]
      have hmid : getU sf (sb + OFF_DIVTMP + 128 + 8 * wsh) 2 = lo.toNat + hi.toNat * 2 ^ 64 := by
        rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
            show sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 0 = sb + OFF_DIVTMP + 128 + 8 * wsh by omega,
            show sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 1 = sb + OFF_DIVTMP + 128 + 8 * (wsh + 1) by omega]
        have hr0 : rdW sf (sb + OFF_DIVTMP + 128 + 8 * wsh) = lo := by
          have : rdW sf (sb + OFF_DIVTMP + 128 + 8 * wsh) = rdW u3 (sb + OFF_DIVTMP + 128 + 8 * wsh) := by unfold rdW MachineState.getMem; rw [hmf]
          rw [this, hf3 _ (by omega) (by omega), hw2, hru1 .x5, h5_5]
        have hr1 : rdW sf (sb + OFF_DIVTMP + 128 + 8 * (wsh + 1)) = hi := by
          have : rdW sf (sb + OFF_DIVTMP + 128 + 8 * (wsh + 1)) = rdW u3 (sb + OFF_DIVTMP + 128 + 8 * (wsh + 1)) := by unfold rdW MachineState.getMem; rw [hmf]
          rw [this, hw3, hru2 .x6, hru1 .x6, h6_5]
        rw [hr0, hr1, Nat.mul_one]
      rw [hsp1, hlo0, Nat.zero_add, hsp2, hhi0, Nat.zero_mul, Nat.add_zero, hmid, hE_eq]
    exact ⟨sf, (GuardedRunsLe.of_exact (r15.thenDo (((ru1.thenDo ru2).thenDo ru3).thenDo ru4))).mono (by omega) (by omega),
      hpcf,
      fun a ha hd => by
        have : rdW sf a = rdW u3 a := by unfold rdW MachineState.getMem; rw [hmf]
        rw [this, hf3 a ha (by omega), hf2 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmu1, hm5],
      fun r hr => (hrf r).trans ((hru3 r).trans ((hru2 r).trans ((hru1 r).trans (hcs5 r hr)))),
      hget⟩
  · have hb1 : 1 ≤ bsh := by omega
    have hnz : t5.getReg .x12 ≠ t5.getReg .x0 := by
      rw [h12_5, getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨v0, rv0, hpcv0, hmv0, hrv0⟩ := step_bne_taken_ex (regions := regions)
      (fetch_of_slice hslice (k := 56) (by rw [biCertTSqCode_length]; decide) hpct5) hpct5 hnz (tsq_pcAt_br myBase (by omega) (by decide) (by decide))
    obtain ⟨v1, rv1, hpcv1, hmv1, hx13_v1, hrv1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 60) (by rw [biCertTSqCode_length]; decide) hpcv0) hpcv0 (by decide)
    obtain ⟨v2, rv2, hpcv2, hmv2, hx13_v2, hrv2⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 61) (by rw [biCertTSqCode_length]; decide) hpcv1) hpcv1 (by decide)
    obtain ⟨v3, rv3, hpcv3, hmv3, hx14_v3, hrv3⟩ := step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 62) (by rw [biCertTSqCode_length]; decide) hpcv2) hpcv2 (by decide)
    have h7_v3 : v3.getReg .x7 = BitVec.ofNat 64 (sb + OFF_DIVTMP + 128 + 8 * wsh) :=
      (hrv3 .x7 (by decide)).trans ((hrv2 .x7 (by decide)).trans ((hrv1 .x7 (by decide)).trans ((hrv0 .x7).trans h7_5)))
    have ha0 : v3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 128 + 8 * wsh) := by
      rw [sext12_zero, BitVec.add_zero, h7_v3]
    obtain ⟨v4, rv4, hpcv4, hwv4, hfv4, hrv4⟩ := step_sd_buf_ex (regions := regions)
      (fetch_of_slice hslice (k := 63) (by rw [biCertTSqCode_length]; decide) hpcv3) hpcv3 hbuf (by omega) ha0
    obtain ⟨v5, rv5, hpcv5, hmv5, hx14_v5, hrv5⟩ := step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 64) (by rw [biCertTSqCode_length]; decide) hpcv4) hpcv4 (by decide)
    obtain ⟨v6, rv6, hpcv6, hmv6, hx15_v6, hrv6⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 65) (by rw [biCertTSqCode_length]; decide) hpcv5) hpcv5 (by decide)
    obtain ⟨v7, rv7, hpcv7, hmv7, hx14_v7, hrv7⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 66) (by rw [biCertTSqCode_length]; decide) hpcv6) hpcv6 (by decide)
    have ha1 : v7.getReg .x7 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 128 + 8 * (wsh + 1)) := by
      rw [hrv7 .x7 (by decide), hrv6 .x7 (by decide), hrv5 .x7 (by decide), hrv4 .x7, h7_v3,
          show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]; congr 1
    obtain ⟨v8, rv8, hpcv8, hwv8, hfv8, hrv8⟩ := step_sd_buf_ex (regions := regions)
      (fetch_of_slice hslice (k := 67) (by rw [biCertTSqCode_length]; decide) hpcv7) hpcv7 hbuf (by omega) ha1
    obtain ⟨v9, rv9, hpcv9, hmv9, hx14_v9, hrv9⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 68) (by rw [biCertTSqCode_length]; decide) hpcv8) hpcv8 (by decide)
    have ha2 : v9.getReg .x7 + signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 128 + 8 * (wsh + 2)) := by
      rw [hrv9 .x7 (by decide), hrv8 .x7, hrv7 .x7 (by decide), hrv6 .x7 (by decide), hrv5 .x7 (by decide), hrv4 .x7,
          h7_v3, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]; congr 1
    obtain ⟨sf, rv10, hpcf, hwv10, hfv10, hrf⟩ := step_sd_buf_ex (regions := regions)
      (fetch_of_slice hslice (k := 69) (by rw [biCertTSqCode_length]; decide) hpcv9) hpcv9 hbuf (by omega) ha2
    have h13_v2 : v2.getReg .x13 = BitVec.ofNat 64 (64 - bsh) := by
      rw [hx13_v2, hx13_v1, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide,
          hrv1 .x12 (by decide), hrv0 .x12, h12_5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega : bsh < 2 ^ 64), bv64_toNat_eq (by decide : 64 < 2 ^ 64), bv64_toNat_eq (by omega : 64 - bsh < 2 ^ 64)]; omega
    have hget : getU sf (sb + OFF_DIVTMP + 128) 10 = (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ E := by
      have hE_eq : E = 64 * wsh + bsh := by omega
      have hsp1 := getU_split_at sf (sb + OFF_DIVTMP + 128) 10 wsh (by omega)
      have hsp2 := getU_split_at sf (sb + OFF_DIVTMP + 128 + 8 * wsh) (10 - wsh) 3 (by omega)
      have hlo0 : getU sf (sb + OFF_DIVTMP + 128) wsh = 0 :=
        (getU_eq_zero_iff _ _ _).mpr fun j hj => by
          rw [hfv10 _ (by omega) (by omega), show rdW v9 _ = rdW v8 _ by unfold rdW MachineState.getMem; rw [hmv9],
              hfv8 _ (by omega) (by omega), show rdW v7 _ = rdW v4 _ by unfold rdW MachineState.getMem; rw [hmv7, hmv6, hmv5],
              hfv4 _ (by omega) (by omega), show rdW v3 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hmv3, hmv2, hmv1, hmv0, hm5],
              hzero j (by omega)]
      have hhi0 : getU sf (sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 3) (10 - wsh - 3) = 0 :=
        (getU_eq_zero_iff _ _ _).mpr fun j hj => by
          have heq : sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 3 + 8 * j = sb + OFF_DIVTMP + 128 + 8 * (wsh + 3 + j) := by omega
          rw [heq, hfv10 _ (by omega) (by omega), show rdW v9 _ = rdW v8 _ by unfold rdW MachineState.getMem; rw [hmv9],
              hfv8 _ (by omega) (by omega), show rdW v7 _ = rdW v4 _ by unfold rdW MachineState.getMem; rw [hmv7, hmv6, hmv5],
              hfv4 _ (by omega) (by omega), show rdW v3 _ = rdW s _ by unfold rdW MachineState.getMem; rw [hmv3, hmv2, hmv1, hmv0, hm5],
              hzero (wsh + 3 + j) (by omega)]
      have hmid : getU sf (sb + OFF_DIVTMP + 128 + 8 * wsh) 3 = (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ bsh := by
        rw [getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
            show sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 0 = sb + OFF_DIVTMP + 128 + 8 * wsh by omega,
            show sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 1 = sb + OFF_DIVTMP + 128 + 8 * (wsh + 1) by omega,
            show sb + OFF_DIVTMP + 128 + 8 * wsh + 8 * 2 = sb + OFF_DIVTMP + 128 + 8 * (wsh + 2) by omega]
        have hr0 : rdW sf (sb + OFF_DIVTMP + 128 + 8 * wsh) = lo <<< ((BitVec.ofNat 64 bsh).toNat % 64) := by
          rw [hfv10 _ (by omega) (by omega), show rdW v9 _ = rdW v8 _ by unfold rdW MachineState.getMem; rw [hmv9],
              hfv8 _ (by omega) (by omega), show rdW v7 _ = rdW v4 _ by unfold rdW MachineState.getMem; rw [hmv7, hmv6, hmv5],
              hwv4, hx14_v3, hrv2 .x5 (by decide), hrv1 .x5 (by decide), hrv0 .x5, h5_5,
              hrv2 .x12 (by decide), hrv1 .x12 (by decide), hrv0 .x12, h12_5]
        have hr1 : rdW sf (sb + OFF_DIVTMP + 128 + 8 * (wsh + 1)) =
            (hi <<< ((BitVec.ofNat 64 bsh).toNat % 64)) ||| (lo >>> ((BitVec.ofNat 64 (64 - bsh)).toNat % 64)) := by
          rw [hfv10 _ (by omega) (by omega), show rdW v9 _ = rdW v8 _ by unfold rdW MachineState.getMem; rw [hmv9],
              hwv8, hx14_v7, hrv6 .x14 (by decide), hx14_v5, hrv4 .x6, hrv3 .x6 (by decide), hrv2 .x6 (by decide),
              hrv1 .x6 (by decide), hrv0 .x6, h6_5, hrv4 .x12, hrv3 .x12 (by decide), hrv2 .x12 (by decide),
              hrv1 .x12 (by decide), hrv0 .x12, h12_5, hx15_v6, hrv5 .x5 (by decide), hrv4 .x5, hrv3 .x5 (by decide),
              hrv2 .x5 (by decide), hrv1 .x5 (by decide), hrv0 .x5, h5_5,
              hrv5 .x13 (by decide), hrv4 .x13, hrv3 .x13 (by decide), h13_v2]
        have hr2 : rdW sf (sb + OFF_DIVTMP + 128 + 8 * (wsh + 2)) = hi >>> ((BitVec.ofNat 64 (64 - bsh)).toNat % 64) := by
          rw [hwv10, hx14_v9, hrv8 .x6, hrv7 .x6 (by decide), hrv6 .x6 (by decide), hrv5 .x6 (by decide),
              hrv4 .x6, hrv3 .x6 (by decide), hrv2 .x6 (by decide), hrv1 .x6 (by decide), hrv0 .x6, h6_5,
              hrv8 .x13, hrv7 .x13 (by decide), hrv6 .x13 (by decide), hrv5 .x13 (by decide), hrv4 .x13,
              hrv3 .x13 (by decide), h13_v2]
        rw [hr0, hr1, hr2, Nat.mul_one, show 64 * 2 = 128 by decide]
        exact two_limb_shift_arith hb1 (by omega)
      rw [hsp1, hlo0, Nat.zero_add, hsp2, hhi0, Nat.zero_mul, Nat.add_zero, hmid, hE_eq, Nat.pow_add, Nat.mul_assoc,
          Nat.mul_comm (2 ^ (64 * wsh))]
    have rv := (((((((((rv0.thenDo rv1).thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7).thenDo rv8).thenDo rv9).thenDo rv10
    exact ⟨sf, (GuardedRunsLe.of_exact (r15.thenDo rv)).mono (by omega) (by omega), hpcf,
      fun a ha hd => by
        rw [hfv10 a ha (by omega), show rdW v9 a = rdW v8 a by unfold rdW MachineState.getMem; rw [hmv9],
            hfv8 a ha (by omega), show rdW v7 a = rdW v4 a by unfold rdW MachineState.getMem; rw [hmv7, hmv6, hmv5],
            hfv4 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmv3, hmv2, hmv1, hmv0, hm5],
      fun r hr => (hrf r).trans ((hrv9 r (tsq_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hrv8 r).trans
        ((hrv7 r (tsq_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hrv6 r (tsq_cs_ne hr).2.2.2.2.2.2.2.2.2).trans
          ((hrv5 r (tsq_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hrv4 r).trans
            ((hrv3 r (tsq_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hrv2 r (tsq_cs_ne hr).2.2.2.2.2.2.2.1).trans
              ((hrv1 r (tsq_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hrv0 r).trans (hcs5 r hr))))))))))),
      hget⟩

/-- **Headline Verified `B9` Certified `T_sq` Specification (`biCertTSq_spec`):**
Computes exact `certifiedTSq m 384 (fun i => getU s0 (dEntryAddr sb i) 14)` into `uint128` at
`sb + OFF_T_SQ`, preserving ALL `IsCalleeSaved`, writing ONLY inside `CertTSqMod sb`, in `≤ 600000` cycles! -/
theorem biCertTSq_spec {regions : MemoryRegions} {image : Image}
    {myBase bLog2 bExp2 sb m ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (biCertTSqCode myBase B bLog2 bExp2))
    (hLog2 : SliceAt image bLog2 biLog2FpCode)
    (hExp2 : SliceAt image bExp2 (biExp2Frac32Code bExp2 B))
    (hB : B.SlicesOk image) (hmy : myBase + 96 < 2 ^ 17) (hbLog2 : bLog2 < 2 ^ 17) (hbExp2 : bExp2 + 44 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hD_pos : ∀ i < m, 0 < getU s0 (dEntryAddr sb i) 14)
    (hT_lt : certifiedTSq m 384 (fun i => getU s0 (dEntryAddr sb i) 14) < 2 ^ 128)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf 600000 600000 ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (CertTSqMod sb) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      getU sf (sb + OFF_T_SQ) 2 = certifiedTSq m 384 (fun i => getU s0 (dEntryAddr sb i) 14) := by
  set D : Nat → Nat := fun i => getU s0 (dEntryAddr sb i) 14
  have hw_buf : BufOk regions image (sb + OFF_DIVTMP) 54 true :=
    mem.sub_bufOk (byteOff := OFF_DIVTMP) (words := 54)
      (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have htsq_buf := mem.tSq_ok
  have hpc0 : s0.pc = pcAt (myBase + 0) := hpc
  -- Prologue (0..12)
  obtain ⟨p0, rp0, hpcp0, hmp0, hx5_p0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [biCertTSqCode_length]; decide) hpc0) hpc0 (by decide)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [biCertTSqCode_length]; decide) hpcp0) hpcp0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_p1, hrp0 .x10 (by decide), hx10, hx5_p0, tsq_lui_0B0, bv64_add]
  have hs_a : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) =
        BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * (off / 8)) := fun off ho ha => by
    have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
      have : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hse, bv64_add, show 8 * (off / 8) = off by omega]
  obtain ⟨s1, r1, hpc1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 2) (by rw [biCertTSqCode_length]; decide) hpcp1) hpcp1 hw_buf (by decide) (by rw [h5_p1]; exact hs_a 0 (by decide) (by decide))
  obtain ⟨s2, r2, hpc2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 3) (by rw [biCertTSqCode_length]; decide) hpc1) hpc1 hw_buf (by decide) (by rw [hr1 .x5, h5_p1]; exact hs_a 8 (by decide) (by decide))
  obtain ⟨s3, r3, hpc3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 4) (by rw [biCertTSqCode_length]; decide) hpc2) hpc2 hw_buf (by decide) (by rw [hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 16 (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 5) (by rw [biCertTSqCode_length]; decide) hpc3) hpc3 hw_buf (by decide) (by rw [hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 24 (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 6) (by rw [biCertTSqCode_length]; decide) hpc4) hpc4 hw_buf (by decide) (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 32 (by decide) (by decide))
  obtain ⟨s6, r6, hpc6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 7) (by rw [biCertTSqCode_length]; decide) hpc5) hpc5 hw_buf (by decide) (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact hs_a 40 (by decide) (by decide))
  obtain ⟨q1, rq1, hpcq1, hmq1, hx18_q1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by rw [biCertTSqCode_length]; decide) hpc6) hpc6 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx19_q2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [biCertTSqCode_length]; decide) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx20_q3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [biCertTSqCode_length]; decide) hpcq2) hpcq2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx21_q4, hrq4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [biCertTSqCode_length]; decide) hpcq3) hpcq3 (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx22_q5, hrq5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [biCertTSqCode_length]; decide) hpcq4) hpcq4 (by decide)
  have hr_s6 : ∀ r, s6.getReg r = p1.getReg r := fun r => (hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r h => (hrp1 r h).trans (hrp0 r h)
  have hm_q5 : q5.mem = s6.mem := hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))
  have hmem_q5 : MemOnlyIn s0 q5 (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 48) := fun a ha hd => by
    have : rdW q5 a = rdW s6 a := by unfold rdW MachineState.getMem; rw [hm_q5]
    rw [this, hf6 a ha (by omega), hf5 a ha (by omega), hf4 a ha (by omega), hf3 a ha (by omega),
        hf2 a ha (by omega), hf1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmp1, hmp0]
  -- Sum loop (13..23): S = ∑_{i < m} log2Fp32 (D i)
  have hsum : ∀ i ≤ m,
      ∃ si : State, GuardedRunsLe regions image q5 si (900 * i) (900 * i) ∧
        si.pc = pcAt (myBase + 13) ∧ si.mem = q5.mem ∧
        si.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
        si.getReg .x19 = BitVec.ofNat 64 sb ∧ si.getReg .x20 = BitVec.ofNat 64 m ∧
        si.getReg .x21 = BitVec.ofNat 64 i ∧
        si.getReg .x22 = BitVec.ofNat 64 (∑ t ∈ Finset.range i, log2Fp32 (D t)) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
          si.getReg r = s0.getReg r) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨q5, GuardedRunsLe.zero _ _ _, hpcq5, rfl,
        (hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans
          ((hrq2 .x18 (by decide)).trans (hx18_q1.trans ((hr_s6 .x5).trans h5_p1))))),
        (hrq5 .x19 (by decide)).trans ((hrq4 .x19 (by decide)).trans ((hrq3 .x19 (by decide)).trans
          (hx19_q2.trans ((hrq1 .x10 (by decide)).trans ((hr_s6 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10)))))),
        (hrq5 .x20 (by decide)).trans ((hrq4 .x20 (by decide)).trans (hx20_q3.trans
          ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans ((hr_s6 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11)))))),
        (hrq5 .x21 (by decide)).trans (hx21_q4.trans sext12_zero),
        by rw [Finset.range_zero, Finset.sum_empty, hx22_q5, sext12_zero],
        fun r hr _ h18 h19 h20 h21 h22 => (hrq5 r h22).trans ((hrq4 r h21).trans ((hrq3 r h20).trans
          ((hrq2 r h19).trans ((hrq1 r h18).trans ((hr_s6 r).trans (hr_p1 r (tsq_cs_ne hr).2.1))))))⟩
    | succ i ih =>
      intro hi1
      obtain ⟨si, ri, hpcsi, hmsi, h18i, h19i, h20i, h21i, h22i, hcsi⟩ := ih (by omega)
      obtain ⟨a0, ra0, hpca0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [biCertTSqCode_length]; decide) hpcsi) hpcsi
        (by rw [h21i, h20i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [biCertTSqCode_length]; decide) hpca0) hpca0 (by decide)
      obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [biCertTSqCode_length]; decide) hpca1) hpca1 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx6_a3, hra3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [biCertTSqCode_length]; decide) hpca2) hpca2 (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx6_a4, hra4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [biCertTSqCode_length]; decide) hpca3) hpca3 (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx10_a5, hra5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [biCertTSqCode_length]; decide) hpca4) hpca4 (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [biCertTSqCode_length]; decide) hpca5) hpca5 (by decide)
      obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by rw [biCertTSqCode_length]; decide) hpca6) hpca6
        (tsq_pcAt_jl_small (by omega) (by omega) hbLog2) (by decide)
      have hma7 : a7.mem = q5.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hma0.trans hmsi)))))))
      have hcsa7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = si.getReg r := fun r hr h1 =>
        (hra7 r h1).trans ((hra6 r (tsq_cs_ne hr).2.2.2.2.2.1).trans
          ((hra5 r (tsq_cs_ne hr).2.2.2.2.1).trans ((hra4 r (tsq_cs_ne hr).2.2.1).trans
            ((hra3 r (tsq_cs_ne hr).2.2.1).trans ((hra2 r (tsq_cs_ne hr).2.1).trans
              ((hra1 r (tsq_cs_ne hr).2.1).trans (hra0 r)))))))
      have h5_a2 : a2.getReg .x5 = BitVec.ofNat 64 (112 * i) := by
        rw [hx5_a2, hra1 .x21 (by decide), hra0 .x21, h21i, hx5_a1,
            show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
      have hDi_a7 : getU a7 (dEntryAddr sb i) 14 = D i :=
        getU_congr fun t ht => by
          have : rdW a7 (dEntryAddr sb i + 8 * t) = rdW q5 (dEntryAddr sb i + 8 * t) := by unfold rdW MachineState.getMem; rw [hma7]
          rw [this, hmem_q5 _ (by have := (mem.dEntry_ok (by omega : i < 65)).lt_pow64; omega)
            (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)]
      obtain ⟨sL, rlog, hpcsL, hmsL, hx10_sL, hcsL⟩ :=
        biLog2Fp_spec (ret := myBase + 21) hLog2 (mem.dEntry_ok (by omega : i < 65)).toRead (by decide) (by decide)
          (by rw [hDi_a7]; exact hD_pos i (by omega)) (ret_lt_pow64_of_small (by omega)) hpca7
          (by rw [hx1_a7, show myBase + 20 + 1 = myBase + 21 by omega])
          (by rw [hra7 .x10 (by decide), hra6 .x10 (by decide), hx10_a5, hx6_a4, hra3 .x19 (by decide),
                  hra2 .x19 (by decide), hra1 .x19 (by decide), hra0 .x19, h19i, hx6_a3, tsq_lui_053,
                  bv64_add, hra4 .x5 (by decide), hra3 .x5 (by decide), h5_a2, bv64_add])
          (by rw [hra7 .x11 (by decide), hx11_a6]; decide)
      obtain ⟨b1, rb1, hpcb1, hmb1, hx22_b1, hrb1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [biCertTSqCode_length]; decide) hpcsL) hpcsL (by decide)
      obtain ⟨b2, rb2, hpcb2, hmb2, hx21_b2, hrb2⟩ := step_addi_nat_ex (off := 1) (regions := regions)
        (fetch_of_slice hslice (k := 22) (by rw [biCertTSqCode_length]; decide) hpcb1) hpcb1 (by decide)
        ((hrb1 .x21 (by decide)).trans ((hcsL .x21 (by decide)).trans ((hcsa7 .x21 (by decide) (by decide)).trans h21i))) (by decide)
      obtain ⟨si1, rb3, hpcsi1, hmsi1, hri1⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 23) (by rw [biCertTSqCode_length]; decide) hpcb2) hpcb2 (tsq_pcAt_jl myBase (by omega) (by decide) (by decide))
      have rpre := ((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7
      refine ⟨si1, (((ri.thenDo (GuardedRunsLe.of_exact rpre)).thenDo rlog).thenDo
          (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3))).mono (by omega) (by omega),
        hpcsi1, hmsi1.trans (hmb2.trans (hmb1.trans (hmsL.trans hma7))),
        (hri1 .x18).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcsL .x18 (by decide)).trans ((hcsa7 .x18 (by decide) (by decide)).trans h18i)))),
        (hri1 .x19).trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19 (by decide)).trans ((hcsL .x19 (by decide)).trans ((hcsa7 .x19 (by decide) (by decide)).trans h19i)))),
        (hri1 .x20).trans ((hrb2 .x20 (by decide)).trans ((hrb1 .x20 (by decide)).trans ((hcsL .x20 (by decide)).trans ((hcsa7 .x20 (by decide) (by decide)).trans h20i)))),
        (hri1 .x21).trans hx21_b2,
        by rw [hri1 .x22, hrb2 .x22 (by decide), hx22_b1, hcsL .x22 (by decide), hcsa7 .x22 (by decide) (by decide),
               h22i, hx10_sL, hDi_a7, bv64_add, Finset.sum_range_succ],
        fun r hr h1 h18 h19 h20 h21 h22 =>
          (hri1 r).trans ((hrb2 r h21).trans ((hrb1 r h22).trans ((hcsL r hr).trans ((hcsa7 r hr h1).trans (hcsi r hr h1 h18 h19 h20 h21 h22)))))⟩
  obtain ⟨sS, rsum, hpcsS, hmsS, h18S, h19S, h20S, h21S, h22S, hcsS⟩ := hsum m le_rfl
  -- Threshold computation (13 → 24..28)
  set S := ∑ t ∈ Finset.range m, log2Fp32 (D t)
  have hS_lt : S < m * (896 * 2 ^ 32) := by
    have hlt_t : ∀ t ∈ Finset.range m, log2Fp32 (D t) < 896 * 2 ^ 32 := fun t _ =>
      log2Fp32_lt_896 (getU_lt s0 (dEntryAddr sb t) 14)
    have hle_t : ∀ t ∈ Finset.range m, log2Fp32 (D t) + 1 ≤ 896 * 2 ^ 32 := fun t ht => hlt_t t ht
    have hs := Finset.sum_le_sum hle_t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, smul_eq_mul, smul_eq_mul] at hs
    omega
  have hS_lt64 : S < 2 ^ 64 := by
    have : m * (896 * 2 ^ 32) ≤ 65 * (896 * 2 ^ 32) := Nat.mul_le_mul_right _ hm65
    omega
  set avg := S / m
  have havg_lt : avg < 896 * 2 ^ 32 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hS_lt)
  obtain ⟨c0, rc0, hpcc0, hmc0, hrc0⟩ := step_bgeu_taken_ex (regions := regions)
    (fetch_of_slice hslice (k := 13) (by rw [biCertTSqCode_length]; decide) hpcsS) hpcsS (by rw [h21S, h20S]) (tsq_pcAt_br myBase (by omega) (by decide) (by decide))
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_divu_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [biCertTSqCode_length]; decide) hpcc0) hpcc0 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx6_c2, hrc2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by rw [biCertTSqCode_length]; decide) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx6_c3, hrc3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by rw [biCertTSqCode_length]; decide) hpcc2) hpcc2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx6_c4, hrc4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by rw [biCertTSqCode_length]; decide) hpcc3) hpcc3 (by decide)
  have h5_c4 : c4.getReg .x5 = BitVec.ofNat 64 avg := by
    rw [hrc4 .x5 (by decide), hrc3 .x5 (by decide), hrc2 .x5 (by decide), hx5_c1, hrc0 .x22, h22S, hrc0 .x20, h20S]
    have hmnz : BitVec.ofNat 64 m ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_eq hmnz, bv64_toNat_eq hS_lt64, bv64_toNat_eq (by omega : m < 2 ^ 64),
        bv64_toNat_eq (by omega : avg < 2 ^ 64)]
  have h6_c4 : c4.getReg .x6 = BitVec.ofNat 64 (384 * 2 ^ 32 + 1) := by
    rw [hx6_c4, hx6_c3, hx6_c2]; decide
  have hmc4 : c4.mem = q5.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans (hmc0.trans hmsS))))
  have hcsc4 : ∀ r, IsCalleeSaved r → c4.getReg r = sS.getReg r := fun r hr =>
    (hrc4 r (tsq_cs_ne hr).2.2.1).trans ((hrc3 r (tsq_cs_ne hr).2.2.1).trans
      ((hrc2 r (tsq_cs_ne hr).2.2.1).trans ((hrc1 r (tsq_cs_ne hr).2.1).trans (hrc0 r))))
  -- Branch to epilogue (89)
  have hto89 : ∃ sE : State, GuardedRunsLe regions image c4 sE 520000 520000 ∧
      sE.pc = pcAt (myBase + 89) ∧
      (∀ a, a < 2 ^ 64 → ¬(InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨
          InRange a (sb + OFF_DIVTMP + 48) (sb + OFF_DIVTMP + 432)) → rdW sE a = rdW q5 a) ∧
      sE.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
        sE.getReg r = s0.getReg r) ∧
      getU sE (sb + OFF_T_SQ) 2 = certifiedTSq m 384 D := by
    by_cases hsm : avg < 384 * 2 ^ 32 + 1
    · obtain ⟨u0, ru0, hpcu0, hmu0, hru0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by rw [biCertTSqCode_length]; decide) hpcc4) hpcc4
        (by rw [h5_c4, h6_c4, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; exact hsm)
      obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by rw [biCertTSqCode_length]; decide) hpcu0) hpcu0 (by decide)
      obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by rw [biCertTSqCode_length]; decide) hpcu1) hpcu1 (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hx5_u3, hru3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by rw [biCertTSqCode_length]; decide) hpcu2) hpcu2 (by decide)
      obtain ⟨u4, ru4, hpcu4, hmu4, hx6_u4, hru4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by rw [biCertTSqCode_length]; decide) hpcu3) hpcu3 (by decide)
      have h5_u4 : u4.getReg .x5 = BitVec.ofNat 64 (sb + OFF_T_SQ) := by
        rw [hru4 .x5 (by decide), hx5_u3, hru2 .x19 (by decide), hru1 .x19 (by decide), hru0 .x19,
            hcsc4 .x19 (by decide), h19S, hx5_u2, hx5_u1, tsq_lui_465, bv64_add]
      have ha0 : u4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_T_SQ + 8 * 0) := by
        rw [sext12_zero, BitVec.add_zero, h5_u4, Nat.mul_zero, Nat.add_zero]
      obtain ⟨u5, ru5, hpcu5, hw5, hf5, hru5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by rw [biCertTSqCode_length]; decide) hpcu4) hpcu4 htsq_buf (by decide) ha0
      have ha1 : u5.getReg .x5 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_T_SQ + 8 * 1) := by
        rw [hru5 .x5, h5_u4, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
      obtain ⟨u6, ru6, hpcu6, hw6, hf6, hru6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by rw [biCertTSqCode_length]; decide) hpcu5) hpcu5 htsq_buf (by decide) ha1
      obtain ⟨sE, ru7, hpcsE, hmsE, hru7⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by rw [biCertTSqCode_length]; decide) hpcu6) hpcu6
        (tsq_pcAt_jl myBase (by omega) (by decide) (by decide))
      have rbr := ((((((ru0.thenDo ru1).thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7
      refine ⟨sE, (GuardedRunsLe.of_exact rbr).mono (by omega) (by omega), hpcsE,
        fun a ha hn => by
          have : rdW sE a = rdW u6 a := by unfold rdW MachineState.getMem; rw [hmsE]
          rw [this, hf6 a ha (by unfold InRange at hn; omega), hf5 a ha (by unfold InRange at hn; omega)]
          unfold rdW MachineState.getMem; rw [hmu4, hmu3, hmu2, hmu1, hmu0, hmc4],
        (hru7 .x18).trans ((hru6 .x18).trans ((hru5 .x18).trans ((hru4 .x18 (by decide)).trans
          ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans
            ((hru0 .x18).trans ((hcsc4 .x18 (by decide)).trans h18S)))))))),
        fun r hr h1 h18 h19 h20 h21 h22 =>
          (hru7 r).trans ((hru6 r).trans ((hru5 r).trans ((hru4 r (tsq_cs_ne hr).2.2.1).trans
            ((hru3 r (tsq_cs_ne hr).2.1).trans ((hru2 r (tsq_cs_ne hr).2.1).trans ((hru1 r (tsq_cs_ne hr).2.1).trans
              ((hru0 r).trans ((hcsc4 r hr).trans (hcsS r hr h1 h18 h19 h20 h21 h22))))))))),
        ?_⟩
      unfold certifiedTSq; dsimp only; rw [if_pos hsm, getU_succ, getU_succ, getU_zero, Nat.zero_add,
        Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      have hr0 : rdW sE (sb + OFF_T_SQ + 8 * 0) = BitVec.ofNat 64 8 := by
        have : rdW sE (sb + OFF_T_SQ + 8 * 0) = rdW u6 (sb + OFF_T_SQ + 8 * 0) := by unfold rdW MachineState.getMem; rw [hmsE]
        rw [this, hf6 _ (by have := htsq_buf.lt_pow64; omega) (by omega), hw5, hx6_u4]; decide
      have hr1 : rdW sE (sb + OFF_T_SQ + 8 * 1) = 0#64 := by
        have : rdW sE (sb + OFF_T_SQ + 8 * 1) = rdW u6 (sb + OFF_T_SQ + 8 * 1) := by unfold rdW MachineState.getMem; rw [hmsE]
        rw [this, hw6, getReg_x0]
      rw [hr0, hr1]; decide
    · -- Main branch (28 → 36..88)
      set adj := avg - 384 * 2 ^ 32 - 1
      set E := adj / 2 ^ 32
      set F := adj % 2 ^ 32
      have hE_lt : E < 512 := by omega
      have hF_lt : F < 2 ^ 32 := Nat.mod_lt adj (by decide)
      obtain ⟨m0, rm0, hpcm0, hmm0, hrm0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by rw [biCertTSqCode_length]; decide) hpcc4) hpcc4
        (by rw [h5_c4, h6_c4, bv64_toNat_eq (by decide : 384 * 2 ^ 32 + 1 < 2 ^ 64), bv64_toNat_eq (by omega : avg < 2 ^ 64)]; omega) (tsq_pcAt_br myBase (by omega) (by decide) (by decide))
      obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by rw [biCertTSqCode_length]; decide) hpcm0) hpcm0 (by decide)
      obtain ⟨m2, rm2, hpcm2, hmm2, hx21_m2, hrm2⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by rw [biCertTSqCode_length]; decide) hpcm1) hpcm1 (by decide)
      obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by rw [biCertTSqCode_length]; decide) hpcm2) hpcm2 (by decide)
      obtain ⟨m4, rm4, hpcm4, hmm4, hx10_m4, hrm4⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by rw [biCertTSqCode_length]; decide) hpcm3) hpcm3 (by decide)
      obtain ⟨m5, rm5, hpcm5, hmm5, hx11_m5, hrm5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by rw [biCertTSqCode_length]; decide) hpcm4) hpcm4 (by decide)
      obtain ⟨m6, rm6, hpcm6, hmm6, hx1_m6, hrm6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by rw [biCertTSqCode_length]; decide) hpcm5) hpcm5
        (tsq_pcAt_jl_small (by omega) (by omega) (by omega)) (by decide)
      have h5_m1 : m1.getReg .x5 = BitVec.ofNat 64 adj := by
        rw [hx5_m1, hrm0 .x5, h5_c4, hrm0 .x6, h6_c4]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_eq (by decide : 384 * 2 ^ 32 + 1 < 2 ^ 64), bv64_toNat_eq (by omega : avg < 2 ^ 64), bv64_toNat_eq (by omega : adj < 2 ^ 64)]; omega
      have h21_m6 : m6.getReg .x21 = BitVec.ofNat 64 E := by
        rw [hrm6 .x21 (by decide), hrm5 .x21 (by decide), hrm4 .x21 (by decide), hrm3 .x21 (by decide), hx21_m2, h5_m1]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), show (32 : BitVec 6).toNat = 32 from rfl,
            Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
      have h10_m6 : m6.getReg .x10 = BitVec.ofNat 64 F := by
        rw [hrm6 .x10 (by decide), hrm5 .x10 (by decide), hx10_m4, hx10_m3, hrm2 .x5 (by decide), h5_m1]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega),
            show (32 : BitVec 6).toNat = 32 from rfl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
            bv64_toNat_eq (by omega)]
        have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]
        rw [h64, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by decide)]
      have h18_m6 : m6.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
        (hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans
          ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans
            ((hrm0 .x18).trans ((hcsc4 .x18 (by decide)).trans h18S)))))))
      have hexp_buf : BufOk regions image (sb + OFF_DIVTMP + 48) 10 true := by
        have h := hw_buf.sub (off := 6) (n := 10) (by decide)
        rwa [show sb + OFF_DIVTMP + 8 * 6 = sb + OFF_DIVTMP + 48 by omega] at h
      obtain ⟨sExp, rexp, hpcsExp, hmemsExp, hx10_exp, hcsExp⟩ :=
        biExp2Frac32_spec (ret := myBase + 42) hExp2 hB hbExp2 hexp_buf hF_lt (ret_lt_pow64_of_small (by omega)) hpcm6
          (by rw [hx1_m6, show myBase + 41 + 1 = myBase + 42 by omega]) h10_m6
          (by rw [hrm6 .x11 (by decide), hx11_m5, hrm4 .x18 (by decide), hrm3 .x18 (by decide),
                  hrm2 .x18 (by decide), hrm1 .x18 (by decide), hrm0 .x18, hcsc4 .x18 (by decide), h18S,
                  show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add])
      -- 42..45: save exp2Frac32 F in x22, zero buf[0..9] ++ den[0..8] (19 words at w+128)
      obtain ⟨z1, rz1, hpcz1, hmz1, hx22_z1, hrz1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by rw [biCertTSqCode_length]; decide) hpcsExp) hpcsExp (by decide)
      obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by rw [biCertTSqCode_length]; decide) hpcz1) hpcz1 (by decide)
      obtain ⟨z3, rz3, hpcz3, hmz3, hx11_z3, hrz3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by rw [biCertTSqCode_length]; decide) hpcz2) hpcz2 (by decide)
      obtain ⟨z4, rz4, hpcz4, hmz4, hx1_z4, hrz4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by rw [biCertTSqCode_length]; decide) hpcz3) hpcz3
        (tsq_pcAt_jl_small (by omega) (by omega) hB.hbZero) (by decide)
      have hzbuf : BufOk regions image (sb + OFF_DIVTMP + 128) 19 true := by
        have h := hw_buf.sub (off := 16) (n := 19) (by decide)
        rwa [show sb + OFF_DIVTMP + 8 * 16 = sb + OFF_DIVTMP + 128 by omega] at h
      obtain ⟨sZ, rzero, hpcsZ, hregZ, hmemZ, hZ_eq⟩ :=
        biZero_spec (ret := myBase + 46) hB.hZero hzbuf (by decide) (ret_lt_pow64_of_small (by omega)) hpcz4
          (by rw [hx1_z4, show myBase + 45 + 1 = myBase + 46 by omega])
          (by rw [hrz4 .x10 (by decide), hrz3 .x10 (by decide), hx10_z2, hrz1 .x18 (by decide), hcsExp .x18 (by decide),
                  h18_m6, show signExtend12 (128 : BitVec 12) = BitVec.ofNat 64 128 by decide, bv64_add])
          (by rw [hrz4 .x11 (by decide), hx11_z3]; decide)
      -- 46..50: num0 = GAMMA_NUM^2 * exp2Frac32 F into (x5=lo, x6=hi)
      obtain ⟨n1, rn1, hpcn1, hmn1, hx7_n1, hrn1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by rw [biCertTSqCode_length]; decide) hpcsZ) hpcsZ (by decide)
      obtain ⟨n2, rn2, hpcn2, hmn2, hx7_n2, hrn2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by rw [biCertTSqCode_length]; decide) hpcn1) hpcn1 (by decide)
      obtain ⟨n3, rn3, hpcn3, hmn3, hx7_n3, hrn3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by rw [biCertTSqCode_length]; decide) hpcn2) hpcn2 (by decide)
      obtain ⟨n4, rn4, hpcn4, hmn4, hx5_n4, hrn4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by rw [biCertTSqCode_length]; decide) hpcn3) hpcn3 (by decide)
      obtain ⟨n5, rn5, hpcn5, hmn5, hx6_n5, hrn5⟩ := step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by rw [biCertTSqCode_length]; decide) hpcn4) hpcn4 (by decide)
      have h7_n3 : n3.getReg .x7 = BitVec.ofNat 64 (GAMMA_NUM * GAMMA_NUM) := by
        rw [hx7_n3, hx7_n2, hx7_n1]; exact tsq_gamma_num_sq
      have h22_n3 : n3.getReg .x22 = BitVec.ofNat 64 (exp2Frac32 F) :=
        (hrn3 .x22 (by decide)).trans ((hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans
          ((hregZ .x22 (by decide)).trans ((hrz4 .x22 (by decide)).trans ((hrz3 .x22 (by decide)).trans
            ((hrz2 .x22 (by decide)).trans (hx22_z1.trans hx10_exp)))))))
      set lo := BitVec.ofNat 64 (GAMMA_NUM * GAMMA_NUM) * BitVec.ofNat 64 (exp2Frac32 F)
      set hi := rv64_mulhu (BitVec.ofNat 64 (GAMMA_NUM * GAMMA_NUM)) (BitVec.ofNat 64 (exp2Frac32 F))
      have hexp_lt : exp2Frac32 F < 2 ^ 64 := by
        have hr := exp2Frac32_le_rpow F
        have hlt1 : (F : ℝ) / (2 : ℝ) ^ 32 < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast hF_lt
        have hpow : (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt1
        have hB63 : (B63 : ℝ) = (2 : ℝ) ^ 63 := by unfold B63; norm_num
        have hr' : (exp2Frac32 F : ℝ) ≤ (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ 63 := by
          rw [← hB63]; exact (div_le_iff₀ (by rw [hB63]; positivity)).mp hr
        have hlt64 : (exp2Frac32 F : ℝ) < (2 : ℝ) ^ 64 := by
          calc (exp2Frac32 F : ℝ)
              ≤ (2 : ℝ) ^ ((F : ℝ) / (2 : ℝ) ^ 32) * (2 : ℝ) ^ 63 := hr'
            _ < (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ 63 := mul_lt_mul_of_pos_right hpow (by positivity)
            _ = (2 : ℝ) ^ 64 := by norm_num
        exact_mod_cast hlt64
      have hhi_lt44 : hi.toNat < 2 ^ 44 := by
        rw [rv64_mulhu_toNat, bv64_toNat_eq (by unfold GAMMA_NUM; decide), bv64_toNat_eq hexp_lt]
        have h1 : GAMMA_NUM * GAMMA_NUM < 2 ^ 44 := by unfold GAMMA_NUM; decide
        have h2 : GAMMA_NUM * GAMMA_NUM * exp2Frac32 F < 2 ^ 44 * 2 ^ 64 := Nat.mul_lt_mul'' h1 hexp_lt
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h2
      have hnum0_eq : lo.toNat + hi.toNat * 2 ^ 64 = (GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F := by
        rw [BitVec.toNat_mul, rv64_mulhu_toNat, bv64_toNat_eq (by unfold GAMMA_NUM; decide), bv64_toNat_eq hexp_lt]
        have := Nat.div_add_mod ((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F) (2 ^ 64); linarith
      have hmn5 : n5.mem = sZ.mem := hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1)))
      have hZ_w : ∀ j < 19, rdW sZ (sb + OFF_DIVTMP + 128 + 8 * j) = 0#64 := (getU_eq_zero_iff _ _ _).mp hZ_eq
      -- 51..69: place num0 * 2^E into buf[0..9]
      obtain ⟨sP, rpl, hpcsP, hmemP, hcsP, hbuf_eq⟩ :=
        tsq_shift_place_spec hslice mem hE_lt hhi_lt44
          (fun j hj => by have : rdW n5 (sb + OFF_DIVTMP + 128 + 8 * j) = rdW sZ (sb + OFF_DIVTMP + 128 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmn5]
                          rw [this]; exact hZ_w j (by omega))
          hpcn5
          (by rw [hrn5 .x5 (by decide), hx5_n4, h7_n3, h22_n3])
          (by rw [hx6_n5, hrn4 .x7 (by decide), h7_n3, hrn4 .x22 (by decide), h22_n3])
          ((hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans ((hrn3 .x18 (by decide)).trans
            ((hrn2 .x18 (by decide)).trans ((hrn1 .x18 (by decide)).trans ((hregZ .x18 (by decide)).trans
              ((hrz4 .x18 (by decide)).trans ((hrz3 .x18 (by decide)).trans ((hrz2 .x18 (by decide)).trans
                ((hrz1 .x18 (by decide)).trans ((hcsExp .x18 (by decide)).trans h18_m6)))))))))))
          ((hrn5 .x21 (by decide)).trans ((hrn4 .x21 (by decide)).trans ((hrn3 .x21 (by decide)).trans
            ((hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans ((hregZ .x21 (by decide)).trans
              ((hrz4 .x21 (by decide)).trans ((hrz3 .x21 (by decide)).trans ((hrz2 .x21 (by decide)).trans
                ((hrz1 .x21 (by decide)).trans ((hcsExp .x21 (by decide)).trans h21_m6)))))))))))
      -- 70..81: den[0] = 500000000000, biDivU(quot, rem, buf + 8, den, 9)
      obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 70) (by rw [biCertTSqCode_length]; decide) hpcsP) hpcsP (by decide)
      obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 71) (by rw [biCertTSqCode_length]; decide) hpcd1) hpcd1 (by decide)
      obtain ⟨d3, rd3, hpcd3, hmd3, hx6_d3, hrd3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 72) (by rw [biCertTSqCode_length]; decide) hpcd2) hpcd2 (by decide)
      obtain ⟨d4, rd4, hpcd4, hmd4, hx6_d4, hrd4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 73) (by rw [biCertTSqCode_length]; decide) hpcd3) hpcd3 (by decide)
      obtain ⟨d5, rd5, hpcd5, hmd5, hx5_d5, hrd5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 74) (by rw [biCertTSqCode_length]; decide) hpcd4) hpcd4 (by decide)
      have h18_sP : sP.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
        (hcsP .x18 (by decide)).trans ((hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans
          ((hrn3 .x18 (by decide)).trans ((hrn2 .x18 (by decide)).trans ((hrn1 .x18 (by decide)).trans
            ((hregZ .x18 (by decide)).trans ((hrz4 .x18 (by decide)).trans ((hrz3 .x18 (by decide)).trans
              ((hrz2 .x18 (by decide)).trans ((hrz1 .x18 (by decide)).trans ((hcsExp .x18 (by decide)).trans h18_m6)))))))))))
      have ha208 : d5.getReg .x18 + signExtend12 (208 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * 26) := by
        rw [hrd5 .x18 (by decide), hrd4 .x18 (by decide), hrd3 .x18 (by decide), hrd2 .x18 (by decide),
            hrd1 .x18 (by decide), h18_sP, show signExtend12 (208 : BitVec 12) = BitVec.ofNat 64 208 by decide, bv64_add]
      obtain ⟨d6, rd6, hpcd6, hwd6, hfd6, hrd6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 75) (by rw [biCertTSqCode_length]; decide) hpcd5) hpcd5 hw_buf (by decide) ha208
      obtain ⟨d7, rd7, hpcd7, hmd7, hx10_d7, hrd7⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 76) (by rw [biCertTSqCode_length]; decide) hpcd6) hpcd6 (by decide)
      obtain ⟨d8, rd8, hpcd8, hmd8, hx11_d8, hrd8⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 77) (by rw [biCertTSqCode_length]; decide) hpcd7) hpcd7 (by decide)
      obtain ⟨d9, rd9, hpcd9, hmd9, hx12_d9, hrd9⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 78) (by rw [biCertTSqCode_length]; decide) hpcd8) hpcd8 (by decide)
      obtain ⟨d10, rd10, hpcd10, hmd10, hx13_d10, hrd10⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 79) (by rw [biCertTSqCode_length]; decide) hpcd9) hpcd9 (by decide)
      obtain ⟨d11, rd11, hpcd11, hmd11, hx14_d11, hrd11⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 80) (by rw [biCertTSqCode_length]; decide) hpcd10) hpcd10 (by decide)
      obtain ⟨d12, rd12, hpcd12, hmd12, hx1_d12, hrd12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 81) (by rw [biCertTSqCode_length]; decide) hpcd11) hpcd11
        (tsq_pcAt_jl_small (by omega) (by omega) hB.hbDivU) (by decide)
      have hquot_buf : BufOk regions image (sb + OFF_DIVTMP + 280) 9 true := by
        have h := hw_buf.sub (off := 35) (n := 9) (by decide)
        rwa [show sb + OFF_DIVTMP + 8 * 35 = sb + OFF_DIVTMP + 280 by omega] at h
      have hrem_buf : BufOk regions image (sb + OFF_DIVTMP + 352) 10 true := by
        have h := hw_buf.sub (off := 44) (n := 10) (by decide)
        rwa [show sb + OFF_DIVTMP + 8 * 44 = sb + OFF_DIVTMP + 352 by omega] at h
      have hnum_buf : BufOk regions image (sb + OFF_DIVTMP + 136) 9 false := by
        have h := (hw_buf.sub (off := 17) (n := 9) (by decide)).toRead
        rwa [show sb + OFF_DIVTMP + 8 * 17 = sb + OFF_DIVTMP + 136 by omega] at h
      have hden_buf : BufOk regions image (sb + OFF_DIVTMP + 208) 9 false := by
        have h := (hw_buf.sub (off := 26) (n := 9) (by decide)).toRead
        rwa [show sb + OFF_DIVTMP + 8 * 26 = sb + OFF_DIVTMP + 208 by omega] at h
      have hmd12 : d12.mem = d6.mem := hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans hmd7))))
      have hden_val : getU d12 (sb + OFF_DIVTMP + 208) 9 = 500000000000 := by
        have hsp := getU_split_at d12 (sb + OFF_DIVTMP + 208) 9 1 (by decide)
        have hhi0 : getU d12 (sb + OFF_DIVTMP + 208 + 8 * 1) 8 = 0 :=
          (getU_eq_zero_iff _ _ _).mpr fun j hj => by
            have : rdW d12 (sb + OFF_DIVTMP + 208 + 8 * 1 + 8 * j) = rdW d6 (sb + OFF_DIVTMP + 208 + 8 * 1 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd12]
            rw [this, hfd6 _ (by have := hw_buf.lt_pow64; omega) (by omega)]
            have : rdW d5 (sb + OFF_DIVTMP + 208 + 8 * 1 + 8 * j) = rdW sP (sb + OFF_DIVTMP + 208 + 8 * 1 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd5, hmd4, hmd3, hmd2, hmd1]
            rw [this, hmemP _ (by have := hw_buf.lt_pow64; omega) (by omega)]
            have : rdW n5 (sb + OFF_DIVTMP + 208 + 8 * 1 + 8 * j) = rdW sZ (sb + OFF_DIVTMP + 208 + 8 * 1 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmn5]
            rw [this, show sb + OFF_DIVTMP + 208 + 8 * 1 + 8 * j = sb + OFF_DIVTMP + 128 + 8 * (11 + j) by omega]
            exact hZ_w (11 + j) (by omega)
        rw [hsp, show 9 - 1 = 8 by decide, hhi0, Nat.zero_mul, Nat.add_zero, getU_succ, getU_zero,
            Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
        have hr0 : rdW d12 (sb + OFF_DIVTMP + 208 + 8 * 0) = BitVec.ofNat 64 500000000000 := by
          have : rdW d12 (sb + OFF_DIVTMP + 208 + 8 * 0) = rdW d6 (sb + OFF_DIVTMP + 8 * 26) := by
            unfold rdW MachineState.getMem; rw [hmd12, show sb + OFF_DIVTMP + 208 + 8 * 0 = sb + OFF_DIVTMP + 8 * 26 by omega]
          rw [this, hwd6, hx5_d5, hrd4 .x5 (by decide), hrd3 .x5 (by decide), hx5_d2, hx5_d1, hx6_d4, hx6_d3]
          exact tsq_den500g
        rw [hr0]; decide
      have hnum_val : getU d12 (sb + OFF_DIVTMP + 136) 9 = ((GAMMA_NUM * GAMMA_NUM) * exp2Frac32 F * 2 ^ E) / 2 ^ 64 := by
        have h1 : getU d12 (sb + OFF_DIVTMP + 136) 9 = getU sP (sb + OFF_DIVTMP + 136) 9 :=
          getU_congr fun j hj => by
            have : rdW d12 (sb + OFF_DIVTMP + 136 + 8 * j) = rdW d6 (sb + OFF_DIVTMP + 136 + 8 * j) := by unfold rdW MachineState.getMem; rw [hmd12]
            rw [this, hfd6 _ (by have := hw_buf.lt_pow64; omega) (by omega)]
            unfold rdW MachineState.getMem; rw [hmd5, hmd4, hmd3, hmd2, hmd1]
        have hsp := getU_split_at sP (sb + OFF_DIVTMP + 128) 10 1 (by decide)
        rw [show sb + OFF_DIVTMP + 128 + 8 * 1 = sb + OFF_DIVTMP + 136 by omega, show 10 - 1 = 9 by decide,
            show 64 * 1 = 64 by decide, hbuf_eq, hnum0_eq] at hsp
        rw [h1, hsp, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
            Nat.div_eq_of_lt (getU_lt sP (sb + OFF_DIVTMP + 128) 1), Nat.zero_add]
      obtain ⟨sD, rdiv, hpcsD, hmemD, hregD, hq_val, _, _⟩ :=
        biDivU_spec (ret := myBase + 82) hB.hDivU hquot_buf hrem_buf hnum_buf hden_buf
          (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
          (by decide) (by decide) (by rw [hden_val]; decide) (ret_lt_pow64_of_small (by omega)) hpcd12
          (by rw [hx1_d12, show myBase + 81 + 1 = myBase + 82 by omega])
          (by rw [hrd12 .x10 (by decide), hrd11 .x10 (by decide), hrd10 .x10 (by decide), hrd9 .x10 (by decide),
                  hrd8 .x10 (by decide), hx10_d7, hrd6 .x18, hrd5 .x18 (by decide), hrd4 .x18 (by decide),
                  hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide), h18_sP,
                  show signExtend12 (280 : BitVec 12) = BitVec.ofNat 64 280 by decide, bv64_add])
          (by rw [hrd12 .x11 (by decide), hrd11 .x11 (by decide), hrd10 .x11 (by decide), hrd9 .x11 (by decide),
                  hx11_d8, hrd7 .x18 (by decide), hrd6 .x18, hrd5 .x18 (by decide), hrd4 .x18 (by decide),
                  hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide), h18_sP,
                  show signExtend12 (352 : BitVec 12) = BitVec.ofNat 64 352 by decide, bv64_add])
          (by rw [hrd12 .x12 (by decide), hrd11 .x12 (by decide), hrd10 .x12 (by decide), hx12_d9,
                  hrd8 .x18 (by decide), hrd7 .x18 (by decide), hrd6 .x18, hrd5 .x18 (by decide), hrd4 .x18 (by decide),
                  hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide), h18_sP,
                  show signExtend12 (136 : BitVec 12) = BitVec.ofNat 64 136 by decide, bv64_add])
          (by rw [hrd12 .x13 (by decide), hrd11 .x13 (by decide), hx13_d10, hrd9 .x18 (by decide),
                  hrd8 .x18 (by decide), hrd7 .x18 (by decide), hrd6 .x18, hrd5 .x18 (by decide), hrd4 .x18 (by decide),
                  hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide), h18_sP,
                  show signExtend12 (208 : BitVec 12) = BitVec.ofNat 64 208 by decide, bv64_add])
          (by rw [hrd12 .x14 (by decide), hx14_d11]; decide)
      -- 82..88: store quot[0..1] to OFF_T_SQ
      have hcsD : ∀ r, IsCalleeSaved r → r ≠ .x1 → sD.getReg r = sP.getReg r := fun r hr h1 =>
        (hregD r (tsq_cs_isDivPres hr)).trans ((hrd12 r h1).trans
          ((hrd11 r (tsq_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hrd10 r (tsq_cs_ne hr).2.2.2.2.2.2.2.1).trans
            ((hrd9 r (tsq_cs_ne hr).2.2.2.2.2.2.1).trans ((hrd8 r (tsq_cs_ne hr).2.2.2.2.2.1).trans
              ((hrd7 r (tsq_cs_ne hr).2.2.2.2.1).trans ((hrd6 r).trans ((hrd5 r (tsq_cs_ne hr).2.1).trans
                ((hrd4 r (tsq_cs_ne hr).2.2.1).trans ((hrd3 r (tsq_cs_ne hr).2.2.1).trans
                  ((hrd2 r (tsq_cs_ne hr).2.1).trans (hrd1 r (tsq_cs_ne hr).2.1))))))))))))
      have h18_sD : sD.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsD .x18 (by decide) (by decide)).trans h18_sP
      have h19_sD : sD.getReg .x19 = BitVec.ofNat 64 sb :=
        (hcsD .x19 (by decide) (by decide)).trans ((hcsP .x19 (by decide)).trans ((hrn5 .x19 (by decide)).trans
          ((hrn4 .x19 (by decide)).trans ((hrn3 .x19 (by decide)).trans ((hrn2 .x19 (by decide)).trans
            ((hrn1 .x19 (by decide)).trans ((hregZ .x19 (by decide)).trans ((hrz4 .x19 (by decide)).trans
              ((hrz3 .x19 (by decide)).trans ((hrz2 .x19 (by decide)).trans ((hrz1 .x19 (by decide)).trans
                ((hcsExp .x19 (by decide)).trans ((hrm6 .x19 (by decide)).trans ((hrm5 .x19 (by decide)).trans
                  ((hrm4 .x19 (by decide)).trans ((hrm3 .x19 (by decide)).trans ((hrm2 .x19 (by decide)).trans
                    ((hrm1 .x19 (by decide)).trans ((hrm0 .x19).trans ((hcsc4 .x19 (by decide)).trans h19S))))))))))))))))))))
      obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 82) (by rw [biCertTSqCode_length]; decide) hpcsD) hpcsD (by decide)
      obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 83) (by rw [biCertTSqCode_length]; decide) hpcf1) hpcf1 (by decide)
      obtain ⟨f3, rf3, hpcf3, hmf3, hx5_f3, hrf3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 84) (by rw [biCertTSqCode_length]; decide) hpcf2) hpcf2 (by decide)
      have ha280 : f3.getReg .x18 + signExtend12 (280 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * 35) := by
        rw [hrf3 .x18 (by decide), hrf2 .x18 (by decide), hrf1 .x18 (by decide), h18_sD,
            show signExtend12 (280 : BitVec 12) = BitVec.ofNat 64 280 by decide, bv64_add]
      obtain ⟨f4, rf4, hpcf4, hmf4, hx6_f4, hrf4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 85) (by rw [biCertTSqCode_length]; decide) hpcf3) hpcf3 hw_buf.toRead (by decide) ha280 (by decide)
      have ha288 : f4.getReg .x18 + signExtend12 (288 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * 36) := by
        rw [hrf4 .x18 (by decide), hrf3 .x18 (by decide), hrf2 .x18 (by decide), hrf1 .x18 (by decide), h18_sD,
            show signExtend12 (288 : BitVec 12) = BitVec.ofNat 64 288 by decide, bv64_add]
      obtain ⟨f5, rf5, hpcf5, hmf5, hx7_f5, hrf5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 86) (by rw [biCertTSqCode_length]; decide) hpcf4) hpcf4 hw_buf.toRead (by decide) ha288 (by decide)
      have h5_f5 : f5.getReg .x5 = BitVec.ofNat 64 (sb + OFF_T_SQ) := by
        rw [hrf5 .x5 (by decide), hrf4 .x5 (by decide), hx5_f3, hrf2 .x19 (by decide), hrf1 .x19 (by decide),
            h19_sD, hx5_f2, hx5_f1, tsq_lui_465, bv64_add]
      have ha_t0 : f5.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_T_SQ + 8 * 0) := by
        rw [sext12_zero, BitVec.add_zero, h5_f5, Nat.mul_zero, Nat.add_zero]
      obtain ⟨f6, rf6, hpcf6, hwf6, hff6, hrf6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 87) (by rw [biCertTSqCode_length]; decide) hpcf5) hpcf5 htsq_buf (by decide) ha_t0
      have ha_t1 : f6.getReg .x5 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_T_SQ + 8 * 1) := by
        rw [hrf6 .x5, h5_f5, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
      obtain ⟨sE, rf7, hpcsE, hwf7, hff7, hrf7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 88) (by rw [biCertTSqCode_length]; decide) hpcf6) hpcf6 htsq_buf (by decide) ha_t1
      have hT_eq : getU sE (sb + OFF_T_SQ) 2 = certifiedTSq m 384 D := by
        have hcert : certifiedTSq m 384 D = getU sD (sb + OFF_DIVTMP + 280) 9 := by
          unfold certifiedTSq; dsimp only; rw [if_neg hsm, hq_val, hnum_val, hden_val, gamma_den_sq_pow63, Nat.div_div_eq_div_mul]
        rw [hcert]
        have hsp := getU_split_at sD (sb + OFF_DIVTMP + 280) 9 2 (by decide)
        have hhi0 : getU sD (sb + OFF_DIVTMP + 280 + 8 * 2) 7 = 0 := by
          rw [← hcert, show 9 - 2 = 7 by decide] at hsp
          have : getU sD (sb + OFF_DIVTMP + 280 + 8 * 2) 7 * 2 ^ 128 < 2 ^ 128 := by omega
          by_contra hnz
          have : 2 ^ 128 ≤ getU sD (sb + OFF_DIVTMP + 280 + 8 * 2) 7 * 2 ^ 128 := Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [hsp, show 9 - 2 = 7 by decide, hhi0, Nat.zero_mul, Nat.add_zero, getU_succ, getU_succ, getU_zero,
            getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
        have hr0 : rdW sE (sb + OFF_T_SQ + 8 * 0) = rdW sD (sb + OFF_DIVTMP + 280 + 8 * 0) := by
          rw [hff7 _ (by have := htsq_buf.lt_pow64; omega) (by omega), hwf6, hrf5 .x6 (by decide), hx6_f4]
          unfold rdW MachineState.getMem; rw [hmf3, hmf2, hmf1, show sb + OFF_DIVTMP + 8 * 35 = sb + OFF_DIVTMP + 280 + 8 * 0 by omega]
        have hr1 : rdW sE (sb + OFF_T_SQ + 8 * 1) = rdW sD (sb + OFF_DIVTMP + 280 + 8 * 1) := by
          rw [hwf7, hrf6 .x7, hx7_f5]
          unfold rdW MachineState.getMem; rw [hmf4, hmf3, hmf2, hmf1, show sb + OFF_DIVTMP + 8 * 36 = sb + OFF_DIVTMP + 280 + 8 * 1 by omega]
        rw [hr0, hr1, Nat.mul_one, show sb + OFF_DIVTMP + 280 + 8 * 1 = sb + OFF_DIVTMP + 280 + 8 by omega]
        ring
      have rM1 := ((((((rm0.thenDo rm1).thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6)
      have rM2 := (((rz1.thenDo rz2).thenDo rz3).thenDo rz4)
      have rM3 := ((((rn1.thenDo rn2).thenDo rn3).thenDo rn4).thenDo rn5)
      have rM4 := (((((((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rd10).thenDo rd11).thenDo rd12)
      have rM5 := ((((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rf6).thenDo rf7)
      have rtot := (((((((((GuardedRunsLe.of_exact rM1).thenDo rexp).thenDo (GuardedRunsLe.of_exact rM2)).thenDo rzero).thenDo
        (GuardedRunsLe.of_exact rM3)).thenDo rpl).thenDo (GuardedRunsLe.of_exact rM4)).thenDo rdiv).thenDo
        (GuardedRunsLe.of_exact rM5))
      refine ⟨sE, rtot.mono (by omega) (by omega), hpcsE,
        fun a ha hn => by
          rw [hff7 a ha (by unfold InRange at hn; omega), hff6 a ha (by unfold InRange at hn; omega)]
          have : rdW f5 a = rdW sD a := by unfold rdW MachineState.getMem; rw [hmf5, hmf4, hmf3, hmf2, hmf1]
          rw [this, hmemD a ha (by unfold InRange at hn; omega) (by unfold InRange at hn; omega)]
          have : rdW d12 a = rdW d6 a := by unfold rdW MachineState.getMem; rw [hmd12]
          rw [this, hfd6 a ha (by unfold InRange at hn; omega)]
          have : rdW d5 a = rdW sP a := by unfold rdW MachineState.getMem; rw [hmd5, hmd4, hmd3, hmd2, hmd1]
          rw [this, hmemP a ha (by unfold InRange at hn; omega)]
          have : rdW n5 a = rdW sZ a := by unfold rdW MachineState.getMem; rw [hmn5]
          rw [this, hmemZ a ha (by unfold InRange at hn; omega)]
          have : rdW z4 a = rdW sExp a := by unfold rdW MachineState.getMem; rw [hmz4, hmz3, hmz2, hmz1]
          rw [this, hmemsExp a ha (by unfold InRange at hn; omega)]
          unfold rdW MachineState.getMem; rw [hmm6, hmm5, hmm4, hmm3, hmm2, hmm1, hmm0, hmc4],
        (hrf7 .x18).trans ((hrf6 .x18).trans ((hrf5 .x18 (by decide)).trans ((hrf4 .x18 (by decide)).trans
          ((hrf3 .x18 (by decide)).trans ((hrf2 .x18 (by decide)).trans ((hrf1 .x18 (by decide)).trans h18_sD)))))),
        fun r hr h1 h18 h19 h20 h21 h22 =>
          (hrf7 r).trans ((hrf6 r).trans ((hrf5 r (tsq_cs_ne hr).2.2.2.1).trans ((hrf4 r (tsq_cs_ne hr).2.2.1).trans
            ((hrf3 r (tsq_cs_ne hr).2.1).trans ((hrf2 r (tsq_cs_ne hr).2.1).trans ((hrf1 r (tsq_cs_ne hr).2.1).trans
              ((hcsD r hr h1).trans ((hcsP r hr).trans ((hrn5 r (tsq_cs_ne hr).2.2.1).trans
                ((hrn4 r (tsq_cs_ne hr).2.1).trans ((hrn3 r (tsq_cs_ne hr).2.2.2.1).trans
                  ((hrn2 r (tsq_cs_ne hr).2.2.2.1).trans ((hrn1 r (tsq_cs_ne hr).2.2.2.1).trans
                    ((hregZ r (tsq_cs_isNotTemp hr)).trans ((hrz4 r h1).trans
                      ((hrz3 r (tsq_cs_ne hr).2.2.2.2.2.1).trans ((hrz2 r (tsq_cs_ne hr).2.2.2.2.1).trans
                        ((hrz1 r h22).trans ((hcsExp r hr).trans ((hrm6 r h1).trans
                          ((hrm5 r (tsq_cs_ne hr).2.2.2.2.2.1).trans ((hrm4 r (tsq_cs_ne hr).2.2.2.2.1).trans
                            ((hrm3 r (tsq_cs_ne hr).2.2.2.2.1).trans ((hrm2 r h21).trans
                              ((hrm1 r (tsq_cs_ne hr).2.1).trans ((hrm0 r).trans
                                ((hcsc4 r hr).trans (hcsS r hr h1 h18 h19 h20 h21 h22)))))))))))))))))))))))))))),
        hT_eq⟩
  obtain ⟨sE, rbr, hpcsE, hmemsE, h18E, hcsE, hTE⟩ := hto89
  -- Epilogue (89..95)
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 89) (by rw [biCertTSqCode_length]; decide) hpcsE) hpcsE hw_buf.toRead (by decide) (by rw [h18E]; exact hs_a 0 (by decide) (by decide)) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx22_e2, hre2⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 90) (by rw [biCertTSqCode_length]; decide) hpce1) hpce1 hw_buf.toRead (by decide) (by rw [hre1 .x18 (by decide), h18E]; exact hs_a 40 (by decide) (by decide)) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx21_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 91) (by rw [biCertTSqCode_length]; decide) hpce2) hpce2 hw_buf.toRead (by decide) (by rw [hre2 .x18 (by decide), hre1 .x18 (by decide), h18E]; exact hs_a 32 (by decide) (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx20_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 92) (by rw [biCertTSqCode_length]; decide) hpce3) hpce3 hw_buf.toRead (by decide) (by rw [hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18E]; exact hs_a 24 (by decide) (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx19_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 93) (by rw [biCertTSqCode_length]; decide) hpce4) hpce4 hw_buf.toRead (by decide) (by rw [hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18E]; exact hs_a 16 (by decide) (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx18_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 94) (by rw [biCertTSqCode_length]; decide) hpce5) hpce5 hw_buf.toRead (by decide) (by rw [hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18E]; exact hs_a 8 (by decide) (by decide)) (by decide)
  let savedW : Nat → BitVec 64 := fun idx =>
    match idx with
    | 0 => pcAt ret
    | 1 => s0.getReg .x18
    | 2 => s0.getReg .x19
    | 3 => s0.getReg .x20
    | 4 => s0.getReg .x21
    | _ => s0.getReg .x22
  have hsave : ∀ idx < 6, rdW sE (sb + OFF_DIVTMP + 8 * idx) = savedW idx := fun idx hidx => by
    have hlt := hw_buf.lt_pow64
    rw [hmemsE _ (by omega) (by unfold InRange OFF_T_SQ OFF_DIVTMP; omega)]
    have : rdW q5 (sb + OFF_DIVTMP + 8 * idx) = rdW s6 (sb + OFF_DIVTMP + 8 * idx) := by unfold rdW MachineState.getMem; rw [hm_q5]
    rw [this]
    interval_cases idx
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hw1, hr_p1 .x1 (by decide), hra]; rfl
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hf3 _ (by omega) (by omega), hw2, hr1 .x18, hr_p1 .x18 (by decide)]; rfl
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega),
          hw3, hr2 .x19, hr1 .x19, hr_p1 .x19 (by decide)]; rfl
    · rw [hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hw4, hr3 .x20, hr2 .x20, hr1 .x20, hr_p1 .x20 (by decide)]; rfl
    · rw [hf6 _ (by omega) (by omega), hw5, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hr_p1 .x21 (by decide)]; rfl
    · rw [hw6, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hr_p1 .x22 (by decide)]; rfl
  have hx1_e6 : e6.getReg .x1 = pcAt ret := by
    rw [hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1, hsave 0 (by decide)]; rfl
  obtain ⟨sf, re7, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 95) (by rw [biCertTSqCode_length]; decide) hpce6) hpce6 hx1_e6 hret
  have hmfE : sf.mem = sE.mem := hmf.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))
  have rpro := (((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo ((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5)
  have rth := (((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4
  have repi := (((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7
  refine ⟨sf, (((((GuardedRunsLe.of_exact rpro).thenDo rsum).thenDo (GuardedRunsLe.of_exact rth)).thenDo rbr).thenDo
      (GuardedRunsLe.of_exact repi)).mono (by omega) (by omega),
    hpcf,
    fun a ha hnot => by
      have : rdW sf a = rdW sE a := by unfold rdW MachineState.getMem; rw [hmfE]
      rw [this, hmemsE a ha (fun h => hnot (by unfold CertTSqMod; unfold InRange at h ⊢; omega)),
          hmem_q5 a ha (by unfold CertTSqMod InRange at hnot; omega)],
    (fun r hr => by
      by_cases h1 : r = .x1
      · subst h1; rw [hrf .x1, hx1_e6, hra]
      · by_cases h18 : r = .x18
        · subst h18; rw [hrf .x18, hx18_e6]; have : rdW e5 (sb + OFF_DIVTMP + 8 * 1) = rdW sE (sb + OFF_DIVTMP + 8 * 1) := by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1]
          rw [this, hsave 1 (by decide)]; rfl
        · by_cases h19 : r = .x19
          · subst h19; rw [hrf .x19, hre6 .x19 (by decide), hx19_e5]; have : rdW e4 (sb + OFF_DIVTMP + 8 * 2) = rdW sE (sb + OFF_DIVTMP + 8 * 2) := by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1]
            rw [this, hsave 2 (by decide)]; rfl
          · by_cases h20 : r = .x20
            · subst h20; rw [hrf .x20, hre6 .x20 (by decide), hre5 .x20 (by decide), hx20_e4]; have : rdW e3 (sb + OFF_DIVTMP + 8 * 3) = rdW sE (sb + OFF_DIVTMP + 8 * 3) := by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]
              rw [this, hsave 3 (by decide)]; rfl
            · by_cases h21 : r = .x21
              · subst h21; rw [hrf .x21, hre6 .x21 (by decide), hre5 .x21 (by decide), hre4 .x21 (by decide), hx21_e3]; have : rdW e2 (sb + OFF_DIVTMP + 8 * 4) = rdW sE (sb + OFF_DIVTMP + 8 * 4) := by unfold rdW MachineState.getMem; rw [hme2, hme1]
                rw [this, hsave 4 (by decide)]; rfl
              · by_cases h22 : r = .x22
                · subst h22; rw [hrf .x22, hre6 .x22 (by decide), hre5 .x22 (by decide), hre4 .x22 (by decide), hre3 .x22 (by decide), hx22_e2]; have : rdW e1 (sb + OFF_DIVTMP + 8 * 5) = rdW sE (sb + OFF_DIVTMP + 8 * 5) := by unfold rdW MachineState.getMem; rw [hme1]
                  rw [this, hsave 5 (by decide)]; rfl
                · exact (hrf r).trans ((hre6 r h18).trans ((hre5 r h19).trans ((hre4 r h20).trans
                    ((hre3 r h21).trans ((hre2 r h22).trans ((hre1 r h1).trans (hcsE r hr h1 h18 h19 h20 h21 h22)))))))
    ),
    by have hgu : getU sf (sb + OFF_T_SQ) 2 = getU sE (sb + OFF_T_SQ) 2 :=
         getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmfE]
       rw [hgu]; exact hTE⟩

end Submission.Step0
