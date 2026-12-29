import Submission.Step0.Step0Log2
import Submission.Step0.Step1ExportMath

/-!
# Step 1 `kleinParams[0..m-1]` Exporter (`Step1ExportMeta`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, zero `.rodata`, preserving ALL `IsCalleeSaved`:
- **`fpExportKleinMetaCode`** (`146` instrs):
  1. Materializes `PI_136` (`14`-limb padded) and `LN2_SQ_128_CEIL << 38` (`3` limbs) in
     `[sb + OFF_DIVTMP + 64, sb + OFF_DIVTMP + 200)` via `li64Code` (zero `.rodata`!).
  2. For each `j < m`, computes:
     - `invSig2 = ((D[j] * PI_136) / 2^384) / s_top_sq` (`14 × 14 → 28` `biMulU`, drop 6 limbs, `11`-limb `biDivU`),
     - `m_j = (103 - Nat.log2 invSig2) / 2` (via `biLog2Fp`),
     - `cMaxFp = (LN2_SQ_128_CEIL * 2^38) / (invSig2 * 2^(2 * m_j)) + 3` (`3`-limb `biDivU`),
     and writes `(invSig2Lo, invSig2Hi, cMaxFp, m_j)` at `kleinParamAddr sb j` (`0x45C000 + 32 * j`).
  3. Connects directly to `step1_kleinParam_sound` (`#164/#168`) for `KleinSpec` & `Math.KleinND`!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Klein

-- =====================================================================
-- Section 1: Pure Bit-Vector Helpers & Scratch Constants
-- =====================================================================

private theorem meta_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem meta_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem meta_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem meta_cs_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lui_val_0B0_meta :
    ((BitVec.ofNat 20 0xB0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide

private theorem lui_val_465_meta :
    ((BitVec.ofNat 20 0x465).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 0x465000 := by decide

private theorem lui_val_053_meta :
    ((BitVec.ofNat 20 0x53).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide

private theorem lui_val_45C_meta :
    ((BitVec.ofNat 20 0x45C).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_KLEIN_PARAMS := by decide

private theorem add_465_m1912_meta :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1912)) = BitVec.ofNat 64 OFF_S_TOP_SQ := by decide

private theorem meta_log2Fp32_shr32 {x : Nat} (hx : x < 2 ^ 128) :
    (BitVec.ofNat 64 (log2Fp32 x) >>> (32 : BitVec 6).toNat) = BitVec.ofNat 64 (Nat.log2 x) := by
  have he : Nat.log2 x < 128 := by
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
  have hlt : log2Fp32 x < 2 ^ 64 := by unfold log2Fp32; dsimp only; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hlt, show (32 : BitVec 6).toNat = 32 from rfl,
      Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
  unfold log2Fp32; dsimp only; omega

/-- 2-limb unsigned left-shift by `1 ≤ sh ≤ 26` when `val * 2^sh < 2^128` (`hi < 2^(64 - sh)`). -/
private theorem meta_shl2_exact {lo hi : BitVec 64} {sh : Nat} (hsh1 : 1 ≤ sh) (hsh26 : sh ≤ 26)
    (hhi_lt : hi.toNat * 2 ^ sh < 2 ^ 64) :
    let d0 := lo <<< sh
    let d1 := (hi <<< sh) ||| (lo >>> (64 - sh))
    d0.toNat + d1.toNat * 2 ^ 64 = (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ sh := by
  intro d0 d1
  have hlo := lo.isLt; have hhi := hi.isLt
  have hd0 : d0.toNat = (lo.toNat * 2 ^ sh) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hhi_s : (hi <<< sh).toNat = hi.toNat * 2 ^ sh := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hhi_lt]
  have hlo_r : (lo >>> (64 - sh)).toNat = lo.toNat / 2 ^ (64 - sh) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlo_r_lt : lo.toNat / 2 ^ (64 - sh) < 2 ^ sh := by
    have hp : 2 ^ sh * 2 ^ (64 - sh) = 2 ^ 64 := by rw [← Nat.pow_add, show sh + (64 - sh) = 64 by omega]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (hp ▸ hlo)
  have hd1 : d1.toNat = hi.toNat * 2 ^ sh + lo.toNat / 2 ^ (64 - sh) := by
    rw [BitVec.toNat_or, hhi_s, hlo_r]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_or, Nat.mul_comm hi.toNat, Nat.testBit_two_pow_mul_add _ hlo_r_lt]
    by_cases ht : t < sh
    · rw [if_pos ht, show (2 ^ sh * hi.toNat).testBit t = false from by
        rw [Nat.testBit_two_pow_mul]; simp only [show ¬(sh ≤ t) by omega, decide_false, Bool.false_and], Bool.false_or]
    · rw [if_neg ht, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo_r_lt (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_two_pow_mul]; simp only [show sh ≤ t by omega, decide_true, Bool.true_and, Bool.or_false]
  have hlo_split : lo.toNat * 2 ^ sh = (lo.toNat * 2 ^ sh) % 2 ^ 64 + (lo.toNat / 2 ^ (64 - sh)) * 2 ^ 64 := by
    have hdm := Nat.div_add_mod (lo.toNat * 2 ^ sh) (2 ^ 64)
    have hq_eq : (lo.toNat * 2 ^ sh) / 2 ^ 64 = lo.toNat / 2 ^ (64 - sh) := by
      have hp : 2 ^ 64 = 2 ^ (64 - sh) * 2 ^ sh := by rw [← Nat.pow_add, show 64 - sh + sh = 64 by omega]
      rw [hp, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
    rw [hq_eq] at hdm; linarith
  rw [hd0, hd1]; linarith

-- =====================================================================
-- Section 2: `fpExportKleinMetaCode` (`146` instrs, 4 clean sub-blocks)
-- =====================================================================

/-- Sub-block 1 `[0..26]` (`27` instrs): save `ra, x18..x23`, zero `[w+64, w+288)`, copy `s_top_sq` to `den1Buf[0..1]`, init pointers. -/
def metaPrologueCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0xB0))             -- 0:  0xB0000
  , .base (.ADD  .x5  .x10 .x5)                            -- 1:  w = sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (0  : BitVec 12))               -- 2:  save ra
  , .base (.SD   .x5  .x18 (8  : BitVec 12))               -- 3:  save x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))               -- 4:  save x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))               -- 5:  save x20
  , .base (.SD   .x5  .x21 (32 : BitVec 12))               -- 6:  save x21
  , .base (.SD   .x5  .x22 (40 : BitVec 12))               -- 7:  save x22
  , .base (.SD   .x5  .x23 (48 : BitVec 12))               -- 8:  save x23
  , .base (.ADDI .x18 .x5  (0  : BitVec 12))               -- 9:  x18 = w
  , .base (.ADDI .x19 .x10 (0  : BitVec 12))               -- 10: x19 = sb
  , .base (.ADDI .x20 .x11 (0  : BitVec 12))               -- 11: x20 = m
  , .base (.ADDI .x10 .x18 (64 : BitVec 12))               -- 12: w + 64
  , .base (.ADDI .x11 .x0  (28 : BitVec 12))               -- 13: 28 words (piBuf+ln2Buf+den1Buf)
  , .base (.JAL  .x1  (relJalOff (myBase + 14) B.bZero))   -- 14: call biZero(w+64, 28)
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))             -- 15: 0x465000
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1912)))      -- 16: OFF_S_TOP_SQ
  , .base (.ADD  .x5  .x19 .x5)                            -- 17: sb + OFF_S_TOP_SQ
  , .base (.LD   .x6  .x5  (0  : BitVec 12))               -- 18: s_top_sq[0]
  , .base (.LD   .x7  .x5  (8  : BitVec 12))               -- 19: s_top_sq[1]
  , .base (.SD   .x18 .x6  (200 : BitVec 12))              -- 20: den1Buf[0]
  , .base (.SD   .x18 .x7  (208 : BitVec 12))              -- 21: den1Buf[1]
  , .base (.LUI  .x21 (BitVec.ofNat 20 0x53))              -- 22: 0x53000
  , .base (.ADD  .x21 .x19 .x21)                           -- 23: x21 = dPtr = sb + OFF_D
  , .base (.LUI  .x22 (BitVec.ofNat 20 0x45C))             -- 24: 0x45C000
  , .base (.ADD  .x22 .x19 .x22)                           -- 25: x22 = pPtr = sb + OFF_KLEIN_PARAMS
  , .base (.ADDI .x23 .x0  (0  : BitVec 12))               -- 26: x23 = j = 0
  ]

/-- Sub-block 2 `[27..88]` (`62` instrs): materialize `PI_136` at `w+64..88` and `LN2_SQ_128_CEIL << 38` at `w+176..200`. -/
def metaConstsCode : List Instruction :=
  li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4) ++ [ .base (.SD .x18 .x5 (64  : BitVec 12)) ] ++
  li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313) ++ [ .base (.SD .x18 .x5 (72  : BitVec 12)) ] ++
  [ .base (.ADDI .x5 .x0 (804 : BitVec 12)), .base (.SD .x18 .x5 (80 : BitVec 12)) ] ++
  li64Code .x5 (BitVec.ofNat 64 0x735fcac000000000) ++ [ .base (.SD .x18 .x5 (176 : BitVec 12)) ] ++
  li64Code .x5 (BitVec.ofNat 64 0xc58ea86f16b06ec9) ++ [ .base (.SD .x18 .x5 (184 : BitVec 12)) ] ++
  li64Code .x5 (BitVec.ofNat 64 0x1ebfbdff82)       ++ [ .base (.SD .x18 .x5 (192 : BitVec 12)) ]

/-- Sub-block 3 `[89..137]` (`49` instrs): main coordinate loop `j = 0 .. m - 1`. -/
def metaLoopCode (myBase bLog2 : Nat) (B : Step0LeafBases) : List Instruction :=
  [ .base (.BGEU .x23 .x20 (relBranchOff 0 49))            -- 0:  if j >= m goto epilogue (myBase + 138)
  -- Step A: biMulU(prodBuf=w+288, dPtr, piBuf=w+64, 14) [1..5]
  , .base (.ADDI .x10 .x18 (288 : BitVec 12))              -- 1:  prodBuf
  , .base (.ADDI .x11 .x21 (0   : BitVec 12))              -- 2:  dPtr
  , .base (.ADDI .x12 .x18 (64  : BitVec 12))              -- 3:  piBuf
  , .base (.ADDI .x13 .x0  (14  : BitVec 12))              -- 4:  L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 94) B.bMulU))   -- 5:  call biMulU
  -- Step B: biDivU(quot1=w+512, rem1=w+600, num1=w+336, den1=w+200, 11) [6..11]
  , .base (.ADDI .x10 .x18 (512 : BitVec 12))              -- 6:  quot1Buf
  , .base (.ADDI .x11 .x18 (600 : BitVec 12))              -- 7:  rem1Buf
  , .base (.ADDI .x12 .x18 (336 : BitVec 12))              -- 8:  prodBuf + 48
  , .base (.ADDI .x13 .x18 (200 : BitVec 12))              -- 9:  den1Buf
  , .base (.ADDI .x14 .x0  (11  : BitVec 12))              -- 10: L = 11
  , .base (.JAL  .x1  (relJalOff (myBase + 100) B.bDivU))  -- 11: call biDivU
  -- Step C: biLog2Fp(quot1=w+512, 2) [12..14]
  , .base (.ADDI .x10 .x18 (512 : BitVec 12))              -- 12: quot1Buf
  , .base (.ADDI .x11 .x0  (2   : BitVec 12))              -- 13: L = 2
  , .base (.JAL  .x1  (relJalOff (myBase + 103) bLog2))    -- 14: call biLog2Fp
  -- Step D: m_j, store (invSig2Lo, invSig2Hi, _, m_j), build den2Buf = invSig2 << (2*m_j) [15..35]
  , .base (.SRLI .x5  .x10 (32  : BitVec 6))               -- 15: lg = Nat.log2 invSig2
  , .base (.ADDI .x6  .x0  (103 : BitVec 12))              -- 16: 103
  , .base (.SUB  .x5  .x6  .x5)                            -- 17: 103 - lg
  , .base (.SRLI .x5  .x5  (1   : BitVec 6))               -- 18: m_j = (103 - lg) / 2
  , .base (.SD   .x22 .x5  (24  : BitVec 12))              -- 19: pPtr[3] = m_j
  , .base (.LD   .x6  .x18 (512 : BitVec 12))              -- 20: lo = invSig2Lo
  , .base (.LD   .x7  .x18 (520 : BitVec 12))              -- 21: hi = invSig2Hi
  , .base (.SD   .x22 .x6  (0   : BitVec 12))              -- 22: pPtr[0] = invSig2Lo
  , .base (.SD   .x22 .x7  (8   : BitVec 12))              -- 23: pPtr[1] = invSig2Hi
  , .base (.SLLI .x5  .x5  (1   : BitVec 6))               -- 24: sh = 2 * m_j
  , .base (.BEQ  .x5  .x0  (relBranchOff 25 33))           -- 25: if sh == 0 goto 33
  , .base (.ADDI .x10 .x0  (64  : BitVec 12))              -- 26: 64
  , .base (.SUB  .x10 .x10 .x5)                            -- 27: 64 - sh
  , .base (.SLL  .x11 .x6  .x5)                            -- 28: d0 = lo <<< sh
  , .base (.SLL  .x12 .x7  .x5)                            -- 29: hi <<< sh
  , .base (.SRL  .x13 .x6  .x10)                           -- 30: lo >>> (64 - sh)
  , .base (.OR   .x7  .x12 .x13)                           -- 31: d1
  , .base (.ADDI .x6  .x11 (0   : BitVec 12))              -- 32: d0
  , .base (.SD   .x18 .x6  (696 : BitVec 12))              -- 33: den2Buf[0]
  , .base (.SD   .x18 .x7  (704 : BitVec 12))              -- 34: den2Buf[1]
  , .base (.SD   .x18 .x0  (712 : BitVec 12))              -- 35: den2Buf[2] = 0
  -- Step E: biDivU(quot2=w+720, rem2=w+744, ln2=w+176, den2=w+696, 3) [36..41]
  , .base (.ADDI .x10 .x18 (720 : BitVec 12))              -- 36: quot2Buf
  , .base (.ADDI .x11 .x18 (744 : BitVec 12))              -- 37: rem2Buf
  , .base (.ADDI .x12 .x18 (176 : BitVec 12))              -- 38: ln2Buf
  , .base (.ADDI .x13 .x18 (696 : BitVec 12))              -- 39: den2Buf
  , .base (.ADDI .x14 .x0  (3   : BitVec 12))              -- 40: L = 3
  , .base (.JAL  .x1  (relJalOff (myBase + 130) B.bDivU))  -- 41: call biDivU
  -- Step F: cMaxFp = quot2[0] + 3, store pPtr[2], advance & loop [42..48]
  , .base (.LD   .x5  .x18 (720 : BitVec 12))              -- 42: q2
  , .base (.ADDI .x5  .x5  (3   : BitVec 12))              -- 43: cMaxFp = q2 + 3
  , .base (.SD   .x22 .x5  (16  : BitVec 12))              -- 44: pPtr[2] = cMaxFp
  , .base (.ADDI .x21 .x21 (112 : BitVec 12))              -- 45: dPtr += 112
  , .base (.ADDI .x22 .x22 (32  : BitVec 12))              -- 46: pPtr += 32
  , .base (.ADDI .x23 .x23 (1   : BitVec 12))              -- 47: j += 1
  , .base (.JAL  .x0  (relJalOff 48 0))                    -- 48: goto 0
  ]

/-- Sub-block 4 `[138..145]` (`8` instrs): restore `ra, x19..x23`, then `x18` last, `ret`. -/
def metaEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x18 (0  : BitVec 12))               -- 0: restore ra
  , .base (.LD   .x19 .x18 (16 : BitVec 12))               -- 1: restore x19
  , .base (.LD   .x20 .x18 (24 : BitVec 12))               -- 2: restore x20
  , .base (.LD   .x21 .x18 (32 : BitVec 12))               -- 3: restore x21
  , .base (.LD   .x22 .x18 (40 : BitVec 12))               -- 4: restore x22
  , .base (.LD   .x23 .x18 (48 : BitVec 12))               -- 5: restore x23
  , .base (.LD   .x18 .x18 (8  : BitVec 12))               -- 6: restore x18 (last!)
  , .base (.JALR .x0  .x1  (0  : BitVec 12))               -- 7: ret
  ]

/-- Complete relocatable `kleinParams[0..m-1]` exporter (`146` instrs, zero `.rodata`). -/
def fpExportKleinMetaCode (myBase bLog2 : Nat) (B : Step0LeafBases) : List Instruction :=
  metaPrologueCode myBase B ++ metaConstsCode ++ metaLoopCode myBase bLog2 B ++ metaEpilogueCode

private theorem metaPrologueCode_len (myBase : Nat) (B : Step0LeafBases) : (metaPrologueCode myBase B).length = 27 := rfl
private theorem metaConstsCode_len : metaConstsCode.length = 62 := by
  unfold metaConstsCode; simp only [List.length_append, List.length_cons, List.length_nil]
  rfl
private theorem metaLoopCode_len (myBase bLog2 : Nat) (B : Step0LeafBases) : (metaLoopCode myBase bLog2 B).length = 49 := rfl
private theorem metaEpilogueCode_len : metaEpilogueCode.length = 8 := rfl

theorem fpExportKleinMetaCode_length (myBase bLog2 : Nat) (B : Step0LeafBases) :
    (fpExportKleinMetaCode myBase bLog2 B).length = 146 := by
  unfold fpExportKleinMetaCode
  simp only [List.length_append, metaPrologueCode_len, metaConstsCode_len, metaLoopCode_len, metaEpilogueCode_len]

theorem fpExportKleinMetaCode_encodable {myBase bLog2 : Nat} {B : Step0LeafBases}
    (hmy : myBase + 146 < 2 ^ 17) (hbLog2 : bLog2 < 2 ^ 17)
    (hbZ : B.bZero < 2 ^ 17) (hbM : B.bMulU < 2 ^ 17) (hbD : B.bDivU < 2 ^ 17) :
    (fpExportKleinMetaCode myBase bLog2 B).all isEncodable = true := by
  clear hmy hbLog2 hbZ hbM hbD
  unfold fpExportKleinMetaCode
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by decide⟩
  · simp only [metaPrologueCode, List.all_cons, List.all_nil, Bool.and_true,
      isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl
  · unfold metaConstsCode
    simp only [List.all_append, Bool.and_eq_true, li64Code_encodable, true_and, and_true]; decide
  · simp only [metaLoopCode, List.all_cons, List.all_nil, Bool.and_true,
      isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl

-- O(1) sub-slice extractors:
private theorem slice_meta_prol {image : Image} {myBase bLog2 : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpExportKleinMetaCode myBase bLog2 B)) :
    SliceAt image myBase (metaPrologueCode myBase B) := h.left.left.left

private theorem slice_meta_consts {image : Image} {myBase bLog2 : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpExportKleinMetaCode myBase bLog2 B)) :
    SliceAt image (myBase + 27) metaConstsCode := by
  have h1 := h.left.left.right; rwa [metaPrologueCode_len] at h1

private theorem slice_meta_loop {image : Image} {myBase bLog2 : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpExportKleinMetaCode myBase bLog2 B)) :
    SliceAt image (myBase + 89) (metaLoopCode myBase bLog2 B) := by
  have h1 := h.left.right
  simp only [List.length_append, metaPrologueCode_len, metaConstsCode_len] at h1; exact h1

private theorem slice_meta_epil {image : Image} {myBase bLog2 : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpExportKleinMetaCode myBase bLog2 B)) :
    SliceAt image (myBase + 138) metaEpilogueCode := by
  have h1 := h.right
  simp only [List.length_append, metaPrologueCode_len, metaConstsCode_len, metaLoopCode_len] at h1; exact h1

/-- Writable region for `fpExportKleinMetaCode`. -/
def ExportMetaMod (sb m a : Nat) : Prop :=
  InRange a (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 776) ∨
  InRange a (sb + OFF_KLEIN_PARAMS) (sb + OFF_KLEIN_PARAMS + 32 * m)

/-- Pure `KleinCoordParam` computed for coordinate `j` from `D_j` and `sTopSq`. -/
def step1KleinParam (Dj sTopSq : Nat) : KleinCoordParam :=
  let N := ((Dj * PI_136) / 2 ^ 384) / sTopSq
  let m_j := min 13 ((103 - Nat.log2 N) / 2)
  let cMax := (LN2_SQ_128_CEIL * 2 ^ 38) / (N * 2 ^ (2 * m_j)) + 3
  { invSig2Lo := BitVec.ofNat 64 N
    invSig2Hi := BitVec.ofNat 64 (N / 2 ^ 64)
    cMaxFp    := BitVec.ofNat 64 cMax
    m_j       := m_j
    hm_j      := Nat.min_le_left 13 _ }

-- =====================================================================
-- Section 3: Modular Sub-Block Specifications (Each ≤ 20 RV64IM Steps!)
-- =====================================================================

/-- Sub-block 2 (`metaConstsCode`, 62 instrs = 62 cycles): populates `PI_136` at `w+64` (`14` limbs)
and `LN2_SQ_128_CEIL * 2^38` at `w+176` (`3` limbs), touching ONLY `[w+64, w+88) ∪ [w+176, w+200)`. -/
private theorem metaConsts_spec {regions : MemoryRegions} {image : Image}
    {base sb : Nat} {s0 : State}
    (hslice : SliceAt image base metaConstsCode)
    (mem : Step0Mem regions image sb)
    (hpc : s0.pc = pcAt base)
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP))
    (hpi_hi0 : ∀ i, 3 ≤ i → i < 14 → rdW s0 (sb + OFF_DIVTMP + 64 + 8 * i) = 0#64) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf 62 62 ∧
      sf.pc = pcAt (base + 62) ∧
      (∀ r, r ≠ .x5 → sf.getReg r = s0.getReg r) ∧
      (∀ a, a < 2 ^ 64 →
        (a + 8 ≤ sb + OFF_DIVTMP + 64 ∨ sb + OFF_DIVTMP + 88 ≤ a) →
        (a + 8 ≤ sb + OFF_DIVTMP + 176 ∨ sb + OFF_DIVTMP + 200 ≤ a) →
        rdW sf a = rdW s0 a) ∧
      getU sf (sb + OFF_DIVTMP + 64) 14 = PI_136 ∧
      getU sf (sb + OFF_DIVTMP + 176) 3 = LN2_SQ_128_CEIL * 2 ^ 38 := by
  have hw_buf : BufOk regions image (sb + OFF_DIVTMP) 97 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have hlt := hw_buf.lt_pow64
  have hli1 : SliceAt image base (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)) :=
    hslice.left.left.left.left.left.left.left.left.left.left
  have hsd1 : SliceAt image (base + 11) [.base (.SD .x18 .x5 (64 : BitVec 12))] := by
    have h := hslice.left.left.left.left.left.left.left.left.left.right
    rwa [show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl] at h
  have hli2 : SliceAt image (base + 12) (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)) := by
    have h := hslice.left.left.left.left.left.left.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl] at h; exact h
  have hsd2 : SliceAt image (base + 23) [.base (.SD .x18 .x5 (72 : BitVec 12))] := by
    have h := hslice.left.left.left.left.left.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)).length = 11 from rfl] at h; exact h
  have hpi2 : SliceAt image (base + 24) [.base (.ADDI .x5 .x0 (804 : BitVec 12)), .base (.SD .x18 .x5 (80 : BitVec 12))] := by
    have h := hslice.left.left.left.left.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)).length = 11 from rfl] at h; exact h
  have hli3 : SliceAt image (base + 26) (li64Code .x5 (BitVec.ofNat 64 0x735fcac000000000)) := by
    have h := hslice.left.left.left.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)).length = 11 from rfl] at h; exact h
  have hsd3 : SliceAt image (base + 37) [.base (.SD .x18 .x5 (176 : BitVec 12))] := by
    have h := hslice.left.left.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x735fcac000000000)).length = 11 from rfl] at h; exact h
  have hli4 : SliceAt image (base + 38) (li64Code .x5 (BitVec.ofNat 64 0xc58ea86f16b06ec9)) := by
    have h := hslice.left.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x735fcac000000000)).length = 11 from rfl] at h; exact h
  have hsd4 : SliceAt image (base + 49) [.base (.SD .x18 .x5 (184 : BitVec 12))] := by
    have h := hslice.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x735fcac000000000)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0xc58ea86f16b06ec9)).length = 11 from rfl] at h; exact h
  have hli5 : SliceAt image (base + 50) (li64Code .x5 (BitVec.ofNat 64 0x1ebfbdff82)) := by
    have h := hslice.left.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x735fcac000000000)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0xc58ea86f16b06ec9)).length = 11 from rfl] at h; exact h
  have hsd5 : SliceAt image (base + 61) [.base (.SD .x18 .x5 (192 : BitVec 12))] := by
    have h := hslice.right
    simp only [List.length_append, List.length_cons, List.length_nil,
      show (li64Code .x5 (BitVec.ofNat 64 0x198a2e03707344a4)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x3f6a8885a308d313)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x735fcac000000000)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0xc58ea86f16b06ec9)).length = 11 from rfl,
      show (li64Code .x5 (BitVec.ofNat 64 0x1ebfbdff82)).length = 11 from rfl] at h; exact h
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := li64_spec (by decide) _ hli1 hpc
  obtain ⟨a2, ra2, hpca2, hwa2, hfa2, hra2⟩ := step_sd_buf_ex (regions := regions) (i := 8)
    (fetch_of_slice hsd1 (k := 0) (by decide) hpca1) hpca1 hw_buf (by decide)
    (by rw [hra1 .x18 (by decide), hx18, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide, bv64_add])
  obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := li64_spec (by decide) _ hli2 hpca2
  obtain ⟨b2, rb2, hpcb2, hwb2, hfb2, hrb2⟩ := step_sd_buf_ex (regions := regions) (i := 9)
    (fetch_of_slice hsd2 (k := 0) (by decide) hpcb1) hpcb1 hw_buf (by decide)
    (by rw [hrb1 .x18 (by decide), hra2 .x18, hra1 .x18 (by decide), hx18,
            show signExtend12 (72 : BitVec 12) = BitVec.ofNat 64 72 by decide, bv64_add])
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_li12_ex (regions := regions)
    (fetch_of_slice hpi2 (k := 0) (by decide) hpcb2) hpcb2 (by decide)
  obtain ⟨c2, rc2, hpcc2, hwc2, hfc2, hrc2⟩ := step_sd_buf_ex (regions := regions) (i := 10)
    (fetch_of_slice hpi2 (k := 1) (by decide) hpcc1) hpcc1 hw_buf (by decide)
    (by rw [hrc1 .x18 (by decide), hrb2 .x18, hrb1 .x18 (by decide), hra2 .x18, hra1 .x18 (by decide), hx18,
            show signExtend12 (80 : BitVec 12) = BitVec.ofNat 64 80 by decide, bv64_add])
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := li64_spec (by decide) _ hli3 hpcc2
  obtain ⟨d2, rd2, hpcd2, hwd2, hfd2, hrd2⟩ := step_sd_buf_ex (regions := regions) (i := 22)
    (fetch_of_slice hsd3 (k := 0) (by decide) hpcd1) hpcd1 hw_buf (by decide)
    (by rw [hrd1 .x18 (by decide), hrc2 .x18, hrc1 .x18 (by decide), hrb2 .x18, hrb1 .x18 (by decide),
            hra2 .x18, hra1 .x18 (by decide), hx18,
            show signExtend12 (176 : BitVec 12) = BitVec.ofNat 64 176 by decide, bv64_add])
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := li64_spec (by decide) _ hli4 hpcd2
  obtain ⟨e2, re2, hpce2, hwe2, hfe2, hre2⟩ := step_sd_buf_ex (regions := regions) (i := 23)
    (fetch_of_slice hsd4 (k := 0) (by decide) hpce1) hpce1 hw_buf (by decide)
    (by rw [hre1 .x18 (by decide), hrd2 .x18, hrd1 .x18 (by decide), hrc2 .x18, hrc1 .x18 (by decide),
            hrb2 .x18, hrb1 .x18 (by decide), hra2 .x18, hra1 .x18 (by decide), hx18,
            show signExtend12 (184 : BitVec 12) = BitVec.ofNat 64 184 by decide, bv64_add])
  obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := li64_spec (by decide) _ hli5 hpce2
  obtain ⟨sf, rf2, hpcf2, hwf2, hff2, hrf2⟩ := step_sd_buf_ex (regions := regions) (i := 24)
    (fetch_of_slice hsd5 (k := 0) (by decide) hpcf1) hpcf1 hw_buf (by decide)
    (by rw [hrf1 .x18 (by decide), hre2 .x18, hre1 .x18 (by decide), hrd2 .x18, hrd1 .x18 (by decide),
            hrc2 .x18, hrc1 .x18 (by decide), hrb2 .x18, hrb1 .x18 (by decide), hra2 .x18, hra1 .x18 (by decide), hx18,
            show signExtend12 (192 : BitVec 12) = BitVec.ofNat 64 192 by decide, bv64_add])
  have hfrm : ∀ a, a < 2 ^ 64 →
      (a + 8 ≤ sb + OFF_DIVTMP + 64 ∨ sb + OFF_DIVTMP + 88 ≤ a) →
      (a + 8 ≤ sb + OFF_DIVTMP + 176 ∨ sb + OFF_DIVTMP + 200 ≤ a) → rdW sf a = rdW s0 a := fun a ha h1 h2 => by
    rw [hff2 a ha (by omega)]; have : rdW f1 a = rdW e2 a := by unfold rdW MachineState.getMem; rw [hmf1]
    rw [this, hfe2 a ha (by omega)]; have : rdW e1 a = rdW d2 a := by unfold rdW MachineState.getMem; rw [hme1]
    rw [this, hfd2 a ha (by omega)]; have : rdW d1 a = rdW c2 a := by unfold rdW MachineState.getMem; rw [hmd1]
    rw [this, hfc2 a ha (by omega)]; have : rdW c1 a = rdW b2 a := by unfold rdW MachineState.getMem; rw [hmc1]
    rw [this, hfb2 a ha (by omega)]; have : rdW b1 a = rdW a2 a := by unfold rdW MachineState.getMem; rw [hmb1]
    rw [this, hfa2 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hma1]
  have hr_eq : ∀ (st1 st2 : State), st1.mem = st2.mem → ∀ a, rdW st1 a = rdW st2 a := fun _ _ hm a => by
    unfold rdW MachineState.getMem; rw [hm]
  have hpi_val : getU sf (sb + OFF_DIVTMP + 64) 14 = PI_136 := by
    have hsp := getU_split_at sf (sb + OFF_DIVTMP + 64) 14 3 (by decide)
    have hhi0 : getU sf (sb + OFF_DIVTMP + 64 + 8 * 3) 11 = 0 :=
      (getU_eq_zero_iff _ _ _).mpr fun i hi => by
        rw [show sb + OFF_DIVTMP + 64 + 8 * 3 + 8 * i = sb + OFF_DIVTMP + 64 + 8 * (3 + i) by omega,
            hfrm _ (by omega) (by omega) (by omega)]
        exact hpi_hi0 (3 + i) (by omega) (by omega)
    rw [hsp, show 14 - 3 = 11 by decide, hhi0, Nat.zero_mul, Nat.add_zero,
        getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    have h0 : rdW sf (sb + OFF_DIVTMP + 64 + 8 * 0) = BitVec.ofNat 64 0x198a2e03707344a4 := by
      rw [hff2 _ (by omega) (by omega), hr_eq f1 e2 hmf1, hfe2 _ (by omega) (by omega), hr_eq e1 d2 hme1,
          hfd2 _ (by omega) (by omega), hr_eq d1 c2 hmd1, hfc2 _ (by omega) (by omega), hr_eq c1 b2 hmc1,
          hfb2 _ (by omega) (by omega), hr_eq b1 a2 hmb1,
          show sb + OFF_DIVTMP + 64 + 8 * 0 = sb + OFF_DIVTMP + 8 * 8 by omega, hwa2, hx5_a1]
    have h1 : rdW sf (sb + OFF_DIVTMP + 64 + 8 * 1) = BitVec.ofNat 64 0x3f6a8885a308d313 := by
      rw [hff2 _ (by omega) (by omega), hr_eq f1 e2 hmf1, hfe2 _ (by omega) (by omega), hr_eq e1 d2 hme1,
          hfd2 _ (by omega) (by omega), hr_eq d1 c2 hmd1, hfc2 _ (by omega) (by omega), hr_eq c1 b2 hmc1,
          show sb + OFF_DIVTMP + 64 + 8 * 1 = sb + OFF_DIVTMP + 8 * 9 by omega, hwb2, hx5_b1]
    have h2 : rdW sf (sb + OFF_DIVTMP + 64 + 8 * 2) = BitVec.ofNat 64 0x324 := by
      rw [hff2 _ (by omega) (by omega), hr_eq f1 e2 hmf1, hfe2 _ (by omega) (by omega), hr_eq e1 d2 hme1,
          hfd2 _ (by omega) (by omega), hr_eq d1 c2 hmd1,
          show sb + OFF_DIVTMP + 64 + 8 * 2 = sb + OFF_DIVTMP + 8 * 10 by omega, hwc2, hx5_c1]; decide
    rw [h0, h1, h2, PI_136_limbs]; decide
  have hln2_val : getU sf (sb + OFF_DIVTMP + 176) 3 = LN2_SQ_128_CEIL * 2 ^ 38 := by
    rw [getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    have h0 : rdW sf (sb + OFF_DIVTMP + 176 + 8 * 0) = BitVec.ofNat 64 0x735fcac000000000 := by
      rw [hff2 _ (by omega) (by omega), hr_eq f1 e2 hmf1, hfe2 _ (by omega) (by omega), hr_eq e1 d2 hme1,
          show sb + OFF_DIVTMP + 176 + 8 * 0 = sb + OFF_DIVTMP + 8 * 22 by omega, hwd2, hx5_d1]
    have h1 : rdW sf (sb + OFF_DIVTMP + 176 + 8 * 1) = BitVec.ofNat 64 0xc58ea86f16b06ec9 := by
      rw [hff2 _ (by omega) (by omega), hr_eq f1 e2 hmf1,
          show sb + OFF_DIVTMP + 176 + 8 * 1 = sb + OFF_DIVTMP + 8 * 23 by omega, hwe2, hx5_e1]
    have h2 : rdW sf (sb + OFF_DIVTMP + 176 + 8 * 2) = BitVec.ofNat 64 0x1ebfbdff82 := by
      rw [show sb + OFF_DIVTMP + 176 + 8 * 2 = sb + OFF_DIVTMP + 8 * 24 by omega, hwf2, hx5_f1]
    rw [h0, h1, h2, LN2_SQ_128_CEIL_sh38_limbs]; decide
  have rtot := ((((((((((ra1.thenDo ra2).thenDo rb1).thenDo rb2).thenDo rc1).thenDo rc2).thenDo rd1).thenDo rd2).thenDo re1).thenDo re2).thenDo rf1).thenDo rf2
  exact ⟨sf, (GuardedRunsLe.of_exact rtot).mono (by omega) (by omega), hpcf2,
    fun r hr => (hrf2 r).trans ((hrf1 r hr).trans ((hre2 r).trans ((hre1 r hr).trans ((hrd2 r).trans
      ((hrd1 r hr).trans ((hrc2 r).trans ((hrc1 r hr).trans ((hrb2 r).trans ((hrb1 r hr).trans
        ((hra2 r).trans (hra1 r hr))))))))))),
    hfrm, hpi_val, hln2_val⟩

/-- Single loop iteration of `metaLoopCode` (`49` instrs: `biMulU` + `biDivU(11)` + `biLog2Fp` + `m_j`/`den2` + `biDivU(3)` + `cMaxFp` + bump). -/
private theorem metaLoop_iter_spec {regions : MemoryRegions} {image : Image}
    {myBase bLog2 sb m j sTopSq : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image (myBase + 89) (metaLoopCode myBase bLog2 B))
    (hLog2 : SliceAt image bLog2 biLog2FpCode)
    (hB : B.SlicesOk image) (hmy : myBase + 146 < 2 ^ 17) (hbLog2 : bLog2 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm65 : m ≤ 65) (hjm : j < m)
    (hsTop_pos : 0 < sTopSq)
    (hD_lt : getU s0 (dEntryAddr sb j) 14 < 2 ^ 895)
    (hN_lo : 2 ^ 76 ≤ ((getU s0 (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / sTopSq)
    (hN_hi : ((getU s0 (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / sTopSq < 2 ^ 104)
    (hpi : getU s0 (sb + OFF_DIVTMP + 64) 14 = PI_136)
    (hln2 : getU s0 (sb + OFF_DIVTMP + 176) 3 = LN2_SQ_128_CEIL * 2 ^ 38)
    (hden1 : getU s0 (sb + OFF_DIVTMP + 200) 11 = sTopSq)
    (hpc : s0.pc = pcAt (myBase + 89))
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP))
    (hx20 : s0.getReg .x20 = BitVec.ofNat 64 m)
    (hx21 : s0.getReg .x21 = BitVec.ofNat 64 (dEntryAddr sb j))
    (hx22 : s0.getReg .x22 = BitVec.ofNat 64 (kleinParamAddr sb j))
    (hx23 : s0.getReg .x23 = BitVec.ofNat 64 j) :
    let P := step1KleinParam (getU s0 (dEntryAddr sb j) 14) sTopSq
    ∃ sf : State, GuardedRunsLe regions image s0 sf 360000 360000 ∧
      sf.pc = pcAt (myBase + 89) ∧
      (∀ a, a < 2 ^ 64 →
        (a + 8 ≤ sb + OFF_DIVTMP + 288 ∨ sb + OFF_DIVTMP + 776 ≤ a) →
        (a < kleinParamAddr sb j ∨ kleinParamAddr sb j + 32 ≤ a) →
        rdW sf a = rdW s0 a) ∧
      sf.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
      sf.getReg .x20 = BitVec.ofNat 64 m ∧
      sf.getReg .x21 = BitVec.ofNat 64 (dEntryAddr sb (j + 1)) ∧
      sf.getReg .x22 = BitVec.ofNat 64 (kleinParamAddr sb (j + 1)) ∧
      sf.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → sf.getReg r = s0.getReg r) ∧
      rdW sf (kleinParamAddr sb j + 0)  = P.invSig2Lo ∧
      rdW sf (kleinParamAddr sb j + 8)  = P.invSig2Hi ∧
      rdW sf (kleinParamAddr sb j + 16) = P.cMaxFp ∧
      rdW sf (kleinParamAddr sb j + 24) = BitVec.ofNat 64 P.m_j := by
  intro P
  set Dj := getU s0 (dEntryAddr sb j) 14
  set N := ((Dj * PI_136) / 2 ^ 384) / sTopSq
  set mj := (103 - Nat.log2 N) / 2
  set cMax := (LN2_SQ_128_CEIL * 2 ^ 38) / (N * 2 ^ (2 * mj)) + 3
  have hsb_lt := mem.hsb_lt
  have hw_buf : BufOk regions image (sb + OFF_DIVTMP) 97 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have hp_buf := mem.kleinParam_ok (j := j) (by omega)
  have hfl : ∀ t < 49, t < (metaLoopCode myBase bLog2 B).length := fun t ht => by rw [metaLoopCode_len]; exact ht
  have hw_a : ∀ off : Nat, off < 2048 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + OFF_DIVTMP + off) := fun off ho => by
    rw [sext12_ofNat ho, bv64_add]
  have hp_a : ∀ off : Nat, off < 32 →
      BitVec.ofNat 64 (kleinParamAddr sb j) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (kleinParamAddr sb j + off) := fun off ho => by
    rw [sext12_ofNat (by omega), bv64_add]
  -- Step A [0..5]: BGEU nt + call biMulU(w+288, dPtr, w+64, 14)
  have hpc0 : s0.pc = pcAt (myBase + 89 + 0) := hpc
  obtain ⟨a0, ra0, hpca0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc0) hpc0
    (by rw [hx23, hx20, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpca0) hpca0 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx1_a5, hra5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpca4) hpca4
    (pcAt_jl_small (by omega) hB.hbMulU) (by decide)
  have hma5_s0 : a5.mem = s0.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))
  have hprod_buf : BufOk regions image (sb + OFF_DIVTMP + 288) 28 true := by
    have h := hw_buf.sub (off := 36) (n := 28) (by decide)
    rwa [show sb + OFF_DIVTMP + 8 * 36 = sb + OFF_DIVTMP + 288 by omega] at h
  have hpi_buf : BufOk regions image (sb + OFF_DIVTMP + 64) 14 false := by
    have h := (hw_buf.sub (off := 8) (n := 14) (by decide)).toRead
    rwa [show sb + OFF_DIVTMP + 8 * 8 = sb + OFF_DIVTMP + 64 by omega] at h
  obtain ⟨sM, rM, hpM, hregM, hmemM, hprod_eq⟩ := biMulU_spec (ret := myBase + 89 + 6) hB.hMulU
    hprod_buf (mem.dEntry_ok (j := j) (by omega)).toRead hpi_buf
    (Or.inr (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)) (Or.inr (by omega)) (by decide)
    (ret_lt_pow64_of_small (by omega)) hpca5 hx1_a5
    (by rw [hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, hra0 .x18, hx18]; exact hw_a 288 (by decide))
    (by rw [hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x21 (by decide), hra0 .x21, hx21])
    (by rw [hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3, hra2 .x18 (by decide), hra1 .x18 (by decide), hra0 .x18, hx18]; exact hw_a 64 (by decide))
    (by rw [hra5 .x13 (by decide), hx13_a4]; decide)
  have hcsM : ∀ r, IsCalleeSaved r → r ≠ .x1 → sM.getReg r = s0.getReg r := fun r hr h1 =>
    (hregM r (Or.inl hr)).trans ((hra5 r h1).trans ((hra4 r (meta_cs_ne hr).2.2.2.2.2.2.1).trans
      ((hra3 r (meta_cs_ne hr).2.2.2.2.2.1).trans ((hra2 r (meta_cs_ne hr).2.2.2.2.1).trans
        ((hra1 r (meta_cs_ne hr).2.2.2.1).trans (hra0 r))))))
  have hprod_val : getU sM (sb + OFF_DIVTMP + 288) 28 = Dj * PI_136 := by
    have h1 : getU a5 (dEntryAddr sb j) 14 = Dj :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma5_s0]
    have h2 : getU a5 (sb + OFF_DIVTMP + 64) 14 = PI_136 :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma5_s0]).trans hpi
    rw [hprod_eq, h1, h2]
  -- Step B [6..11]: biDivU(w+512, w+600, w+336, w+200, 11)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpM) hpM (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpcb1) hpcb1 (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpcb2) hpcb2 (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx13_b4, hrb4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpcb3) hpcb3 (by decide)
  obtain ⟨b5, rb5, hpcb5, hmb5, hx14_b5, hrb5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpcb4) hpcb4 (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpcb5) hpcb5
    (pcAt_jl_small (by omega) hB.hbDivU) (by decide)
  have hmb6_sM : b6.mem = sM.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))
  have hq1_buf : BufOk regions image (sb + OFF_DIVTMP + 512) 11 true := by
    have h := hw_buf.sub (off := 64) (n := 11) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 64 = sb + OFF_DIVTMP + 512 by omega] at h
  have hr1_buf : BufOk regions image (sb + OFF_DIVTMP + 600) 12 true := by
    have h := hw_buf.sub (off := 75) (n := 12) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 75 = sb + OFF_DIVTMP + 600 by omega] at h
  have hn1_buf : BufOk regions image (sb + OFF_DIVTMP + 336) 11 false := by
    have h := (hw_buf.sub (off := 42) (n := 11) (by decide)).toRead; rwa [show sb + OFF_DIVTMP + 8 * 42 = sb + OFF_DIVTMP + 336 by omega] at h
  have hd1_buf : BufOk regions image (sb + OFF_DIVTMP + 200) 11 false := by
    have h := (hw_buf.sub (off := 25) (n := 11) (by decide)).toRead; rwa [show sb + OFF_DIVTMP + 8 * 25 = sb + OFF_DIVTMP + 200 by omega] at h
  have hnum1_val : getU b6 (sb + OFF_DIVTMP + 336) 11 = (Dj * PI_136) / 2 ^ 384 := by
    have h1 : getU b6 (sb + OFF_DIVTMP + 336) 11 = getU sM (sb + OFF_DIVTMP + 336) 11 :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6_sM]
    rw [h1]
    have hsp1 := getU_split_at sM (sb + OFF_DIVTMP + 288) 28 6 (by decide)
    have hsp2 := getU_split_at sM (sb + OFF_DIVTMP + 336) 22 11 (by decide)
    have hdiv6 : getU sM (sb + OFF_DIVTMP + 336) 22 = (Dj * PI_136) / 2 ^ 384 := by
      rw [← hprod_val, hsp1, show sb + OFF_DIVTMP + 288 + 8 * 6 = sb + OFF_DIVTMP + 336 by omega,
          show 28 - 6 = 22 by decide, show 64 * 6 = 384 by decide,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt (getU_lt sM (sb + OFF_DIVTMP + 288) 6), Nat.zero_add]
    have hlt_704 : (Dj * PI_136) / 2 ^ 384 < 2 ^ (64 * 11) := by
      have hpi_lt : PI_136 < 2 ^ 138 := by unfold PI_136; decide
      have hmul : Dj * PI_136 < 2 ^ 895 * 2 ^ 138 := Nat.mul_lt_mul'' hD_lt hpi_lt
      have hpow : 2 ^ 895 * 2 ^ 138 ≤ 2 ^ (64 * 11) * 2 ^ 384 := by
        rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (lt_of_lt_of_le hmul hpow)
    have hhi0 : getU sM (sb + OFF_DIVTMP + 336 + 8 * 11) 11 = 0 := by
      rw [hsp2, show 22 - 11 = 11 by decide] at hdiv6
      rw [← hdiv6] at hlt_704
      by_contra hnz
      have hge : 2 ^ (64 * 11) ≤ getU sM (sb + OFF_DIVTMP + 336 + 8 * 11) 11 * 2 ^ (64 * 11) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hsp2, show 22 - 11 = 11 by decide, hhi0, Nat.zero_mul, Nat.add_zero] at hdiv6
    exact hdiv6
  have hden1_val : getU b6 (sb + OFF_DIVTMP + 200) 11 = sTopSq := by
    rw [← hden1]; refine getU_congr fun i hi => ?_
    have : rdW b6 (sb + OFF_DIVTMP + 200 + 8 * i) = rdW sM (sb + OFF_DIVTMP + 200 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmb6_sM]
    rw [this, hmemM.rdW_eq (by have := hd1_buf.lt_pow64; omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hma5_s0]
  have h18_sM : sM.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsM .x18 (by decide) (by decide)).trans hx18
  obtain ⟨sD1, rD1, hpD1, hmemD1, hregD1, hq1_val, _, _⟩ := biDivU_spec (ret := myBase + 89 + 12) hB.hDivU
    hq1_buf hr1_buf hn1_buf hd1_buf (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (by decide) (by decide) (by rw [hden1_val]; exact hsTop_pos) (ret_lt_pow64_of_small (by omega)) hpcb6
    hx1_b6
    (by rw [hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, h18_sM]; exact hw_a 512 (by decide))
    (by rw [hrb6 .x11 (by decide), hrb5 .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2, hrb1 .x18 (by decide), h18_sM]; exact hw_a 600 (by decide))
    (by rw [hrb6 .x12 (by decide), hrb5 .x12 (by decide), hrb4 .x12 (by decide), hx12_b3, hrb2 .x18 (by decide), hrb1 .x18 (by decide), h18_sM]; exact hw_a 336 (by decide))
    (by rw [hrb6 .x13 (by decide), hrb5 .x13 (by decide), hx13_b4, hrb3 .x18 (by decide), hrb2 .x18 (by decide), hrb1 .x18 (by decide), h18_sM]; exact hw_a 200 (by decide))
    (by rw [hrb6 .x14 (by decide), hx14_b5]; decide)
  have hcsD1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sD1.getReg r = s0.getReg r := fun r hr h1 =>
    (hregD1 r (isCalleeSaved_isDivPreserved hr)).trans ((hrb6 r h1).trans ((hrb5 r (meta_cs_ne hr).2.2.2.2.2.2.2).trans
      ((hrb4 r (meta_cs_ne hr).2.2.2.2.2.2.1).trans ((hrb3 r (meta_cs_ne hr).2.2.2.2.2.1).trans
        ((hrb2 r (meta_cs_ne hr).2.2.2.2.1).trans ((hrb1 r (meta_cs_ne hr).2.2.2.1).trans (hcsM r hr h1)))))))
  have hq1_2_eq : getU sD1 (sb + OFF_DIVTMP + 512) 2 = N := by
    have hsp := getU_split_at sD1 (sb + OFF_DIVTMP + 512) 11 2 (by decide)
    rw [hq1_val, hnum1_val, hden1_val] at hsp
    have hN_lt128 : N < 2 ^ 128 := lt_trans hN_hi (by decide)
    have hhi0 : getU sD1 (sb + OFF_DIVTMP + 512 + 8 * 2) 9 = 0 := by
      rw [show 11 - 2 = 9 by decide, show 64 * 2 = 128 by decide] at hsp
      by_contra hnz
      have hge : 2 ^ 128 ≤ getU sD1 (sb + OFF_DIVTMP + 512 + 8 * 2) 9 * 2 ^ 128 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [show 11 - 2 = 9 by decide, hhi0, Nat.zero_mul, Nat.add_zero] at hsp; exact hsp.symm
  -- Step C [12..14]: biLog2Fp(w+512, 2)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpD1) hpD1 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx1_c3, hrc3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpcc2) hpcc2
    (pcAt_jl_small (by omega) hbLog2) (by decide)
  have hmc3_D1 : c3.mem = sD1.mem := hmc3.trans (hmc2.trans hmc1)
  have hq1_2_c3 : getU c3 (sb + OFF_DIVTMP + 512) 2 = N := by
    rw [← hq1_2_eq]; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc3_D1]
  obtain ⟨sL, rL, hpL, hmL, hx10_L, hcsL⟩ := biLog2Fp_spec (ret := myBase + 89 + 15) hLog2
    (by have h := hq1_buf.sub (off := 0) (n := 2) (by decide) |>.toRead; rwa [Nat.mul_zero, Nat.add_zero] at h)
    (by decide) (by decide) (by rw [hq1_2_c3]; omega) (ret_lt_pow64_of_small (by omega)) hpcc3
    hx1_c3
    (by rw [hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, (hcsD1 .x18 (by decide) (by decide)).trans hx18]; exact hw_a 512 (by decide))
    (by rw [hrc3 .x11 (by decide), hx11_c2]; decide)
  have hcsL' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sL.getReg r = s0.getReg r := fun r hr h1 =>
    (hcsL r hr).trans ((hrc3 r h1).trans ((hrc2 r (meta_cs_ne hr).2.2.2.2.1).trans
      ((hrc1 r (meta_cs_ne hr).2.2.2.1).trans (hcsD1 r hr h1))))
  have hmL_D1 : sL.mem = sD1.mem := hmL.trans hmc3_D1
  have h18_sL : sL.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsL' .x18 (by decide) (by decide)).trans hx18
  have h22_sL : sL.getReg .x22 = BitVec.ofNat 64 (kleinParamAddr sb j) := (hcsL' .x22 (by decide) (by decide)).trans hx22
  -- Step D [15..35]: m_j, store pPtr[0,1,3], build den2Buf = invSig2 << (2 * mj)
  have hlg_le : Nat.log2 N ≤ 103 := by have := (Nat.log2_lt (by omega : N ≠ 0)).mpr hN_hi; omega
  have hlg_ge : 76 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).mpr hN_lo
  have hmj_le : mj ≤ 13 := by dsimp only [mj]; omega
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpL) hpL (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx6_d2, hrd2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx5_d3, hrd3⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcd2) hpcd2 (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx5_d4, hrd4⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpcd3) hpcd3 (by decide)
  have h5_d4 : d4.getReg .x5 = BitVec.ofNat 64 mj := by
    have h1 : d1.getReg .x5 = BitVec.ofNat 64 (Nat.log2 N) := by
      rw [hx5_d1, hx10_L, hq1_2_c3]; exact meta_log2Fp32_shr32 (lt_trans hN_hi (by decide))
    have h3 : d3.getReg .x5 = BitVec.ofNat 64 (103 - Nat.log2 N) := by
      rw [hx5_d3, hx6_d2, show signExtend12 (103 : BitVec 12) = BitVec.ofNat 64 103 by decide, hrd2 .x5 (by decide), h1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]; omega
    rw [hx5_d4, h3]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), show (1 : BitVec 6).toNat = 1 from rfl,
        Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
  have h22_d4 : d4.getReg .x22 = BitVec.ofNat 64 (kleinParamAddr sb j) :=
    (hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans h22_sL)))
  have h18_d4 : d4.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans h18_sL)))
  obtain ⟨d5, rd5, hpcd5, hwd5, hfd5, hrd5⟩ := step_sd_buf_ex (regions := regions) (i := 3)
    (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpcd4) hpcd4 hp_buf (by decide) (by rw [h22_d4]; exact hp_a 24 (by decide))
  obtain ⟨d6, rd6, hpcd6, hmd6, hx6_d6, hrd6⟩ := step_ld_buf_ex (regions := regions) (i := 64)
    (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpcd5) hpcd5 hw_buf.toRead (by decide) (by rw [hrd5 .x18, h18_d4]; exact hw_a 512 (by decide)) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx7_d7, hrd7⟩ := step_ld_buf_ex (regions := regions) (i := 65)
    (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpcd6) hpcd6 hw_buf.toRead (by decide) (by rw [hrd6 .x18 (by decide), hrd5 .x18, h18_d4]; exact hw_a 520 (by decide)) (by decide)
  obtain ⟨d8, rd8, hpcd8, hwd8, hfd8, hrd8⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpcd7) hpcd7 hp_buf (by decide)
    (by rw [hrd7 .x22 (by decide), hrd6 .x22 (by decide), hrd5 .x22, h22_d4]; exact hp_a 0 (by decide))
  obtain ⟨d9, rd9, hpcd9, hwd9, hfd9, hrd9⟩ := step_sd_buf_ex (regions := regions) (i := 1)
    (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpcd8) hpcd8 hp_buf (by decide)
    (by rw [hrd8 .x22, hrd7 .x22 (by decide), hrd6 .x22 (by decide), hrd5 .x22, h22_d4]; exact hp_a 8 (by decide))
  obtain ⟨d10, rd10, hpcd10, hmd10, hx5_d10, hrd10⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpcd9) hpcd9 (by decide)
  have hlo_eq : rdW sD1 (sb + OFF_DIVTMP + 512) = BitVec.ofNat 64 N := by
    rw [← hq1_2_eq, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, show 64 * 1 = 64 by decide, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rdW sD1 _).isLt]
  have hhi_eq : rdW sD1 (sb + OFF_DIVTMP + 520) = BitVec.ofNat 64 (N / 2 ^ 64) := by
    rw [← hq1_2_eq, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    apply BitVec.eq_of_toNat_eq
    rw [show 64 * 1 = 64 by decide, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
        Nat.div_eq_of_lt (rdW sD1 _).isLt, Nat.zero_add, bv64_toNat_eq (rdW sD1 _).isLt]
  have h6_d10 : d10.getReg .x6 = BitVec.ofNat 64 N := by
    rw [hrd10 .x6 (by decide), hrd9 .x6, hrd8 .x6, hrd7 .x6 (by decide), hx6_d6,
        show sb + OFF_DIVTMP + 8 * 64 = sb + OFF_DIVTMP + 512 by omega,
        hfd5 _ (by have := hw_buf.lt_pow64; omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega)]
    have : rdW d4 (sb + OFF_DIVTMP + 512) = rdW sD1 (sb + OFF_DIVTMP + 512) := by
      unfold rdW MachineState.getMem; rw [hmd4, hmd3, hmd2, hmd1, hmL_D1]
    rw [this, hlo_eq]
  have h7_d10 : d10.getReg .x7 = BitVec.ofNat 64 (N / 2 ^ 64) := by
    rw [hrd10 .x7 (by decide), hrd9 .x7, hrd8 .x7, hx7_d7,
        show sb + OFF_DIVTMP + 8 * 65 = sb + OFF_DIVTMP + 520 by omega]
    have : rdW d6 (sb + OFF_DIVTMP + 520) = rdW d5 (sb + OFF_DIVTMP + 520) := by unfold rdW MachineState.getMem; rw [hmd6]
    rw [this, hfd5 _ (by have := hw_buf.lt_pow64; omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega)]
    have : rdW d4 (sb + OFF_DIVTMP + 520) = rdW sD1 (sb + OFF_DIVTMP + 520) := by
      unfold rdW MachineState.getMem; rw [hmd4, hmd3, hmd2, hmd1, hmL_D1]
    rw [this, hhi_eq]
  have h5_d10 : d10.getReg .x5 = BitVec.ofNat 64 (2 * mj) := by
    rw [hx5_d10, hrd9 .x5, hrd8 .x5, hrd7 .x5 (by decide), hrd6 .x5 (by decide), hrd5 .x5, h5_d4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), show (1 : BitVec 6).toNat = 1 from rfl,
        Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega), Nat.mul_comm]
  -- Conditional 2-limb left shift [25..32] -> pc 33
  have hN_sh_lt : N * 2 ^ (2 * mj) < 2 ^ 104 := by
    have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    have h2 : N * 2 ^ (2 * mj) < 2 ^ (Nat.log2 N + 1) * 2 ^ (2 * mj) := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
    rw [← Nat.pow_add] at h2
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by dsimp only [mj]; omega))
  have hsh_branch : ∃ u : State, GuardedRunsLe regions image d10 u 8 8 ∧ u.pc = pcAt (myBase + 89 + 33) ∧ u.mem = d10.mem ∧
      (u.getReg .x6).toNat + (u.getReg .x7).toNat * 2 ^ 64 = N * 2 ^ (2 * mj) ∧
      (∀ r, IsCalleeSaved r → u.getReg r = d10.getReg r) := by
    by_cases hsh0 : 2 * mj = 0
    · obtain ⟨u, ru, hpcu, hmu, hru⟩ := step_beq_taken_ex (regions := regions)
        (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpcd10) hpcd10
        (by rw [h5_d10, hsh0, getReg_x0]) (meta_pcAt_br (myBase + 89) (by omega) (by decide) (by decide))
      refine ⟨u, (GuardedRunsLe.of_exact ru).mono (by omega) (by omega), hpcu, hmu, ?_, fun r _ => hru r⟩
      rw [hru .x6, hru .x7, h6_d10, h7_d10, hsh0, Nat.pow_zero, Nat.mul_one,
          BitVec.toNat_ofNat, bv64_toNat_eq (by have : N < 2 ^ 104 := hN_hi; omega)]
      have := Nat.div_add_mod N (2 ^ 64); linarith
    · have hnz : d10.getReg .x5 ≠ d10.getReg .x0 := by
        rw [h5_d10, getReg_x0]; intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
      obtain ⟨v0, rv0, hpcv0, hmv0, hrv0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpcd10) hpcd10 hnz
      obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpcv0) hpcv0 (by decide)
      obtain ⟨v2, rv2, hpcv2, hmv2, hx10_v2, hrv2⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpcv1) hpcv1 (by decide)
      obtain ⟨v3, rv3, hpcv3, hmv3, hx11_v3, hrv3⟩ := step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpcv2) hpcv2 (by decide)
      obtain ⟨v4, rv4, hpcv4, hmv4, hx12_v4, hrv4⟩ := step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpcv3) hpcv3 (by decide)
      obtain ⟨v5, rv5, hpcv5, hmv5, hx13_v5, hrv5⟩ := step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpcv4) hpcv4 (by decide)
      obtain ⟨v6, rv6, hpcv6, hmv6, hx7_v6, hrv6⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpcv5) hpcv5 (by decide)
      obtain ⟨v7, rv7, hpcv7, hmv7, hx6_v7, hrv7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpcv6) hpcv6 (by decide)
      have h10_v2 : v2.getReg .x10 = BitVec.ofNat 64 (64 - 2 * mj) := by
        rw [hx10_v2, hx10_v1, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide, hrv1 .x5 (by decide), hrv0 .x5, h5_d10]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]; omega
      have hhi_lt64 : (BitVec.ofNat 64 (N / 2 ^ 64)).toNat * 2 ^ (2 * mj) < 2 ^ 64 := by
        rw [bv64_toNat_eq (by omega)]
        have h1 : (N / 2 ^ 64) * 2 ^ 64 ≤ N := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
        have h2 : (N / 2 ^ 64) * 2 ^ (2 * mj) * 2 ^ 64 ≤ N * 2 ^ (2 * mj) := by
          have : (N / 2 ^ 64) * 2 ^ (2 * mj) * 2 ^ 64 = ((N / 2 ^ 64) * 2 ^ 64) * 2 ^ (2 * mj) := by ring
          rw [this]; exact Nat.mul_le_mul_right _ h1
        have h3 : 2 ^ 104 < 2 ^ 64 * 2 ^ 64 := by decide
        have h4 : (N / 2 ^ 64) * 2 ^ (2 * mj) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := lt_of_le_of_lt h2 (lt_trans hN_sh_lt h3)
        exact Nat.lt_of_mul_lt_mul_right h4
      have hsh_eq := meta_shl2_exact (lo := BitVec.ofNat 64 N) (hi := BitVec.ofNat 64 (N / 2 ^ 64)) (by omega) (by omega) hhi_lt64
      have hdm : (BitVec.ofNat 64 N).toNat + (BitVec.ofNat 64 (N / 2 ^ 64)).toNat * 2 ^ 64 = N := by
        rw [BitVec.toNat_ofNat, bv64_toNat_eq (by omega)]; have := Nat.div_add_mod N (2 ^ 64); linarith
      have rtot := ((((((rv0.thenDo rv1).thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7
      refine ⟨v7, (GuardedRunsLe.of_exact rtot).mono (by omega) (by omega), hpcv7,
        hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans (hmv1.trans hmv0)))))), ?_,
        fun r hr => (hrv7 r (meta_cs_ne hr).2.1).trans ((hrv6 r (meta_cs_ne hr).2.2.1).trans ((hrv5 r (meta_cs_ne hr).2.2.2.2.2.2.1).trans
          ((hrv4 r (meta_cs_ne hr).2.2.2.2.2.1).trans ((hrv3 r (meta_cs_ne hr).2.2.2.2.1).trans ((hrv2 r (meta_cs_ne hr).2.2.2.1).trans
            ((hrv1 r (meta_cs_ne hr).2.2.2.1).trans (hrv0 r)))))))⟩
      have h6v7 : v7.getReg .x6 = BitVec.ofNat 64 N <<< (2 * mj) := by
        rw [hx6_v7, hrv6 .x11 (by decide), hrv5 .x11 (by decide), hrv4 .x11 (by decide), hx11_v3,
            hrv2 .x6 (by decide), hrv1 .x6 (by decide), hrv0 .x6, h6_d10,
            hrv2 .x5 (by decide), hrv1 .x5 (by decide), hrv0 .x5, h5_d10,
            bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega : 2 * mj < 64)]
      have h7v7 : v7.getReg .x7 = (BitVec.ofNat 64 (N / 2 ^ 64) <<< (2 * mj)) ||| (BitVec.ofNat 64 N >>> (64 - 2 * mj)) := by
        rw [hrv7 .x7 (by decide), hx7_v6, hrv5 .x12 (by decide), hx12_v4,
            hrv3 .x7 (by decide), hrv2 .x7 (by decide), hrv1 .x7 (by decide), hrv0 .x7, h7_d10,
            hrv3 .x5 (by decide), hrv2 .x5 (by decide), hrv1 .x5 (by decide), hrv0 .x5, h5_d10,
            hx13_v5, hrv4 .x6 (by decide), hrv3 .x6 (by decide), hrv2 .x6 (by decide), hrv1 .x6 (by decide), hrv0 .x6, h6_d10,
            hrv4 .x10 (by decide), hrv3 .x10 (by decide), h10_v2,
            bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
            Nat.mod_eq_of_lt (by omega : 2 * mj < 64), Nat.mod_eq_of_lt (by omega : 64 - 2 * mj < 64)]
      rw [h6v7, h7v7]; dsimp only at hsh_eq; rw [hsh_eq, hdm]
  obtain ⟨u, ru, hpcu, hmu, hu_val, hcsu⟩ := hsh_branch
  have hcs_u : ∀ r, IsCalleeSaved r → r ≠ .x1 → u.getReg r = s0.getReg r := fun r hr h1 =>
    (hcsu r hr).trans ((hrd10 r (meta_cs_ne hr).1).trans ((hrd9 r).trans ((hrd8 r).trans
      ((hrd7 r (meta_cs_ne hr).2.2.1).trans ((hrd6 r (meta_cs_ne hr).2.1).trans ((hrd5 r).trans
        ((hrd4 r (meta_cs_ne hr).1).trans ((hrd3 r (meta_cs_ne hr).1).trans ((hrd2 r (meta_cs_ne hr).2.1).trans
          ((hrd1 r (meta_cs_ne hr).1).trans (hcsL' r hr h1)))))))))))
  have h18_u : u.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcs_u .x18 (by decide) (by decide)).trans hx18
  -- Store den2Buf[0..2] & call biDivU(w+720, w+744, w+176, w+696, 3) [33..41]
  obtain ⟨e1, re1, hpce1, hwe1, hfe1, hre1⟩ := step_sd_buf_ex (regions := regions) (i := 87)
    (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpcu) hpcu hw_buf (by decide) (by rw [h18_u]; exact hw_a 696 (by decide))
  obtain ⟨e2, re2, hpce2, hwe2, hfe2, hre2⟩ := step_sd_buf_ex (regions := regions) (i := 88)
    (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpce1) hpce1 hw_buf (by decide) (by rw [hre1 .x18, h18_u]; exact hw_a 704 (by decide))
  obtain ⟨e3, re3, hpce3, hwe3, hfe3, hre3⟩ := step_sd_buf_ex (regions := regions) (i := 89)
    (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpce2) hpce2 hw_buf (by decide) (by rw [hre2 .x18, hre1 .x18, h18_u]; exact hw_a 712 (by decide))
  obtain ⟨e4, re4, hpce4, hme4, hx10_e4, hre4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpce3) hpce3 (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx11_e5, hre5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpce4) hpce4 (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx12_e6, hre6⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpce5) hpce5 (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx13_e7, hre7⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpce6) hpce6 (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx14_e8, hre8⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpce7) hpce7 (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx1_e9, hre9⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpce8) hpce8
    (pcAt_jl_small (by omega) hB.hbDivU) (by decide)
  have hme9_e3 : e9.mem = e3.mem := hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans hme4))))
  have hq2_buf : BufOk regions image (sb + OFF_DIVTMP + 720) 3 true := by
    have h := hw_buf.sub (off := 90) (n := 3) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 90 = sb + OFF_DIVTMP + 720 by omega] at h
  have hr2_buf : BufOk regions image (sb + OFF_DIVTMP + 744) 4 true := by
    have h := hw_buf.sub (off := 93) (n := 4) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 93 = sb + OFF_DIVTMP + 744 by omega] at h
  have hln2_buf : BufOk regions image (sb + OFF_DIVTMP + 176) 3 false := by
    have h := (hw_buf.sub (off := 22) (n := 3) (by decide)).toRead; rwa [show sb + OFF_DIVTMP + 8 * 22 = sb + OFF_DIVTMP + 176 by omega] at h
  have hd2_buf : BufOk regions image (sb + OFF_DIVTMP + 696) 3 false := by
    have h := (hw_buf.sub (off := 87) (n := 3) (by decide)).toRead; rwa [show sb + OFF_DIVTMP + 8 * 87 = sb + OFF_DIVTMP + 696 by omega] at h
  have hfrm_e3_s0 : ∀ a, a < 2 ^ 64 →
      (a + 8 ≤ sb + OFF_DIVTMP + 288 ∨ sb + OFF_DIVTMP + 720 ≤ a) →
      (a < kleinParamAddr sb j ∨ kleinParamAddr sb j + 32 ≤ a) → rdW e3 a = rdW s0 a := fun a ha h1 h2 => by
    rw [hfe3 a ha (by omega), hfe2 a ha (by omega), hfe1 a ha (by omega)]
    have : rdW u a = rdW d9 a := by unfold rdW MachineState.getMem; rw [hmu, hmd10]
    rw [this, hfd9 a ha (by omega), hfd8 a ha (by omega)]
    have : rdW d7 a = rdW d5 a := by unfold rdW MachineState.getMem; rw [hmd7, hmd6]
    rw [this, hfd5 a ha (by omega)]
    have : rdW d4 a = rdW sD1 a := by unfold rdW MachineState.getMem; rw [hmd4, hmd3, hmd2, hmd1, hmL_D1]
    rw [this, hmemD1 a ha (by omega) (by omega)]
    have : rdW b6 a = rdW sM a := by unfold rdW MachineState.getMem; rw [hmb6_sM]
    rw [this, hmemM.rdW_eq ha (by omega)]; unfold rdW MachineState.getMem; rw [hma5_s0]
  have hln2_e9 : getU e9 (sb + OFF_DIVTMP + 176) 3 = LN2_SQ_128_CEIL * 2 ^ 38 := by
    rw [← hln2]; exact getU_congr fun i hi => by
      have : rdW e9 (sb + OFF_DIVTMP + 176 + 8 * i) = rdW e3 (sb + OFF_DIVTMP + 176 + 8 * i) := by unfold rdW MachineState.getMem; rw [hme9_e3]
      rw [this]; exact hfrm_e3_s0 _ (by have := hln2_buf.lt_pow64; omega) (by omega)
        (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega)
  have hd2_e9 : getU e9 (sb + OFF_DIVTMP + 696) 3 = N * 2 ^ (2 * mj) := by
    rw [getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    have hr0 : rdW e9 (sb + OFF_DIVTMP + 696 + 8 * 0) = u.getReg .x6 := by
      have : rdW e9 (sb + OFF_DIVTMP + 696 + 8 * 0) = rdW e3 (sb + OFF_DIVTMP + 8 * 87) := by
        unfold rdW MachineState.getMem; rw [hme9_e3]
      rw [this, hfe3 _ (by have := hw_buf.lt_pow64; omega) (by omega), hfe2 _ (by have := hw_buf.lt_pow64; omega) (by omega), hwe1]
    have hr1 : rdW e9 (sb + OFF_DIVTMP + 696 + 8 * 1) = u.getReg .x7 := by
      have : rdW e9 (sb + OFF_DIVTMP + 696 + 8 * 1) = rdW e3 (sb + OFF_DIVTMP + 8 * 88) := by
        unfold rdW MachineState.getMem; rw [hme9_e3]
      rw [this, hfe3 _ (by have := hw_buf.lt_pow64; omega) (by omega), hwe2, hre1 .x7]
    have hr2 : rdW e9 (sb + OFF_DIVTMP + 696 + 8 * 2) = 0#64 := by
      have : rdW e9 (sb + OFF_DIVTMP + 696 + 8 * 2) = rdW e3 (sb + OFF_DIVTMP + 8 * 89) := by
        unfold rdW MachineState.getMem; rw [hme9_e3]
      rw [this, hwe3, getReg_x0]
    rw [hr0, hr1, hr2, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero, show 64 * 1 = 64 by decide, hu_val]
  obtain ⟨sD2, rD2, hpD2, hmemD2, hregD2, hq2_val, _, _⟩ := biDivU_spec (ret := myBase + 89 + 42) hB.hDivU
    hq2_buf hr2_buf hln2_buf hd2_buf (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (by decide) (by decide) (by rw [hd2_e9]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
    (ret_lt_pow64_of_small (by omega)) hpce9 hx1_e9
    (by rw [hre9 .x10 (by decide), hre8 .x10 (by decide), hre7 .x10 (by decide), hre6 .x10 (by decide), hre5 .x10 (by decide), hx10_e4, hre3 .x18, hre2 .x18, hre1 .x18, h18_u]; exact hw_a 720 (by decide))
    (by rw [hre9 .x11 (by decide), hre8 .x11 (by decide), hre7 .x11 (by decide), hre6 .x11 (by decide), hx11_e5, hre4 .x18 (by decide), hre3 .x18, hre2 .x18, hre1 .x18, h18_u]; exact hw_a 744 (by decide))
    (by rw [hre9 .x12 (by decide), hre8 .x12 (by decide), hre7 .x12 (by decide), hx12_e6, hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18, hre2 .x18, hre1 .x18, h18_u]; exact hw_a 176 (by decide))
    (by rw [hre9 .x13 (by decide), hre8 .x13 (by decide), hx13_e7, hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18, hre2 .x18, hre1 .x18, h18_u]; exact hw_a 696 (by decide))
    (by rw [hre9 .x14 (by decide), hx14_e8]; decide)
  have hcsD2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sD2.getReg r = s0.getReg r := fun r hr h1 =>
    (hregD2 r (isCalleeSaved_isDivPreserved hr)).trans ((hre9 r h1).trans ((hre8 r (meta_cs_ne hr).2.2.2.2.2.2.2).trans
      ((hre7 r (meta_cs_ne hr).2.2.2.2.2.2.1).trans ((hre6 r (meta_cs_ne hr).2.2.2.2.2.1).trans
        ((hre5 r (meta_cs_ne hr).2.2.2.2.1).trans ((hre4 r (meta_cs_ne hr).2.2.2.1).trans
          ((hre3 r).trans ((hre2 r).trans ((hre1 r).trans (hcs_u r hr h1))))))))))
  -- Step F [42..48]: load quot2[0], add 3, store pPtr[2], bump dPtr/pPtr/j, jump back to 0
  have h18_D2 : sD2.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hcsD2 .x18 (by decide) (by decide)).trans hx18
  have h21_D2 : sD2.getReg .x21 = BitVec.ofNat 64 (dEntryAddr sb j) := (hcsD2 .x21 (by decide) (by decide)).trans hx21
  have h22_D2 : sD2.getReg .x22 = BitVec.ofNat 64 (kleinParamAddr sb j) := (hcsD2 .x22 (by decide) (by decide)).trans hx22
  have h23_D2 : sD2.getReg .x23 = BitVec.ofNat 64 j := (hcsD2 .x23 (by decide) (by decide)).trans hx23
  obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_ld_buf_ex (regions := regions) (i := 90)
    (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpD2) hpD2 hw_buf.toRead (by decide) (by rw [h18_D2]; exact hw_a 720 (by decide)) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpcf1) hpcf1 (by decide)
  obtain ⟨f3, rf3, hpcf3, hwf3, hff3, hrf3⟩ := step_sd_buf_ex (regions := regions) (i := 2)
    (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpcf2) hpcf2 hp_buf (by decide)
    (by rw [hrf2 .x22 (by decide), hrf1 .x22 (by decide), h22_D2]; exact hp_a 16 (by decide))
  obtain ⟨f4, rf4, hpcf4, hmf4, hx21_f4, hrf4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpcf3) hpcf3 (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx22_f5, hrf5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpcf4) hpcf4 (by decide)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx23_f6, hrf6⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpcf5) hpcf5 (by decide)
  obtain ⟨sf, rf7, hpcf7, hmf7, hrf7⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpcf6) hpcf6
    (meta_pcAt_jl (myBase + 89) (by omega) (by decide) (by decide))
  have hmf_f3 : sf.mem = f3.mem := hmf7.trans (hmf6.trans (hmf5.trans hmf4))
  have hq2_0_eq : rdW sD2 (sb + OFF_DIVTMP + 720) = BitVec.ofNat 64 ((LN2_SQ_128_CEIL * 2 ^ 38) / (N * 2 ^ (2 * mj))) := by
    have hsp := getU_split_at sD2 (sb + OFF_DIVTMP + 720) 3 1 (by decide)
    rw [hq2_val, hln2_e9, hd2_e9] at hsp
    have hq2_lt64 : (LN2_SQ_128_CEIL * 2 ^ 38) / (N * 2 ^ (2 * mj)) < 2 ^ 64 := by
      have hsnd := (step1_kleinParam_sound hN_lo hN_hi).2.1; dsimp only [mj]; omega
    have hhi0 : getU sD2 (sb + OFF_DIVTMP + 720 + 8 * 1) 2 = 0 := by
      rw [show 3 - 1 = 2 by decide, show 64 * 1 = 64 by decide] at hsp
      by_contra hnz
      have hge : 2 ^ 64 ≤ getU sD2 (sb + OFF_DIVTMP + 720 + 8 * 1) 2 * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [show 3 - 1 = 2 by decide, hhi0, Nat.zero_mul, Nat.add_zero, getU_succ, getU_zero,
        Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one] at hsp
    apply BitVec.eq_of_toNat_eq; rw [← hsp, bv64_toNat_eq hq2_lt64]
  have rA := GuardedRunsLe.of_exact (((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5)
  have rB := GuardedRunsLe.of_exact (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6)
  have rC := GuardedRunsLe.of_exact ((rc1.thenDo rc2).thenDo rc3)
  have rD := GuardedRunsLe.of_exact (((((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rd10)
  have rE := GuardedRunsLe.of_exact ((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9)
  have rF := GuardedRunsLe.of_exact ((((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rf6).thenDo rf7)
  have rtot := (((((((((rA.thenDo rM).thenDo rB).thenDo rD1).thenDo rC).thenDo rL).thenDo rD).thenDo ru).thenDo rE).thenDo rD2).thenDo rF
  have hkeep_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → sf.getReg r = s0.getReg r := fun r hr h1 h21 h22 h23 =>
    (hrf7 r).trans ((hrf6 r h23).trans ((hrf5 r h22).trans ((hrf4 r h21).trans ((hrf3 r).trans
      ((hrf2 r (meta_cs_ne hr).1).trans ((hrf1 r (meta_cs_ne hr).1).trans (hcsD2 r hr h1)))))))
  have hrw_p : ∀ off, off ∈ [0, 8, 24] → rdW sf (kleinParamAddr sb j + off) = rdW d9 (kleinParamAddr sb j + off) := fun off hoff => by
    have hlt := hp_buf.lt_pow64
    have hne : kleinParamAddr sb j + off ≠ kleinParamAddr sb j + 8 * 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl | rfl <;> omega
    have h1 : rdW sf (kleinParamAddr sb j + off) = rdW f3 (kleinParamAddr sb j + off) := by unfold rdW MachineState.getMem; rw [hmf_f3]
    have h2 : rdW f2 (kleinParamAddr sb j + off) = rdW sD2 (kleinParamAddr sb j + off) := by unfold rdW MachineState.getMem; rw [hmf2, hmf1]
    have h3 : rdW e9 (kleinParamAddr sb j + off) = rdW e3 (kleinParamAddr sb j + off) := by unfold rdW MachineState.getMem; rw [hme9_e3]
    have h4 : rdW u (kleinParamAddr sb j + off) = rdW d9 (kleinParamAddr sb j + off) := by unfold rdW MachineState.getMem; rw [hmu, hmd10]
    have hbo : off ≤ 24 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl | rfl <;> omega
    rw [h1, hff3 _ (by omega) hne, h2,
        hmemD2 _ (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega),
        h3, hfe3 _ (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega),
        hfe2 _ (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega),
        hfe1 _ (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega), h4]
  refine ⟨sf, rtot.mono (by omega) (by omega), by simpa only [Nat.add_zero] using hpcf7,
    fun a ha h1 h2 => by
      have hsf_f3 : rdW sf a = rdW f3 a := by unfold rdW MachineState.getMem; rw [hmf_f3]
      have hf2_D2 : rdW f2 a = rdW sD2 a := by unfold rdW MachineState.getMem; rw [hmf2, hmf1]
      have he9_e3 : rdW e9 a = rdW e3 a := by unfold rdW MachineState.getMem; rw [hme9_e3]
      rw [hsf_f3, hff3 a ha (by omega), hf2_D2, hmemD2 a ha (by omega) (by omega), he9_e3]
      exact hfrm_e3_s0 a ha (by omega) h2,
    (hkeep_sf .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18,
    (hkeep_sf .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20,
    by rw [hrf7 .x21, hrf6 .x21 (by decide), hrf5 .x21 (by decide), hx21_f4, hrf3 .x21, hrf2 .x21 (by decide), hrf1 .x21 (by decide), h21_D2,
           show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_add]; unfold dEntryAddr; congr 1,
    by rw [hrf7 .x22, hrf6 .x22 (by decide), hx22_f5, hrf4 .x22 (by decide), hrf3 .x22, hrf2 .x22 (by decide), hrf1 .x22 (by decide), h22_D2,
           show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]; unfold kleinParamAddr; congr 1,
    by rw [hrf7 .x23, hx23_f6, hrf5 .x23 (by decide), hrf4 .x23 (by decide), hrf3 .x23, hrf2 .x23 (by decide), hrf1 .x23 (by decide), h23_D2,
           show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add],
    hkeep_sf, ?_, ?_, ?_, ?_⟩
  · rw [hrw_p 0 (by decide), hfd9 _ (by have := hp_buf.lt_pow64; omega) (by omega),
        show kleinParamAddr sb j + 0 = kleinParamAddr sb j + 8 * 0 by omega, hwd8,
        hrd7 .x6 (by decide), hx6_d6, show sb + OFF_DIVTMP + 8 * 64 = sb + OFF_DIVTMP + 512 by omega,
        hfd5 _ (by have := hw_buf.lt_pow64; omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega)]
    have : rdW d4 (sb + OFF_DIVTMP + 512) = rdW sD1 (sb + OFF_DIVTMP + 512) := by unfold rdW MachineState.getMem; rw [hmd4, hmd3, hmd2, hmd1, hmL_D1]
    rw [this, hlo_eq]; rfl
  · rw [hrw_p 8 (by decide), show kleinParamAddr sb j + 8 = kleinParamAddr sb j + 8 * 1 by omega, hwd9, hrd8 .x7, hx7_d7,
        show sb + OFF_DIVTMP + 8 * 65 = sb + OFF_DIVTMP + 520 by omega]
    have : rdW d6 (sb + OFF_DIVTMP + 520) = rdW d5 (sb + OFF_DIVTMP + 520) := by unfold rdW MachineState.getMem; rw [hmd6]
    rw [this, hfd5 _ (by have := hw_buf.lt_pow64; omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega)]
    have : rdW d4 (sb + OFF_DIVTMP + 520) = rdW sD1 (sb + OFF_DIVTMP + 520) := by unfold rdW MachineState.getMem; rw [hmd4, hmd3, hmd2, hmd1, hmL_D1]
    rw [this, hhi_eq]; rfl
  · have hsf_f3 : rdW sf (kleinParamAddr sb j + 16) = rdW f3 (kleinParamAddr sb j + 8 * 2) := by
      unfold rdW MachineState.getMem; rw [hmf_f3]
    rw [hsf_f3, hwf3, hx5_f2, hx5_f1, show sb + OFF_DIVTMP + 8 * 90 = sb + OFF_DIVTMP + 720 by omega, hq2_0_eq,
        show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide, bv64_add]
    dsimp only [P, step1KleinParam]; rw [Nat.min_eq_right hmj_le]
  · rw [hrw_p 24 (by decide), hfd9 _ (by have := hp_buf.lt_pow64; omega) (by omega),
        hfd8 _ (by have := hp_buf.lt_pow64; omega) (by omega)]
    have : rdW d7 (kleinParamAddr sb j + 24) = rdW d5 (kleinParamAddr sb j + 8 * 3) := by
      unfold rdW MachineState.getMem; rw [hmd7, hmd6]
    rw [this, hwd5, h5_d4]
    dsimp only [P, step1KleinParam]; rw [Nat.min_eq_right hmj_le]

-- =====================================================================
-- Section 4: Headline `fpExportKleinMeta_spec` Theorem
-- =====================================================================

/-- **Headline Verified `kleinParams[0..m-1]` Exporter Specification (`fpExportKleinMeta_spec`):**
Writes exact `step1KleinParam (D j) sTopSq` to `kleinParamAddr sb j` for all `j < m`,
preserving ALL `IsCalleeSaved` and touching ONLY `ExportMetaMod sb m`, in `≤ 360000 * m + 350` cycles! -/
theorem fpExportKleinMeta_spec {regions : MemoryRegions} {image : Image}
    {myBase bLog2 sb m ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpExportKleinMetaCode myBase bLog2 B))
    (hLog2 : SliceAt image bLog2 biLog2FpCode)
    (hB : B.SlicesOk image) (hmy : myBase + 146 < 2 ^ 17) (hbLog2 : bLog2 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hsTop_pos : 0 < getU s0 (sb + OFF_S_TOP_SQ) 2)
    (hD_lt : ∀ j < m, getU s0 (dEntryAddr sb j) 14 < 2 ^ 895)
    (hN_bounds : ∀ j < m,
      let N := ((getU s0 (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / getU s0 (sb + OFF_S_TOP_SQ) 2
      2 ^ 76 ≤ N ∧ N < 2 ^ 104)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m) :
    let sTop := getU s0 (sb + OFF_S_TOP_SQ) 2
    let params : Nat → KleinCoordParam := fun j => step1KleinParam (getU s0 (dEntryAddr sb j) 14) sTop
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (360000 * m + 350) (360000 * m + 350) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (ExportMetaMod sb m) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ j < m,
        rdW sf (kleinParamAddr sb j + 0)  = (params j).invSig2Lo ∧
        rdW sf (kleinParamAddr sb j + 8)  = (params j).invSig2Hi ∧
        rdW sf (kleinParamAddr sb j + 16) = (params j).cMaxFp ∧
        rdW sf (kleinParamAddr sb j + 24) = BitVec.ofNat 64 (params j).m_j) := by
  intro sTop params
  have hsb_lt := mem.hsb_lt
  have hw_buf : BufOk regions image (sb + OFF_DIVTMP) 97 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  have htop_buf : BufOk regions image (sb + OFF_S_TOP_SQ) 2 false :=
    (mem.sub_bufOk (by unfold OFF_S_TOP_SQ; omega) (by unfold OFF_S_TOP_SQ REGION_AB_BYTES; omega)).toRead
  have hs_prol := slice_meta_prol hslice
  have hs_consts := slice_meta_consts hslice
  have hs_loop := slice_meta_loop hslice
  have hs_epil := slice_meta_epil hslice
  have hflp : ∀ t < 27, t < (metaPrologueCode myBase B).length := fun t ht => by rw [metaPrologueCode_len]; exact ht
  have hfle : ∀ t < 8, t < metaEpilogueCode.length := fun t ht => by rw [metaEpilogueCode_len]; exact ht
  have hs_a : ∀ i < 7, BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 (8 * i)) =
      BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * i) := fun i hi => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (8 * i) := by interval_cases i <;> decide
    rw [hse, bv64_add]
  -- Prologue part 1 [0..14]: save ra, x18..x23 & call biZero(w+64, 28)
  obtain ⟨p0, rp0, hpc0, hmp0, hx5_0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hs_prol (k := 0) (hflp 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, rp1, hpc1, hmp1, hx5_1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hs_prol (k := 1) (hflp 1 (by decide)) hpc0) hpc0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_1, hrp0 .x10 (by decide), hx10, hx5_0, lui_val_0B0_meta, bv64_add]
  obtain ⟨s1, r1, hpcs1, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hs_prol (k := 2) (hflp 2 (by decide)) hpc1) hpc1 hw_buf (by decide) (by rw [h5_p1]; exact hs_a 0 (by decide))
  obtain ⟨s2, r2, hpcs2, hws2, hfs2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hs_prol (k := 3) (hflp 3 (by decide)) hpcs1) hpcs1 hw_buf (by decide) (by rw [hrs1 .x5, h5_p1]; exact hs_a 1 (by decide))
  obtain ⟨s3, r3, hpcs3, hws3, hfs3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hs_prol (k := 4) (hflp 4 (by decide)) hpcs2) hpcs2 hw_buf (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 2 (by decide))
  obtain ⟨s4, r4, hpcs4, hws4, hfs4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hs_prol (k := 5) (hflp 5 (by decide)) hpcs3) hpcs3 hw_buf (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 3 (by decide))
  obtain ⟨s5, r5, hpcs5, hws5, hfs5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hs_prol (k := 6) (hflp 6 (by decide)) hpcs4) hpcs4 hw_buf (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 4 (by decide))
  obtain ⟨s6, r6, hpcs6, hws6, hfs6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hs_prol (k := 7) (hflp 7 (by decide)) hpcs5) hpcs5 hw_buf (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 5 (by decide))
  obtain ⟨s7, r7, hpcs7, hws7, hfs7, hrs7⟩ := step_sd_buf_ex (regions := regions) (i := 6) (fetch_of_slice hs_prol (k := 8) (hflp 8 (by decide)) hpcs6) hpcs6 hw_buf (by decide) (by rw [hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact hs_a 6 (by decide))
  obtain ⟨q1, rq1, hpcq1, hmq1, hx18_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hs_prol (k := 9) (hflp 9 (by decide)) hpcs7) hpcs7 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx19_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hs_prol (k := 10) (hflp 10 (by decide)) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx20_3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hs_prol (k := 11) (hflp 11 (by decide)) hpcq2) hpcq2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx10_4, hrq4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hs_prol (k := 12) (hflp 12 (by decide)) hpcq3) hpcq3 (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx11_5, hrq5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hs_prol (k := 13) (hflp 13 (by decide)) hpcq4) hpcq4 (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx1_6, hrq6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hs_prol (k := 14) (hflp 14 (by decide)) hpcq5) hpcq5
    (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  have hr_s7 : ∀ r, s7.getReg r = p1.getReg r := fun r =>
    (hrs7 r).trans ((hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans (hrs1 r))))))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
  have h18_q3 : q3.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans (hx18_1.trans ((hr_s7 .x5).trans h5_p1)))
  have h19_q3 : q3.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq3 .x19 (by decide)).trans (hx19_2.trans ((hrq1 .x10 (by decide)).trans ((hr_s7 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10))))
  have h20_q3 : q3.getReg .x20 = BitVec.ofNat 64 m :=
    hx20_3.trans ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans ((hr_s7 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11))))
  let savedW : Nat → BitVec 64 := fun i => match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19 | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23
  have hsave_s7 : ∀ i < 7, rdW s7 (sb + OFF_DIVTMP + 8 * i) = savedW i := fun i hi => by
    have hlt := hw_buf.lt_pow64
    interval_cases i
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hfs2 _ (by omega) (by omega), hws1, hr_p1 .x1 (by decide), hra]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hws2, hrs1 .x18, hr_p1 .x18 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hfs4 _ (by omega) (by omega), hws3, hrs2 .x19, hrs1 .x19, hr_p1 .x19 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hws4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr_p1 .x20 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hws5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr_p1 .x21 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hws6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr_p1 .x22 (by decide)]; rfl
    · rw [hws7, hrs6 .x23, hrs5 .x23, hrs4 .x23, hrs3 .x23, hrs2 .x23, hrs1 .x23, hr_p1 .x23 (by decide)]; rfl
  have hz_buf : BufOk regions image (sb + OFF_DIVTMP + 64) 28 true := by
    have h := hw_buf.sub (off := 8) (n := 28) (by decide); rwa [show sb + OFF_DIVTMP + 8 * 8 = sb + OFF_DIVTMP + 64 by omega] at h
  obtain ⟨sZ, rZ, hpZ, hregZ, hmemZ, hZ_eq⟩ := biZero_spec (ret := myBase + 15) hB.hZero hz_buf (by decide)
    (ret_lt_pow64_of_small (by omega)) hpcq6 (by rw [hx1_6])
    (by rw [hrq6 .x10 (by decide), hrq5 .x10 (by decide), hx10_4, h18_q3, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide, bv64_add])
    (by rw [hrq6 .x11 (by decide), hx11_5]; decide)
  have hcsZ : ∀ r, IsCalleeSaved r → r ≠ .x1 → sZ.getReg r = q3.getReg r := fun r hr h1 =>
    (hregZ r (meta_cs_isNotTemp hr)).trans ((hrq6 r h1).trans ((hrq5 r (meta_cs_ne hr).2.2.2.2.1).trans (hrq4 r (meta_cs_ne hr).2.2.2.1)))
  -- Prologue part 2 [15..26]: copy s_top_sq -> den1Buf[0..1], init x21/x22/x23
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hs_prol (k := 15) (hflp 15 (by decide)) hpZ) hpZ (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hs_prol (k := 16) (hflp 16 (by decide)) hpcm1) hpcm1 (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_m3, hrm3⟩ := step_add_ex (regions := regions) (fetch_of_slice hs_prol (k := 17) (hflp 17 (by decide)) hpcm2) hpcm2 (by decide)
  have h5_m3 : m3.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S_TOP_SQ) := by
    rw [hx5_m3, hrm2 .x19 (by decide), hrm1 .x19 (by decide), (hcsZ .x19 (by decide) (by decide)).trans h19_q3,
        hx5_m2, hx5_m1, lui_val_465_meta, add_465_m1912_meta, bv64_add]
  obtain ⟨m4, rm4, hpcm4, hmm4, hx6_m4, hrm4⟩ := step_ld_buf_ex (regions := regions) (i := 0)
    (fetch_of_slice hs_prol (k := 18) (hflp 18 (by decide)) hpcm3) hpcm3 htop_buf (by decide)
    (by rw [h5_m3, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx7_m5, hrm5⟩ := step_ld_buf_ex (regions := regions) (i := 1)
    (fetch_of_slice hs_prol (k := 19) (hflp 19 (by decide)) hpcm4) hpcm4 htop_buf (by decide)
    (by rw [hrm4 .x5 (by decide), h5_m3, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]) (by decide)
  have h18_m5 : m5.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans
      ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcsZ .x18 (by decide) (by decide)).trans h18_q3)))))
  obtain ⟨m6, rm6, hpcm6, hwm6, hfm6, hrm6⟩ := step_sd_buf_ex (regions := regions) (i := 25)
    (fetch_of_slice hs_prol (k := 20) (hflp 20 (by decide)) hpcm5) hpcm5 hw_buf (by decide)
    (by rw [h18_m5, show signExtend12 (200 : BitVec 12) = BitVec.ofNat 64 200 by decide, bv64_add])
  obtain ⟨m7, rm7, hpcm7, hwm7, hfm7, hrm7⟩ := step_sd_buf_ex (regions := regions) (i := 26)
    (fetch_of_slice hs_prol (k := 21) (hflp 21 (by decide)) hpcm6) hpcm6 hw_buf (by decide)
    (by rw [hrm6 .x18, h18_m5, show signExtend12 (208 : BitVec 12) = BitVec.ofNat 64 208 by decide, bv64_add])
  obtain ⟨m8, rm8, hpcm8, hmm8, hx21_m8, hrm8⟩ := step_lui_ex (regions := regions) (fetch_of_slice hs_prol (k := 22) (hflp 22 (by decide)) hpcm7) hpcm7 (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx21_m9, hrm9⟩ := step_add_ex (regions := regions) (fetch_of_slice hs_prol (k := 23) (hflp 23 (by decide)) hpcm8) hpcm8 (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx22_m10, hrm10⟩ := step_lui_ex (regions := regions) (fetch_of_slice hs_prol (k := 24) (hflp 24 (by decide)) hpcm9) hpcm9 (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx22_m11, hrm11⟩ := step_add_ex (regions := regions) (fetch_of_slice hs_prol (k := 25) (hflp 25 (by decide)) hpcm10) hpcm10 (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx23_m12, hrm12⟩ := step_li12_ex (regions := regions) (fetch_of_slice hs_prol (k := 26) (hflp 26 (by decide)) hpcm11) hpcm11 (by decide)
  have hZ_w := (getU_eq_zero_iff _ _ _).mp hZ_eq
  have hmem_m12 : ∀ a, a < 2 ^ 64 → (a < sb + OFF_DIVTMP ∨ sb + OFF_DIVTMP + 288 ≤ a) → rdW m12 a = rdW s0 a := fun a ha hdisj => by
    have h1 : rdW m12 a = rdW m7 a := by unfold rdW MachineState.getMem; rw [hmm12, hmm11, hmm10, hmm9, hmm8]
    have h2 : rdW m5 a = rdW sZ a := by unfold rdW MachineState.getMem; rw [hmm5, hmm4, hmm3, hmm2, hmm1]
    have h3 : rdW q6 a = rdW s7 a := by unfold rdW MachineState.getMem; rw [hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]
    have h4 : rdW p1 a = rdW s0 a := by unfold rdW MachineState.getMem; rw [hmp1, hmp0]
    rw [h1, hfm7 a ha (by omega), hfm6 a ha (by omega), h2, hmemZ.rdW_eq ha (by omega), h3,
        hfs7 a ha (by omega), hfs6 a ha (by omega), hfs5 a ha (by omega), hfs4 a ha (by omega),
        hfs3 a ha (by omega), hfs2 a ha (by omega), hfs1 a ha (by omega), h4]
  have hpi_hi0_m12 : ∀ i, 3 ≤ i → i < 14 → rdW m12 (sb + OFF_DIVTMP + 64 + 8 * i) = 0#64 := fun i hi1 hi2 => by
    have h1 : rdW m12 (sb + OFF_DIVTMP + 64 + 8 * i) = rdW m7 (sb + OFF_DIVTMP + 64 + 8 * i) := by
      unfold rdW MachineState.getMem; rw [hmm12, hmm11, hmm10, hmm9, hmm8]
    have h2 : rdW m5 (sb + OFF_DIVTMP + 64 + 8 * i) = rdW sZ (sb + OFF_DIVTMP + 64 + 8 * i) := by
      unfold rdW MachineState.getMem; rw [hmm5, hmm4, hmm3, hmm2, hmm1]
    rw [h1, hfm7 _ (by have := hw_buf.lt_pow64; omega) (by omega), hfm6 _ (by have := hw_buf.lt_pow64; omega) (by omega), h2]
    exact hZ_w i (by omega)
  have h18_m12 : m12.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) :=
    (hrm12 .x18 (by decide)).trans ((hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans
      ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hrm7 .x18).trans ((hrm6 .x18).trans h18_m5))))))
  -- Sub-block 2 [27..88]: metaConstsCode
  obtain ⟨sC, rC, hpC, hregC, hmemC, hpi_sC, hln2_sC⟩ :=
    metaConsts_spec hs_consts mem hpcm12 h18_m12 hpi_hi0_m12
  have hden1_sC : getU sC (sb + OFF_DIVTMP + 200) 11 = sTop := by
    have hsp := getU_split_at sC (sb + OFF_DIVTMP + 200) 11 2 (by decide)
    have hhi0 : getU sC (sb + OFF_DIVTMP + 200 + 8 * 2) 9 = 0 := (getU_eq_zero_iff _ _ _).mpr fun i hi => by
      have hlt := hw_buf.lt_pow64
      rw [hmemC _ (by omega) (by omega) (by omega)]
      have h1 : rdW m12 (sb + OFF_DIVTMP + 200 + 8 * 2 + 8 * i) = rdW m7 (sb + OFF_DIVTMP + 200 + 8 * 2 + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hmm12, hmm11, hmm10, hmm9, hmm8]
      have h2 : rdW m5 (sb + OFF_DIVTMP + 200 + 8 * 2 + 8 * i) = rdW sZ (sb + OFF_DIVTMP + 200 + 8 * 2 + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hmm5, hmm4, hmm3, hmm2, hmm1]
      rw [h1, hfm7 _ (by omega) (by omega), hfm6 _ (by omega) (by omega), h2,
          show sb + OFF_DIVTMP + 200 + 8 * 2 + 8 * i = sb + OFF_DIVTMP + 64 + 8 * (19 + i) by omega]
      exact hZ_w (19 + i) (by omega)
    rw [hsp, show 11 - 2 = 9 by decide, hhi0, Nat.zero_mul, Nat.add_zero]
    dsimp only [sTop]
    have hEqW : ∀ i < 2, rdW sC (sb + OFF_DIVTMP + 200 + 8 * i) = rdW s0 (sb + OFF_S_TOP_SQ + 8 * i) := fun i hi => by
      have hlt := hw_buf.lt_pow64
      rw [hmemC _ (by omega) (by omega) (by omega)]
      have h1 : rdW m12 (sb + OFF_DIVTMP + 200 + 8 * i) = rdW m7 (sb + OFF_DIVTMP + 200 + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hmm12, hmm11, hmm10, hmm9, hmm8]
      rw [h1]
      have htop_sZ : ∀ k < 2, rdW sZ (sb + OFF_S_TOP_SQ + 8 * k) = rdW s0 (sb + OFF_S_TOP_SQ + 8 * k) := fun k hk => by
        have hlt2 := htop_buf.lt_pow64
        rw [hmemZ.rdW_eq (by omega) (by unfold OFF_S_TOP_SQ OFF_DIVTMP; omega)]
        have : rdW q6 (sb + OFF_S_TOP_SQ + 8 * k) = rdW s7 (sb + OFF_S_TOP_SQ + 8 * k) := by
          unfold rdW MachineState.getMem; rw [hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]
        rw [this, hfs7 _ (by omega) (by unfold OFF_S_TOP_SQ OFF_DIVTMP; omega),
            hfs6 _ (by omega) (by unfold OFF_S_TOP_SQ OFF_DIVTMP; omega),
            hfs5 _ (by omega) (by unfold OFF_S_TOP_SQ OFF_DIVTMP; omega),
            hfs4 _ (by omega) (by unfold OFF_S_TOP_SQ OFF_DIVTMP; omega),
            hfs3 _ (by omega) (by unfold OFF_S_TOP_SQ OFF_DIVTMP; omega),
            hfs2 _ (by omega) (by unfold OFF_S_TOP_SQ OFF_DIVTMP; omega),
            hfs1 _ (by omega) (by unfold OFF_S_TOP_SQ OFF_DIVTMP; omega)]
        unfold rdW MachineState.getMem; rw [hmp1, hmp0]
      interval_cases i
      · rw [hfm7 _ (by omega) (by omega), show sb + OFF_DIVTMP + 200 + 8 * 0 = sb + OFF_DIVTMP + 8 * 25 by omega,
            hwm6, hrm5 .x6 (by decide), hx6_m4]
        have : rdW m3 (sb + OFF_S_TOP_SQ + 8 * 0) = rdW sZ (sb + OFF_S_TOP_SQ + 8 * 0) := by unfold rdW MachineState.getMem; rw [hmm3, hmm2, hmm1]
        rw [this, htop_sZ 0 (by decide)]
      · rw [show sb + OFF_DIVTMP + 200 + 8 * 1 = sb + OFF_DIVTMP + 8 * 26 by omega, hwm7, hrm6 .x7, hx7_m5]
        have : rdW m4 (sb + OFF_S_TOP_SQ + 8 * 1) = rdW sZ (sb + OFF_S_TOP_SQ + 8 * 1) := by unfold rdW MachineState.getMem; rw [hmm4, hmm3, hmm2, hmm1]
        rw [this, htop_sZ 1 (by decide)]
    rw [getU_succ, getU_succ, getU_zero, getU_succ, getU_succ, getU_zero,
        hEqW 0 (by decide), hEqW 1 (by decide)]
  -- Loop invariant for `j = 0 .. m`
  let LInv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (myBase + 89) ∧
    st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) ∧
    st.getReg .x20 = BitVec.ofNat 64 m ∧
    st.getReg .x21 = BitVec.ofNat 64 (dEntryAddr sb j) ∧
    st.getReg .x22 = BitVec.ofNat 64 (kleinParamAddr sb j) ∧
    st.getReg .x23 = BitVec.ofNat 64 j ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      st.getReg r = s0.getReg r) ∧
    MemExcept s0 st (ExportMetaMod sb m) ∧
    (∀ i < 7, rdW st (sb + OFF_DIVTMP + 8 * i) = savedW i) ∧
    getU st (sb + OFF_DIVTMP + 64) 14 = PI_136 ∧
    getU st (sb + OFF_DIVTMP + 176) 3 = LN2_SQ_128_CEIL * 2 ^ 38 ∧
    getU st (sb + OFF_DIVTMP + 200) 11 = sTop ∧
    (∀ j' < j,
      rdW st (kleinParamAddr sb j' + 0)  = (params j').invSig2Lo ∧
      rdW st (kleinParamAddr sb j' + 8)  = (params j').invSig2Hi ∧
      rdW st (kleinParamAddr sb j' + 16) = (params j').cMaxFp ∧
      rdW st (kleinParamAddr sb j' + 24) = BitVec.ofNat 64 (params j').m_j)
  have hloop : ∀ rem, rem ≤ m → ∀ st, LInv (m - rem) st →
      ∃ stf, GuardedRunsLe regions image st stf (360000 * rem) (360000 * rem) ∧ LInv m stf := by
    intro rem
    induction rem with
    | zero => intro _ st h; rw [Nat.sub_zero] at h; exact ⟨st, GuardedRunsLe.zero _ _ _ |>.mono (by omega) (by omega), h⟩
    | succ c ih =>
      intro hcle st ⟨hps, h18s, h20s, h21s, h22s, h23s, hcss, hmems, hsaves, hpis, hln2s, hden1s, hvals⟩
      set j := m - (c + 1)
      have hjm : j < m := by omega
      have hDj_eq : getU st (dEntryAddr sb j) 14 = getU s0 (dEntryAddr sb j) 14 := getU_congr fun i hi =>
        hmems.rdW_eq (by have := (mem.dEntry_ok (j := j) (by omega)).lt_pow64; omega)
          (by unfold ExportMetaMod InRange dEntryAddr OFF_D OFF_DIVTMP OFF_KLEIN_PARAMS; omega)
      have hNb := hN_bounds j hjm
      obtain ⟨st1, rstep, hp1, hfrm1, h18_1, h20_1, h21_1, h22_1, h23_1, hcs1, hp0, hp8, hp16, hp24⟩ :=
        metaLoop_iter_spec hs_loop hLog2 hB hmy hbLog2 mem hm65 hjm hsTop_pos
          (by rw [hDj_eq]; exact hD_lt j hjm) (by rw [hDj_eq]; exact hNb.1) (by rw [hDj_eq]; exact hNb.2)
          hpis hln2s hden1s hps h18s h20s h21s h22s h23s
      have hj1_eq : j + 1 = m - c := by omega
      have hlt_w := hw_buf.lt_pow64
      obtain ⟨stf, rrest, hinvf⟩ := ih (by omega) st1
        ⟨hp1, h18_1, h20_1, by rw [h21_1, hj1_eq], by rw [h22_1, hj1_eq], by rw [h23_1, hj1_eq],
         fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs1 r hr h1 h21 h22 h23).trans (hcss r hr h1 h18 h19 h20 h21 h22 h23),
         fun a ha hn => by
           rw [hfrm1 a ha (by unfold ExportMetaMod InRange at hn; omega) (by unfold ExportMetaMod InRange at hn; unfold kleinParamAddr; omega)]
           exact hmems.rdW_eq ha hn,
         fun i hi => by
           rw [hfrm1 _ (by omega) (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega)]
           exact hsaves i hi,
         by rw [← hpis]; exact getU_congr fun i hi => hfrm1 _ (by omega) (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega),
         by rw [← hln2s]; exact getU_congr fun i hi => hfrm1 _ (by omega) (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega),
         by rw [← hden1s]; exact getU_congr fun i hi => hfrm1 _ (by omega) (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega),
         fun j' hj' => by
           by_cases hje : j' = j
           · subst hje; rw [hp0, hp8, hp16, hp24, hDj_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
           · have hltp := (mem.kleinParam_ok (j := j') (by omega)).lt_pow64
             have hfr : ∀ off < 32, rdW st1 (kleinParamAddr sb j' + off) = rdW st (kleinParamAddr sb j' + off) := fun off hoff =>
               hfrm1 _ (by omega) (by unfold kleinParamAddr OFF_KLEIN_PARAMS OFF_DIVTMP; omega) (by unfold kleinParamAddr; omega)
             rw [hfr 0 (by decide), hfr 8 (by decide), hfr 16 (by decide), hfr 24 (by decide)]
             exact hvals j' (by omega)⟩
      exact ⟨stf, (rstep.thenDo rrest).mono (by omega) (by omega), hinvf⟩
  have hsC_inv : LInv (m - m) sC := by
    rw [Nat.sub_self]
    refine ⟨by rw [hpC],
      (hregC .x18 (by decide)).trans h18_m12,
      (hregC .x20 (by decide)).trans ((hrm12 .x20 (by decide)).trans ((hrm11 .x20 (by decide)).trans
        ((hrm10 .x20 (by decide)).trans ((hrm9 .x20 (by decide)).trans ((hrm8 .x20 (by decide)).trans
          ((hrm7 .x20).trans ((hrm6 .x20).trans ((hrm5 .x20 (by decide)).trans ((hrm4 .x20 (by decide)).trans
            ((hrm3 .x20 (by decide)).trans ((hrm2 .x20 (by decide)).trans ((hrm1 .x20 (by decide)).trans
              ((hcsZ .x20 (by decide) (by decide)).trans h20_q3))))))))))))),
      by rw [hregC .x21 (by decide), hrm12 .x21 (by decide), hrm11 .x21 (by decide), hrm10 .x21 (by decide),
             hx21_m9, hrm8 .x19 (by decide), hrm7 .x19, hrm6 .x19, hrm5 .x19 (by decide), hrm4 .x19 (by decide),
             hrm3 .x19 (by decide), hrm2 .x19 (by decide), hrm1 .x19 (by decide),
             (hcsZ .x19 (by decide) (by decide)).trans h19_q3, hx21_m8, lui_val_053_meta, bv64_add]
         unfold dEntryAddr; rfl,
      by rw [hregC .x22 (by decide), hrm12 .x22 (by decide), hx22_m11, hrm10 .x19 (by decide), hrm9 .x19 (by decide),
             hrm8 .x19 (by decide), hrm7 .x19, hrm6 .x19, hrm5 .x19 (by decide), hrm4 .x19 (by decide),
             hrm3 .x19 (by decide), hrm2 .x19 (by decide), hrm1 .x19 (by decide),
             (hcsZ .x19 (by decide) (by decide)).trans h19_q3, hx22_m10, lui_val_45C_meta, bv64_add]
         unfold kleinParamAddr; rfl,
      by rw [hregC .x23 (by decide), hx23_m12, sext12_zero],
      fun r hr h1 h18 h19 h20 h21 h22 h23 =>
        (hregC r (meta_cs_ne hr).1).trans ((hrm12 r h23).trans ((hrm11 r h22).trans ((hrm10 r h22).trans
          ((hrm9 r h21).trans ((hrm8 r h21).trans ((hrm7 r).trans ((hrm6 r).trans ((hrm5 r (meta_cs_ne hr).2.2.1).trans
            ((hrm4 r (meta_cs_ne hr).2.1).trans ((hrm3 r (meta_cs_ne hr).1).trans ((hrm2 r (meta_cs_ne hr).1).trans
              ((hrm1 r (meta_cs_ne hr).1).trans ((hcsZ r hr h1).trans ((hrq3 r h20).trans
                ((hrq2 r h19).trans ((hrq1 r h18).trans ((hr_s7 r).trans (hr_p1 r (meta_cs_ne hr).1)))))))))))))))))),
      fun a ha hn => by
        rw [hmemC a ha (by unfold ExportMetaMod InRange at hn; omega) (by unfold ExportMetaMod InRange at hn; omega)]
        exact hmem_m12 a ha (by unfold ExportMetaMod InRange at hn; omega),
      fun i hi => by
        have hlt := hw_buf.lt_pow64
        rw [hmemC _ (by omega) (by omega) (by omega)]
        have h1 : rdW m12 (sb + OFF_DIVTMP + 8 * i) = rdW m7 (sb + OFF_DIVTMP + 8 * i) := by unfold rdW MachineState.getMem; rw [hmm12, hmm11, hmm10, hmm9, hmm8]
        have h2 : rdW m5 (sb + OFF_DIVTMP + 8 * i) = rdW sZ (sb + OFF_DIVTMP + 8 * i) := by unfold rdW MachineState.getMem; rw [hmm5, hmm4, hmm3, hmm2, hmm1]
        have h3 : rdW q6 (sb + OFF_DIVTMP + 8 * i) = rdW s7 (sb + OFF_DIVTMP + 8 * i) := by unfold rdW MachineState.getMem; rw [hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]
        rw [h1, hfm7 _ (by omega) (by omega), hfm6 _ (by omega) (by omega), h2, hmemZ.rdW_eq (by omega) (by omega), h3]
        exact hsave_s7 i hi,
      hpi_sC, hln2_sC, hden1_sC, fun j' hj' => by omega⟩
  obtain ⟨sEnd, rloop, hpEnd, h18E, h20E, _, _, h23E, hcsE, hmemE, hsaveE, _, _, _, hvalE⟩ := hloop m le_rfl sC hsC_inv
  -- Exit loop [89 -> 138] + Epilogue [138..145]
  obtain ⟨e0, re0, hpce0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions)
    (fetch_of_slice hs_loop (k := 0) (by rw [metaLoopCode_len]; decide) hpEnd) hpEnd
    (by rw [h23E, h20E])
    (meta_pcAt_br (myBase + 89) (by omega) (by decide) (by decide))
  have hpce0' : e0.pc = pcAt (myBase + 138 + 0) := by rw [hpce0]
  have h18_e0 : e0.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := (hre0 .x18).trans h18E
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hs_epil (k := 0) (hfle 0 (by decide)) hpce0') hpce0' hw_buf.toRead (by decide) (by rw [h18_e0]; exact hs_a 0 (by decide)) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx19_e2, hre2⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hs_epil (k := 1) (hfle 1 (by decide)) hpce1) hpce1 hw_buf.toRead (by decide) (by rw [hre1 .x18 (by decide), h18_e0]; exact hs_a 2 (by decide)) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx20_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hs_epil (k := 2) (hfle 2 (by decide)) hpce2) hpce2 hw_buf.toRead (by decide) (by rw [hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 3 (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx21_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hs_epil (k := 3) (hfle 3 (by decide)) hpce3) hpce3 hw_buf.toRead (by decide) (by rw [hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 4 (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx22_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hs_epil (k := 4) (hfle 4 (by decide)) hpce4) hpce4 hw_buf.toRead (by decide) (by rw [hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 5 (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx23_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hs_epil (k := 5) (hfle 5 (by decide)) hpce5) hpce5 hw_buf.toRead (by decide) (by rw [hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 6 (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx18_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hs_epil (k := 6) (hfle 6 (by decide)) hpce6) hpce6 hw_buf.toRead (by decide) (by rw [hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), h18_e0]; exact hs_a 1 (by decide)) (by decide)
  have hx1_e7 : e7.getReg .x1 = pcAt ret := by
    rw [hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide),
        hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1]
    have : rdW e0 (sb + OFF_DIVTMP + 8 * 0) = rdW sEnd (sb + OFF_DIVTMP + 8 * 0) := by unfold rdW MachineState.getMem; rw [hme0]
    rw [this, hsaveE 0 (by decide)]; rfl
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hs_epil (k := 7) (hfle 7 (by decide)) hpce7) hpce7 hx1_e7 hret
  have hmf_E : sf.mem = sEnd.mem := hmf.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))))))
  have rP1 := GuardedRunsLe.of_exact ((((((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6)
  have rP2 := GuardedRunsLe.of_exact (((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12)
  have rEpi := GuardedRunsLe.of_exact ((((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo rret)
  have rtot := ((((rP1.thenDo rZ).thenDo rP2).thenDo rC).thenDo rloop).thenDo rEpi
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf, hmemE.trans (MemExcept.of_mem_eq hmf_E _), ?_, ?_⟩
  · intro r hr
    have hld : ∀ i < 7, rdW e0 (sb + OFF_DIVTMP + 8 * i) = savedW i := fun i hi => by
      have : rdW e0 (sb + OFF_DIVTMP + 8 * i) = rdW sEnd (sb + OFF_DIVTMP + 8 * i) := by unfold rdW MachineState.getMem; rw [hme0]
      rw [this]; exact hsaveE i hi
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hrf .x1, hx1_e7, hra]
    · exact (hrf .x8).trans ((hre7 .x8 (by decide)).trans ((hre6 .x8 (by decide)).trans ((hre5 .x8 (by decide)).trans
        ((hre4 .x8 (by decide)).trans ((hre3 .x8 (by decide)).trans ((hre2 .x8 (by decide)).trans
          ((hre1 .x8 (by decide)).trans ((hre0 .x8).trans (hcsE .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x9).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans
        ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans
          ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans (hcsE .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · rw [hrf .x18, hx18_e7]; have : ∀ a, rdW e6 a = rdW e0 a := fun a => by unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1]
      rw [this, hld 1 (by decide)]; rfl
    · rw [hrf .x19, hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hre4 .x19 (by decide), hre3 .x19 (by decide), hx19_e2]
      have : ∀ a, rdW e1 a = rdW e0 a := fun a => by unfold rdW MachineState.getMem; rw [hme1]
      rw [this, hld 2 (by decide)]; rfl
    · rw [hrf .x20, hre7 .x20 (by decide), hre6 .x20 (by decide), hre5 .x20 (by decide), hre4 .x20 (by decide), hx20_e3]
      have : ∀ a, rdW e2 a = rdW e0 a := fun a => by unfold rdW MachineState.getMem; rw [hme2, hme1]
      rw [this, hld 3 (by decide)]; rfl
    · rw [hrf .x21, hre7 .x21 (by decide), hre6 .x21 (by decide), hre5 .x21 (by decide), hx21_e4]
      have : ∀ a, rdW e3 a = rdW e0 a := fun a => by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1]
      rw [this, hld 4 (by decide)]; rfl
    · rw [hrf .x22, hre7 .x22 (by decide), hre6 .x22 (by decide), hx22_e5]
      have : ∀ a, rdW e4 a = rdW e0 a := fun a => by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1]
      rw [this, hld 5 (by decide)]; rfl
    · rw [hrf .x23, hre7 .x23 (by decide), hx23_e6]
      have : ∀ a, rdW e5 a = rdW e0 a := fun a => by unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1]
      rw [this, hld 6 (by decide)]; rfl
    · exact (hrf .x24).trans ((hre7 .x24 (by decide)).trans ((hre6 .x24 (by decide)).trans ((hre5 .x24 (by decide)).trans
        ((hre4 .x24 (by decide)).trans ((hre3 .x24 (by decide)).trans ((hre2 .x24 (by decide)).trans
          ((hre1 .x24 (by decide)).trans ((hre0 .x24).trans (hcsE .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x25).trans ((hre7 .x25 (by decide)).trans ((hre6 .x25 (by decide)).trans ((hre5 .x25 (by decide)).trans
        ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans ((hre2 .x25 (by decide)).trans
          ((hre1 .x25 (by decide)).trans ((hre0 .x25).trans (hcsE .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x26).trans ((hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans ((hre5 .x26 (by decide)).trans
        ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans
          ((hre1 .x26 (by decide)).trans ((hre0 .x26).trans (hcsE .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
    · exact (hrf .x27).trans ((hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans ((hre5 .x27 (by decide)).trans
        ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans
          ((hre1 .x27 (by decide)).trans ((hre0 .x27).trans (hcsE .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
  · intro j hjm
    have hrw : ∀ a, rdW sf a = rdW sEnd a := fun a => by unfold rdW MachineState.getMem; rw [hmf_E]
    rw [hrw, hrw, hrw, hrw]; exact hvalE j hjm

end Submission.Step0
