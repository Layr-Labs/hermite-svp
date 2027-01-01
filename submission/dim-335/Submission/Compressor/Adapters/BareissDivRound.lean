import Submission.Compressor.Adapters.JalrWrap
import Submission.Compressor.Adapters.BareissMath
import Submission.Compressor.Common.BigIntLeaf
import Submission.Compressor.Primal.BigIntDiv
import Submission.Compressor.Primal.DiagScale

/-!
# Relocatable RV64IM Exact Signed Half-ULP Rounded Division (`bareissDivRoundSCode`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`
via `SliceAt`, reusing our audited core kernels (`biZeroCode`, `biCopyCode`, `biAddCode`,
`biNegCode`, `biShr1Code`, `biDivRemUCode`):

- `bareissLeafLibCode` (154 instrs): contiguous slice of the 6 audited leaf/div helpers.
- `bareissDivRoundSBodyCode` (87 instrs) + `JALR` + `bareissLeafLibCode` =
  `bareissDivRoundSCode` (242 instrs, ZERO hardware `DIV`/`REM`, ZERO stack):
  - Args: `x10 = out_ptr`, `x11 = num_ptr` (`L_in` signed), `x12 = den_ptr` (`L_in` positive),
    `x13 = L_in`, `x14 = P_words`, `x15 = L_out`, `x16 = work_ptr` (`15 + 3 * P_words + 4 * L_in` words).
  - Computes `q_mag := (2^(64 * P_words) * |num| + den / 2) / den` via audited `biDivRemUCode`,
    zero-extends/truncates to `L_out` limbs, and negates in-place via `biNegCode` iff `num < 0`.
  - Preserves **`IsFullCalleeSaved` (`sp` + all 13 `IsCalleeSaved`)** with zero stack, returns
    to ANY 4-byte-aligned `retPC`, touches ONLY `out_ptr` and `work_ptr`, and proves BOTH:
    1. When `0 ≤ getS s num L_in`: `getU sf out L_out = bareissRoundU P_words (getU s num L_in) (getU s den L_in)`
       (full unsigned `L_out`-limb range for `D_out[i]`), AND
    2. For ANY signed `num` (including negative & `INT_MIN`) with `bareissRoundU < 2^(64 * L_out - 1)`:
       `getS sf out L_out = bareissRoundS P_words (getS s num L_in) (getU s den L_in)`!
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

-- =====================================================================
-- Section 1: Code Definitions, Lengths, Encodability & `sp`-Safety
-- =====================================================================

/-- Contiguous 154-instruction slice of the 6 audited core helpers used by Bareiss conversion. -/
def bareissLeafLibCode : List Instruction :=
  biZeroCode ++ biCopyCode ++ biAddCode ++ biNegCode ++ biShr1Code ++ biDivRemUCode

def divOffZero : Nat := 88
def divOffCopy : Nat := 96
def divOffAdd  : Nat := 106
def divOffNeg  : Nat := 125
def divOffShr1 : Nat := 139
def divOffDiv  : Nat := 153

/-- Relocatable 87-instruction body for exact signed half-ULP rounded division
`out := bareissRoundS P_words num den` (`out_ptr, num_ptr, den_ptr, L_in, P_words, L_out, work_ptr`
in `x10..x16`). -/
def bareissDivRoundSBodyCode : List Instruction :=
  -- Part 1 (0..31): save ra, s0..s8; move args to s0..s6; cache sub-ptrs; extract is_neg into s8
  [ .base (.SD   .x16 .x1  (0 : BitVec 12))           -- 0:  save ra
  , .base (.SD   .x16 .x8  (8 : BitVec 12))           -- 1:  save s0
  , .base (.SD   .x16 .x9  (16 : BitVec 12))          -- 2:  save s1
  , .base (.SD   .x16 .x18 (24 : BitVec 12))          -- 3:  save s2
  , .base (.SD   .x16 .x19 (32 : BitVec 12))          -- 4:  save s3
  , .base (.SD   .x16 .x20 (40 : BitVec 12))          -- 5:  save s4
  , .base (.SD   .x16 .x21 (48 : BitVec 12))          -- 6:  save s5
  , .base (.SD   .x16 .x22 (56 : BitVec 12))          -- 7:  save s6
  , .base (.SD   .x16 .x23 (64 : BitVec 12))          -- 8:  save s7
  , .base (.SD   .x16 .x24 (72 : BitVec 12))          -- 9:  save s8
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))           -- 10: s0 = out_ptr
  , .base (.ADDI .x9  .x11 (0 : BitVec 12))           -- 11: s1 = num_ptr
  , .base (.ADDI .x18 .x12 (0 : BitVec 12))           -- 12: s2 = den_ptr
  , .base (.ADDI .x19 .x13 (0 : BitVec 12))           -- 13: s3 = L_in
  , .base (.ADDI .x20 .x14 (0 : BitVec 12))           -- 14: s4 = P_words
  , .base (.ADDI .x21 .x15 (0 : BitVec 12))           -- 15: s5 = L_out
  , .base (.ADDI .x22 .x16 (0 : BitVec 12))           -- 16: s6 = work_ptr
  , .base (.ADD  .x23 .x20 .x19)                      -- 17: s7 = L_num = P_words + L_in
  , .base (.ADDI .x5  .x22 (112 : BitVec 12))         -- 18: halfDPtr = work_ptr + 8*14
  , .base (.SD   .x22 .x5  (80 : BitVec 12))          -- 19: work[10] = halfDPtr
  , .base (.SLLI .x6  .x23 (3#6))                     -- 20: 8 * L_num
  , .base (.ADD  .x5  .x5  .x6)                       -- 21: numBufPtr
  , .base (.SD   .x22 .x5  (88 : BitVec 12))          -- 22: work[11] = numBufPtr
  , .base (.ADD  .x5  .x5  .x6)                       -- 23: quotPtr
  , .base (.SD   .x22 .x5  (96 : BitVec 12))          -- 24: work[12] = quotPtr
  , .base (.ADD  .x5  .x5  .x6)                       -- 25: remPtr
  , .base (.SD   .x22 .x5  (104 : BitVec 12))         -- 26: work[13] = remPtr
  , .base (.ADDI .x5  .x19 (BitVec.ofInt 12 (-1)))    -- 27: L_in - 1
  , .base (.SLLI .x5  .x5  (3#6))                     -- 28: 8 * (L_in - 1)
  , .base (.ADD  .x5  .x9  .x5)                       -- 29: num_ptr + 8 * (L_in - 1)
  , .base (.LD   .x5  .x5  (0 : BitVec 12))           -- 30: top limb of num
  , .base (.SRLI .x24 .x5  (63#6))                    -- 31: s8 = is_neg (0 or 1)
  -- Part 2 (32..43): numBuf := 2^(64 * P_words) * |num|
  , .base (.LD   .x10 .x22 (88 : BitVec 12))          -- 32: numBufPtr
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))           -- 33: P_words
  , .base (.JAL  .x1  (relJalOff 34 divOffZero))      -- 34: biZero(numBuf, P_words)
  , .base (.LD   .x5  .x22 (88 : BitVec 12))          -- 35: numBufPtr
  , .base (.SLLI .x6  .x20 (3#6))                     -- 36: 8 * P_words
  , .base (.ADD  .x10 .x5  .x6)                       -- 37: numBuf + 8 * P_words
  , .base (.ADDI .x11 .x9  (0 : BitVec 12))           -- 38: num_ptr
  , .base (.ADDI .x12 .x19 (0 : BitVec 12))           -- 39: L_in
  , .base (.BNE  .x24 .x0  (relBranchOff 40 43))      -- 40: if is_neg != 0 goto 43
  , .base (.JAL  .x1  (relJalOff 41 divOffCopy))      -- 41: biCopy
  , .base (.JAL  .x0  (relJalOff 42 44))              -- 42: goto 44
  , .base (.JAL  .x1  (relJalOff 43 divOffNeg))       -- 43: biNeg
  -- Part 3 (44..62): halfD := den / 2, numBuf += halfD, biDivRemU(quot, rem, numBuf, den, L_num, L_in)
  , .base (.LD   .x10 .x22 (80 : BitVec 12))          -- 44: halfDPtr
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))           -- 45: L_num
  , .base (.JAL  .x1  (relJalOff 46 divOffZero))      -- 46: biZero(halfD, L_num)
  , .base (.LD   .x10 .x22 (80 : BitVec 12))          -- 47: halfDPtr
  , .base (.ADDI .x11 .x18 (0 : BitVec 12))           -- 48: den_ptr
  , .base (.ADDI .x12 .x19 (0 : BitVec 12))           -- 49: L_in
  , .base (.JAL  .x1  (relJalOff 50 divOffShr1))      -- 50: biShr1(halfD, den, L_in)
  , .base (.LD   .x10 .x22 (88 : BitVec 12))          -- 51: numBufPtr
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))           -- 52: numBufPtr
  , .base (.LD   .x12 .x22 (80 : BitVec 12))          -- 53: halfDPtr
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))           -- 54: L_num
  , .base (.JAL  .x1  (relJalOff 55 divOffAdd))       -- 55: biAdd(numBuf, numBuf, halfD, L_num)
  , .base (.LD   .x10 .x22 (96 : BitVec 12))          -- 56: quotPtr
  , .base (.LD   .x11 .x22 (104 : BitVec 12))         -- 57: remPtr
  , .base (.LD   .x12 .x22 (88 : BitVec 12))          -- 58: numBufPtr
  , .base (.ADDI .x13 .x18 (0 : BitVec 12))           -- 59: den_ptr
  , .base (.ADDI .x14 .x23 (0 : BitVec 12))           -- 60: L_num
  , .base (.ADDI .x15 .x19 (0 : BitVec 12))           -- 61: L_in
  , .base (.JAL  .x1  (relJalOff 62 divOffDiv))       -- 62: biDivRemU
  -- Part 4 (63..76): out := zero-extend/trunc(quot, L_out); if is_neg != 0 then biNeg(out, out, L_out)
  , .base (.ADDI .x10 .x8  (0 : BitVec 12))           -- 63: out_ptr
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))           -- 64: L_out
  , .base (.JAL  .x1  (relJalOff 65 divOffZero))      -- 65: biZero(out_ptr, L_out)
  , .base (.ADDI .x10 .x8  (0 : BitVec 12))           -- 66: out_ptr
  , .base (.LD   .x11 .x22 (96 : BitVec 12))          -- 67: quotPtr
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))           -- 68: copy_len = L_out
  , .base (.BLTU .x21 .x23 (relBranchOff 69 71))      -- 69: if L_out < L_num goto 71
  , .base (.ADDI .x12 .x23 (0 : BitVec 12))           -- 70: copy_len = L_num
  , .base (.JAL  .x1  (relJalOff 71 divOffCopy))      -- 71: biCopy(out_ptr, quotPtr, min(L_out, L_num))
  , .base (.BEQ  .x24 .x0  (relBranchOff 72 77))      -- 72: if is_neg == 0 goto 77
  , .base (.ADDI .x10 .x8  (0 : BitVec 12))           -- 73: out_ptr
  , .base (.ADDI .x11 .x8  (0 : BitVec 12))           -- 74: out_ptr
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))           -- 75: L_out
  , .base (.JAL  .x1  (relJalOff 76 divOffNeg))       -- 76: biNeg(out_ptr, out_ptr, L_out)
  -- Part 5 (77..86): restore ra, s0..s8 (s6 = x22 last!)
  , .base (.LD   .x1  .x22 (0 : BitVec 12))           -- 77: restore ra
  , .base (.LD   .x8  .x22 (8 : BitVec 12))           -- 78: restore s0
  , .base (.LD   .x9  .x22 (16 : BitVec 12))          -- 79: restore s1
  , .base (.LD   .x18 .x22 (24 : BitVec 12))          -- 80: restore s2
  , .base (.LD   .x19 .x22 (32 : BitVec 12))          -- 81: restore s3
  , .base (.LD   .x20 .x22 (40 : BitVec 12))          -- 82: restore s4
  , .base (.LD   .x21 .x22 (48 : BitVec 12))          -- 83: restore s5
  , .base (.LD   .x23 .x22 (64 : BitVec 12))          -- 84: restore s7
  , .base (.LD   .x24 .x22 (72 : BitVec 12))          -- 85: restore s8
  , .base (.LD   .x22 .x22 (56 : BitVec 12))          -- 86: restore s6 LAST
  ]

/-- Self-contained 242-instruction relocatable `JALR`-returning signed half-ULP rounded division
subroutine (`jalrWrapCode bareissDivRoundSBodyCode ++ bareissLeafLibCode`). -/
def bareissDivRoundSCode : List Instruction :=
  jalrWrapCode bareissDivRoundSBodyCode ++ bareissLeafLibCode

private theorem len_biZero : biZeroCode.length = 8 := rfl
private theorem len_biCopy : biCopyCode.length = 10 := rfl
private theorem len_biAdd  : biAddCode.length = 19 := rfl
private theorem len_biNeg  : biNegCode.length = 14 := rfl
private theorem len_biDiv  : biDivRemUCode.length = 89 := by
  simp only [biDivRemUCode, List.length_append, divShl1AddBitCode, divCmpGeCode, divSubIfGeCode]; rfl

theorem bareissLeafLibCode_length : bareissLeafLibCode.length = 154 := by
  simp only [bareissLeafLibCode, List.length_append, len_biZero, len_biCopy, len_biAdd,
    len_biNeg, biShr1Code_length, len_biDiv]

theorem bareissDivRoundSBodyCode_length : bareissDivRoundSBodyCode.length = 87 := rfl

theorem bareissDivRoundSCode_length : bareissDivRoundSCode.length = 242 := by
  simp only [bareissDivRoundSCode, jalrWrapCode, List.length_append, List.length_singleton,
    bareissDivRoundSBodyCode_length, bareissLeafLibCode_length]

theorem bareissLeafLibCode_encodable : bareissLeafLibCode.all isEncodable = true := by
  unfold bareissLeafLibCode
  simp only [List.all_append, biZeroCode_encodable, biCopyCode_encodable, biAddCode_encodable,
    biNegCode_encodable, biShr1Code_encodable, biDivRemUCode_encodable, Bool.and_self]

theorem bareissDivRoundSBodyCode_encodable : bareissDivRoundSBodyCode.all isEncodable = true := by
  decide

theorem bareissDivRoundSCode_encodable : bareissDivRoundSCode.all isEncodable = true := by
  unfold bareissDivRoundSCode
  rw [List.all_append, jalrWrapCode_encodable bareissDivRoundSBodyCode_encodable,
      bareissLeafLibCode_encodable]; rfl

theorem bareissLeafLibCode_preservesSp : codePreservesSp bareissLeafLibCode = true := by decide
theorem bareissDivRoundSBodyCode_preservesSp : codePreservesSp bareissDivRoundSBodyCode = true := by decide
theorem bareissDivRoundSCode_preservesSp : codePreservesSp bareissDivRoundSCode = true :=
  codePreservesSp_append (jalrWrapCode_preservesSp bareissDivRoundSBodyCode_preservesSp)
    bareissLeafLibCode_preservesSp

/-- Scratch words required by `bareissDivRoundSCode` (`15 + 3 * P_words + 4 * L_in`). -/
def divWorkWords (L_in P_words : Nat) : Nat :=
  15 + 3 * P_words + 4 * L_in

/-- Proven RV64IM cycle upper bound for `bareissDivRoundSCode`. -/
def divRoundSCyc (L_in P_words L_out : Nat) : Nat :=
  let L_num := P_words + L_in
  134 + 6 * P_words + 28 * L_in + 27 * L_num + 17 * L_out + 8 * min L_out L_num +
    64 * L_num * (51 + 36 * L_in)

private theorem dr_ret_lt {base k : Nat} (hbase : 0x1000 + 4 * (base + 242) < 2 ^ 64) (hk : k ≤ 242) :
    0x1000 + 4 * (base + k) < 2 ^ 64 := by omega

-- =====================================================================
-- Section 2: Slice Extractors & Arithmetic Helpers
-- =====================================================================

private theorem dr_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem dr_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem divSlice_leaf {image : Image} {base : Nat} (h : SliceAt image base bareissDivRoundSCode) :
    SliceAt image (base + divOffZero) bareissLeafLibCode := by
  have hr := h.right
  have hlen : (jalrWrapCode bareissDivRoundSBodyCode).length = divOffZero := by
    simp only [jalrWrapCode, List.length_append, List.length_singleton,
      bareissDivRoundSBodyCode_length, divOffZero]
  rwa [hlen] at hr

theorem divSlice_zero {image : Image} {base : Nat} (h : SliceAt image base bareissDivRoundSCode) :
    SliceAt image (base + divOffZero) biZeroCode :=
  (divSlice_leaf h).left.left.left.left.left

theorem divSlice_copy {image : Image} {base : Nat} (h : SliceAt image base bareissDivRoundSCode) :
    SliceAt image (base + divOffCopy) biCopyCode := by
  have hr := (divSlice_leaf h).left.left.left.left.right
  have heq : base + divOffZero + biZeroCode.length = base + divOffCopy := by
    rw [len_biZero]; unfold divOffZero divOffCopy; omega
  rwa [heq] at hr

private theorem divSlice_add {image : Image} {base : Nat} (h : SliceAt image base bareissDivRoundSCode) :
    SliceAt image (base + divOffAdd) biAddCode := by
  have hr := (divSlice_leaf h).left.left.left.right
  have heq : base + divOffZero + (biZeroCode ++ biCopyCode).length = base + divOffAdd := by
    simp only [List.length_append, len_biZero, len_biCopy]; unfold divOffZero divOffAdd; omega
  rwa [heq] at hr

private theorem divSlice_neg {image : Image} {base : Nat} (h : SliceAt image base bareissDivRoundSCode) :
    SliceAt image (base + divOffNeg) biNegCode := by
  have hr := (divSlice_leaf h).left.left.right
  have heq : base + divOffZero + (biZeroCode ++ biCopyCode ++ biAddCode).length = base + divOffNeg := by
    simp only [List.length_append, len_biZero, len_biCopy, len_biAdd]; unfold divOffZero divOffNeg; omega
  rwa [heq] at hr

private theorem divSlice_shr1 {image : Image} {base : Nat} (h : SliceAt image base bareissDivRoundSCode) :
    SliceAt image (base + divOffShr1) biShr1Code := by
  have hr := (divSlice_leaf h).left.right
  have heq : base + divOffZero + (biZeroCode ++ biCopyCode ++ biAddCode ++ biNegCode).length =
      base + divOffShr1 := by
    simp only [List.length_append, len_biZero, len_biCopy, len_biAdd, len_biNeg]
    unfold divOffZero divOffShr1; omega
  rwa [heq] at hr

private theorem divSlice_div {image : Image} {base : Nat} (h : SliceAt image base bareissDivRoundSCode) :
    SliceAt image (base + divOffDiv) biDivRemUCode := by
  have hr := (divSlice_leaf h).right
  have heq : base + divOffZero + (biZeroCode ++ biCopyCode ++ biAddCode ++ biNegCode ++ biShr1Code).length =
      base + divOffDiv := by
    simp only [List.length_append, len_biZero, len_biCopy, len_biAdd, len_biNeg, biShr1Code_length]
    unfold divOffZero divOffDiv; omega
  rwa [heq] at hr

/-- If `getU s ptr L_src < 2^(64 * L_dst)` and `L_dst ≤ L_src`, truncating to `L_dst` limbs
preserves the exact unsigned value. -/
private theorem getU_trunc_eq {s : State} {ptr L_src L_dst : Nat}
    (hle : L_dst ≤ L_src) (hlt : getU s ptr L_src < 2 ^ (64 * L_dst)) :
    getU s ptr L_dst = getU s ptr L_src := by
  have hsp := getU_split_at s ptr L_src L_dst hle
  have hhi0 : getU s (ptr + 8 * L_dst) (L_src - L_dst) = 0 := by
    by_contra hnz
    have : 1 * 2 ^ (64 * L_dst) ≤ getU s (ptr + 8 * L_dst) (L_src - L_dst) * 2 ^ (64 * L_dst) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [hhi0, Nat.zero_mul, Nat.add_zero] at hsp
  exact hsp.symm

/-- For any signed `L_in`-limb integer at `num_ptr`, its sign bit `(top >>> 63)` is `0` iff
`getS ≥ 0` and `1` iff `getS < 0`, and `|getS|` equals `getU` (when nonneg) or `2^(64*L_in) - getU` (when neg). -/
private theorem getS_sign_natAbs {s : State} {ptr L : Nat} (hL : 1 ≤ L) :
    let top := rdW s (ptr + 8 * (L - 1))
    (top.toNat < 2 ^ 63 → 0 ≤ getS s ptr L ∧ (getS s ptr L).natAbs = getU s ptr L) ∧
    (¬(top.toNat < 2 ^ 63) → getS s ptr L < 0 ∧
      ((getS s ptr L).natAbs : Int) + (getU s ptr L : Int) = (2 ^ (64 * L) : Int)) := by
  dsimp only
  have heq := getS_eq_getU_sub_sign s ptr L (by omega)
  have hlt := getU_lt s ptr L
  have htop := getU_split_top s ptr L (by omega)
  have hph : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L - 1 = 63 + 64 * (L - 1) by omega, Nat.pow_add]
  have hp : 2 ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
    conv_lhs => rw [show 64 * L = (64 * L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  constructor
  · intro h
    simp only [h, ↓reduceIte, Int.sub_zero] at heq
    exact ⟨by omega, by omega⟩
  · intro h
    simp only [h, ↓reduceIte] at heq
    have hge_top : 2 ^ 63 ≤ (rdW s (ptr + 8 * (L - 1))).toNat := Nat.le_of_not_lt h
    have hge_u : 2 ^ (64 * L - 1) ≤ getU s ptr L := by
      rw [htop, hph]; nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * (L - 1))]
    have hlt_i : (getU s ptr L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast hlt
    have hge_i : (2 ^ (64 * L - 1) : Int) ≤ (getU s ptr L : Int) := by exact_mod_cast hge_u
    have hneg : getS s ptr L < 0 := by omega
    exact ⟨hneg, by omega⟩

-- =====================================================================
-- Section 3: Chunked Proof of `bareissDivRoundSBodyCode` (Parts 1..5)
-- =====================================================================

/-- Context bundle for `bareissDivRoundSBodyCode` sub-lemmas (keeps local contexts lean!). -/
private structure DRCtx (regions : MemoryRegions) (image : Image)
    (base out num den L_in P_words L_out work : Nat) (s0 : State) : Prop where
  hsl      : SliceAt image base bareissDivRoundSCode
  hout     : BufOk regions image out L_out true
  hnum     : BufOk regions image num L_in false
  hden     : BufOk regions image den L_in false
  hwork    : BufOk regions image work (divWorkWords L_in P_words) true
  hdisj_on : out + 8 * L_out ≤ num ∨ num + 8 * L_in ≤ out
  hdisj_od : out + 8 * L_out ≤ den ∨ den + 8 * L_in ≤ out
  hdisj_ow : out + 8 * L_out ≤ work ∨ work + 8 * divWorkWords L_in P_words ≤ out
  hdisj_wn : work + 8 * divWorkWords L_in P_words ≤ num ∨ num + 8 * L_in ≤ work
  hdisj_wd : work + 8 * divWorkWords L_in P_words ≤ den ∨ den + 8 * L_in ≤ work
  hLin_pos : 1 ≤ L_in
  hLout_pos : 1 ≤ L_out
  hL_bnd   : L_in + P_words + L_out < 2 ^ 20
  hbase    : 0x1000 + 4 * (base + 242) < 2 ^ 64
  hden_pos : 0 < getU s0 den L_in
  hden_s   : getU s0 den L_in < 2 ^ (64 * L_in - 1)

private abbrev drLnum (L_in P_words : Nat) : Nat := P_words + L_in
private abbrev drHalfD (work : Nat) : Nat := work + 112
private abbrev drNumBuf (work L_in P_words : Nat) : Nat := work + 112 + 8 * drLnum L_in P_words
private abbrev drQuot (work L_in P_words : Nat) : Nat := work + 112 + 16 * drLnum L_in P_words
private abbrev drRem (work L_in P_words : Nat) : Nat := work + 112 + 24 * drLnum L_in P_words

private abbrev DRMod (out L_out work L_in P_words : Nat) (a : Nat) : Prop :=
  InRange a out (out + 8 * L_out) ∨ InRange a work (work + 8 * divWorkWords L_in P_words)

/-- Active invariant held between Parts 1..4 of `bareissDivRoundSBodyCode`. -/
private structure DRInv (out num den L_in P_words L_out work : Nat) (s0 st : State) : Prop where
  hs0   : st.getReg .x8  = BitVec.ofNat 64 out
  hs1   : st.getReg .x9  = BitVec.ofNat 64 num
  hs2   : st.getReg .x18 = BitVec.ofNat 64 den
  hs3   : st.getReg .x19 = BitVec.ofNat 64 L_in
  hs4   : st.getReg .x20 = BitVec.ofNat 64 P_words
  hs5   : st.getReg .x21 = BitVec.ofNat 64 L_out
  hs6   : st.getReg .x22 = BitVec.ofNat 64 work
  hs7   : st.getReg .x23 = BitVec.ofNat 64 (drLnum L_in P_words)
  hs8   : st.getReg .x24 = if (rdW s0 (num + 8 * (L_in - 1))).toNat < 2 ^ 63 then 0#64 else 1#64
  hs9   : st.getReg .x25 = s0.getReg .x25
  hs10  : st.getReg .x26 = s0.getReg .x26
  hs11  : st.getReg .x27 = s0.getReg .x27
  hsave : rdW st (work + 0)  = s0.getReg .x1  ∧ rdW st (work + 8)  = s0.getReg .x8  ∧
          rdW st (work + 16) = s0.getReg .x9  ∧ rdW st (work + 24) = s0.getReg .x18 ∧
          rdW st (work + 32) = s0.getReg .x19 ∧ rdW st (work + 40) = s0.getReg .x20 ∧
          rdW st (work + 48) = s0.getReg .x21 ∧ rdW st (work + 56) = s0.getReg .x22 ∧
          rdW st (work + 64) = s0.getReg .x23 ∧ rdW st (work + 72) = s0.getReg .x24
  hptrs : rdW st (work + 80)  = BitVec.ofNat 64 (drHalfD work) ∧
          rdW st (work + 88)  = BitVec.ofNat 64 (drNumBuf work L_in P_words) ∧
          rdW st (work + 96)  = BitVec.ofNat 64 (drQuot work L_in P_words) ∧
          rdW st (work + 104) = BitVec.ofNat 64 (drRem work L_in P_words)
  hnum_eq : ∀ j, j < L_in → rdW st (num + 8 * j) = rdW s0 (num + 8 * j)
  hden_eq : ∀ j, j < L_in → rdW st (den + 8 * j) = rdW s0 (den + 8 * j)

private theorem DRInv.preserve_of_cs_mem {out num den L_in P_words L_out work : Nat}
    {s0 st1 st2 : State} (hinv : DRInv out num den L_in P_words L_out work s0 st1)
    (hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → st2.getReg r = st1.getReg r)
    (hhdr : ∀ i, i < 14 → rdW st2 (work + 8 * i) = rdW st1 (work + 8 * i))
    (hnum_c : ∀ j, j < L_in → rdW st2 (num + 8 * j) = rdW st1 (num + 8 * j))
    (hden_c : ∀ j, j < L_in → rdW st2 (den + 8 * j) = rdW st1 (den + 8 * j)) :
    DRInv out num den L_in P_words L_out work s0 st2 :=
  { hs0  := (hcs .x8  (by decide) (by decide)).trans hinv.hs0
    hs1  := (hcs .x9  (by decide) (by decide)).trans hinv.hs1
    hs2  := (hcs .x18 (by decide) (by decide)).trans hinv.hs2
    hs3  := (hcs .x19 (by decide) (by decide)).trans hinv.hs3
    hs4  := (hcs .x20 (by decide) (by decide)).trans hinv.hs4
    hs5  := (hcs .x21 (by decide) (by decide)).trans hinv.hs5
    hs6  := (hcs .x22 (by decide) (by decide)).trans hinv.hs6
    hs7  := (hcs .x23 (by decide) (by decide)).trans hinv.hs7
    hs8  := (hcs .x24 (by decide) (by decide)).trans hinv.hs8
    hs9  := (hcs .x25 (by decide) (by decide)).trans hinv.hs9
    hs10 := (hcs .x26 (by decide) (by decide)).trans hinv.hs10
    hs11 := (hcs .x27 (by decide) (by decide)).trans hinv.hs11
    hsave := ⟨(hhdr 0 (by decide)).trans hinv.hsave.1,
      (hhdr 1 (by decide)).trans hinv.hsave.2.1,
      (hhdr 2 (by decide)).trans hinv.hsave.2.2.1,
      (hhdr 3 (by decide)).trans hinv.hsave.2.2.2.1,
      (hhdr 4 (by decide)).trans hinv.hsave.2.2.2.2.1,
      (hhdr 5 (by decide)).trans hinv.hsave.2.2.2.2.2.1,
      (hhdr 6 (by decide)).trans hinv.hsave.2.2.2.2.2.2.1,
      (hhdr 7 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.1,
      (hhdr 8 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.1,
      (hhdr 9 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2⟩
    hptrs := ⟨(hhdr 10 (by decide)).trans hinv.hptrs.1,
      (hhdr 11 (by decide)).trans hinv.hptrs.2.1,
      (hhdr 12 (by decide)).trans hinv.hptrs.2.2.1,
      (hhdr 13 (by decide)).trans hinv.hptrs.2.2.2⟩
    hnum_eq := fun j hj => (hnum_c j hj).trans (hinv.hnum_eq j hj)
    hden_eq := fun j hj => (hden_c j hj).trans (hinv.hden_eq j hj) }

private theorem DRCtx.buf_halfD {regions image base out num den L_in P_words L_out work s0}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0) :
    BufOk regions image (drHalfD work) (drLnum L_in P_words) true :=
  ctx.hwork.sub (off := 14) (n := drLnum L_in P_words) (by unfold divWorkWords drLnum; omega)

private theorem DRCtx.buf_numBuf {regions image base out num den L_in P_words L_out work s0}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0) :
    BufOk regions image (drNumBuf work L_in P_words) (drLnum L_in P_words) true := by
  have h := ctx.hwork.sub (off := 14 + drLnum L_in P_words) (n := drLnum L_in P_words)
    (by unfold divWorkWords drLnum; omega)
  have heq : work + 8 * (14 + drLnum L_in P_words) = drNumBuf work L_in P_words := by
    unfold drNumBuf; omega
  rwa [heq] at h

private theorem DRCtx.buf_quot {regions image base out num den L_in P_words L_out work s0}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0) :
    BufOk regions image (drQuot work L_in P_words) (drLnum L_in P_words) true := by
  have h := ctx.hwork.sub (off := 14 + 2 * drLnum L_in P_words) (n := drLnum L_in P_words)
    (by unfold divWorkWords drLnum; omega)
  have heq : work + 8 * (14 + 2 * drLnum L_in P_words) = drQuot work L_in P_words := by
    unfold drQuot; omega
  rwa [heq] at h

private theorem DRCtx.buf_rem {regions image base out num den L_in P_words L_out work s0}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0) :
    BufOk regions image (drRem work L_in P_words) (L_in + 1) true := by
  have h := ctx.hwork.sub (off := 14 + 3 * drLnum L_in P_words) (n := L_in + 1)
    (by unfold divWorkWords drLnum; omega)
  have heq : work + 8 * (14 + 3 * drLnum L_in P_words) = drRem work L_in P_words := by
    unfold drRem; omega
  rwa [heq] at h

/-- Part 1a (`0..16`, 17 steps): save `ra, s0..s8` to `work[0..9]` and move `x10..x16` into `s0..s6`. -/
private theorem dr_prologue_save {regions image base out num den L_in P_words L_out work s0}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0)
    (hpc : s0.pc = pcAt base)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 out) (h11 : s0.getReg .x11 = BitVec.ofNat 64 num)
    (h12 : s0.getReg .x12 = BitVec.ofNat 64 den) (h13 : s0.getReg .x13 = BitVec.ofNat 64 L_in)
    (h14 : s0.getReg .x14 = BitVec.ofNat 64 P_words) (h15 : s0.getReg .x15 = BitVec.ofNat 64 L_out)
    (h16 : s0.getReg .x16 = BitVec.ofNat 64 work) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 17 17 ∧
      s1.pc = pcAt (base + 17) ∧ MemOnlyIn s0 s1 work (work + 80) ∧
      s1.getReg .x8  = BitVec.ofNat 64 out ∧ s1.getReg .x9  = BitVec.ofNat 64 num ∧
      s1.getReg .x18 = BitVec.ofNat 64 den ∧ s1.getReg .x19 = BitVec.ofNat 64 L_in ∧
      s1.getReg .x20 = BitVec.ofNat 64 P_words ∧ s1.getReg .x21 = BitVec.ofNat 64 L_out ∧
      s1.getReg .x22 = BitVec.ofNat 64 work ∧
      s1.getReg .x25 = s0.getReg .x25 ∧ s1.getReg .x26 = s0.getReg .x26 ∧
      s1.getReg .x27 = s0.getReg .x27 ∧
      (rdW s1 (work + 0)  = s0.getReg .x1  ∧ rdW s1 (work + 8)  = s0.getReg .x8  ∧
       rdW s1 (work + 16) = s0.getReg .x9  ∧ rdW s1 (work + 24) = s0.getReg .x18 ∧
       rdW s1 (work + 32) = s0.getReg .x19 ∧ rdW s1 (work + 40) = s0.getReg .x20 ∧
       rdW s1 (work + 48) = s0.getReg .x21 ∧ rdW s1 (work + 56) = s0.getReg .x22 ∧
       rdW s1 (work + 64) = s0.getReg .x23 ∧ rdW s1 (work + 72) = s0.getReg .x24) := by
  have hsl := jalrWrap_body ctx.hsl.left
  have hw_lt : work + 80 ≤ 2 ^ 64 := by have := ctx.hwork.lt_pow64; unfold divWorkWords at this; omega
  have hsd_addr : ∀ (k : Nat) (hk : k < 10),
      BitVec.ofNat 64 work + signExtend12 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (work + 8 * k) :=
    fun k hk => bv64_add_sext12_nat (by omega)
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨u1, r1, hp1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hwork (i := 0) (by unfold divWorkWords; omega) (by rw [h16]; exact hsd_addr 0 (by decide))
  obtain ⟨u2, r2, hp2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 ctx.hwork (i := 1) (by unfold divWorkWords; omega) (by rw [hr1 .x16, h16]; exact hsd_addr 1 (by decide))
  obtain ⟨u3, r3, hp3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 ctx.hwork (i := 2) (by unfold divWorkWords; omega) (by rw [hr2 .x16, hr1 .x16, h16]; exact hsd_addr 2 (by decide))
  obtain ⟨u4, r4, hp4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 ctx.hwork (i := 3) (by unfold divWorkWords; omega) (by rw [hr3 .x16, hr2 .x16, hr1 .x16, h16]; exact hsd_addr 3 (by decide))
  obtain ⟨u5, r5, hp5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 ctx.hwork (i := 4) (by unfold divWorkWords; omega) (by rw [hr4 .x16, hr3 .x16, hr2 .x16, hr1 .x16, h16]; exact hsd_addr 4 (by decide))
  obtain ⟨u6, r6, hp6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 ctx.hwork (i := 5) (by unfold divWorkWords; omega) (by rw [hr5 .x16, hr4 .x16, hr3 .x16, hr2 .x16, hr1 .x16, h16]; exact hsd_addr 5 (by decide))
  obtain ⟨u7, r7, hp7, hw7, hf7, hr7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 ctx.hwork (i := 6) (by unfold divWorkWords; omega) (by rw [hr6 .x16, hr5 .x16, hr4 .x16, hr3 .x16, hr2 .x16, hr1 .x16, h16]; exact hsd_addr 6 (by decide))
  obtain ⟨u8, r8, hp8, hw8, hf8, hr8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 ctx.hwork (i := 7) (by unfold divWorkWords; omega) (by rw [hr7 .x16, hr6 .x16, hr5 .x16, hr4 .x16, hr3 .x16, hr2 .x16, hr1 .x16, h16]; exact hsd_addr 7 (by decide))
  obtain ⟨u9, r9, hp9, hw9, hf9, hr9⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 ctx.hwork (i := 8) (by unfold divWorkWords; omega) (by rw [hr8 .x16, hr7 .x16, hr6 .x16, hr5 .x16, hr4 .x16, hr3 .x16, hr2 .x16, hr1 .x16, h16]; exact hsd_addr 8 (by decide))
  obtain ⟨u10, r10, hp10, hw10, hf10, hr10⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 ctx.hwork (i := 9) (by unfold divWorkWords; omega) (by rw [hr9 .x16, hr8 .x16, hr7 .x16, hr6 .x16, hr5 .x16, hr4 .x16, hr3 .x16, hr2 .x16, hr1 .x16, h16]; exact hsd_addr 9 (by decide))
  have hr_u10 : ∀ r, u10.getReg r = s0.getReg r := fun r =>
    (hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))))))))
  obtain ⟨v1, rv1, hpv1, hmv1, hx8_1, hrv1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 (by decide)
  obtain ⟨v2, rv2, hpv2, hmv2, hx9_2, hrv2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hpv1) hpv1 (by decide)
  obtain ⟨v3, rv3, hpv3, hmv3, hx18_3, hrv3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpv2) hpv2 (by decide)
  obtain ⟨v4, rv4, hpv4, hmv4, hx19_4, hrv4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpv3) hpv3 (by decide)
  obtain ⟨v5, rv5, hpv5, hmv5, hx20_5, hrv5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hpv4) hpv4 (by decide)
  obtain ⟨v6, rv6, hpv6, hmv6, hx21_6, hrv6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpv5) hpv5 (by decide)
  obtain ⟨v7, rv7, hpv7, hmv7, hx22_7, hrv7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpv6) hpv6 (by decide)
  have hm_v7 : v7.mem = u10.mem := hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))))
  have r_all : GuardedRuns regions image s0 v7 17 17 :=
    ((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo rv1).thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7)
  have hmem : MemOnlyIn s0 v7 work (work + 80) := fun a ha hd => by
    rw [show rdW v7 a = rdW u10 a by unfold rdW MachineState.getMem; rw [hm_v7]]
    rw [hf10 a ha (by omega), hf9 a ha (by omega), hf8 a ha (by omega), hf7 a ha (by omega),
        hf6 a ha (by omega), hf5 a ha (by omega), hf4 a ha (by omega), hf3 a ha (by omega),
        hf2 a ha (by omega), hf1 a ha (by omega)]
  have hsave_v7 : ∀ a, rdW v7 a = rdW u10 a := fun a => by unfold rdW MachineState.getMem; rw [hm_v7]
  refine ⟨v7, r_all, hpv7, hmem,
    (hrv7 .x8 (by decide)).trans ((hrv6 .x8 (by decide)).trans ((hrv5 .x8 (by decide)).trans ((hrv4 .x8 (by decide)).trans ((hrv3 .x8 (by decide)).trans ((hrv2 .x8 (by decide)).trans (hx8_1.trans ((hr_u10 .x10).trans h10))))))),
    (hrv7 .x9 (by decide)).trans ((hrv6 .x9 (by decide)).trans ((hrv5 .x9 (by decide)).trans ((hrv4 .x9 (by decide)).trans ((hrv3 .x9 (by decide)).trans (hx9_2.trans ((hrv1 .x11 (by decide)).trans ((hr_u10 .x11).trans h11))))))),
    (hrv7 .x18 (by decide)).trans ((hrv6 .x18 (by decide)).trans ((hrv5 .x18 (by decide)).trans ((hrv4 .x18 (by decide)).trans (hx18_3.trans ((hrv2 .x12 (by decide)).trans ((hrv1 .x12 (by decide)).trans ((hr_u10 .x12).trans h12))))))),
    (hrv7 .x19 (by decide)).trans ((hrv6 .x19 (by decide)).trans ((hrv5 .x19 (by decide)).trans (hx19_4.trans ((hrv3 .x13 (by decide)).trans ((hrv2 .x13 (by decide)).trans ((hrv1 .x13 (by decide)).trans ((hr_u10 .x13).trans h13))))))),
    (hrv7 .x20 (by decide)).trans ((hrv6 .x20 (by decide)).trans (hx20_5.trans ((hrv4 .x14 (by decide)).trans ((hrv3 .x14 (by decide)).trans ((hrv2 .x14 (by decide)).trans ((hrv1 .x14 (by decide)).trans ((hr_u10 .x14).trans h14))))))),
    (hrv7 .x21 (by decide)).trans (hx21_6.trans ((hrv5 .x15 (by decide)).trans ((hrv4 .x15 (by decide)).trans ((hrv3 .x15 (by decide)).trans ((hrv2 .x15 (by decide)).trans ((hrv1 .x15 (by decide)).trans ((hr_u10 .x15).trans h15))))))),
    hx22_7.trans ((hrv6 .x16 (by decide)).trans ((hrv5 .x16 (by decide)).trans ((hrv4 .x16 (by decide)).trans ((hrv3 .x16 (by decide)).trans ((hrv2 .x16 (by decide)).trans ((hrv1 .x16 (by decide)).trans ((hr_u10 .x16).trans h16))))))),
    (hrv7 .x25 (by decide)).trans ((hrv6 .x25 (by decide)).trans ((hrv5 .x25 (by decide)).trans ((hrv4 .x25 (by decide)).trans ((hrv3 .x25 (by decide)).trans ((hrv2 .x25 (by decide)).trans ((hrv1 .x25 (by decide)).trans (hr_u10 .x25))))))),
    (hrv7 .x26 (by decide)).trans ((hrv6 .x26 (by decide)).trans ((hrv5 .x26 (by decide)).trans ((hrv4 .x26 (by decide)).trans ((hrv3 .x26 (by decide)).trans ((hrv2 .x26 (by decide)).trans ((hrv1 .x26 (by decide)).trans (hr_u10 .x26))))))),
    (hrv7 .x27 (by decide)).trans ((hrv6 .x27 (by decide)).trans ((hrv5 .x27 (by decide)).trans ((hrv4 .x27 (by decide)).trans ((hrv3 .x27 (by decide)).trans ((hrv2 .x27 (by decide)).trans ((hrv1 .x27 (by decide)).trans (hr_u10 .x27))))))),
    ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsave_v7, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show work + 0 = work + 8 * 0 by omega, hw1]
  · rw [hsave_v7, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show work + 8 = work + 8 * 1 by omega, hw2, hr1 .x8]
  · rw [hsave_v7, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show work + 16 = work + 8 * 2 by omega, hw3, hr2 .x9, hr1 .x9]
  · rw [hsave_v7, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show work + 24 = work + 8 * 3 by omega, hw4, hr3 .x18, hr2 .x18, hr1 .x18]
  · rw [hsave_v7, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show work + 32 = work + 8 * 4 by omega, hw5, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19]
  · rw [hsave_v7, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show work + 40 = work + 8 * 5 by omega, hw6, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20]
  · rw [hsave_v7, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show work + 48 = work + 8 * 6 by omega, hw7, hr6 .x21, hr5 .x21, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21]
  · rw [hsave_v7, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), show work + 56 = work + 8 * 7 by omega, hw8, hr7 .x22, hr6 .x22, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22]
  · rw [hsave_v7, hf10 _ (by omega) (by omega), show work + 64 = work + 8 * 8 by omega, hw9, hr8 .x23, hr7 .x23, hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23]
  · rw [hsave_v7, show work + 72 = work + 8 * 9 by omega, hw10, hr9 .x24, hr8 .x24, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24]

/-- Part 1b (`17..32`, 15 steps): compute `L_num`, store `halfD..rem` ptrs at `work[10..13]`, extract `is_neg` into `s8`. -/
private theorem dr_prologue_ptrs {regions image base out num den L_in P_words L_out work s0 s1}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0)
    (hpc : s1.pc = pcAt (base + 17)) (hmem1 : MemOnlyIn s0 s1 work (work + 80))
    (hs0 : s1.getReg .x8 = BitVec.ofNat 64 out) (hs1 : s1.getReg .x9 = BitVec.ofNat 64 num)
    (hs2 : s1.getReg .x18 = BitVec.ofNat 64 den) (hs3 : s1.getReg .x19 = BitVec.ofNat 64 L_in)
    (hs4 : s1.getReg .x20 = BitVec.ofNat 64 P_words) (hs5 : s1.getReg .x21 = BitVec.ofNat 64 L_out)
    (hs6 : s1.getReg .x22 = BitVec.ofNat 64 work)
    (hs9 : s1.getReg .x25 = s0.getReg .x25) (hs10 : s1.getReg .x26 = s0.getReg .x26)
    (hs11 : s1.getReg .x27 = s0.getReg .x27)
    (hsave : rdW s1 (work + 0)  = s0.getReg .x1  ∧ rdW s1 (work + 8)  = s0.getReg .x8  ∧
             rdW s1 (work + 16) = s0.getReg .x9  ∧ rdW s1 (work + 24) = s0.getReg .x18 ∧
             rdW s1 (work + 32) = s0.getReg .x19 ∧ rdW s1 (work + 40) = s0.getReg .x20 ∧
             rdW s1 (work + 48) = s0.getReg .x21 ∧ rdW s1 (work + 56) = s0.getReg .x22 ∧
             rdW s1 (work + 64) = s0.getReg .x23 ∧ rdW s1 (work + 72) = s0.getReg .x24) :
    ∃ s2 : State, GuardedRuns regions image s1 s2 15 15 ∧
      s2.pc = pcAt (base + 32) ∧ MemOnlyIn s1 s2 (work + 80) (work + 112) ∧
      DRInv out num den L_in P_words L_out work s0 s2 := by
  have hsl := jalrWrap_body ctx.hsl.left
  have hLin := ctx.hLin_pos; have hLb := ctx.hL_bnd
  have hw_lt : work + 112 ≤ 2 ^ 64 := by have := ctx.hwork.lt_pow64; unfold divWorkWords at this; omega
  obtain ⟨u1, r1, hp1, hm1, hx23_1, hr1⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hpc) hpc (by decide)
  have hx23_v : u1.getReg .x23 = BitVec.ofNat 64 (drLnum L_in P_words) := by rw [hx23_1, hs4, hs3, bv64_add]
  obtain ⟨u2, r2, hp2, hm2, hx5_2, hr2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp1) hp1 (by decide) ((hr1 .x22 (by decide)).trans hs6) (by decide)
  obtain ⟨u3, r3, hp3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hp2) hp2 ctx.hwork (i := 10) (by unfold divWorkWords; omega) (by rw [hr2 .x22 (by decide), hr1 .x22 (by decide), hs6]; exact bv64_add_sext12_nat (off := 80) (by decide))
  obtain ⟨u4, r4, hp4, hm4, hx6_4, hr4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp3) hp3 (by decide)
  have hx6_v : u4.getReg .x6 = BitVec.ofNat 64 (8 * drLnum L_in P_words) := by
    rw [hx6_4, hr3 .x23, hr2 .x23 (by decide), hx23_v, slli3_eq_mul8' (by unfold drLnum; omega)]
  obtain ⟨u5, r5, hp5, hm5, hx5_5, hr5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hp4) hp4 (by decide)
  have hx5_v5 : u5.getReg .x5 = BitVec.ofNat 64 (drNumBuf work L_in P_words) := by
    rw [hx5_5, hr4 .x5 (by decide), hr3 .x5, hx5_2, hx6_v, bv64_add]
  obtain ⟨u6, r6, hp6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hp5) hp5 ctx.hwork (i := 11) (by unfold divWorkWords; omega) (by rw [hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22, hr2 .x22 (by decide), hr1 .x22 (by decide), hs6]; exact bv64_add_sext12_nat (off := 88) (by decide))
  obtain ⟨u7, r7, hp7, hm7, hx5_7, hr7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp6) hp6 (by decide)
  have hx5_v7 : u7.getReg .x5 = BitVec.ofNat 64 (drQuot work L_in P_words) := by
    rw [hx5_7, hr6 .x5, hx5_v5, hr6 .x6, hr5 .x6 (by decide), hx6_v, bv64_add]; congr 1; unfold drNumBuf drQuot; omega
  obtain ⟨u8, r8, hp8, hw8, hf8, hr8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hp7) hp7 ctx.hwork (i := 12) (by unfold divWorkWords; omega) (by rw [hr7 .x22 (by decide), hr6 .x22, hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22, hr2 .x22 (by decide), hr1 .x22 (by decide), hs6]; exact bv64_add_sext12_nat (off := 96) (by decide))
  obtain ⟨u9, r9, hp9, hm9, hx5_9, hr9⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp8) hp8 (by decide)
  have hx5_v9 : u9.getReg .x5 = BitVec.ofNat 64 (drRem work L_in P_words) := by
    rw [hx5_9, hr8 .x5, hx5_v7, hr8 .x6, hr7 .x6 (by decide), hr6 .x6, hr5 .x6 (by decide), hx6_v, bv64_add]; congr 1; unfold drQuot drRem; omega
  obtain ⟨u10, r10, hp10, hw10, hf10, hr10⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hp9) hp9 ctx.hwork (i := 13) (by unfold divWorkWords; omega) (by rw [hr9 .x22 (by decide), hr8 .x22, hr7 .x22 (by decide), hr6 .x22, hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22, hr2 .x22 (by decide), hr1 .x22 (by decide), hs6]; exact bv64_add_sext12_nat (off := 104) (by decide))
  have hr_keep10 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x23 → u10.getReg r = s1.getReg r := fun r h5 h6 h23 =>
    (hr10 r).trans ((hr9 r h5).trans ((hr8 r).trans ((hr7 r h5).trans ((hr6 r).trans ((hr5 r h5).trans ((hr4 r h6).trans ((hr3 r).trans ((hr2 r h5).trans (hr1 r h23)))))))))
  obtain ⟨u11, r11, hp11, hm11, hx5_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hp10) hp10 (by decide)
  have hx5_v11 : u11.getReg .x5 = BitVec.ofNat 64 (L_in - 1) := by
    rw [hx5_11, hr_keep10 .x19 (by decide) (by decide) (by decide), hs3, bv64_sub_one (by omega) (by omega)]
  obtain ⟨u12, r12, hp12, hm12, hx5_12, hr12⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hp11) hp11 (by decide)
  obtain ⟨u13, r13, hp13, hm13, hx5_13, hr13⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 29) (by decide) hp12) hp12 (by decide)
  have htop_addr : u13.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (num + 8 * (L_in - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_13, hr12 .x9 (by decide), hr11 .x9 (by decide),
        hr_keep10 .x9 (by decide) (by decide) (by decide), hs1, hx5_12, hx5_v11, slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨u14, r14, hp14, hm14, hx5_14, hr14⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 30) (by decide) hp13) hp13 ctx.hnum (i := L_in - 1) (by omega) htop_addr (by decide)
  obtain ⟨u15, r15, hp15, hm15, hx24_15, hr15⟩ := step_srli_ex (regions := regions) (fetch_of_slice hsl (k := 31) (by decide) hp14) hp14 (by decide)
  have hm_tail : u15.mem = u10.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11)))
  have hmem : MemOnlyIn s1 u15 (work + 80) (work + 112) := fun a ha hd => by
    rw [show rdW u15 a = rdW u10 a by unfold rdW MachineState.getMem; rw [hm_tail]]
    rw [hf10 a ha (by omega), show rdW u9 a = rdW u8 a by unfold rdW MachineState.getMem; rw [hm9],
        hf8 a ha (by omega), show rdW u7 a = rdW u6 a by unfold rdW MachineState.getMem; rw [hm7],
        hf6 a ha (by omega), show rdW u5 a = rdW u3 a by unfold rdW MachineState.getMem; rw [hm5, hm4],
        hf3 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hm2, hm1]
  have hmem_s0 : MemOnlyIn s0 u15 work (work + 112) :=
    (hmem1.mono le_rfl (by omega)).trans (hmem.mono (by omega) le_rfl)
  have hr_u15 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x23 → r ≠ .x24 → u15.getReg r = s1.getReg r := fun r h5 h6 h23 h24 =>
    (hr15 r h24).trans ((hr14 r h5).trans ((hr13 r h5).trans ((hr12 r h5).trans ((hr11 r h5).trans (hr_keep10 r h5 h6 h23)))))
  have hnum_u15 : ∀ j, j < L_in → rdW u15 (num + 8 * j) = rdW s0 (num + 8 * j) := fun j hj =>
    hmem_s0.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_wn with h | h <;> dsimp only [divWorkWords] at * <;> omega)
  have hden_u15 : ∀ j, j < L_in → rdW u15 (den + 8 * j) = rdW s0 (den + 8 * j) := fun j hj =>
    hmem_s0.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_wd with h | h <;> dsimp only [divWorkWords] at * <;> omega)
  have htop_rd : rdW u13 (num + 8 * (L_in - 1)) = rdW s0 (num + 8 * (L_in - 1)) := by
    have heq : rdW u13 (num + 8 * (L_in - 1)) = rdW u15 (num + 8 * (L_in - 1)) := by
      unfold rdW MachineState.getMem; rw [hm15, hm14]
    exact heq.trans (hnum_u15 (L_in - 1) (by omega))
  have r15 : GuardedRuns regions image s1 u15 15 15 :=
    ((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15)
  refine ⟨u15, r15, hp15, hmem,
    { hs0  := (hr_u15 .x8 (by decide) (by decide) (by decide) (by decide)).trans hs0
      hs1  := (hr_u15 .x9 (by decide) (by decide) (by decide) (by decide)).trans hs1
      hs2  := (hr_u15 .x18 (by decide) (by decide) (by decide) (by decide)).trans hs2
      hs3  := (hr_u15 .x19 (by decide) (by decide) (by decide) (by decide)).trans hs3
      hs4  := (hr_u15 .x20 (by decide) (by decide) (by decide) (by decide)).trans hs4
      hs5  := (hr_u15 .x21 (by decide) (by decide) (by decide) (by decide)).trans hs5
      hs6  := (hr_u15 .x22 (by decide) (by decide) (by decide) (by decide)).trans hs6
      hs7  := (hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans ((hr13 .x23 (by decide)).trans ((hr12 .x23 (by decide)).trans ((hr11 .x23 (by decide)).trans ((hr10 .x23).trans ((hr9 .x23 (by decide)).trans ((hr8 .x23).trans ((hr7 .x23 (by decide)).trans ((hr6 .x23).trans ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans ((hr3 .x23).trans ((hr2 .x23 (by decide)).trans hx23_v)))))))))))))
      hs8  := by rw [hx24_15, hx5_14, htop_rd, bv64_srli63_msb']
      hs9  := (hr_u15 .x25 (by decide) (by decide) (by decide) (by decide)).trans hs9
      hs10 := (hr_u15 .x26 (by decide) (by decide) (by decide) (by decide)).trans hs10
      hs11 := (hr_u15 .x27 (by decide) (by decide) (by decide) (by decide)).trans hs11
      hsave := ⟨(hmem.rdW_eq (by omega) (by omega)).trans hsave.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.2.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.2.2.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.2.2.2.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.2.2.2.2.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.2.2.2.2.2.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.2.2.2.2.2.2.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.2.2.2.2.2.2.2.1,
        (hmem.rdW_eq (by omega) (by omega)).trans hsave.2.2.2.2.2.2.2.2.2⟩
      hptrs := ⟨by
          rw [show rdW u15 (work + 80) = rdW u10 (work + 80) by unfold rdW MachineState.getMem; rw [hm_tail],
              hf10 _ (by omega) (by omega), show rdW u9 (work + 80) = rdW u8 (work + 80) by unfold rdW MachineState.getMem; rw [hm9],
              hf8 _ (by omega) (by omega), show rdW u7 (work + 80) = rdW u6 (work + 80) by unfold rdW MachineState.getMem; rw [hm7],
              hf6 _ (by omega) (by omega), show rdW u5 (work + 80) = rdW u3 (work + 80) by unfold rdW MachineState.getMem; rw [hm5, hm4],
              show work + 80 = work + 8 * 10 by omega, hw3, hx5_2],
        by
          rw [show rdW u15 (work + 88) = rdW u10 (work + 88) by unfold rdW MachineState.getMem; rw [hm_tail],
              hf10 _ (by omega) (by omega), show rdW u9 (work + 88) = rdW u8 (work + 88) by unfold rdW MachineState.getMem; rw [hm9],
              hf8 _ (by omega) (by omega), show rdW u7 (work + 88) = rdW u6 (work + 88) by unfold rdW MachineState.getMem; rw [hm7],
              show work + 88 = work + 8 * 11 by omega, hw6, hx5_v5],
        by
          rw [show rdW u15 (work + 96) = rdW u10 (work + 96) by unfold rdW MachineState.getMem; rw [hm_tail],
              hf10 _ (by omega) (by omega), show rdW u9 (work + 96) = rdW u8 (work + 96) by unfold rdW MachineState.getMem; rw [hm9],
              show work + 96 = work + 8 * 12 by omega, hw8, hx5_v7],
        by
          rw [show rdW u15 (work + 104) = rdW u10 (work + 104) by unfold rdW MachineState.getMem; rw [hm_tail],
              show work + 104 = work + 8 * 13 by omega, hw10, hx5_v9]⟩
      hnum_eq := hnum_u15
      hden_eq := hden_u15 }⟩

/-- Part 2 (`32..44`): build `numBuf = 2^(64 * P_words) * |getS s0 num L_in|`. -/
private theorem dr_build_numbuf {regions image base out num den L_in P_words L_out work s0 s2}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0)
    (hpc : s2.pc = pcAt (base + 32))
    (hinv : DRInv out num den L_in P_words L_out work s0 s2) :
    ∃ s3 : State, GuardedRunsLe regions image s2 s3 (20 + 6 * P_words + 11 * L_in) (20 + 6 * P_words + 11 * L_in) ∧
      s3.pc = pcAt (base + 44) ∧
      MemOnlyIn s2 s3 (drNumBuf work L_in P_words) (drNumBuf work L_in P_words + 8 * drLnum L_in P_words) ∧
      DRInv out num den L_in P_words L_out work s0 s3 ∧
      getU s3 (drNumBuf work L_in P_words) (drLnum L_in P_words) =
        2 ^ (64 * P_words) * (getS s0 num L_in).natAbs := by
  have hsl := jalrWrap_body ctx.hsl.left
  have hLin := ctx.hLin_pos; have hLb := ctx.hL_bnd; have hbase := ctx.hbase
  set nb := drNumBuf work L_in P_words
  set L_num := drLnum L_in P_words
  have hnb_buf := ctx.buf_numBuf
  have hnb_lo : BufOk regions image nb P_words true := hnb_buf.sub (off := 0) (n := P_words) (by unfold drLnum; omega)
  have hnb_hi : BufOk regions image (nb + 8 * P_words) L_in true := hnb_buf.sub (off := P_words) (n := L_in) (by unfold drLnum; omega)
  -- 32..34: biZero(numBuf, P_words)
  obtain ⟨a1, ra1, hpa1, hma1, hx10_1, hra1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 32) (by decide) hpc) hpc ctx.hwork.toRead (i := 11) (by unfold divWorkWords; omega) (by rw [hinv.hs6]; exact bv64_add_sext12_nat (off := 88) (by decide)) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 33) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx1_3, hra3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 34) (by decide) hpa2) hpa2 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨z1, rz1, hpz1, hregz1, hmz1, hgu_lo⟩ :=
    biZero_spec (divSlice_zero ctx.hsl) hnb_lo (by omega) (by omega) hpa3 hx1_3
      ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_1.trans hinv.hptrs.2.1)))
      ((hra3 .x11 (by decide)).trans (hx11_2.trans ((hra1 .x20 (by decide)).trans hinv.hs4)))
  have hmz1_s2 : MemOnlyIn s2 z1 nb (nb + 8 * L_num) :=
    (MemOnlyIn.of_mem_eq (hma3.trans (hma2.trans hma1)) _ _).trans (hmz1.mono le_rfl (by dsimp only [L_num, drLnum]; omega))
  have hinv_z1 : DRInv out num den L_in P_words L_out work s0 z1 :=
    hinv.preserve_of_cs_mem
      (fun r hr h1 => by
        have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact (h1 rfl).elim | decide
        exact (hregz1 r hnt.1).trans ((hra3 r h1).trans ((hra2 r hnt.2.2).trans (hra1 r hnt.2.1))))
      (fun i hi => hmz1_s2.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by dsimp only [nb, drNumBuf, L_num, drLnum]; omega))
      (fun j hj => hmz1_s2.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_wn with h | h <;> dsimp only [nb, drNumBuf, L_num, drLnum, divWorkWords] at * <;> omega))
      (fun j hj => hmz1_s2.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_wd with h | h <;> dsimp only [nb, drNumBuf, L_num, drLnum, divWorkWords] at * <;> omega))
  -- 35..39: setup args for copy/neg into nb + 8 * P_words
  obtain ⟨b1, rb1, hpb1, hmb1, hx5_1, hrb1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 35) (by decide) hpz1) hpz1 ctx.hwork.toRead (i := 11) (by unfold divWorkWords; omega) (by rw [hinv_z1.hs6]; exact bv64_add_sext12_nat (off := 88) (by decide)) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx6_2, hrb2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 36) (by decide) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx10_3, hrb3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 37) (by decide) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx11_4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 38) (by decide) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx12_5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 39) (by decide) hpb4) hpb4 (by decide)
  have hm_b5 : b5.mem = z1.mem := hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))
  have hb5_10 : b5.getReg .x10 = BitVec.ofNat 64 (nb + 8 * P_words) := by
    rw [hrb5 .x10 (by decide), hrb4 .x10 (by decide), hx10_3, hrb2 .x5 (by decide), hx5_1, hinv_z1.hptrs.2.1,
        hx6_2, hrb1 .x20 (by decide), hinv_z1.hs4, slli3_eq_mul8' (by omega), bv64_add]
  have hb5_11 : b5.getReg .x11 = BitVec.ofNat 64 num := by
    rw [hrb5 .x11 (by decide), hx11_4, hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9 (by decide), hinv_z1.hs1]
  have hb5_12 : b5.getReg .x12 = BitVec.ofNat 64 L_in := by
    rw [hx12_5, hrb4 .x19 (by decide), hrb3 .x19 (by decide), hrb2 .x19 (by decide), hrb1 .x19 (by decide), hinv_z1.hs3]
  have hb5_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → b5.getReg r = z1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact (h1 rfl).elim | decide
    exact (hrb5 r hn.2.2.2.2).trans ((hrb4 r hn.2.2.2.1).trans ((hrb3 r hn.2.2.1).trans ((hrb2 r hn.2.1).trans (hrb1 r hn.1))))
  have hdisj_nb_num : (nb + 8 * P_words) + 8 * L_in ≤ num ∨ num + 8 * L_in ≤ nb + 8 * P_words := by
    rcases ctx.hdisj_wn with h | h <;> [left; right] <;> dsimp only [nb, drNumBuf, L_num, drLnum, divWorkWords] at * <;> omega
  have r_pre := ((GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo rz1).thenDo
    (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))
  have hsgn := getS_sign_natAbs (s := s0) (ptr := num) (L := L_in) hLin
  have hnum_b5 : getU b5 num L_in = getU s0 num L_in :=
    getU_congr fun j hj => by unfold rdW MachineState.getMem; rw [hm_b5]; exact hinv_z1.hnum_eq j hj
  by_cases hnn : (rdW s0 (num + 8 * (L_in - 1))).toNat < 2 ^ 63
  · have hx24_0 : b5.getReg .x24 = b5.getReg .x0 := by
      rw [hb5_cs .x24 (by decide) (by decide), hinv_z1.hs8, getReg_x0]; simp only [hnn, ↓reduceIte]
    obtain ⟨c1, rc1, hpc1, hmc1, hrc1⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hsl (k := 40) (by decide) hpb5) hpb5 hx24_0
    obtain ⟨c2, rc2, hpc2, hmc2, hx1_2, hrc2⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 41) (by decide) hpc1) hpc1 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    obtain ⟨c3, rc3, hpc3, hregc3, hmc3, hcopy3⟩ :=
      biCopy_spec (divSlice_copy ctx.hsl) hnb_hi ctx.hnum (Or.inr hdisj_nb_num) (by omega) (by omega) hpc2 hx1_2
        ((hrc2 .x10 (by decide)).trans ((hrc1 .x10).trans hb5_10))
        ((hrc2 .x11 (by decide)).trans ((hrc1 .x11).trans hb5_11))
        ((hrc2 .x12 (by decide)).trans ((hrc1 .x12).trans hb5_12))
    obtain ⟨s3, rj, hp3, hm3, hr3⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 42) (by decide) hpc3) hpc3 (dr_pcAt_jl base (by omega) (by decide) (by decide))
    have hm_z1_s3 : MemOnlyIn z1 s3 (nb + 8 * P_words) (nb + 8 * P_words + 8 * L_in) :=
      ((MemOnlyIn.of_mem_eq (hmc2.trans (hmc1.trans hm_b5)) _ _).trans hmc3).trans (MemOnlyIn.of_mem_eq hm3 _ _)
    have hm_s2_s3 : MemOnlyIn s2 s3 nb (nb + 8 * L_num) :=
      hmz1_s2.trans (hm_z1_s3.mono (by omega) (by dsimp only [L_num, drLnum]; omega))
    have hgu_s3 : getU s3 nb L_num = 2 ^ (64 * P_words) * (getS s0 num L_in).natAbs := by
      rw [getU_split_at s3 nb L_num P_words (by dsimp only [L_num, drLnum]; omega), show L_num - P_words = L_in by dsimp only [L_num, drLnum]; omega]
      have hlo : getU s3 nb P_words = 0 := (hm_z1_s3.getU_eq (by have := hnb_lo.lt_pow64; omega) (Or.inl (by omega))).trans hgu_lo
      have hhi : getU s3 (nb + 8 * P_words) L_in = getU s0 num L_in := by
        have h1 : getU s3 (nb + 8 * P_words) L_in = getU c3 (nb + 8 * P_words) L_in :=
          getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm3]
        rw [h1]; exact (getU_congr_ptr hcopy3).trans ((getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc2, hmc1]).trans hnum_b5)
      rw [hlo, Nat.zero_add, hhi, (hsgn.1 hnn).2, Nat.mul_comm]
    refine ⟨s3, ((r_pre.thenDo (GuardedRunsLe.of_exact (rc1.thenDo rc2))).thenDo rc3).thenDo (GuardedRunsLe.of_exact rj) |>.mono (by omega) (by omega),
      hp3, hm_s2_s3,
      hinv_z1.preserve_of_cs_mem
        (fun r hr h1 => by
          have hnt : IsNotTemp r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hr3 r).trans ((hregc3 r hnt).trans ((hrc2 r h1).trans ((hrc1 r).trans (hb5_cs r hr h1)))))
        (fun i hi => hm_z1_s3.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by dsimp only [nb, drNumBuf, L_num, drLnum]; omega))
        (fun j hj => hm_z1_s3.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases hdisj_nb_num with h | h <;> omega))
        (fun j hj => hm_z1_s3.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_wd with h | h <;> dsimp only [nb, drNumBuf, L_num, drLnum, divWorkWords] at * <;> omega)),
      hgu_s3⟩
  · have hx24_ne : b5.getReg .x24 ≠ b5.getReg .x0 := by
      rw [hb5_cs .x24 (by decide) (by decide), hinv_z1.hs8, getReg_x0]; simp only [hnn, ↓reduceIte]; decide
    obtain ⟨c1, rc1, hpc1, hmc1, hrc1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hsl (k := 40) (by decide) hpb5) hpb5 hx24_ne (dr_pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨c2, rc2, hpc2, hmc2, hx1_2, hrc2⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 43) (by decide) hpc1) hpc1 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    obtain ⟨s3, rc3, hp3, hregc3, hmc3, hneg3⟩ :=
      biNeg_spec (divSlice_neg ctx.hsl) hnb_hi ctx.hnum (Or.inr hdisj_nb_num) (by omega) (by omega) hpc2 hx1_2
        ((hrc2 .x10 (by decide)).trans ((hrc1 .x10).trans hb5_10))
        ((hrc2 .x11 (by decide)).trans ((hrc1 .x11).trans hb5_11))
        ((hrc2 .x12 (by decide)).trans ((hrc1 .x12).trans hb5_12))
    have hm_z1_s3 : MemOnlyIn z1 s3 (nb + 8 * P_words) (nb + 8 * P_words + 8 * L_in) :=
      (MemOnlyIn.of_mem_eq (hmc2.trans (hmc1.trans hm_b5)) _ _).trans hmc3
    have hm_s2_s3 : MemOnlyIn s2 s3 nb (nb + 8 * L_num) :=
      hmz1_s2.trans (hm_z1_s3.mono (by omega) (by dsimp only [L_num, drLnum]; omega))
    have hhi_eq : getU s3 (nb + 8 * P_words) L_in = (getS s0 num L_in).natAbs := by
      have hnum_c2 : getU c2 num L_in = getU s0 num L_in :=
        (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc2, hmc1]).trans hnum_b5
      rw [hnum_c2] at hneg3
      have hsum_nat := (hsgn.2 hnn).2
      have hlt_s3 := getU_lt s3 (nb + 8 * P_words) L_in
      have hlt_num := getU_lt s0 num L_in
      have hge_num : 1 ≤ getU s0 num L_in := by
        have htop := getU_split_top s0 num L_in (by omega)
        have : 2 ^ 63 ≤ (rdW s0 (num + 8 * (L_in - 1))).toNat := Nat.le_of_not_lt hnn
        nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := 64 * (L_in - 1))]
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hneg3
      have hk1 : k = 1 := by
        have hpos : (0 : Int) < (getU s3 (nb + 8 * P_words) L_in : Int) + (getU s0 num L_in : Int) := by omega
        have hlt2 : (getU s3 (nb + 8 * P_words) L_in : Int) + (getU s0 num L_in : Int) < 2 * (2 ^ (64 * L_in) : Int) := by
          have h1 : (getU s3 (nb + 8 * P_words) L_in : Int) < (2 ^ (64 * L_in) : Int) := by exact_mod_cast hlt_s3
          have h2 : (getU s0 num L_in : Int) < (2 ^ (64 * L_in) : Int) := by exact_mod_cast hlt_num
          omega
        nlinarith [pow_pos (show (0 : Int) < 2 by decide) (64 * L_in)]
      subst hk1; rw [Int.mul_one] at hk; omega
    have hgu_s3 : getU s3 nb L_num = 2 ^ (64 * P_words) * (getS s0 num L_in).natAbs := by
      rw [getU_split_at s3 nb L_num P_words (by dsimp only [L_num, drLnum]; omega), show L_num - P_words = L_in by dsimp only [L_num, drLnum]; omega]
      have hlo : getU s3 nb P_words = 0 := (hm_z1_s3.getU_eq (by have := hnb_lo.lt_pow64; omega) (Or.inl (by omega))).trans hgu_lo
      rw [hlo, Nat.zero_add, hhi_eq, Nat.mul_comm]
    refine ⟨s3, ((r_pre.thenDo (GuardedRunsLe.of_exact (rc1.thenDo rc2))).thenDo rc3).mono (by omega) (by omega),
      hp3, hm_s2_s3,
      hinv_z1.preserve_of_cs_mem
        (fun r hr h1 => by
          have hnt : IsNotTemp r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hregc3 r hnt).trans ((hrc2 r h1).trans ((hrc1 r).trans (hb5_cs r hr h1))))
        (fun i hi => hm_z1_s3.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by dsimp only [nb, drNumBuf, L_num, drLnum]; omega))
        (fun j hj => hm_z1_s3.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases hdisj_nb_num with h | h <;> omega))
        (fun j hj => hm_z1_s3.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_wd with h | h <;> dsimp only [nb, drNumBuf, L_num, drLnum, divWorkWords] at * <;> omega)),
      hgu_s3⟩

/-- Part 3 (`44..63`): `halfD := den/2`, `numBuf += halfD`, `biDivRemU(quot, rem, numBuf, den)`. -/
private theorem dr_div_phase {regions image base out num den L_in P_words L_out work s0 s3}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0)
    (hpc : s3.pc = pcAt (base + 44))
    (hinv : DRInv out num den L_in P_words L_out work s0 s3)
    (hnb : getU s3 (drNumBuf work L_in P_words) (drLnum L_in P_words) =
      2 ^ (64 * P_words) * (getS s0 num L_in).natAbs) :
    let L_num := drLnum L_in P_words
    ∃ s4 : State,
      GuardedRunsLe regions image s3 s4
        (45 + 27 * L_num + 17 * L_in + 64 * L_num * (51 + 36 * L_in))
        (45 + 27 * L_num + 17 * L_in + 64 * L_num * (51 + 36 * L_in)) ∧
      s4.pc = pcAt (base + 63) ∧
      MemOnlyIn s3 s4 (drHalfD work) (work + 8 * divWorkWords L_in P_words) ∧
      DRInv out num den L_in P_words L_out work s0 s4 ∧
      getU s4 (drQuot work L_in P_words) L_num =
        bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in) := by
  dsimp only
  have hsl := jalrWrap_body ctx.hsl.left
  have hLin := ctx.hLin_pos; have hLb := ctx.hL_bnd; have hbase := ctx.hbase
  set L_num := drLnum L_in P_words
  set hd := drHalfD work; set nb := drNumBuf work L_in P_words
  set qb := drQuot work L_in P_words; set rb := drRem work L_in P_words
  set wend := work + 8 * divWorkWords L_in P_words
  have hhd_buf := ctx.buf_halfD; have hnb_buf := ctx.buf_numBuf
  have hqb_buf := ctx.buf_quot; have hrb_buf := ctx.buf_rem
  -- 44..46: biZero(halfD, L_num)
  obtain ⟨a1, ra1, hpa1, hma1, hx10_1, hra1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 44) (by decide) hpc) hpc ctx.hwork.toRead (i := 10) (by unfold divWorkWords; omega) (by rw [hinv.hs6]; exact bv64_add_sext12_nat (off := 80) (by decide)) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 45) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx1_3, hra3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 46) (by decide) hpa2) hpa2 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨z1, rz1, hpz1, hregz1, hmz1, hhd_zero⟩ :=
    biZero_spec (divSlice_zero ctx.hsl) hhd_buf (by unfold drLnum; omega) (by omega) hpa3 hx1_3
      ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_1.trans hinv.hptrs.1)))
      ((hra3 .x11 (by decide)).trans (hx11_2.trans ((hra1 .x23 (by decide)).trans hinv.hs7)))
  have hmz1_s3 : MemOnlyIn s3 z1 hd (hd + 8 * L_num) :=
    (MemOnlyIn.of_mem_eq (hma3.trans (hma2.trans hma1)) _ _).trans hmz1
  have hinv_z1 : DRInv out num den L_in P_words L_out work s0 z1 :=
    hinv.preserve_of_cs_mem
      (fun r hr h1 => by
        have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hregz1 r hnt.1).trans ((hra3 r h1).trans ((hra2 r hnt.2.2).trans (hra1 r hnt.2.1))))
      (fun i hi => hmz1_s3.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by dsimp only [hd, drHalfD]; omega))
      (fun j hj => hmz1_s3.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_wn with h | h <;> dsimp only [hd, drHalfD, L_num, drLnum, divWorkWords] at * <;> omega))
      (fun j hj => hmz1_s3.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_wd with h | h <;> dsimp only [hd, drHalfD, L_num, drLnum, divWorkWords] at * <;> omega))
  -- 47..50: biShr1(halfD, den, L_in)
  obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 47) (by decide) hpz1) hpz1 ctx.hwork.toRead (i := 10) (by unfold divWorkWords; omega) (by rw [hinv_z1.hs6]; exact bv64_add_sext12_nat (off := 80) (by decide)) (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx11_b2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 48) (by decide) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx12_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 49) (by decide) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx1_b4, hrb4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 50) (by decide) hpb3) hpb3 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hhd_in : BufOk regions image hd L_in true := hhd_buf.sub (off := 0) (n := L_in) (by dsimp only [L_num, drLnum]; omega)
  have hdisj_hd_den : hd + 8 * L_in ≤ den ∨ den + 8 * L_in ≤ hd := by
    rcases ctx.hdisj_wd with h | h <;> [left; right] <;> dsimp only [hd, drHalfD, divWorkWords] at * <;> omega
  obtain ⟨z2, rz2, hpz2, hregz2, hmz2, hshr2⟩ :=
    biShr1_spec (divSlice_shr1 ctx.hsl) hhd_in ctx.hden (Or.inr hdisj_hd_den) (by omega) (by omega) hpb4 hx1_b4
      ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans (hx10_b1.trans hinv_z1.hptrs.1))))
      ((hrb4 .x11 (by decide)).trans ((hrb3 .x11 (by decide)).trans (hx11_b2.trans ((hrb1 .x18 (by decide)).trans hinv_z1.hs2))))
      ((hrb4 .x12 (by decide)).trans (hx12_b3.trans ((hrb2 .x19 (by decide)).trans ((hrb1 .x19 (by decide)).trans hinv_z1.hs3))))
  have hmz2_z1 : MemOnlyIn z1 z2 hd (hd + 8 * L_in) :=
    (MemOnlyIn.of_mem_eq (hmb4.trans (hmb3.trans (hmb2.trans hmb1))) _ _).trans hmz2
  have hinv_z2 : DRInv out num den L_in P_words L_out work s0 z2 :=
    hinv_z1.preserve_of_cs_mem
      (fun r hr h1 => by
        have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hregz2 r hnt.1).trans ((hrb4 r h1).trans ((hrb3 r hnt.2.2.2).trans ((hrb2 r hnt.2.2.1).trans (hrb1 r hnt.2.1)))))
      (fun i hi => hmz2_z1.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by dsimp only [hd, drHalfD]; omega))
      (fun j hj => hmz2_z1.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_wn with h | h <;> dsimp only [hd, drHalfD, divWorkWords] at * <;> omega))
      (fun j hj => hmz2_z1.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases hdisj_hd_den with h | h <;> omega))
  have hhd_val : getU z2 hd L_num = getU s0 den L_in / 2 := by
    rw [getU_split_at z2 hd L_num L_in (by dsimp only [L_num, drLnum]; omega)]
    have hhi0 : getU z2 (hd + 8 * L_in) (L_num - L_in) = 0 := by
      have heq : getU z2 (hd + 8 * L_in) (L_num - L_in) = getU z1 (hd + 8 * L_in) (L_num - L_in) :=
        hmz2_z1.getU_eq (by have := hhd_buf.lt_pow64; dsimp only [L_num, drLnum] at *; omega) (Or.inr le_rfl)
      rw [heq]
      have hsp := getU_split_at z1 hd L_num L_in (by dsimp only [L_num, drLnum]; omega)
      rw [hhd_zero] at hsp
      have : getU z1 (hd + 8 * L_in) (L_num - L_in) * 2 ^ (64 * L_in) = 0 := by omega
      exact (mul_eq_zero.mp this).resolve_right (by positivity)
    have hden_b4 : getU b4 den L_in = getU s0 den L_in :=
      getU_congr fun j hj => by unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1]; exact hinv_z1.hden_eq j hj
    rw [hhi0, Nat.zero_mul, Nat.add_zero, hshr2, hden_b4]
  -- 51..55: biAdd(numBuf, numBuf, halfD, L_num)
  obtain ⟨c1, rc1, hpc1, hmc1, hx10_c1, hrc1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 51) (by decide) hpz2) hpz2 ctx.hwork.toRead (i := 11) (by unfold divWorkWords; omega) (by rw [hinv_z2.hs6]; exact bv64_add_sext12_nat (off := 88) (by decide)) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 52) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx12_c3, hrc3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 53) (by decide) hpc2) hpc2 ctx.hwork.toRead (i := 10) (by unfold divWorkWords; omega) (by rw [hrc2 .x22 (by decide), hrc1 .x22 (by decide), hinv_z2.hs6]; exact bv64_add_sext12_nat (off := 80) (by decide)) (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx13_c4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 54) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 55) (by decide) hpc4) hpc4 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨z3, rz3, hpz3, hcsz3, hmz3, _, hsum3⟩ :=
    biAdd_spec (divSlice_add ctx.hsl) hnb_buf hnb_buf.toRead hhd_buf.toRead (Or.inl rfl)
      (Or.inr (Or.inr (by dsimp only [hd, nb, drHalfD, drNumBuf, L_num, drLnum]; omega)))
      (by dsimp only [L_num, drLnum]; omega) (by omega) hpc5 hx1_c5
      ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans (hx10_c1.trans hinv_z2.hptrs.2.1)))))
      ((hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans (hx11_c2.trans (hx10_c1.trans hinv_z2.hptrs.2.1)))))
      ((hrc5 .x12 (by decide)).trans ((hrc4 .x12 (by decide)).trans (hx12_c3.trans (by rw [show rdW c2 (work + 80) = rdW z2 (work + 80) by unfold rdW MachineState.getMem; rw [hmc2, hmc1]]; exact hinv_z2.hptrs.1))))
      ((hrc5 .x13 (by decide)).trans (hx13_c4.trans ((hrc3 .x23 (by decide)).trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans hinv_z2.hs7)))))
  have hmz3_z2 : MemOnlyIn z2 z3 nb (nb + 8 * L_num) :=
    (MemOnlyIn.of_mem_eq (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))) _ _).trans hmz3
  have hinv_z3 : DRInv out num den L_in P_words L_out work s0 z3 :=
    hinv_z2.preserve_of_cs_mem
      (fun r hr h1 => by
        have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hcsz3 r hr).trans ((hrc5 r h1).trans ((hrc4 r hn.2.2.2).trans ((hrc3 r hn.2.2.1).trans ((hrc2 r hn.2.1).trans (hrc1 r hn.1))))))
      (fun i hi => hmz3_z2.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by dsimp only [nb, drNumBuf, L_num, drLnum]; omega))
      (fun j hj => hmz3_z2.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_wn with h | h <;> dsimp only [nb, drNumBuf, L_num, drLnum, divWorkWords] at * <;> omega))
      (fun j hj => hmz3_z2.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_wd with h | h <;> dsimp only [nb, drNumBuf, L_num, drLnum, divWorkWords] at * <;> omega))
  have hnb_z3 : getU z3 nb L_num = 2 ^ (64 * P_words) * (getS s0 num L_in).natAbs + getU s0 den L_in / 2 := by
    have hnb_c5 : getU c5 nb L_num = 2 ^ (64 * P_words) * (getS s0 num L_in).natAbs := by
      have h1 : getU c5 nb L_num = getU z2 nb L_num := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]
      have h2 : getU z2 nb L_num = getU s3 nb L_num :=
        (hmz2_z1.getU_eq (by have := hnb_buf.lt_pow64; omega) (Or.inr (by dsimp only [hd, nb, drHalfD, drNumBuf, L_num, drLnum]; omega))).trans
          (hmz1_s3.getU_eq (by have := hnb_buf.lt_pow64; omega) (Or.inr (by dsimp only [hd, nb, drHalfD, drNumBuf, L_num, drLnum]; omega)))
      rw [h1, h2, hnb]
    have hhd_c5 : getU c5 hd L_num = getU s0 den L_in / 2 :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc5, hmc4, hmc3, hmc2, hmc1]).trans hhd_val
    rw [hnb_c5, hhd_c5] at hsum3
    -- Show carry = 0 because 2^(64*P_words)*|num| + den/2 < 2^(64*L_num)
    have hna_le : (getS s0 num L_in).natAbs ≤ 2 ^ (64 * L_in - 1) := by
      have hb := getS_bounds s0 num L_in (by omega)
      have hi : ((getS s0 num L_in).natAbs : Int) ≤ (2 ^ (64 * L_in - 1) : Int) := by omega
      exact_mod_cast hi
    have hfit_sum : 2 ^ (64 * P_words) * (getS s0 num L_in).natAbs + getU s0 den L_in / 2 < 2 ^ (64 * L_num) := by
      have hp1 : 2 ^ (64 * L_num) = 2 ^ (64 * P_words) * 2 ^ (64 * L_in) := by
        rw [← Nat.pow_add]; congr 1; dsimp only [L_num, drLnum]; ring
      have hp2 : 2 ^ (64 * L_in) = 2 * 2 ^ (64 * L_in - 1) := by
        conv_lhs => rw [show 64 * L_in = (64 * L_in - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have h1 : 2 ^ (64 * P_words) * (getS s0 num L_in).natAbs ≤ 2 ^ (64 * P_words) * 2 ^ (64 * L_in - 1) :=
        Nat.mul_le_mul_left _ hna_le
      have h2 : getU s0 den L_in / 2 < 2 ^ (64 * L_in - 1) := by have := ctx.hden_s; omega
      have h3 : 1 ≤ 2 ^ (64 * P_words) := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have hcar0 : (z3.getReg .x10).toNat = 0 := by
      by_contra hnz
      have : 1 * 2 ^ (64 * L_num) ≤ (z3.getReg .x10).toNat * 2 ^ (64 * L_num) := Nat.mul_le_mul_right _ (by omega)
      linarith
    rw [hcar0, Nat.zero_mul, Nat.add_zero] at hsum3; exact hsum3
  -- 56..62: biDivRemU(quot, rem, numBuf, den, L_num, L_in)
  obtain ⟨d1, rd1, hpd1, hmd1, hx10_d1, hrd1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 56) (by decide) hpz3) hpz3 ctx.hwork.toRead (i := 12) (by unfold divWorkWords; omega) (by rw [hinv_z3.hs6]; exact bv64_add_sext12_nat (off := 96) (by decide)) (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx11_d2, hrd2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 57) (by decide) hpd1) hpd1 ctx.hwork.toRead (i := 13) (by unfold divWorkWords; omega) (by rw [hrd1 .x22 (by decide), hinv_z3.hs6]; exact bv64_add_sext12_nat (off := 104) (by decide)) (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx12_d3, hrd3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 58) (by decide) hpd2) hpd2 ctx.hwork.toRead (i := 11) (by unfold divWorkWords; omega) (by rw [hrd2 .x22 (by decide), hrd1 .x22 (by decide), hinv_z3.hs6]; exact bv64_add_sext12_nat (off := 88) (by decide)) (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx13_d4, hrd4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 59) (by decide) hpd3) hpd3 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hx14_d5, hrd5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 60) (by decide) hpd4) hpd4 (by decide)
  obtain ⟨d6, rd6, hpd6, hmd6, hx15_d6, hrd6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 61) (by decide) hpd5) hpd5 (by decide)
  obtain ⟨d7, rd7, hpd7, hmd7, hx1_d7, hrd7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 62) (by decide) hpd6) hpd6 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_d7 : d7.mem = z3.mem := hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))
  have hden_d7 : getU d7 den L_in = getU s0 den L_in :=
    getU_congr fun j hj => by unfold rdW MachineState.getMem; rw [hm_d7]; exact hinv_z3.hden_eq j hj
  obtain ⟨s4, rdiv, hp4, hcs4, hmdiv, hquot4, _, _⟩ :=
    biDivRemU_spec (ret := base + 63) (divSlice_div ctx.hsl) hqb_buf hrb_buf hnb_buf.toRead ctx.hden
      (Or.inl (by dsimp only [qb, rb, drQuot, drRem, L_num, drLnum]; omega))
      (Or.inr (by dsimp only [qb, nb, drQuot, drNumBuf, L_num, drLnum]; omega))
      (by have := ctx.hdisj_wd; dsimp only [qb, drQuot, L_num, drLnum, divWorkWords] at *; rcases this with h | h <;> [left; right] <;> omega)
      (Or.inr (by dsimp only [rb, nb, drRem, drNumBuf, L_num, drLnum]; omega))
      (by have := ctx.hdisj_wd; dsimp only [rb, drRem, L_num, drLnum, divWorkWords] at *; rcases this with h | h <;> [left; right] <;> omega)
      (by dsimp only [L_num, drLnum]; omega) (by dsimp only [L_num, drLnum]; omega) (by omega) (by omega)
      (by rw [hden_d7]; exact ctx.hden_pos) (dr_ret_lt hbase (by decide)) hpd7 hx1_d7
      ((hrd7 .x10 (by decide)).trans ((hrd6 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans (hx10_d1.trans hinv_z3.hptrs.2.2.1)))))))
      ((hrd7 .x11 (by decide)).trans ((hrd6 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans ((hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans (hx11_d2.trans (by rw [show rdW d1 (work + 104) = rdW z3 (work + 104) by unfold rdW MachineState.getMem; rw [hmd1]]; exact hinv_z3.hptrs.2.2.2)))))))
      ((hrd7 .x12 (by decide)).trans ((hrd6 .x12 (by decide)).trans ((hrd5 .x12 (by decide)).trans ((hrd4 .x12 (by decide)).trans (hx12_d3.trans (by rw [show rdW d2 (work + 88) = rdW z3 (work + 88) by unfold rdW MachineState.getMem; rw [hmd2, hmd1]]; exact hinv_z3.hptrs.2.1))))))
      ((hrd7 .x13 (by decide)).trans ((hrd6 .x13 (by decide)).trans ((hrd5 .x13 (by decide)).trans (hx13_d4.trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hinv_z3.hs2)))))))
      ((hrd7 .x14 (by decide)).trans ((hrd6 .x14 (by decide)).trans (hx14_d5.trans ((hrd4 .x23 (by decide)).trans ((hrd3 .x23 (by decide)).trans ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans hinv_z3.hs7)))))))
      ((hrd7 .x15 (by decide)).trans (hx15_d6.trans ((hrd5 .x19 (by decide)).trans ((hrd4 .x19 (by decide)).trans ((hrd3 .x19 (by decide)).trans ((hrd2 .x19 (by decide)).trans ((hrd1 .x19 (by decide)).trans hinv_z3.hs3)))))))
  have hm_z3_s4 : MemOnlyIn z3 s4 qb wend := fun a ha hdisj' => by
    rw [hmdiv.rdW_eq ha (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp only [qb, rb, wend, drQuot, drRem, L_num, drLnum, divWorkWords] at * <;> omega)]
    unfold rdW MachineState.getMem; rw [hm_d7]
  have hm_s3_s4 : MemOnlyIn s3 s4 hd wend :=
    ((hmz1_s3.mono le_rfl (by dsimp only [hd, wend, drHalfD, L_num, drLnum, divWorkWords]; omega)).trans
      (hmz2_z1.mono le_rfl (by dsimp only [hd, wend, drHalfD, L_num, drLnum, divWorkWords]; omega))).trans
      ((hmz3_z2.mono (by dsimp only [hd, nb, drHalfD, drNumBuf]; omega) (by dsimp only [nb, wend, drNumBuf, L_num, drLnum, divWorkWords]; omega)).trans
        (hm_z3_s4.mono (by dsimp only [hd, qb, drHalfD, drQuot]; omega) le_rfl))
  have hinv_s4 : DRInv out num den L_in P_words L_out work s0 s4 :=
    hinv_z3.preserve_of_cs_mem
      (fun r hr h1 => by
        have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hcs4 r hr).trans ((hrd7 r h1).trans ((hrd6 r hn.2.2.2.2.2).trans ((hrd5 r hn.2.2.2.2.1).trans
          ((hrd4 r hn.2.2.2.1).trans ((hrd3 r hn.2.2.1).trans ((hrd2 r hn.2.1).trans (hrd1 r hn.1))))))))
      (fun i hi => hm_z3_s4.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by dsimp only [qb, drQuot, L_num, drLnum]; omega))
      (fun j hj => hm_z3_s4.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_wn with h | h <;> dsimp only [qb, wend, drQuot, L_num, drLnum, divWorkWords] at * <;> omega))
      (fun j hj => hm_z3_s4.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_wd with h | h <;> dsimp only [qb, wend, drQuot, L_num, drLnum, divWorkWords] at * <;> omega))
  have hnb_d7 : getU d7 nb L_num = 2 ^ (64 * P_words) * (getS s0 num L_in).natAbs + getU s0 den L_in / 2 :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_d7]).trans hnb_z3
  have r_tot := (((((((GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo rz1).thenDo
    (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4))).thenDo rz2).thenDo
    (GuardedRunsLe.of_exact ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5))).thenDo rz3).thenDo
    (GuardedRunsLe.of_exact ((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7))).thenDo rdiv
  refine ⟨s4, r_tot.mono (by dsimp only [L_num]; omega) (by dsimp only [L_num]; omega), hp4, hm_s3_s4, hinv_s4, ?_⟩
  rw [hquot4, hnb_d7, hden_d7]; rfl

/-- Part 4 (`63..77`): copy `quot` to `out[0..L_out-1]` (zero-extending or truncating) and
negate in-place if `is_neg ≠ 0`. -/
private theorem dr_out_phase {regions image base out num den L_in P_words L_out work s0 s4}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0)
    (hpc : s4.pc = pcAt (base + 63))
    (hinv : DRInv out num den L_in P_words L_out work s0 s4)
    (hquot : getU s4 (drQuot work L_in P_words) (drLnum L_in P_words) =
      bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in))
    (hfit_u : bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in) < 2 ^ (64 * L_out)) :
    let q := bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in)
    ∃ s5 : State,
      GuardedRunsLe regions image s4 s5 (26 + 17 * L_out + 8 * min L_out (drLnum L_in P_words))
        (26 + 17 * L_out + 8 * min L_out (drLnum L_in P_words)) ∧
      s5.pc = pcAt (base + 77) ∧
      MemOnlyIn s4 s5 out (out + 8 * L_out) ∧
      DRInv out num den L_in P_words L_out work s0 s5 ∧
      (0 ≤ getS s0 num L_in → getU s5 out L_out = q) ∧
      (getS s0 num L_in < 0 → ((getU s5 out L_out : Int) + (q : Int)) % (2 ^ (64 * L_out) : Int) = 0) := by
  dsimp only
  have hsl := jalrWrap_body ctx.hsl.left
  have hLin := ctx.hLin_pos; have hLout := ctx.hLout_pos; have hLb := ctx.hL_bnd; have hbase := ctx.hbase
  set L_num := drLnum L_in P_words; set qb := drQuot work L_in P_words
  set q := bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in)
  -- 63..65: biZero(out, L_out)
  obtain ⟨a1, ra1, hpa1, hma1, hx10_1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 63) (by decide) hpc) hpc (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 64) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx1_3, hra3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 65) (by decide) hpa2) hpa2 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨z1, rz1, hpz1, hregz1, hmz1, hout_z1⟩ :=
    biZero_spec (ret := base + 66) (divSlice_zero ctx.hsl) ctx.hout (by omega)
      (dr_ret_lt hbase (by decide)) hpa3 hx1_3
      ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_1.trans hinv.hs0)))
      ((hra3 .x11 (by decide)).trans (hx11_2.trans ((hra1 .x21 (by decide)).trans hinv.hs5)))
  have hmz1_s4 : MemOnlyIn s4 z1 out (out + 8 * L_out) :=
    (MemOnlyIn.of_mem_eq (hma3.trans (hma2.trans hma1)) _ _).trans hmz1
  have hinv_z1 : DRInv out num den L_in P_words L_out work s0 z1 :=
    hinv.preserve_of_cs_mem
      (fun r hr h1 => by
        have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hregz1 r hnt.1).trans ((hra3 r h1).trans ((hra2 r hnt.2.2).trans (hra1 r hnt.2.1))))
      (fun i hi => hmz1_s4.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by have := ctx.hdisj_ow; dsimp only [divWorkWords] at this; rcases this with h | h <;> omega))
      (fun j hj => hmz1_s4.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_on with h | h <;> omega))
      (fun j hj => hmz1_s4.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_od with h | h <;> omega))
  -- 66..71: biCopy(out, quotPtr, min(L_out, L_num))
  obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 66) (by decide) hpz1) hpz1 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx11_b2, hrb2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 67) (by decide) hpb1) hpb1 ctx.hwork.toRead (i := 12) (by unfold divWorkWords; omega) (by rw [hrb1 .x22 (by decide), hinv_z1.hs6]; exact bv64_add_sext12_nat (off := 96) (by decide)) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx12_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 68) (by decide) hpb2) hpb2 (by decide)
  have hm_b3 : b3.mem = z1.mem := hmb3.trans (hmb2.trans hmb1)
  have hb3_10 : b3.getReg .x10 = BitVec.ofNat 64 out := (hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans (hx10_b1.trans hinv_z1.hs0))
  have hb3_11 : b3.getReg .x11 = BitVec.ofNat 64 qb := (hrb3 .x11 (by decide)).trans (hx11_b2.trans (by rw [show rdW b1 (work + 96) = rdW z1 (work + 96) by unfold rdW MachineState.getMem; rw [hmb1]]; exact hinv_z1.hptrs.2.2.1))
  have hb3_12 : b3.getReg .x12 = BitVec.ofNat 64 L_out := hx12_b3.trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans hinv_z1.hs5))
  have hb3_21 : b3.getReg .x21 = BitVec.ofNat 64 L_out := (hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans hinv_z1.hs5))
  have hb3_23 : b3.getReg .x23 = BitVec.ofNat 64 L_num := (hrb3 .x23 (by decide)).trans ((hrb2 .x23 (by decide)).trans ((hrb1 .x23 (by decide)).trans hinv_z1.hs7))
  have hb3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → b3.getReg r = z1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrb3 r hn.2.2).trans ((hrb2 r hn.2.1).trans (hrb1 r hn.1))
  set clen := min L_out L_num
  have hclen_step : ∃ b5 : State, GuardedRunsLe regions image b3 b5 2 2 ∧
      b5.pc = pcAt (base + 71) ∧ b5.mem = b3.mem ∧
      b5.getReg .x10 = BitVec.ofNat 64 out ∧ b5.getReg .x11 = BitVec.ofNat 64 qb ∧
      b5.getReg .x12 = BitVec.ofNat 64 clen ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → b5.getReg r = z1.getReg r) := by
    by_cases hlt : L_out < L_num
    · have hlt_bv : (b3.getReg .x21).toNat < (b3.getReg .x23).toNat := by
        rw [hb3_21, hb3_23, bv64_toNat_eq (by omega), bv64_toNat_eq (by dsimp only [L_num, drLnum]; omega)]; exact hlt
      obtain ⟨b4, rb4, hpb4, hmb4, hrb4⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 69) (by decide) hpb3) hpb3 hlt_bv (dr_pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨b4, (GuardedRunsLe.of_exact rb4).mono (by omega) (by omega), hpb4, hmb4,
        (hrb4 .x10).trans hb3_10, (hrb4 .x11).trans hb3_11,
        (hrb4 .x12).trans (by rw [hb3_12]; congr 1; exact (Nat.min_eq_left (by omega)).symm),
        fun r hr h1 => (hrb4 r).trans (hb3_cs r hr h1)⟩
    · have hge_bv : (b3.getReg .x23).toNat ≤ (b3.getReg .x21).toNat := by
        rw [hb3_21, hb3_23, bv64_toNat_eq (by dsimp only [L_num, drLnum]; omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨b4, rb4, hpb4, hmb4, hrb4⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 69) (by decide) hpb3) hpb3 hge_bv
      obtain ⟨b5, rb5, hpb5, hmb5, hx12_b5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 70) (by decide) hpb4) hpb4 (by decide)
      exact ⟨b5, GuardedRunsLe.of_exact (rb4.thenDo rb5), hpb5, hmb5.trans hmb4,
        (hrb5 .x10 (by decide)).trans ((hrb4 .x10).trans hb3_10),
        (hrb5 .x11 (by decide)).trans ((hrb4 .x11).trans hb3_11),
        hx12_b5.trans ((hrb4 .x23).trans (by rw [hb3_23]; congr 1; exact (Nat.min_eq_right (by omega)).symm)),
        fun r hr h1 => (hrb5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrb4 r).trans (hb3_cs r hr h1))⟩
  obtain ⟨b5, rb5, hpb5, hmb5, hb5_10, hb5_11, hb5_12, hb5_cs⟩ := hclen_step
  obtain ⟨b6, rb6, hpb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 71) (by decide) hpb5) hpb5 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hout_clen : BufOk regions image out clen true := ctx.hout.sub (off := 0) (n := clen) (by omega)
  have hqb_clen : BufOk regions image qb clen false := ctx.buf_quot.toRead.sub (off := 0) (n := clen) (by omega)
  have hdisj_oq : out + 8 * clen ≤ qb ∨ qb + 8 * clen ≤ out := by
    rcases ctx.hdisj_ow with h | h <;> [left; right] <;> dsimp only [clen, qb, drQuot, L_num, drLnum, divWorkWords] at * <;> omega
  obtain ⟨z2, rz2, hpz2, hregz2, hmz2, hcp2⟩ :=
    biCopy_spec (ret := base + 72) (divSlice_copy ctx.hsl) hout_clen hqb_clen (Or.inr hdisj_oq)
      (by dsimp only [clen]; omega) (dr_ret_lt hbase (by decide)) hpb6 hx1_b6
      ((hrb6 .x10 (by decide)).trans hb5_10) ((hrb6 .x11 (by decide)).trans hb5_11) ((hrb6 .x12 (by decide)).trans hb5_12)
  have hmz2_z1 : MemOnlyIn z1 z2 out (out + 8 * L_out) :=
    (MemOnlyIn.of_mem_eq (hmb6.trans (hmb5.trans hm_b3)) _ _).trans (hmz2.mono le_rfl (by dsimp only [clen]; omega))
  have hinv_z2 : DRInv out num den L_in P_words L_out work s0 z2 :=
    hinv_z1.preserve_of_cs_mem
      (fun r hr h1 => by
        have hnt : IsNotTemp r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hregz2 r hnt).trans ((hrb6 r h1).trans (hb5_cs r hr h1)))
      (fun i hi => hmz2_z1.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by have := ctx.hdisj_ow; dsimp only [divWorkWords] at this; rcases this with h | h <;> omega))
      (fun j hj => hmz2_z1.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_on with h | h <;> omega))
      (fun j hj => hmz2_z1.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_od with h | h <;> omega))
  have hout_z2 : getU z2 out L_out = q := by
    have hqb_b6 : getU b6 qb L_num = q := by
      have h1 : getU b6 qb L_num = getU z1 qb L_num := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6, hmb5, hm_b3]
      have h2 : getU z1 qb L_num = getU s4 qb L_num :=
        hmz1_s4.getU_eq (by have := ctx.buf_quot.lt_pow64; omega) (by rcases ctx.hdisj_ow with h | h <;> dsimp only [qb, drQuot, L_num, drLnum, divWorkWords] at * <;> omega)
      rw [h1, h2, hquot]
    have hlo : getU z2 out clen = getU b6 qb clen := getU_congr_ptr hcp2
    by_cases hle : L_out ≤ L_num
    · have hc : clen = L_out := Nat.min_eq_left hle
      rw [← hc, hlo, hc, getU_trunc_eq hle (by rw [hqb_b6]; exact hfit_u), hqb_b6]
    · have hc : clen = L_num := Nat.min_eq_right (by omega)
      rw [getU_split_at z2 out L_out L_num (by omega)]
      have hhi0 : getU z2 (out + 8 * L_num) (L_out - L_num) = 0 := by
        have h1 : getU z2 (out + 8 * L_num) (L_out - L_num) = getU z1 (out + 8 * L_num) (L_out - L_num) :=
          ((MemOnlyIn.of_mem_eq (hmb6.trans (hmb5.trans hm_b3)) _ _).trans hmz2).getU_eq
            (by have := ctx.hout.lt_pow64; omega) (Or.inr (by rw [hc]))
        rw [h1]
        have hsp := getU_split_at z1 out L_out L_num (by omega)
        rw [hout_z1] at hsp
        exact (mul_eq_zero.mp (by omega : getU z1 (out + 8 * L_num) (L_out - L_num) * 2 ^ (64 * L_num) = 0)).resolve_right (by positivity)
      rw [hhi0, Nat.zero_mul, Nat.add_zero, ← hc, hlo, hc, hqb_b6]
  have r_pre := (((((GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo rz1).thenDo
    (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3))).thenDo rb5).thenDo
    (GuardedRunsLe.of_exact rb6)).thenDo rz2
  have hsgn := getS_sign_natAbs (s := s0) (ptr := num) (L := L_in) hLin
  -- 72..76: if is_neg != 0 then biNeg(out, out, L_out)
  by_cases hnn : (rdW s0 (num + 8 * (L_in - 1))).toNat < 2 ^ 63
  · have hx24_0 : z2.getReg .x24 = z2.getReg .x0 := by
      rw [hinv_z2.hs8, getReg_x0]; simp only [hnn, ↓reduceIte]
    obtain ⟨s5, rbr, hp5, hm5, hr5⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl (k := 72) (by decide) hpz2) hpz2 hx24_0 (dr_pcAt_br base (by omega) (by decide) (by decide))
    have hm_tot : MemOnlyIn s4 s5 out (out + 8 * L_out) := (hmz1_s4.trans hmz2_z1).trans (MemOnlyIn.of_mem_eq hm5 _ _)
    refine ⟨s5, (r_pre.thenDo (GuardedRunsLe.of_exact rbr)).mono (by omega) (by omega), hp5, hm_tot,
      hinv_z2.preserve_of_cs_mem (fun r _ _ => hr5 r) (fun _ _ => by unfold rdW MachineState.getMem; rw [hm5])
        (fun _ _ => by unfold rdW MachineState.getMem; rw [hm5]) (fun _ _ => by unfold rdW MachineState.getMem; rw [hm5]),
      fun _ => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm5]).trans hout_z2,
      fun hneg => absurd hneg (Int.not_lt.mpr (hsgn.1 hnn).1)⟩
  · have hx24_ne : z2.getReg .x24 ≠ z2.getReg .x0 := by
      rw [hinv_z2.hs8, getReg_x0]; simp only [hnn, ↓reduceIte]; decide
    obtain ⟨c1, rc1, hpc1, hmc1, hrc1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl (k := 72) (by decide) hpz2) hpz2 hx24_ne
    obtain ⟨c2, rc2, hpc2, hmc2, hx10_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 73) (by decide) hpc1) hpc1 (by decide)
    obtain ⟨c3, rc3, hpc3, hmc3, hx11_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 74) (by decide) hpc2) hpc2 (by decide)
    obtain ⟨c4, rc4, hpc4, hmc4, hx12_c4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 75) (by decide) hpc3) hpc3 (by decide)
    obtain ⟨c5, rc5, hpc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 76) (by decide) hpc4) hpc4 (dr_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    obtain ⟨s5, rneg, hp5, hreg5, hmneg, hmod5⟩ :=
      biNeg_spec (ret := base + 77) (divSlice_neg ctx.hsl) ctx.hout ctx.hout.toRead (Or.inl rfl)
        (by omega) (dr_ret_lt hbase (by decide)) hpc5 hx1_c5
        ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans (hx10_c2.trans ((hrc1 .x8).trans hinv_z2.hs0)))))
        ((hrc5 .x11 (by decide)).trans ((hrc4 .x11 (by decide)).trans (hx11_c3.trans ((hrc2 .x8 (by decide)).trans ((hrc1 .x8).trans hinv_z2.hs0)))))
        ((hrc5 .x12 (by decide)).trans (hx12_c4.trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans ((hrc1 .x21).trans hinv_z2.hs5)))))
    have hm_c5 : c5.mem = z2.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
    have hm_z2_s5 : MemOnlyIn z2 s5 out (out + 8 * L_out) := (MemOnlyIn.of_mem_eq hm_c5 _ _).trans hmneg
    have hout_c5 : getU c5 out L_out = q := (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_c5]).trans hout_z2
    rw [hout_c5] at hmod5
    refine ⟨s5, ((r_pre.thenDo (GuardedRunsLe.of_exact ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5))).thenDo rneg).mono (by omega) (by omega),
      hp5, (hmz1_s4.trans hmz2_z1).trans hm_z2_s5,
      hinv_z2.preserve_of_cs_mem
        (fun r hr h1 => by
          have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hreg5 r hnt.1).trans ((hrc5 r h1).trans ((hrc4 r hnt.2.2.2).trans ((hrc3 r hnt.2.2.1).trans ((hrc2 r hnt.2.1).trans (hrc1 r))))))
        (fun i hi => hm_z2_s5.rdW_eq (by have := ctx.hwork.lt_pow64; dsimp only [divWorkWords] at *; omega) (by have := ctx.hdisj_ow; dsimp only [divWorkWords] at this; rcases this with h | h <;> omega))
        (fun j hj => hm_z2_s5.rdW_eq (by have := ctx.hnum.lt_pow64; omega) (by rcases ctx.hdisj_on with h | h <;> omega))
        (fun j hj => hm_z2_s5.rdW_eq (by have := ctx.hden.lt_pow64; omega) (by rcases ctx.hdisj_od with h | h <;> omega)),
      fun hpos => absurd (hsgn.2 hnn).1 (Int.not_lt.mpr hpos),
      fun _ => hmod5⟩

/-- Part 5 (`77..87`, 10 steps): restore `ra, s0..s8` (restoring `s6 = x22` last!). -/
private theorem dr_epilogue {regions image base out num den L_in P_words L_out work s0 s5}
    (ctx : DRCtx regions image base out num den L_in P_words L_out work s0)
    (hpc : s5.pc = pcAt (base + 77))
    (hinv : DRInv out num den L_in P_words L_out work s0 s5) :
    ∃ s6 : State, GuardedRuns regions image s5 s6 10 10 ∧
      s6.pc = pcAt (base + 87) ∧ s6.mem = s5.mem ∧
      (∀ r, IsCalleeSaved r → s6.getReg r = s0.getReg r) := by
  have hsl := jalrWrap_body ctx.hsl.left
  have hld_addr : ∀ (k : Nat) (hk : k < 10),
      BitVec.ofNat 64 work + signExtend12 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (work + 8 * k) :=
    fun k hk => bv64_add_sext12_nat (by omega)
  obtain ⟨u1, r1, hp1, hm1, hx1_1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 77) (by decide) hpc) hpc ctx.hwork.toRead (i := 0) (by unfold divWorkWords; omega) (by rw [hinv.hs6]; exact hld_addr 0 (by decide)) (by decide)
  obtain ⟨u2, r2, hp2, hm2, hx8_2, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 78) (by decide) hp1) hp1 ctx.hwork.toRead (i := 1) (by unfold divWorkWords; omega) (by rw [hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 1 (by decide)) (by decide)
  obtain ⟨u3, r3, hp3, hm3, hx9_3, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 79) (by decide) hp2) hp2 ctx.hwork.toRead (i := 2) (by unfold divWorkWords; omega) (by rw [hr2 .x22 (by decide), hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 2 (by decide)) (by decide)
  obtain ⟨u4, r4, hp4, hm4, hx18_4, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 80) (by decide) hp3) hp3 ctx.hwork.toRead (i := 3) (by unfold divWorkWords; omega) (by rw [hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 3 (by decide)) (by decide)
  obtain ⟨u5, r5, hp5, hm5, hx19_5, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 81) (by decide) hp4) hp4 ctx.hwork.toRead (i := 4) (by unfold divWorkWords; omega) (by rw [hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 4 (by decide)) (by decide)
  obtain ⟨u6, r6, hp6, hm6, hx20_6, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 82) (by decide) hp5) hp5 ctx.hwork.toRead (i := 5) (by unfold divWorkWords; omega) (by rw [hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 5 (by decide)) (by decide)
  obtain ⟨u7, r7, hp7, hm7, hx21_7, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 83) (by decide) hp6) hp6 ctx.hwork.toRead (i := 6) (by unfold divWorkWords; omega) (by rw [hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 6 (by decide)) (by decide)
  obtain ⟨u8, r8, hp8, hm8, hx23_8, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 84) (by decide) hp7) hp7 ctx.hwork.toRead (i := 8) (by unfold divWorkWords; omega) (by rw [hr7 .x22 (by decide), hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 8 (by decide)) (by decide)
  obtain ⟨u9, r9, hp9, hm9, hx24_9, hr9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 85) (by decide) hp8) hp8 ctx.hwork.toRead (i := 9) (by unfold divWorkWords; omega) (by rw [hr8 .x22 (by decide), hr7 .x22 (by decide), hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 9 (by decide)) (by decide)
  obtain ⟨u10, r10, hp10, hm10, hx22_10, hr10⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 86) (by decide) hp9) hp9 ctx.hwork.toRead (i := 7) (by unfold divWorkWords; omega) (by rw [hr9 .x22 (by decide), hr8 .x22 (by decide), hr7 .x22 (by decide), hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide), hinv.hs6]; exact hld_addr 7 (by decide)) (by decide)
  have hm_all : u10.mem = s5.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))
  have r_all := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
  refine ⟨u10, r_all, hp10, hm_all, fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hr10 .x1 (by decide), hr9 .x1 (by decide), hr8 .x1 (by decide), hr7 .x1 (by decide), hr6 .x1 (by decide), hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1_1]; exact hinv.hsave.1
  · rw [hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hx8_2]; unfold rdW MachineState.getMem; rw [hm1]; exact hinv.hsave.2.1
  · rw [hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hx9_3]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hinv.hsave.2.2.1
  · rw [hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hx18_4]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]; exact hinv.hsave.2.2.2.1
  · rw [hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hx19_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.1
  · rw [hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hx20_6]; unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.1
  · rw [hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hx21_7]; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.1
  · rw [hx22_10]; unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.1
  · rw [hr10 .x23 (by decide), hr9 .x23 (by decide), hx23_8]; unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.2.1
  · rw [hr10 .x24 (by decide), hx24_9]; unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.2.2
  · exact (hr10 .x25 (by decide)).trans ((hr9 .x25 (by decide)).trans ((hr8 .x25 (by decide)).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25 (by decide)).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans hinv.hs9)))))))))
  · exact (hr10 .x26 (by decide)).trans ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hinv.hs10)))))))))
  · exact (hr10 .x27 (by decide)).trans ((hr9 .x27 (by decide)).trans ((hr8 .x27 (by decide)).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans hinv.hs11)))))))))

-- =====================================================================
-- Section 4: Master Relocatable Specs for `bareissDivRoundSCode` (242 instrs)
-- =====================================================================

private theorem bareissDivRoundS_spec_cs {regions : MemoryRegions} {image : Image}
    {base out num den L_in P_words L_out work : Nat} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base bareissDivRoundSCode)
    (hout : BufOk regions image out L_out true)
    (hnum : BufOk regions image num L_in false)
    (hden : BufOk regions image den L_in false)
    (hwork : BufOk regions image work (divWorkWords L_in P_words) true)
    (hdisj_on : out + 8 * L_out ≤ num ∨ num + 8 * L_in ≤ out)
    (hdisj_od : out + 8 * L_out ≤ den ∨ den + 8 * L_in ≤ out)
    (hdisj_ow : out + 8 * L_out ≤ work ∨ work + 8 * divWorkWords L_in P_words ≤ out)
    (hdisj_wn : work + 8 * divWorkWords L_in P_words ≤ num ∨ num + 8 * L_in ≤ work)
    (hdisj_wd : work + 8 * divWorkWords L_in P_words ≤ den ∨ den + 8 * L_in ≤ work)
    (hLin_pos : 1 ≤ L_in) (hLout_pos : 1 ≤ L_out) (hL_bnd : L_in + P_words + L_out < 2 ^ 20)
    (hbase : 0x1000 + 4 * (base + 242) < 2 ^ 64)
    (hden_pos : 0 < getU s0 den L_in) (hden_s : getU s0 den L_in < 2 ^ (64 * L_in - 1))
    (hfit_u : bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in) < 2 ^ (64 * L_out))
    (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 out) (h11 : s0.getReg .x11 = BitVec.ofNat 64 num)
    (h12 : s0.getReg .x12 = BitVec.ofNat 64 den) (h13 : s0.getReg .x13 = BitVec.ofNat 64 L_in)
    (h14 : s0.getReg .x14 = BitVec.ofNat 64 P_words) (h15 : s0.getReg .x15 = BitVec.ofNat 64 L_out)
    (h16 : s0.getReg .x16 = BitVec.ofNat 64 work) :
    let q_u := bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in)
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (divRoundSCyc L_in P_words L_out) (divRoundSCyc L_in P_words L_out) ∧
      sf.pc = retPC ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (fun a => InRange a out (out + 8 * L_out) ∨
        InRange a work (work + 8 * divWorkWords L_in P_words)) ∧
      (0 ≤ getS s0 num L_in → getU sf out L_out = q_u) ∧
      (q_u < 2 ^ (64 * L_out - 1) →
        getS sf out L_out = bareissRoundS P_words (getS s0 num L_in) (getU s0 den L_in)) := by
  dsimp only
  let ctx : DRCtx regions image base out num den L_in P_words L_out work s0 :=
    ⟨hslice, hout, hnum, hden, hwork, hdisj_on, hdisj_od, hdisj_ow, hdisj_wn, hdisj_wd,
     hLin_pos, hLout_pos, hL_bnd, hbase, hden_pos, hden_s⟩
  obtain ⟨s1, r1, hp1, hm1, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs9, hs10, hs11, hsave⟩ :=
    dr_prologue_save ctx hpc h10 h11 h12 h13 h14 h15 h16
  obtain ⟨s2, r2, hp2, hm2, hinv2⟩ :=
    dr_prologue_ptrs ctx hp1 hm1 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs9 hs10 hs11 hsave
  obtain ⟨s3, r3, hp3, hm3, hinv3, hnb3⟩ := dr_build_numbuf ctx hp2 hinv2
  obtain ⟨s4, r4, hp4, hm4, hinv4, hq4⟩ := dr_div_phase ctx hp3 hinv3 hnb3
  obtain ⟨s5, r5, hp5, hm5, hinv5, hpos5, hneg5⟩ := dr_out_phase ctx hp4 hinv4 hq4 hfit_u
  obtain ⟨s6, r6, hp6, hm6, hcs6⟩ := dr_epilogue ctx hp5 hinv5
  have hret_fetch : fetch image s6 = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) :=
    (jalrWrap_ret hslice.left).fetch_eq (k := 0) (by decide) rfl
      (by rw [bareissDivRoundSBodyCode_length, Nat.add_zero]; exact hp6)
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ :=
    step_ret_pc_ex (regions := regions) hret_fetch hp6 ((hcs6 .x1 (Or.inl rfl)).trans hra) halign
  set ModP := DRMod out L_out work L_in P_words
  have hmem01 : MemExcept s0 s1 ModP := MemExcept.of_memOnlyIn hm1 fun _ h1 h2 => Or.inr ⟨h1, by unfold divWorkWords; omega⟩
  have hmem12 : MemExcept s1 s2 ModP := MemExcept.of_memOnlyIn hm2 fun _ h1 h2 => Or.inr ⟨by omega, by unfold divWorkWords; omega⟩
  have hmem23 : MemExcept s2 s3 ModP := MemExcept.of_memOnlyIn hm3 fun _ h1 h2 => Or.inr ⟨by dsimp only [drNumBuf] at h1; omega, by dsimp only [drNumBuf, drLnum, divWorkWords] at *; omega⟩
  have hmem34 : MemExcept s3 s4 ModP := MemExcept.of_memOnlyIn hm4 fun _ h1 h2 => Or.inr ⟨by dsimp only [drHalfD] at h1; omega, h2⟩
  have hmem45 : MemExcept s4 s5 ModP := MemExcept.of_memOnlyIn hm5 fun _ h1 h2 => Or.inl ⟨h1, h2⟩
  have hmem_tot : MemExcept s0 sf ModP :=
    ((((hmem01.trans hmem12).trans hmem23).trans hmem34).trans hmem45).trans
      (MemExcept.of_mem_eq (hmf.trans hm6) ModP)
  have hrun_tot := (((((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo r3).thenDo r4).thenDo r5).thenDo
    (GuardedRunsLe.of_exact (r6.thenDo rret)))
  have hgu_sf : getU sf out L_out = getU s5 out L_out :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm6]
  refine ⟨sf, hrun_tot.mono (by dsimp only [divRoundSCyc, drLnum]; omega) (by dsimp only [divRoundSCyc, drLnum]; omega),
    hpcf, fun r hr => (hrf r).trans (hcs6 r hr), hmem_tot,
    fun hnn => hgu_sf.trans (hpos5 hnn),
    fun hfit_s => ?_⟩
  have hfit_si : ((bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in) : Nat) : Int) <
      (2 ^ (64 * L_out - 1) : Int) := by exact_mod_cast hfit_s
  by_cases hneg : getS s0 num L_in < 0
  · rw [bareissRoundS_of_neg hneg]
    apply getS_eq_val_of_getU (by omega) (by omega) (by omega)
    rw [hgu_sf]; simpa only [sub_neg_eq_add] using hneg5 hneg
  · have hnn : 0 ≤ getS s0 num L_in := Int.not_lt.mp hneg
    rw [bareissRoundS_of_nonneg hnn]
    apply getS_eq_val_of_getU (by omega) (by omega) (by omega)
    rw [hgu_sf, hpos5 hnn, sub_self, Int.zero_emod]

/-- **Master Relocatable Spec for `bareissDivRoundSCode` (242 instrs, `IsFullCalleeSaved`):**
Computes exact unsigned (`D_out`) and signed (`MU_out`) half-ULP rounded fixed-point quotients
using audited `biDivRemUCode`, preserving **`sp` (`x2`) + all 13 `IsCalleeSaved` (`IsFullCalleeSaved`)**
with zero stack and returning to ANY 4-byte-aligned `retPC : BitVec 64`! -/
theorem bareissDivRoundS_spec {regions : MemoryRegions} {image : Image}
    {base out num den L_in P_words L_out work : Nat} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base bareissDivRoundSCode)
    (hout : BufOk regions image out L_out true)
    (hnum : BufOk regions image num L_in false)
    (hden : BufOk regions image den L_in false)
    (hwork : BufOk regions image work (divWorkWords L_in P_words) true)
    (hdisj_on : out + 8 * L_out ≤ num ∨ num + 8 * L_in ≤ out)
    (hdisj_od : out + 8 * L_out ≤ den ∨ den + 8 * L_in ≤ out)
    (hdisj_ow : out + 8 * L_out ≤ work ∨ work + 8 * divWorkWords L_in P_words ≤ out)
    (hdisj_wn : work + 8 * divWorkWords L_in P_words ≤ num ∨ num + 8 * L_in ≤ work)
    (hdisj_wd : work + 8 * divWorkWords L_in P_words ≤ den ∨ den + 8 * L_in ≤ work)
    (hLin_pos : 1 ≤ L_in) (hLout_pos : 1 ≤ L_out) (hL_bnd : L_in + P_words + L_out < 2 ^ 20)
    (hbase : 0x1000 + 4 * (base + 242) < 2 ^ 64)
    (hden_pos : 0 < getU s0 den L_in) (hden_s : getU s0 den L_in < 2 ^ (64 * L_in - 1))
    (hfit_u : bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in) < 2 ^ (64 * L_out))
    (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 out) (h11 : s0.getReg .x11 = BitVec.ofNat 64 num)
    (h12 : s0.getReg .x12 = BitVec.ofNat 64 den) (h13 : s0.getReg .x13 = BitVec.ofNat 64 L_in)
    (h14 : s0.getReg .x14 = BitVec.ofNat 64 P_words) (h15 : s0.getReg .x15 = BitVec.ofNat 64 L_out)
    (h16 : s0.getReg .x16 = BitVec.ofNat 64 work) :
    let q_u := bareissRoundU P_words (getS s0 num L_in).natAbs (getU s0 den L_in)
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (divRoundSCyc L_in P_words L_out) (divRoundSCyc L_in P_words L_out) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (fun a => InRange a out (out + 8 * L_out) ∨
        InRange a work (work + 8 * divWorkWords L_in P_words)) ∧
      (0 ≤ getS s0 num L_in → getU sf out L_out = q_u) ∧
      (q_u < 2 ^ (64 * L_out - 1) →
        getS sf out L_out = bareissRoundS P_words (getS s0 num L_in) (getU s0 den L_in)) := by
  obtain ⟨sf, hrun_m, hpcf, hcs, hmem, hpos, hneg⟩ :=
    bareissDivRoundS_spec_cs (sliceAt_maskImage hslice) hout hnum hden hwork
      hdisj_on hdisj_od hdisj_ow hdisj_wn hdisj_wd hLin_pos hLout_pos hL_bnd hbase
      hden_pos hden_s hfit_u halign hpc hra h10 h11 h12 h13 h14 h15 h16
  obtain ⟨hrun_orig, hfull⟩ :=
    guardedRunsLe_maskImage_fullCalleeSaved hslice bareissDivRoundSCode_preservesSp hrun_m hcs
  exact ⟨sf, hrun_orig, hpcf, hfull, hmem, hpos, hneg⟩

end Compressor.Adapters
