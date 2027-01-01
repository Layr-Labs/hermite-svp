import Submission.Compressor.Babai.Layout

/-!
# Project 3: Babai Compression — Relocatable RV64IM Bit-Reader (`BitReader`)

Zero `DIVU`/`REMU`, zero memory writes, 100% relocatable over abstract `(regions : MemoryRegions)`,
`(image : Image)`, `(base : Nat)`.

Provides:
- `readCoord2MCode failRel` (58 instrs): decodes one 2-Mode Pure-Shift Rice coordinate
  `decodeCoord2M cp ((memBits s packedPtr B).drop bitPos)` (LSB-first `Unary` `0^Q 1` or
  `Shifted-3` + `m`-bit `decodeFixedLE`), jumping to `base + failRel` on malformed/truncated
  bitstreams, and otherwise falling through to `base + 58` with `x10 = BitVec.ofNat 64 u` and
  `x13 = BitVec.ofNat 64 bitPos'` in `≤ 43 + 10 * (bitPos' - bitPos - cp.shift - 1)` cycles!
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Pure Bit-Level Memory Reading Lemmas for `memBits`
-- =====================================================================

/-- Bit at index `pos < B` in `memBits s ptr B` matches `((rdW s (ptr + 8*(pos/64))) >>> (pos%64)) &&& 1`. -/
theorem memBits_bit_eq_word_shift (s : State) (ptr B pos : Nat) (hpos : pos < B) :
    let w := rdW s (ptr + 8 * (pos / 64))
    ((w >>> (pos % 64)) &&& 1#64) =
      if (memBits s ptr B)[pos]'(by rw [memBits_length]; exact hpos) then 1#64 else 0#64 := by
  dsimp only
  rw [memBits_getElem s ptr B pos hpos]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  cases i with
  | zero =>
    rw [Nat.add_zero]
    have h1 : (1#64).getLsbD 0 = true := rfl
    rw [h1, Bool.and_true]
    cases (rdW s (ptr + 8 * (pos / 64))).getLsbD (pos % 64) <;> rfl
  | succ j =>
    have h0 : (1#64).getLsbD (j + 1) = false := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      rw [this]; simp only [Nat.zero_mod, show decide (0 = 1) = false from rfl, Bool.and_false]
    rw [h0, Bool.and_false]
    cases (rdW s (ptr + 8 * (pos / 64))).getLsbD (pos % 64)
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
    · simp only [↓reduceIte]; exact h0.symm

/-- `List.drop` splits off one head element when `pos < l.length`. -/
theorem list_drop_eq_cons {α : Type _} (l : List α) (pos : Nat) (h : pos < l.length) :
    l.drop pos = l[pos] :: l.drop (pos + 1) := by
  induction l generalizing pos with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a t ih =>
    cases pos with
    | zero => rfl
    | succ p =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih p (Nat.lt_of_succ_lt_succ h)

/-- Reading `width` LSB-first bits (`1 ≤ width < 64`) starting at `pos` (`pos + width ≤ B`)
by combining word `pos / 64` (shifted right by `pos % 64`) and optionally word `pos / 64 + 1`
(shifted left by `64 - pos % 64` when `pos % 64 + width > 64`), masked to `width` bits,
matches `decodeFixedLE width ((memBits s ptr B).drop pos)`! -/
theorem decodeFixedLE_memBits_eq (s : State) (ptr B pos width : Nat)
    (hw1 : 1 ≤ width) (hw64 : width < 64) (hfit : pos + width ≤ B) :
    let w0 := rdW s (ptr + 8 * (pos / 64))
    let lo := w0 >>> (pos % 64)
    let comb := if pos % 64 + width > 64 then
                  lo ||| (rdW s (ptr + 8 * (pos / 64 + 1)) <<< (64 - pos % 64))
                else lo
    let val := comb &&& ((1#64 <<< width) + signExtend12 (BitVec.ofInt 12 (-1)))
    decodeFixedLE width ((memBits s ptr B).drop pos) =
      some (val.toNat, (memBits s ptr B).drop (pos + width)) := by
  dsimp only
  set w0 := rdW s (ptr + 8 * (pos / 64))
  set lo := w0 >>> (pos % 64)
  set comb := if pos % 64 + width > 64 then
                lo ||| (rdW s (ptr + 8 * (pos / 64 + 1)) <<< (64 - pos % 64))
              else lo
  set val := comb &&& ((1#64 <<< width) + signExtend12 (BitVec.ofInt 12 (-1)))
  have hval_lt : val.toNat < 2 ^ width := by
    have h1m : 1#64 <<< width = BitVec.ofNat 64 (2 ^ width) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
          bv64_toNat_eq (Nat.pow_lt_pow_right (by decide) hw64),
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hw64)]
    have hpow_pos : 0 < 2 ^ width := Nat.two_pow_pos width
    have hpow_lt : 2 ^ width < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hw64
    dsimp only [val]
    rw [h1m, bv64_sub_one hpow_pos hpow_lt, BitVec.toNat_and, bv64_toNat_eq (by omega),
        Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ hpow_pos
  -- Show `(memBits s ptr B).drop pos = encodeFixedLE width val.toNat ++ (memBits s ptr B).drop (pos + width)`
  suffices hsplit : (memBits s ptr B).drop pos =
      encodeFixedLE width val.toNat ++ (memBits s ptr B).drop (pos + width) by
    rw [hsplit]
    exact decodeFixedLE_encodeFixedLE width val.toNat hval_lt _
  apply List.ext_getElem
  · rw [List.length_drop, List.length_append, encodeFixedLE_length, List.length_drop, memBits_length]
    omega
  · intro j hj1 _
    rw [List.length_drop, memBits_length] at hj1
    rw [List.getElem_drop]
    by_cases hjw : j < width
    · rw [List.getElem_append_left (by rw [encodeFixedLE_length]; exact hjw)]
      rw [memBits_getElem s ptr B (pos + j) (by omega)]
      -- Match bit `j` of `encodeFixedLE width val.toNat` with bit `j` of `val`
      have henc_bit : (encodeFixedLE width val.toNat)[j]'(by rw [encodeFixedLE_length]; exact hjw) =
          val.getLsbD j := by
        -- Prove `encodeFixedLE m v [j] = v.testBit j` directly
        have hget : ∀ m v t, (ht : t < m) →
            (encodeFixedLE m v)[t]'(by rw [encodeFixedLE_length]; exact ht) = v.testBit t := by
          intro m; induction m with
          | zero => intro _ _ ht; exact absurd ht (Nat.not_lt_zero _)
          | succ m ihm =>
            intro v t ht
            cases t with
            | zero =>
              simp only [encodeFixedLE, List.getElem_cons_zero, Nat.testBit_zero]
            | succ t' =>
              simp only [encodeFixedLE, List.getElem_cons_succ, Nat.testBit_succ]
              exact ihm (v / 2) t' (Nat.lt_of_succ_lt_succ ht)
        rw [hget width val.toNat j hjw]
        rfl
      rw [henc_bit]
      -- Compute `val.getLsbD j`
      have hmask_bit : ((1#64 <<< width) + signExtend12 (BitVec.ofInt 12 (-1))).getLsbD j = true := by
        have h1m : 1#64 <<< width = BitVec.ofNat 64 (2 ^ width) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
              bv64_toNat_eq (Nat.pow_lt_pow_right (by decide) hw64),
              Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hw64)]
        rw [h1m, bv64_sub_one (Nat.two_pow_pos width) (Nat.pow_lt_pow_right (by decide) hw64),
            BitVec.getLsbD_ofNat, decide_eq_true (by omega : j < 64), Bool.true_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true hjw]
      dsimp only [val]
      rw [BitVec.getLsbD_and, hmask_bit, Bool.and_true]
      dsimp only [comb, lo, w0]
      by_cases hsp : pos % 64 + width > 64
      · simp only [hsp, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_shiftLeft]
        by_cases hlo : pos % 64 + j < 64
        · have hdiv : (pos + j) / 64 = pos / 64 := by omega
          have hmod : (pos + j) % 64 = pos % 64 + j := by omega
          have hjlt : j < 64 - pos % 64 := by omega
          rw [hdiv, hmod]
          simp only [hjlt, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
        · have hdiv : (pos + j) / 64 = pos / 64 + 1 := by omega
          have hmod : (pos + j) % 64 = j - (64 - pos % 64) := by omega
          have hge64 : 64 ≤ pos % 64 + j := by omega
          have hlo_false : (rdW s (ptr + 8 * (pos / 64))).getLsbD (pos % 64 + j) = false := by
            rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none hge64]; rfl
          have hnot_lt : ¬(j < 64 - pos % 64) := by omega
          rw [hdiv, hmod, hlo_false, Bool.false_or]
          simp only [show j < 64 by omega, decide_true, Bool.true_and, hnot_lt, decide_false,
            Bool.not_false]
      · simp only [hsp, ↓reduceIte, BitVec.getLsbD_ushiftRight]
        have hdiv : (pos + j) / 64 = pos / 64 := by omega
        have hmod : (pos + j) % 64 = pos % 64 + j := by omega
        rw [hdiv, hmod]
    · have hjge : width ≤ j := Nat.le_of_not_lt hjw
      rw [List.getElem_append_right (by rw [encodeFixedLE_length]; exact hjge)]
      simp only [encodeFixedLE_length, List.getElem_drop]
      congr 1; omega

/-- Helper: `decodeFixedLE 2` directly from `lo ||| (w1 <<< 1)` when `pos % 64 == 63`, masked by `3`. -/
theorem decodeFixedLE2_memBits_eq (s : State) (ptr B pos : Nat) (hfit : pos + 2 ≤ B) :
    let w0 := rdW s (ptr + 8 * (pos / 64))
    let lo := w0 >>> (pos % 64)
    let comb := if pos % 64 = 63 then
                  lo ||| (rdW s (ptr + 8 * (pos / 64 + 1)) <<< 1)
                else lo
    let tag := comb &&& signExtend12 (3 : BitVec 12)
    decodeFixedLE 2 ((memBits s ptr B).drop pos) =
      some (tag.toNat, (memBits s ptr B).drop (pos + 2)) := by
  have h := decodeFixedLE_memBits_eq s ptr B pos 2 (by decide) (by decide) hfit
  have hmask : ((1#64 <<< 2) + signExtend12 (BitVec.ofInt 12 (-1))) = signExtend12 (3 : BitVec 12) := by
    decide
  have hiff : (pos % 64 + 2 > 64) ↔ (pos % 64 = 63) := by omega
  dsimp only at h ⊢
  rw [hmask] at h
  by_cases h63 : pos % 64 = 63
  · simp only [h63, ↓reduceIte] at h ⊢
    rw [show 64 - 63 = 1 from rfl] at h
    exact h
  · have hnot : ¬(pos % 64 + 2 > 64) := fun hg => h63 (hiff.mp hg)
    simp only [h63, hnot, ↓reduceIte] at h ⊢
    exact h

-- =====================================================================
-- Section 2: Relocatable `readCoord2MCode` (58 instrs, Zero `DIVU`/`REMU`)
-- =====================================================================

/-- Registers preserved by `readCoord2MCode`: everything except `x5, x6, x7, x10, x13, x28..x31`
(notably preserves `x11, x12, x14, x15, x16, x17` and ALL `IsBabaiSaved` registers!). -/
def ReadCoordPreserved (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧
  r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

instance instDecReadCoordPreserved (r : Reg) : Decidable (ReadCoordPreserved r) := by
  unfold ReadCoordPreserved; infer_instance

/-- Relocatable 58-instruction 2-Mode Pure-Shift Rice coordinate bit-reader (ZERO memory writes,
ZERO `DIVU`/`REMU`):
- Inputs: `x28 = m` (`0 ≤ m < 64`), `x29 = mode` (`0` = unary, `1` = shifted3),
  `x12 = packedPtr`, `x13 = bitPos` (`bitPos ≤ B`), `x14 = B`.
- Exits:
  - Success: falls through to `base + 58` with `x10 = BitVec.ofNat 64 u` and `x13 = bitPos'`.
  - Truncated/malformed bitstream: jumps to `base + failRel` (`failRel ≤ 500`). -/
def readCoord2MCode (failRel : Nat) : List Instruction :=
  -- [0..3] Dispatch on mode: Mode 0 -> targetBit = 1, Q = -1, jump to unaryLoop (24)
  [ .base (.BNE  .x29 .x0  (relBranchOff 0 4))        -- 0:  if mode != 0 goto shifted3 (4)
  , .base (.ADDI .x30 .x0  (1 : BitVec 12))           -- 1:  targetBit = 1
  , .base (.ADDI .x5  .x0  (BitVec.ofInt 12 (-1)))    -- 2:  Q = -1
  , .base (.JAL  .x0  (relJalOff 3 24))               -- 3:  goto unaryLoop (24)
  -- [4..23] Mode 1 (Shifted-3): read 2-bit tag into x5
  , .base (.SUB  .x6  .x14 .x13)                      -- 4:  remBits = B - bitPos
  , .base (.ADDI .x7  .x0  (2 : BitVec 12))           -- 5:  2
  , .base (.BLTU .x6  .x7  (relBranchOff 6 failRel))  -- 6:  if remBits < 2 -> fail
  , .base (.SRLI .x6  .x13 (6#6))                     -- 7:  wIdx
  , .base (.SLLI .x6  .x6  (3#6))                     -- 8:  wIdx * 8
  , .base (.ADD  .x6  .x12 .x6)                       -- 9:  addr
  , .base (.LD   .x7  .x6  (0 : BitVec 12))           -- 10: w0
  , .base (.SRL  .x5  .x7  .x13)                      -- 11: lo = w0 >> bOff
  , .base (.ANDI .x30 .x13 (63 : BitVec 12))          -- 12: bOff
  , .base (.ADDI .x31 .x0  (63 : BitVec 12))          -- 13: 63
  , .base (.BNE  .x30 .x31 (relBranchOff 14 18))      -- 14: if bOff != 63 goto 18
  , .base (.LD   .x7  .x6  (8 : BitVec 12))           -- 15: w1
  , .base (.SLLI .x7  .x7  (1#6))                     -- 16: w1 << 1
  , .base (.OR   .x5  .x5  .x7)                       -- 17: lo |= w1 << 1
  , .base (.ANDI .x5  .x5  (3 : BitVec 12))           -- 18: tag = lo & 3
  , .base (.ADDI .x13 .x13 (2 : BitVec 12))           -- 19: bitPos += 2
  , .base (.ADDI .x6  .x0  (3 : BitVec 12))           -- 20: 3
  , .base (.BLTU .x5  .x6  (relBranchOff 21 34))      -- 21: if tag < 3 goto readRem (34)
  , .base (.ADDI .x30 .x0  (0 : BitVec 12))           -- 22: targetBit = 0
  , .base (.ADDI .x5  .x0  (2 : BitVec 12))           -- 23: Q = 2 (becomes 3 on 1st iter)
  -- [24..33] Shared unary loop (10 cycles/bit): stops when bit == targetBit
  , .base (.BGEU .x13 .x14 (relBranchOff 24 failRel)) -- 24: if bitPos >= B -> fail
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))           -- 25: Q += 1
  , .base (.SRLI .x6  .x13 (6#6))                     -- 26: wIdx
  , .base (.SLLI .x6  .x6  (3#6))                     -- 27: wIdx * 8
  , .base (.ADD  .x6  .x12 .x6)                       -- 28: addr
  , .base (.LD   .x7  .x6  (0 : BitVec 12))           -- 29: w0
  , .base (.SRL  .x7  .x7  .x13)                      -- 30: w0 >> bOff
  , .base (.ANDI .x7  .x7  (1 : BitVec 12))           -- 31: bit
  , .base (.ADDI .x13 .x13 (1 : BitVec 12))           -- 32: bitPos += 1
  , .base (.BNE  .x7  .x30 (relBranchOff 33 24))      -- 33: if bit != targetBit goto 24
  -- [34..57] Read m-bit LSB-first remainder (0 <= m < 64) & assemble u = (Q << m) | rem
  , .base (.BNE  .x28 .x0  (relBranchOff 34 37))      -- 34: if m != 0 goto 37
  , .base (.ADDI .x10 .x5  (0 : BitVec 12))           -- 35: u = Q
  , .base (.JAL  .x0  (relJalOff 36 58))              -- 36: goto done (58)
  , .base (.SUB  .x6  .x14 .x13)                      -- 37: remBits = B - bitPos
  , .base (.BLTU .x6  .x28 (relBranchOff 38 failRel)) -- 38: if remBits < m -> fail
  , .base (.SRLI .x6  .x13 (6#6))                     -- 39: wIdx
  , .base (.SLLI .x6  .x6  (3#6))                     -- 40: wIdx * 8
  , .base (.ADD  .x6  .x12 .x6)                       -- 41: addr
  , .base (.LD   .x7  .x6  (0 : BitVec 12))           -- 42: w0
  , .base (.SRL  .x10 .x7  .x13)                      -- 43: lo = w0 >> bOff
  , .base (.ANDI .x30 .x13 (63 : BitVec 12))          -- 44: bOff
  , .base (.ADDI .x31 .x0  (64 : BitVec 12))          -- 45: 64
  , .base (.SUB  .x31 .x31 .x30)                      -- 46: remInWord = 64 - bOff
  , .base (.BGEU .x31 .x28 (relBranchOff 47 51))      -- 47: if remInWord >= m goto 51
  , .base (.LD   .x7  .x6  (8 : BitVec 12))           -- 48: w1
  , .base (.SLL  .x7  .x7  .x31)                      -- 49: w1 << remInWord
  , .base (.OR   .x10 .x10 .x7)                       -- 50: lo |= w1 << remInWord
  , .base (.ADDI .x30 .x0  (1 : BitVec 12))           -- 51: 1
  , .base (.SLL  .x30 .x30 .x28)                      -- 52: 1 << m
  , .base (.ADDI .x30 .x30 (BitVec.ofInt 12 (-1)))    -- 53: (1 << m) - 1
  , .base (.AND  .x10 .x10 .x30)                      -- 54: rem = lo & mask
  , .base (.ADD  .x13 .x13 .x28)                      -- 55: bitPos += m
  , .base (.SLL  .x5  .x5  .x28)                      -- 56: Q << m
  , .base (.OR   .x10 .x5  .x10)                      -- 57: u = (Q << m) | rem
  ]

theorem readCoord2MCode_length (failRel : Nat) : (readCoord2MCode failRel).length = 58 := rfl

theorem readCoord2MCode_encodable (failRel : Nat) :
    (readCoord2MCode failRel).all isEncodable = true := by
  unfold readCoord2MCode
  simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
    relBranchOff_even, relJalOff_even]
  rfl

-- Helper: shared unary bit-scan spec (`stopBit = true` -> `decodeUnary0`, `stopBit = false` -> `decodeUnary`)
private def decodeUnaryStop (stopBit : Bool) : List Bool → Option (Nat × List Bool)
  | [] => none
  | b :: bs =>
    if b = stopBit then some (0, bs)
    else
      match decodeUnaryStop stopBit bs with
      | none => none
      | some (k, rest) => some (k + 1, rest)

private theorem decodeUnaryStop_true (bs : List Bool) :
    decodeUnaryStop true bs = decodeUnary0 bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp only [decodeUnaryStop, decodeUnary0, ih] <;> rfl

private theorem decodeUnaryStop_false (bs : List Bool) :
    decodeUnaryStop false bs = decodeUnary bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp only [decodeUnaryStop, decodeUnary, ih] <;> rfl

private theorem bv64_sub_nat' {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem bv64_widx_byte_addr' {ptr pos : Nat} (hpos : pos < 2 ^ 64) :
    BitVec.ofNat 64 ptr +
      ((BitVec.ofNat 64 pos >>> (6#6).toNat) <<< (3#6).toNat) =
    BitVec.ofNat 64 (ptr + 8 * (pos / 64)) := by
  have hdiv : BitVec.ofNat 64 pos >>> (6#6).toNat = BitVec.ofNat 64 (pos / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hpos, show (6#6).toNat = 6 from rfl,
        Nat.shiftRight_eq_div_pow, show (2 ^ 6 : Nat) = 64 from rfl, bv64_toNat_eq (by omega)]
  have hmul : BitVec.ofNat 64 (pos / 64) <<< (3#6).toNat = BitVec.ofNat 64 (8 * (pos / 64)) :=
    slli3_eq_mul8 (by omega)
  rw [hdiv, hmul, bv64_add]

private theorem bv64_andi63' {pos : Nat} (hpos : pos < 2 ^ 64) :
    BitVec.ofNat 64 pos &&& signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 (pos % 64) := by
  rw [show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv64_toNat_eq hpos, show (BitVec.ofNat 64 63).toNat = 63 from rfl,
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 6 : Nat) = 64 from rfl, bv64_toNat_eq (by omega)]

private theorem rcFetch {image : Image} {base failRel : Nat} {s : State}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (k : Nat) (hk : k < 58) (hpc : s.pc = pcAt (base + k)) :
    fetch image s =
      some ((readCoord2MCode failRel)[k]'(by rw [readCoord2MCode_length]; exact hk)) :=
  fetch_of_slice hslice (k := k) (by rw [readCoord2MCode_length]; exact hk) hpc

/-- One iteration of shared unary loop [24..33] when `pos < B`. -/
private theorem readCoord_unary_one_step {regions : MemoryRegions} {image : Image}
    {base failRel packedPtr B pos : Nat} {stopBit : Bool} {qVal : BitVec 64} {s : State}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (hbuf : BufOk regions image packedPtr (wordsPerVec B) false)
    (hB_lt : B < 2 ^ 58) (hpos : pos < B)
    (hpc : s.pc = pcAt (base + 24))
    (hx5 : s.getReg .x5 = qVal)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 packedPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 pos)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B)
    (hx30 : s.getReg .x30 = if stopBit then 1#64 else 0#64) :
    let b := (memBits s packedPtr B)[pos]'(by rw [memBits_length]; exact hpos)
    ∃ s' : State, GuardedRuns regions image s s' 10 10 ∧
      s'.pc = pcAt (base + if b = stopBit then 34 else 24) ∧
      s'.mem = s.mem ∧
      s'.getReg .x5 = qVal + 1#64 ∧
      s'.getReg .x13 = BitVec.ofNat 64 (pos + 1) ∧
      s'.getReg .x28 = s.getReg .x28 ∧
      s'.getReg .x30 = (if stopBit then 1#64 else 0#64) ∧
      (∀ r, ReadCoordPreserved r → s'.getReg r = s.getReg r) := by
  dsimp only
  have hlt_cond : (s.getReg .x13).toNat < (s.getReg .x14).toNat := by
    rw [hx13, hx14, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hpos
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (rcFetch hslice 24 (by decide) hpc) hpc hlt_cond
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_addi_ex (regions := regions) (rcFetch hslice 25 (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_srli_ex (regions := regions) (rcFetch hslice 26 (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_slli_ex (regions := regions) (rcFetch hslice 27 (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
    step_add_ex (regions := regions) (rcFetch hslice 28 (by decide) hpc4) hpc4 (by decide)
  have h13_2 : s2.getReg .x13 = BitVec.ofNat 64 pos := (hr2 .x13 (by decide)).trans ((hr1 .x13).trans hx13)
  have h12_4 : s4.getReg .x12 = BitVec.ofNat 64 packedPtr :=
    (hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)))
  have haddr5 : s5.getReg .x6 = BitVec.ofNat 64 (packedPtr + 8 * (pos / 64)) := by
    rw [hx6_5, h12_4, hx6_4, hx6_3, h13_2, bv64_widx_byte_addr' (by omega)]
  have hwidx_lt : pos / 64 < wordsPerVec B := by unfold wordsPerVec; omega
  have hld_addr : s5.getReg .x6 + signExtend12 (0 : BitVec 12) =
      BitVec.ofNat 64 (packedPtr + 8 * (pos / 64)) := by
    rw [haddr5, sext12_zero, BitVec.add_zero]
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (rcFetch hslice 29 (by decide) hpc5)
      hpc5 hbuf hwidx_lt hld_addr (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
    step_srl_ex (regions := regions) (rcFetch hslice 30 (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ :=
    step_andi_ex (regions := regions) (rcFetch hslice 31 (by decide) hpc7) hpc7 (by decide)
  have h13_8 : s8.getReg .x13 = BitVec.ofNat 64 pos := by
    rw [hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide),
        hr4 .x13 (by decide), hr3 .x13 (by decide), h13_2]
  obtain ⟨s9, r9, hpc9, hm9, hx13_9, hr9⟩ :=
    step_addi_nat_ex (regions := regions) (rcFetch hslice 32 (by decide) hpc8)
      hpc8 (by decide) h13_8 (by decide)
  have hmem9 : s9.mem = s.mem :=
    hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hx5_9 : s9.getReg .x5 = qVal + 1#64 := by
    rw [hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide),
        hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hx5_2, hr1 .x5, hx5, sext12_one]
  have hx30_9 : s9.getReg .x30 = if stopBit then 1#64 else 0#64 := by
    rw [hr9 .x30 (by decide), hr8 .x30 (by decide), hr7 .x30 (by decide), hr6 .x30 (by decide),
        hr5 .x30 (by decide), hr4 .x30 (by decide), hr3 .x30 (by decide), hr2 .x30 (by decide),
        hr1 .x30, hx30]
  have hx28_9 : s9.getReg .x28 = s.getReg .x28 := by
    rw [hr9 .x28 (by decide), hr8 .x28 (by decide), hr7 .x28 (by decide), hr6 .x28 (by decide),
        hr5 .x28 (by decide), hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28]
  have hpres9 : ∀ r, ReadCoordPreserved r → s9.getReg r = s.getReg r := by
    intro r ⟨h5, h6, h7, _, h13, _, _, _, _⟩
    rw [hr9 r h13, hr8 r h7, hr7 r h7, hr6 r h7, hr5 r h6, hr4 r h6, hr3 r h6, hr2 r h5, hr1 r]
  have hbit9 : s9.getReg .x7 =
      if (memBits s packedPtr B)[pos]'(by rw [memBits_length]; exact hpos) then 1#64 else 0#64 := by
    have h13_6 : s6.getReg .x13 = BitVec.ofNat 64 pos := by
      rw [hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide), hr3 .x13 (by decide), h13_2]
    have hmem5 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    rw [hr9 .x7 (by decide), hx7_8, hx7_7, hx7_6, h13_6, bv64_toNat_eq (by omega), sext12_one]
    have hrd : rdW s5 (packedPtr + 8 * (pos / 64)) = rdW s (packedPtr + 8 * (pos / 64)) := by
      unfold rdW MachineState.getMem; rw [hmem5]
    rw [hrd]
    exact memBits_bit_eq_word_shift s packedPtr B pos hpos
  have r9 : GuardedRuns regions image s s9 9 9 :=
    ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)
  set b := (memBits s packedPtr B)[pos]'(by rw [memBits_length]; exact hpos)
  by_cases hstop : b = stopBit
  · have heq : s9.getReg .x7 = s9.getReg .x30 := by rw [hbit9, hx30_9, hstop]
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ :=
      step_bne_nt_ex (regions := regions) (rcFetch hslice 33 (by decide) hpc9) hpc9 heq
    exact ⟨s10, r9.thenDo r10, by simp only [hstop, ↓reduceIte]; exact hpc10, hm10.trans hmem9,
      (hr10 .x5).trans hx5_9, (hr10 .x13).trans hx13_9, (hr10 .x28).trans hx28_9,
      (hr10 .x30).trans hx30_9, fun r hr => (hr10 r).trans (hpres9 r hr)⟩
  · have hne : s9.getReg .x7 ≠ s9.getReg .x30 := by
      rw [hbit9, hx30_9]
      cases hb : b <;> cases hs : stopBit <;> simp_all
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ :=
      step_bne_taken_ex (regions := regions) (rcFetch hslice 33 (by decide) hpc9)
        hpc9 hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 33) (toIdx := 24) (by omega) (by omega))
    exact ⟨s10, r9.thenDo r10, by simp only [hstop, ↓reduceIte]; exact hpc10, hm10.trans hmem9,
      (hr10 .x5).trans hx5_9, (hr10 .x13).trans hx13_9, (hr10 .x28).trans hx28_9,
      (hr10 .x30).trans hx30_9, fun r hr => (hr10 r).trans (hpres9 r hr)⟩

/-- Full execution of shared unary loop [24..33] by induction on `rem = B - pos`. -/
private theorem readCoord_unary_loop {regions : MemoryRegions} {image : Image}
    {base failRel packedPtr B : Nat} {stopBit : Bool}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (hfail : failRel ≤ 500)
    (hbuf : BufOk regions image packedPtr (wordsPerVec B) false)
    (hB_lt : B < 2 ^ 58) :
    ∀ (rem pos : Nat) (qInit : BitVec 64) (s : State),
      pos + rem = B →
      s.pc = pcAt (base + 24) →
      s.getReg .x5 = qInit →
      s.getReg .x12 = BitVec.ofNat 64 packedPtr →
      s.getReg .x13 = BitVec.ofNat 64 pos →
      s.getReg .x14 = BitVec.ofNat 64 B →
      s.getReg .x30 = (if stopBit then 1#64 else 0#64) →
      match decodeUnaryStop stopBit ((memBits s packedPtr B).drop pos) with
      | none =>
        ∃ sf : State, GuardedRuns regions image s sf (10 * rem + 1) (10 * rem + 1) ∧
          sf.pc = pcAt (base + failRel) ∧ sf.mem = s.mem ∧
          (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r)
      | some (k, rest) =>
        pos + k + 1 ≤ B ∧
        rest = (memBits s packedPtr B).drop (pos + k + 1) ∧
        ∃ sf : State, GuardedRuns regions image s sf (10 * (k + 1)) (10 * (k + 1)) ∧
          sf.pc = pcAt (base + 34) ∧ sf.mem = s.mem ∧
          sf.getReg .x5 = qInit + BitVec.ofNat 64 (k + 1) ∧
          sf.getReg .x13 = BitVec.ofNat 64 (pos + k + 1) ∧
          sf.getReg .x28 = s.getReg .x28 ∧
          (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r) := by
  intro rem
  induction rem with
  | zero =>
    intro pos qInit s hsum hpc _ _ hx13 hx14 _
    have hdrop : (memBits s packedPtr B).drop pos = [] := by
      rw [List.drop_eq_nil_iff, memBits_length]; omega
    rw [hdrop]; dsimp only [decodeUnaryStop]
    have hge_cond : (s.getReg .x14).toNat ≤ (s.getReg .x13).toNat := by
      rw [hx14, hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_bgeu_taken_ex (regions := regions) (rcFetch hslice 24 (by decide) hpc)
        hpc hge_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 24) (toIdx := failRel) (by omega) (by omega))
    exact ⟨sf, rf, hpcf, hmf, fun r _ => hrf r⟩
  | succ rem' ih =>
    intro pos qInit s hsum hpc hx5 hx12 hx13 hx14 hx30
    have hpos_lt : pos < B := by omega
    have hdrop := list_drop_eq_cons (memBits s packedPtr B) pos (by rw [memBits_length]; exact hpos_lt)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hx13_1, hx28_1, hx30_1, hpres1⟩ :=
      readCoord_unary_one_step hslice hbuf hB_lt hpos_lt hpc hx5 hx12 hx13 hx14 hx30
    set b := (memBits s packedPtr B)[pos]'(by rw [memBits_length]; exact hpos_lt)
    rw [hdrop]; dsimp only [decodeUnaryStop]
    by_cases hstop : b = stopBit
    · simp only [hstop, ↓reduceIte] at hpc1 ⊢
      exact ⟨by omega, trivial, s1, r1, hpc1, hm1, hx5_1, hx13_1, hx28_1, hpres1⟩
    · simp only [hstop, ↓reduceIte] at hpc1 ⊢
      have hmb_eq : memBits s1 packedPtr B = memBits s packedPtr B :=
        memBits_congr fun i _ => by unfold rdW MachineState.getMem; rw [hm1]
      have hrec := ih (pos + 1) (qInit + 1#64) s1 (by omega) hpc1 hx5_1
        ((hpres1 .x12 (by decide)).trans hx12) hx13_1
        ((hpres1 .x14 (by decide)).trans hx14) hx30_1
      rw [hmb_eq] at hrec
      cases hdec : decodeUnaryStop stopBit ((memBits s packedPtr B).drop (pos + 1)) with
      | none =>
        rw [hdec] at hrec; dsimp only at hrec ⊢
        obtain ⟨sf, rf, hpcf, hmf, hpresf⟩ := hrec
        have hst : 10 + (10 * rem' + 1) = 10 * (rem' + 1) + 1 := by omega
        exact ⟨sf, hst ▸ r1.thenDo rf, hpcf, hmf.trans hm1,
          fun r hr => (hpresf r hr).trans (hpres1 r hr)⟩
      | some kr =>
        rcases kr with ⟨k, rest⟩
        rw [hdec] at hrec; dsimp only at hrec ⊢
        obtain ⟨hfit, hrest, sf, rf, hpcf, hmf, hx5f, hx13f, hx28f, hpresf⟩ := hrec
        have hst : 10 + 10 * (k + 1) = 10 * (k + 1 + 1) := by omega
        have hqadd : qInit + 1#64 + BitVec.ofNat 64 (k + 1) = qInit + BitVec.ofNat 64 (k + 1 + 1) := by
          rw [BitVec.add_assoc]; congr 1
          rw [bv64_add]; congr 1; omega
        refine ⟨by omega, by rw [hrest]; congr 1; omega, sf, hst ▸ r1.thenDo rf, hpcf, hmf.trans hm1,
          by rw [hx5f, hqadd], by rw [hx13f]; congr 1; omega, hx28f.trans hx28_1,
          fun r hr => (hpresf r hr).trans (hpres1 r hr)⟩

-- Helper for `readCoord_s3_tag`: mask 2-bit tag & dispatch [18..23] from `sm`
private theorem readCoord_s3_tag_tail {regions : MemoryRegions} {image : Image}
    {base failRel packedPtr B pos : Nat} {s sm : State}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (hfit : pos + 2 ≤ B)
    (hpc18 : sm.pc = pcAt (base + 18)) (hmm : sm.mem = s.mem)
    (hx5m : sm.getReg .x5 = if pos % 64 = 63 then
        (rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)) |||
          (rdW s (packedPtr + 8 * (pos / 64 + 1)) <<< 1)
      else rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64))
    (hx13m : sm.getReg .x13 = BitVec.ofNat 64 pos)
    (hx28m : sm.getReg .x28 = s.getReg .x28)
    (hpresm : ∀ r, ReadCoordPreserved r → sm.getReg r = s.getReg r) :
    ∃ (tag : Nat) (sf : State), tag < 4 ∧
      decodeFixedLE 2 ((memBits s packedPtr B).drop pos) =
        some (tag, (memBits s packedPtr B).drop (pos + 2)) ∧
      GuardedRunsLe regions image sm sf 6 6 ∧
      sf.pc = pcAt (base + if tag < 3 then 34 else 24) ∧
      sf.mem = s.mem ∧
      sf.getReg .x5 = BitVec.ofNat 64 (if tag < 3 then tag else 2) ∧
      sf.getReg .x13 = BitVec.ofNat 64 (pos + 2) ∧
      sf.getReg .x28 = s.getReg .x28 ∧
      (tag = 3 → sf.getReg .x30 = 0#64) ∧
      (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r) := by
  let comb := if pos % 64 = 63 then
      (rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)) |||
        (rdW s (packedPtr + 8 * (pos / 64 + 1)) <<< 1)
    else rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ :=
    step_andi_ex (regions := regions) (rcFetch hslice 18 (by decide) hpc18) hpc18 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx13_u2, hru2⟩ :=
    step_addi_nat_ex (regions := regions) (rcFetch hslice 19 (by decide) hpcu1)
      hpcu1 (by decide) ((hru1 .x13 (by decide)).trans hx13m) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx6_u3, hru3⟩ :=
    step_li12_ex (regions := regions) (rcFetch hslice 20 (by decide) hpcu2) hpcu2 (by decide)
  set tagBv := comb &&& signExtend12 (3 : BitVec 12)
  have htag_lt : tagBv.toNat < 4 := by
    dsimp only [tagBv]
    rw [show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide, BitVec.toNat_and,
      show (BitVec.ofNat 64 3).toNat = 3 from rfl, show (3 : Nat) = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hx5_u3 : u3.getReg .x5 = tagBv := by
    rw [hru3 .x5 (by decide), hru2 .x5 (by decide), hx5_u1, hx5m]
  have hx6_u3_val : u3.getReg .x6 = BitVec.ofNat 64 3 := by
    rw [hx6_u3, show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide]
  have hmem_u3 : u3.mem = s.mem := hmu3.trans (hmu2.trans (hmu1.trans hmm))
  have hpres_u3 : ∀ r, ReadCoordPreserved r → u3.getReg r = s.getReg r := fun r hr =>
    (hru3 r hr.2.1).trans ((hru2 r hr.2.2.2.2.1).trans ((hru1 r hr.1).trans (hpresm r hr)))
  have h13_u3 : u3.getReg .x13 = BitVec.ofNat 64 (pos + 2) := (hru3 .x13 (by decide)).trans hx13_u2
  have h28_u3 : u3.getReg .x28 = s.getReg .x28 :=
    (hru3 .x28 (by decide)).trans ((hru2 .x28 (by decide)).trans ((hru1 .x28 (by decide)).trans hx28m))
  have r_u3 : GuardedRuns regions image sm u3 3 3 := (ru1.thenDo ru2).thenDo ru3
  have hdec2 := decodeFixedLE2_memBits_eq s packedPtr B pos hfit
  by_cases ht3 : tagBv.toNat < 3
  · have hlt_cond : (u3.getReg .x5).toNat < (u3.getReg .x6).toNat := by
      rw [hx5_u3, hx6_u3_val, bv64_toNat_eq (by decide)]; exact ht3
    obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ :=
      step_bltu_taken_ex (regions := regions) (rcFetch hslice 21 (by decide) hpcu3)
        hpcu3 hlt_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 21) (toIdx := 34) (by omega) (by omega))
    refine ⟨tagBv.toNat, u4, htag_lt, hdec2,
      (GuardedRunsLe.of_exact (r_u3.thenDo ru4)).mono (by omega) (by omega),
      by simp only [ht3, ↓reduceIte]; exact hpcu4, hmu4.trans hmem_u3,
      by simp only [ht3, ↓reduceIte]; rw [hru4 .x5, hx5_u3, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      (hru4 .x13).trans h13_u3, (hru4 .x28).trans h28_u3, fun h => absurd h (by omega),
      fun r hr => (hru4 r).trans (hpres_u3 r hr)⟩
  · have hge_cond : (u3.getReg .x6).toNat ≤ (u3.getReg .x5).toNat := by
      rw [hx6_u3_val, hx5_u3, bv64_toNat_eq (by decide)]; omega
    obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ :=
      step_bltu_nt_ex (regions := regions) (rcFetch hslice 21 (by decide) hpcu3) hpcu3 hge_cond
    obtain ⟨u5, ru5, hpcu5, hmu5, hx30_u5, hru5⟩ :=
      step_li12_ex (regions := regions) (rcFetch hslice 22 (by decide) hpcu4) hpcu4 (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx5_u6, hru6⟩ :=
      step_li12_ex (regions := regions) (rcFetch hslice 23 (by decide) hpcu5) hpcu5 (by decide)
    refine ⟨tagBv.toNat, u6, htag_lt, hdec2,
      GuardedRunsLe.of_exact (r_u3.thenDo ((ru4.thenDo ru5).thenDo ru6)),
      by simp only [ht3, ↓reduceIte]; exact hpcu6,
      hmu6.trans (hmu5.trans (hmu4.trans hmem_u3)),
      by simp only [ht3, ↓reduceIte]; rw [hx5_u6, show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 by decide],
      (hru6 .x13 (by decide)).trans ((hru5 .x13 (by decide)).trans ((hru4 .x13).trans h13_u3)),
      (hru6 .x28 (by decide)).trans ((hru5 .x28 (by decide)).trans ((hru4 .x28).trans h28_u3)),
      fun _ => by rw [hru6 .x30 (by decide), hx30_u5, sext12_zero],
      fun r hr => (hru6 r hr.1).trans ((hru5 r hr.2.2.2.2.2.2.2.1).trans ((hru4 r).trans (hpres_u3 r hr)))⟩

-- Sub-lemma: Shifted-3 prefix reader [4..23] + unary tail -> lands at base + 34 or base + failRel
private theorem readCoord_s3_tag {regions : MemoryRegions} {image : Image}
    {base failRel packedPtr B pos : Nat} {s : State}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (hfail : failRel ≤ 500)
    (hbuf : BufOk regions image packedPtr (wordsPerVec B) false)
    (hB_lt : B < 2 ^ 58) (hpos_le : pos ≤ B)
    (hpc : s.pc = pcAt (base + 4))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 packedPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 pos)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B) :
    (pos + 2 > B ∧
      ∃ sf : State, GuardedRuns regions image s sf 3 3 ∧
        sf.pc = pcAt (base + failRel) ∧ sf.mem = s.mem ∧
        (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r)) ∨
    (pos + 2 ≤ B ∧
      ∃ (tag : Nat) (sf : State), tag < 4 ∧
        decodeFixedLE 2 ((memBits s packedPtr B).drop pos) =
          some (tag, (memBits s packedPtr B).drop (pos + 2)) ∧
        GuardedRunsLe regions image s sf 20 20 ∧
        sf.pc = pcAt (base + if tag < 3 then 34 else 24) ∧
        sf.mem = s.mem ∧
        sf.getReg .x5 = BitVec.ofNat 64 (if tag < 3 then tag else 2) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (pos + 2) ∧
        sf.getReg .x28 = s.getReg .x28 ∧
        (tag = 3 → sf.getReg .x30 = 0#64) ∧
        (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r)) := by
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_sub_ex (regions := regions) (rcFetch hslice 4 (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ :=
    step_li12_ex (regions := regions) (rcFetch hslice 5 (by decide) hpc1) hpc1 (by decide)
  have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (B - pos) := by
    rw [hr2 .x6 (by decide), hx6_1, hx14, hx13, bv64_sub_nat' hpos_le (by omega)]
  have hx7_val : s2.getReg .x7 = BitVec.ofNat 64 2 := by
    rw [hx7_2, show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 by decide]
  by_cases hfit : pos + 2 ≤ B
  · right
    have hge_cond : (s2.getReg .x7).toNat ≤ (s2.getReg .x6).toNat := by
      rw [hx7_val, hx6_2, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_bltu_nt_ex (regions := regions) (rcFetch hslice 6 (by decide) hpc2) hpc2 hge_cond
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
      step_srli_ex (regions := regions) (rcFetch hslice 7 (by decide) hpc3) hpc3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
      step_slli_ex (regions := regions) (rcFetch hslice 8 (by decide) hpc4) hpc4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
      step_add_ex (regions := regions) (rcFetch hslice 9 (by decide) hpc5) hpc5 (by decide)
    have h13_3 : s3.getReg .x13 = BitVec.ofNat 64 pos :=
      (hr3 .x13).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))
    have h12_5 : s5.getReg .x12 = BitVec.ofNat 64 packedPtr :=
      (hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans ((hr3 .x12).trans
        ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))))
    have haddr6 : s6.getReg .x6 = BitVec.ofNat 64 (packedPtr + 8 * (pos / 64)) := by
      rw [hx6_6, h12_5, hx6_5, hx6_4, h13_3, bv64_widx_byte_addr' (by omega)]
    have hwidx_lt : pos / 64 < wordsPerVec B := by unfold wordsPerVec; omega
    have hld_addr : s6.getReg .x6 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (packedPtr + 8 * (pos / 64)) := by
      rw [haddr6, sext12_zero, BitVec.add_zero]
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
      step_ld_buf_ex (regions := regions) (rcFetch hslice 10 (by decide) hpc6)
        hpc6 hbuf hwidx_lt hld_addr (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ :=
      step_srl_ex (regions := regions) (rcFetch hslice 11 (by decide) hpc7) hpc7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ :=
      step_andi_ex (regions := regions) (rcFetch hslice 12 (by decide) hpc8) hpc8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx31_10, hr10⟩ :=
      step_li12_ex (regions := regions) (rcFetch hslice 13 (by decide) hpc9) hpc9 (by decide)
    have hmem10 : s10.mem = s.mem :=
      hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans
        (hm2.trans hm1))))))))
    have h13_7 : s7.getReg .x13 = BitVec.ofNat 64 pos :=
      (hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans
        ((hr4 .x13 (by decide)).trans h13_3)))
    have hx5_10 : s10.getReg .x5 = rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64) := by
      rw [hr10 .x5 (by decide), hr9 .x5 (by decide), hx5_8, hx7_7, h13_7, bv64_toNat_eq (by omega)]
      congr 1; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]
    have hx30_10 : s10.getReg .x30 = BitVec.ofNat 64 (pos % 64) := by
      rw [hr10 .x30 (by decide), hx30_9, hr8 .x13 (by decide), h13_7, bv64_andi63' (by omega)]
    have hx31_10_val : s10.getReg .x31 = BitVec.ofNat 64 63 := by
      rw [hx31_10, show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide]
    have hreg10_keep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x30 → r ≠ .x31 →
        s10.getReg r = s.getReg r := fun r h5 h6 h7 h30 h31 =>
      (hr10 r h31).trans ((hr9 r h30).trans ((hr8 r h5).trans ((hr7 r h7).trans ((hr6 r h6).trans
        ((hr5 r h6).trans ((hr4 r h6).trans ((hr3 r).trans ((hr2 r h7).trans (hr1 r h6)))))))))
    have r10_pre : GuardedRuns regions image s s10 10 10 :=
      (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)
    let comb := if pos % 64 = 63 then
        (rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)) |||
          (rdW s (packedPtr + 8 * (pos / 64 + 1)) <<< 1)
      else rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)
    have hjoin : ∃ sm : State, GuardedRunsLe regions image s10 sm 4 4 ∧
        sm.pc = pcAt (base + 18) ∧ sm.mem = s.mem ∧ sm.getReg .x5 = comb ∧
        sm.getReg .x13 = BitVec.ofNat 64 pos ∧ sm.getReg .x28 = s.getReg .x28 ∧
        (∀ r, ReadCoordPreserved r → sm.getReg r = s.getReg r) := by
      by_cases h63 : pos % 64 = 63
      · have heq : s10.getReg .x30 = s10.getReg .x31 := by rw [hx30_10, hx31_10_val, h63]
        obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
          step_bne_nt_ex (regions := regions) (rcFetch hslice 14 (by decide) hpc10) hpc10 heq
        have hw1_lt : pos / 64 + 1 < wordsPerVec B := by unfold wordsPerVec; omega
        have hld1_addr : t1.getReg .x6 + signExtend12 (8 : BitVec 12) =
            BitVec.ofNat 64 (packedPtr + 8 * (pos / 64 + 1)) := by
          rw [hrt1 .x6, hr10 .x6 (by decide), hr9 .x6 (by decide), hr8 .x6 (by decide),
              hr7 .x6 (by decide), haddr6, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
          congr 1
        obtain ⟨t2, rt2, hpct2, hmt2, hx7_t2, hrt2⟩ :=
          step_ld_buf_ex (regions := regions) (rcFetch hslice 15 (by decide) hpct1)
            hpct1 hbuf hw1_lt hld1_addr (by decide)
        obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ :=
          step_slli_ex (regions := regions) (rcFetch hslice 16 (by decide) hpct2) hpct2 (by decide)
        obtain ⟨t4, rt4, hpct4, hmt4, hx5_t4, hrt4⟩ :=
          step_or_ex (regions := regions) (rcFetch hslice 17 (by decide) hpct3) hpct3 (by decide)
        have hmt : t4.mem = s.mem := hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmem10)))
        have hx5_comb : t4.getReg .x5 = comb := by
          dsimp only [comb]; simp only [h63, ↓reduceIte]
          rw [hx5_t4, hrt3 .x5 (by decide), hrt2 .x5 (by decide), hrt1 .x5, hx5_10,
              hx7_t3, hx7_t2, show (1#6).toNat = 1 from rfl]
          congr 2; unfold rdW MachineState.getMem; rw [hmt1, hmem10]
        exact ⟨t4, GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4), hpct4, hmt,
          hx5_comb,
          (hrt4 .x13 (by decide)).trans ((hrt3 .x13 (by decide)).trans ((hrt2 .x13 (by decide)).trans
            ((hrt1 .x13).trans ((hreg10_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)))),
          (hrt4 .x28 (by decide)).trans ((hrt3 .x28 (by decide)).trans ((hrt2 .x28 (by decide)).trans
            ((hrt1 .x28).trans (hreg10_keep .x28 (by decide) (by decide) (by decide) (by decide) (by decide))))),
          fun r hr => (hrt4 r hr.1).trans ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans
            (hreg10_keep r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2))))⟩
      · have hne : s10.getReg .x30 ≠ s10.getReg .x31 := by
          rw [hx30_10, hx31_10_val]; intro h
          have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)] at this
          exact h63 this
        obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
          step_bne_taken_ex (regions := regions) (rcFetch hslice 14 (by decide) hpc10)
            hpc10 hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 14) (toIdx := 18) (by omega) (by omega))
        exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1, hmt1.trans hmem10,
          by dsimp only [comb]; simp only [h63, ↓reduceIte]; exact (hrt1 .x5).trans hx5_10,
          (hrt1 .x13).trans ((hreg10_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13),
          (hrt1 .x28).trans (hreg10_keep .x28 (by decide) (by decide) (by decide) (by decide) (by decide)),
          fun r hr => (hrt1 r).trans (hreg10_keep r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2)⟩
    obtain ⟨sm, rm, hpc18, hmm, hx5m, hx13m, hx28m, hpresm⟩ := hjoin
    obtain ⟨tag, sf, htag4, hdec2, rtail, hpcf, hmf, hx5f, hx13f, hx28f, hx30f, hpresf⟩ :=
      readCoord_s3_tag_tail hslice hfit hpc18 hmm hx5m hx13m hx28m hpresm
    exact ⟨hfit, tag, sf, htag4, hdec2, ((GuardedRunsLe.of_exact r10_pre).thenDo rm).thenDo rtail,
      hpcf, hmf, hx5f, hx13f, hx28f, hx30f, hpresf⟩
  · left
    have hlt_cond : (s2.getReg .x6).toNat < (s2.getReg .x7).toNat := by
      rw [hx6_2, hx7_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_bltu_taken_ex (regions := regions) (rcFetch hslice 6 (by decide) hpc2)
        hpc2 hlt_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 6) (toIdx := failRel) (by omega) (by omega))
    exact ⟨by omega, s3, (r1.thenDo r2).thenDo r3, hpc3, hm3.trans (hm2.trans hm1),
      fun r hr => (hr3 r).trans ((hr2 r hr.2.2.1).trans (hr1 r hr.2.1))⟩

-- Helper for `readCoord_rem`: combine `rem` & `Q` in [51..57] (7 cycles)
private theorem readCoord_rem_combine {regions : MemoryRegions} {image : Image}
    {base failRel packedPtr B pos m' Q : Nat} {s sm : State}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (hm : m' + 1 < 64) (hfit : pos + (m' + 1) ≤ B)
    (hpc51 : sm.pc = pcAt (base + 51)) (hmm : sm.mem = s.mem)
    (hx10m : sm.getReg .x10 = if pos % 64 + (m' + 1) > 64 then
        (rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)) |||
          (rdW s (packedPtr + 8 * (pos / 64 + 1)) <<< (64 - pos % 64))
      else rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64))
    (hx5m : sm.getReg .x5 = BitVec.ofNat 64 Q)
    (hx13m : sm.getReg .x13 = BitVec.ofNat 64 pos)
    (hx28m : sm.getReg .x28 = BitVec.ofNat 64 (m' + 1))
    (hpresm : ∀ r, ReadCoordPreserved r → sm.getReg r = s.getReg r) :
    ∃ (rem : Nat) (sf : State), rem < 2 ^ (m' + 1) ∧
      decodeFixedLE (m' + 1) ((memBits s packedPtr B).drop pos) =
        some (rem, (memBits s packedPtr B).drop (pos + (m' + 1))) ∧
      GuardedRuns regions image sm sf 7 7 ∧
      sf.pc = pcAt (base + 58) ∧ sf.mem = s.mem ∧
      sf.getReg .x10 = BitVec.ofNat 64 (Q * 2 ^ (m' + 1) + rem) ∧
      sf.getReg .x13 = BitVec.ofNat 64 (pos + (m' + 1)) ∧
      (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r) := by
  let comb := if pos % 64 + (m' + 1) > 64 then
      (rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)) |||
        (rdW s (packedPtr + 8 * (pos / 64 + 1)) <<< (64 - pos % 64))
    else rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)
  obtain ⟨u1, ru1, hpcu1, hmu1, hx30_u1, hru1⟩ :=
    step_li12_ex (regions := regions) (rcFetch hslice 51 (by decide) hpc51) hpc51 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx30_u2, hru2⟩ :=
    step_sll_ex (regions := regions) (rcFetch hslice 52 (by decide) hpcu1) hpcu1 (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx30_u3, hru3⟩ :=
    step_addi_ex (regions := regions) (rcFetch hslice 53 (by decide) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx10_u4, hru4⟩ :=
    step_and_ex (regions := regions) (rcFetch hslice 54 (by decide) hpcu3) hpcu3 (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx13_u5, hru5⟩ :=
    step_add_ex (regions := regions) (rcFetch hslice 55 (by decide) hpcu4) hpcu4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx5_u6, hru6⟩ :=
    step_sll_ex (regions := regions) (rcFetch hslice 56 (by decide) hpcu5) hpcu5 (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx10_u7, hru7⟩ :=
    step_or_ex (regions := regions) (rcFetch hslice 57 (by decide) hpcu6) hpcu6 (by decide)
  set remBv := comb &&& ((1#64 <<< (m' + 1)) + signExtend12 (BitVec.ofInt 12 (-1)))
  have hrem_lt : remBv.toNat < 2 ^ (m' + 1) := by
    dsimp only [remBv]
    have h1m : 1#64 <<< (m' + 1) = BitVec.ofNat 64 (2 ^ (m' + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
          bv64_toNat_eq (Nat.pow_lt_pow_right (by decide) hm),
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hm)]
    rw [h1m, bv64_sub_one (Nat.two_pow_pos _) (Nat.pow_lt_pow_right (by decide) hm),
        BitVec.toNat_and, bv64_toNat_eq (by
          have := Nat.pow_lt_pow_right (a := 2) (by decide) hm; omega),
        Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx10_u4_eq : u4.getReg .x10 = remBv := by
    rw [hx10_u4, hru3 .x10 (by decide), hru2 .x10 (by decide), hru1 .x10 (by decide), hx10m,
        hx30_u3, hx30_u2, hx30_u1, sext12_one, hru1 .x28 (by decide), hx28m,
        bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hm]
  have hx5_u6_eq : u6.getReg .x5 = BitVec.ofNat 64 Q <<< (m' + 1) := by
    rw [hx5_u6, hru5 .x5 (by decide), hru4 .x5 (by decide), hru3 .x5 (by decide),
        hru2 .x5 (by decide), hru1 .x5 (by decide), hx5m,
        hru5 .x28 (by decide), hru4 .x28 (by decide), hru3 .x28 (by decide),
        hru2 .x28 (by decide), hru1 .x28 (by decide), hx28m,
        bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hm]
  have hx10_comb_eq : u7.getReg .x10 = BitVec.ofNat 64 (Q * 2 ^ (m' + 1) + remBv.toNat) := by
    rw [hx10_u7, hx5_u6_eq, hru6 .x10 (by decide), hru5 .x10 (by decide), hx10_u4_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        decide_eq_true hi, Bool.true_and]
    by_cases him : i < m' + 1
    · simp only [him, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
      have htest : (Q * 2 ^ (m' + 1) + remBv.toNat).testBit i = remBv.toNat.testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (m' + 1) = 2 ^ i * 2 ^ (m' + 1 - i) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hdvd : 2 ∣ Q * 2 ^ (m' + 1 - i) := by
          have hge1 : 1 ≤ m' + 1 - i := by omega
          exact dvd_mul_of_dvd_right (by simpa only [pow_one] using Nat.pow_dvd_pow 2 hge1) Q
        obtain ⟨K, hK⟩ := hdvd
        have hdiv : (Q * 2 ^ (m' + 1) + remBv.toNat) / 2 ^ i = 2 * K + remBv.toNat / 2 ^ i := by
          rw [hpow, show Q * (2 ^ i * 2 ^ (m' + 1 - i)) = 2 ^ i * (Q * 2 ^ (m' + 1 - i)) by ring,
              hK, Nat.mul_add_div (Nat.two_pow_pos i)]
        rw [hdiv, Nat.mul_add_mod]
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, htest]; rfl
    · have hge : m' + 1 ≤ i := Nat.le_of_not_lt him
      have hrem_bit : remBv.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem hi, Option.getD_some,
            BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (m' + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le hrem_lt hpow)]; rfl
      simp only [hi, decide_true, Bool.true_and, him, decide_false, Bool.not_false,
        hrem_bit, Bool.or_false, BitVec.getLsbD_ofNat, show i - (m' + 1) < 64 by omega]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ (m' + 1) * 2 ^ (i - (m' + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (Q * 2 ^ (m' + 1) + remBv.toNat) / 2 ^ i = Q / 2 ^ (i - (m' + 1)) := by
        rw [hpow, ← Nat.div_div_eq_div_mul,
            Nat.mul_comm Q (2 ^ (m' + 1)), Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      rw [hdiv]
  have r_u7 : GuardedRuns regions image sm u7 7 7 :=
    ((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7)
  have hdec_m := decodeFixedLE_memBits_eq s packedPtr B pos (m' + 1) (by omega) hm hfit
  exact ⟨remBv.toNat, u7, hrem_lt, hdec_m, r_u7, hpcu7,
    hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans (hmu1.trans hmm)))))),
    hx10_comb_eq,
    by rw [hru7 .x13 (by decide), hru6 .x13 (by decide), hx13_u5,
           hru4 .x13 (by decide), hru3 .x13 (by decide), hru2 .x13 (by decide), hru1 .x13 (by decide),
           hx13m, hru4 .x28 (by decide), hru3 .x28 (by decide), hru2 .x28 (by decide),
           hru1 .x28 (by decide), hx28m, bv64_add],
    fun r hr => (hru7 r hr.2.2.2.1).trans ((hru6 r hr.1).trans ((hru5 r hr.2.2.2.2.1).trans
      ((hru4 r hr.2.2.2.1).trans ((hru3 r hr.2.2.2.2.2.2.2.1).trans ((hru2 r hr.2.2.2.2.2.2.2.1).trans
        ((hru1 r hr.2.2.2.2.2.2.2.1).trans (hpresm r hr)))))))⟩

-- Sub-lemma: Remainder reader [34..57] (`0 ≤ m < 64`) & combine `u = (Q << m) | rem`
private theorem readCoord_rem {regions : MemoryRegions} {image : Image}
    {base failRel packedPtr B pos m Q : Nat} {s : State}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (hfail : failRel ≤ 500)
    (hbuf : BufOk regions image packedPtr (wordsPerVec B) false)
    (hB_lt : B < 2 ^ 58) (hm : m < 64) (hpos_le : pos ≤ B)
    (_hQ_lt : Q < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 34))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 Q)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 packedPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 pos)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 m) :
    (pos + m > B ∧
      ∃ sf : State, GuardedRuns regions image s sf 3 3 ∧
        sf.pc = pcAt (base + failRel) ∧ sf.mem = s.mem ∧
        (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r)) ∨
    (pos + m ≤ B ∧
      ∃ (rem : Nat) (sf : State), rem < 2 ^ m ∧
        decodeFixedLE m ((memBits s packedPtr B).drop pos) =
          some (rem, (memBits s packedPtr B).drop (pos + m)) ∧
        GuardedRunsLe regions image s sf 22 22 ∧
        sf.pc = pcAt (base + 58) ∧ sf.mem = s.mem ∧
        sf.getReg .x10 = BitVec.ofNat 64 (Q * 2 ^ m + rem) ∧
        sf.getReg .x13 = BitVec.ofNat 64 (pos + m) ∧
        (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r)) := by
  cases m with
  | zero =>
    right
    have heq : s.getReg .x28 = s.getReg .x0 := by rw [hx28, getReg_x0]
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_bne_nt_ex (regions := regions) (rcFetch hslice 34 (by decide) hpc) hpc heq
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
      step_mv_ex (regions := regions) (rcFetch hslice 35 (by decide) hpc1) hpc1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_j_ex (regions := regions) (rcFetch hslice 36 (by decide) hpc2)
        hpc2 (pcAt_add_signExtend21_rel (base := base) (fromIdx := 36) (toIdx := 58) (by omega) (by omega))
    exact ⟨by omega, 0, s3, by decide, rfl,
      (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega),
      hpc3, hm3.trans (hm2.trans hm1),
      by rw [hr3 .x10, hx10_2, hr1 .x5, hx5, Nat.pow_zero, Nat.mul_one, Nat.add_zero],
      by rw [hr3 .x13, hr2 .x13 (by decide), hr1 .x13, hx13, Nat.add_zero],
      fun r hr => (hr3 r).trans ((hr2 r hr.2.2.2.1).trans (hr1 r))⟩
  | succ m' =>
    have hne : s.getReg .x28 ≠ s.getReg .x0 := by
      rw [hx28, getReg_x0]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_bne_taken_ex (regions := regions) (rcFetch hslice 34 (by decide) hpc)
        hpc hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 34) (toIdx := 37) (by omega) (by omega))
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
      step_sub_ex (regions := regions) (rcFetch hslice 37 (by decide) hpc1) hpc1 (by decide)
    have hx6_val : s2.getReg .x6 = BitVec.ofNat 64 (B - pos) := by
      rw [hx6_2, hr1 .x14, hr1 .x13, hx14, hx13, bv64_sub_nat' hpos_le (by omega)]
    have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 (m' + 1) :=
      (hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)
    by_cases hfit : pos + (m' + 1) ≤ B
    · right
      have hge_cond : (s2.getReg .x28).toNat ≤ (s2.getReg .x6).toNat := by
        rw [hx28_2, hx6_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
        step_bltu_nt_ex (regions := regions) (rcFetch hslice 38 (by decide) hpc2) hpc2 hge_cond
      obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
        step_srli_ex (regions := regions) (rcFetch hslice 39 (by decide) hpc3) hpc3 (by decide)
      obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
        step_slli_ex (regions := regions) (rcFetch hslice 40 (by decide) hpc4) hpc4 (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
        step_add_ex (regions := regions) (rcFetch hslice 41 (by decide) hpc5) hpc5 (by decide)
      have h13_3 : s3.getReg .x13 = BitVec.ofNat 64 pos :=
        (hr3 .x13).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13).trans hx13))
      have h12_5 : s5.getReg .x12 = BitVec.ofNat 64 packedPtr :=
        (hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans ((hr3 .x12).trans
          ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12))))
      have haddr6 : s6.getReg .x6 = BitVec.ofNat 64 (packedPtr + 8 * (pos / 64)) := by
        rw [hx6_6, h12_5, hx6_5, hx6_4, h13_3, bv64_widx_byte_addr' (by omega)]
      have hwidx_lt : pos / 64 < wordsPerVec B := by unfold wordsPerVec; omega
      have hld_addr : s6.getReg .x6 + signExtend12 (0 : BitVec 12) =
          BitVec.ofNat 64 (packedPtr + 8 * (pos / 64)) := by
        rw [haddr6, sext12_zero, BitVec.add_zero]
      obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
        step_ld_buf_ex (regions := regions) (rcFetch hslice 42 (by decide) hpc6)
          hpc6 hbuf hwidx_lt hld_addr (by decide)
      obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ :=
        step_srl_ex (regions := regions) (rcFetch hslice 43 (by decide) hpc7) hpc7 (by decide)
      obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ :=
        step_andi_ex (regions := regions) (rcFetch hslice 44 (by decide) hpc8) hpc8 (by decide)
      obtain ⟨s10, r10, hpc10, hm10, hx31_10, hr10⟩ :=
        step_li12_ex (regions := regions) (rcFetch hslice 45 (by decide) hpc9) hpc9 (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hx31_11, hr11⟩ :=
        step_sub_ex (regions := regions) (rcFetch hslice 46 (by decide) hpc10) hpc10 (by decide)
      have hmem11 : s11.mem = s.mem :=
        hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans
          (hm3.trans (hm2.trans hm1)))))))))
      have h13_7 : s7.getReg .x13 = BitVec.ofNat 64 pos :=
        (hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans
          ((hr4 .x13 (by decide)).trans h13_3)))
      have hx10_11 : s11.getReg .x10 = rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64) := by
        rw [hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide), hx10_8, hx7_7,
            h13_7, bv64_toNat_eq (by omega)]
        congr 1; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]
      have hx31_11_val : s11.getReg .x31 = BitVec.ofNat 64 (64 - pos % 64) := by
        rw [hx31_11, hx31_10, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide,
            hr10 .x30 (by decide), hx30_9,
            hr8 .x13 (by decide), h13_7, bv64_andi63' (by omega), bv64_sub_nat' (by omega) (by decide)]
      have hreg11_keep : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x30 → r ≠ .x31 →
          s11.getReg r = s.getReg r := fun r h6 h7 h10 h30 h31 =>
        (hr11 r h31).trans ((hr10 r h31).trans ((hr9 r h30).trans ((hr8 r h10).trans
          ((hr7 r h7).trans ((hr6 r h6).trans ((hr5 r h6).trans ((hr4 r h6).trans
            ((hr3 r).trans ((hr2 r h6).trans (hr1 r))))))))))
      have hx28_11 : s11.getReg .x28 = BitVec.ofNat 64 (m' + 1) :=
        (hreg11_keep .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28
      have r11_pre : GuardedRuns regions image s s11 11 11 :=
        ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
      let comb := if pos % 64 + (m' + 1) > 64 then
          (rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)) |||
            (rdW s (packedPtr + 8 * (pos / 64 + 1)) <<< (64 - pos % 64))
        else rdW s (packedPtr + 8 * (pos / 64)) >>> (pos % 64)
      have hjoin : ∃ sm : State, GuardedRunsLe regions image s11 sm 4 4 ∧
          sm.pc = pcAt (base + 51) ∧ sm.mem = s.mem ∧ sm.getReg .x10 = comb ∧
          sm.getReg .x5 = BitVec.ofNat 64 Q ∧ sm.getReg .x13 = BitVec.ofNat 64 pos ∧
          sm.getReg .x28 = BitVec.ofNat 64 (m' + 1) ∧
          (∀ r, ReadCoordPreserved r → sm.getReg r = s.getReg r) := by
        by_cases hsp : pos % 64 + (m' + 1) > 64
        · have hlt_cond : (s11.getReg .x31).toNat < (s11.getReg .x28).toNat := by
            rw [hx31_11_val, hx28_11, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
          obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
            step_bgeu_nt_ex (regions := regions) (rcFetch hslice 47 (by decide) hpc11) hpc11 hlt_cond
          have hw1_lt : pos / 64 + 1 < wordsPerVec B := by unfold wordsPerVec; omega
          have hld1_addr : t1.getReg .x6 + signExtend12 (8 : BitVec 12) =
              BitVec.ofNat 64 (packedPtr + 8 * (pos / 64 + 1)) := by
            rw [hrt1 .x6, hr11 .x6 (by decide), hr10 .x6 (by decide), hr9 .x6 (by decide),
                hr8 .x6 (by decide), hr7 .x6 (by decide), haddr6,
                show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
            congr 1
          obtain ⟨t2, rt2, hpct2, hmt2, hx7_t2, hrt2⟩ :=
            step_ld_buf_ex (regions := regions) (rcFetch hslice 48 (by decide) hpct1)
              hpct1 hbuf hw1_lt hld1_addr (by decide)
          obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ :=
            step_sll_ex (regions := regions) (rcFetch hslice 49 (by decide) hpct2) hpct2 (by decide)
          obtain ⟨t4, rt4, hpct4, hmt4, hx10_t4, hrt4⟩ :=
            step_or_ex (regions := regions) (rcFetch hslice 50 (by decide) hpct3) hpct3 (by decide)
          have hmt : t4.mem = s.mem := hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmem11)))
          have hx10_comb : t4.getReg .x10 = comb := by
            dsimp only [comb]; simp only [hsp, ↓reduceIte]
            have hsh : (t2.getReg .x31).toNat % 64 = 64 - pos % 64 := by
              rw [hrt2 .x31 (by decide), hrt1 .x31, hx31_11_val, bv64_toNat_eq (by omega),
                  Nat.mod_eq_of_lt (by omega)]
            rw [hx10_t4, hrt3 .x10 (by decide), hrt2 .x10 (by decide), hrt1 .x10, hx10_11,
                hx7_t3, hx7_t2, hsh]
            congr 2; unfold rdW MachineState.getMem; rw [hmt1, hmem11]
          have hkeep4 : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x30 → r ≠ .x31 →
              t4.getReg r = s.getReg r := fun r h6 h7 h10 h30 h31 =>
            (hrt4 r h10).trans ((hrt3 r h7).trans ((hrt2 r h7).trans ((hrt1 r).trans
              (hreg11_keep r h6 h7 h10 h30 h31))))
          exact ⟨t4, GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4), hpct4, hmt,
            hx10_comb,
            (hkeep4 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5,
            (hkeep4 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13,
            (hkeep4 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28,
            fun r hr => hkeep4 r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2⟩
        · have hge_cond : (s11.getReg .x28).toNat ≤ (s11.getReg .x31).toNat := by
            rw [hx28_11, hx31_11_val, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
          obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
            step_bgeu_taken_ex (regions := regions) (rcFetch hslice 47 (by decide) hpc11)
              hpc11 hge_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 47) (toIdx := 51) (by omega) (by omega))
          exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1, hmt1.trans hmem11,
            by dsimp only [comb]; simp only [hsp, ↓reduceIte]; exact (hrt1 .x10).trans hx10_11,
            (hrt1 .x5).trans ((hreg11_keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5),
            (hrt1 .x13).trans ((hreg11_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13),
            (hrt1 .x28).trans hx28_11,
            fun r hr => (hrt1 r).trans (hreg11_keep r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2)⟩
      obtain ⟨sm, rm, hpc51, hmm, hx10m, hx5m, hx13m, hx28m, hpresm⟩ := hjoin
      obtain ⟨rem, sf, hrem_lt, hdec_m, r_u7, hpcf, hmf, hx10f, hx13f, hpresf⟩ :=
        readCoord_rem_combine hslice hm hfit hpc51 hmm hx10m hx5m hx13m hx28m hpresm
      exact ⟨hfit, rem, sf, hrem_lt, hdec_m,
        ((GuardedRunsLe.of_exact r11_pre).thenDo rm).thenDo (GuardedRunsLe.of_exact r_u7),
        hpcf, hmf, hx10f, hx13f, hpresf⟩
    · left
      have hlt_cond : (s2.getReg .x6).toNat < (s2.getReg .x28).toNat := by
        rw [hx6_val, hx28_2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
        step_bltu_taken_ex (regions := regions) (rcFetch hslice 38 (by decide) hpc2)
          hpc2 hlt_cond (pcAt_add_signExtend13_rel (base := base) (fromIdx := 38) (toIdx := failRel) (by omega) (by omega))
      exact ⟨by omega, s3, (r1.thenDo r2).thenDo r3, hpc3, hm3.trans (hm2.trans hm1),
        fun r hr => (hr3 r).trans ((hr2 r hr.2.1).trans (hr1 r))⟩

-- Helper for `readCoord2M_spec`: Mode 1 (`Shifted-3`) path
private theorem readCoord2M_shifted3 {regions : MemoryRegions} {image : Image}
    {base failRel packedPtr B pos : Nat} {cp : RiceCoordParam} {s : State}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (hfail : failRel ≤ 500)
    (hbuf : BufOk regions image packedPtr (wordsPerVec B) false)
    (hB_lt : B < 2 ^ 58) (hsh : cp.shift < 64) (hpos_le : pos ≤ B)
    (hmode : cp.mode = .shifted3)
    (hpc : s.pc = pcAt base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 packedPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 pos)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 cp.shift)
    (hx29 : s.getReg .x29 = 1#64) :
    match decodeCoord2M cp ((memBits s packedPtr B).drop pos) with
    | none =>
      ∃ sf : State,
        GuardedRunsLe regions image s sf (43 + 10 * (B - pos)) (43 + 10 * (B - pos)) ∧
        sf.pc = pcAt (base + failRel) ∧ sf.mem = s.mem ∧
        (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r)
    | some (u, rest) =>
      ∃ pos' : Nat, pos + cp.shift + 1 ≤ pos' ∧ pos' ≤ B ∧
        rest = (memBits s packedPtr B).drop pos' ∧
        ∃ sf : State,
          GuardedRunsLe regions image s sf
            (43 + 10 * (pos' - pos - cp.shift - 1)) (43 + 10 * (pos' - pos - cp.shift - 1)) ∧
          sf.pc = pcAt (base + 58) ∧ sf.mem = s.mem ∧
          sf.getReg .x10 = BitVec.ofNat 64 u ∧
          sf.getReg .x13 = BitVec.ofNat 64 pos' ∧
          (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  unfold decodeCoord2M; rw [hmode]; dsimp only
  have hne : s.getReg .x29 ≠ s.getReg .x0 := by rw [hx29, getReg_x0]; decide
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bne_taken_ex (regions := regions) (rcFetch hslice 0 (by decide) hpc0)
      hpc0 hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 0) (toIdx := 4) (by omega) (by omega))
  have hmb1 : memBits s1 packedPtr B = memBits s packedPtr B :=
    memBits_congr fun i _ => by unfold rdW MachineState.getMem; rw [hm1]
  rcases readCoord_s3_tag hslice hfail hbuf hB_lt hpos_le hpc1
      ((hr1 .x12).trans hx12) ((hr1 .x13).trans hx13) ((hr1 .x14).trans hx14) with
    ⟨hov, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit2, tag, s2, htag4, hdec2, r2, hpc2, hm2, hx5_2, hx13_2, hx28_2, hx30_2, hpres2⟩
  · have hnone : decodeShifted3 ((memBits s packedPtr B).drop pos) = none := by
      cases hdrop : (memBits s packedPtr B).drop pos with
      | nil => rfl
      | cons b0 t0 =>
        cases t0 with
        | nil => cases b0 <;> rfl
        | cons b1 t1 =>
          have := congrArg List.length hdrop
          rw [List.length_drop, memBits_length, List.length_cons, List.length_cons] at this; omega
    rw [hnone]
    exact ⟨sf, (GuardedRunsLe.of_exact (r1.thenDo rf)).mono (by omega) (by omega),
      hpcf, hmf.trans hm1, fun r hr => (hpresf r hr).trans (hr1 r)⟩
  · rw [hmb1] at hdec2
    have hm2_all : s2.mem = s.mem := hm2.trans hm1
    have hmb2 : memBits s2 packedPtr B = memBits s packedPtr B :=
      memBits_congr fun i _ => by unfold rdW MachineState.getMem; rw [hm2_all]
    obtain ⟨_, hsplit2⟩ := encodeFixedLE_of_decodeFixedLE 2 _ tag _ hdec2
    have hx28_2' : s2.getReg .x28 = BitVec.ofNat 64 cp.shift := hx28_2.trans ((hr1 .x28).trans hx28)
    by_cases ht3 : tag < 3
    · have hds3 : decodeShifted3 ((memBits s packedPtr B).drop pos) =
          some (tag, (memBits s packedPtr B).drop (pos + 2)) := by
        rw [hsplit2]
        match tag, ht3 with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      rw [hds3]; dsimp only
      simp only [ht3, ↓reduceIte] at hpc2 hx5_2
      rcases readCoord_rem hslice hfail hbuf hB_lt hsh hfit2 (by omega) hpc2 hx5_2
          ((hpres2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)) hx13_2
          ((hpres2 .x14 (by decide)).trans ((hr1 .x14).trans hx14)) hx28_2' with
        ⟨hov, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit3, rem, sf, _, hdec_r, r_rem, hpcf, hmf, hx10f, hx13f, hpresf⟩
      · have hnone : decodeFixedLE cp.shift ((memBits s packedPtr B).drop (pos + 2)) = none := by
          cases hd : decodeFixedLE cp.shift ((memBits s packedPtr B).drop (pos + 2)) with
          | none => rfl
          | some rr =>
            rcases rr with ⟨rv, rest'⟩
            obtain ⟨_, hbs⟩ := encodeFixedLE_of_decodeFixedLE cp.shift _ rv rest' hd
            have := congrArg List.length hbs
            rw [List.length_drop, memBits_length, List.length_append, encodeFixedLE_length] at this; omega
        rw [hnone]
        exact ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact rf)).mono
            (by omega) (by omega),
          hpcf, hmf.trans hm2_all, fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hr1 r))⟩
      · rw [hmb2] at hdec_r; rw [hdec_r]; dsimp only
        refine ⟨pos + 2 + cp.shift, by omega, hfit3, rfl, sf,
          (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo r_rem).mono (by omega) (by omega),
          hpcf, hmf.trans hm2_all, hx10f, hx13f,
          fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hr1 r))⟩
    · have htag3 : tag = 3 := by omega
      subst htag3
      simp only [ht3, ↓reduceIte] at hpc2 hx5_2
      have hds3_head : (memBits s packedPtr B).drop pos =
          true :: true :: (memBits s packedPtr B).drop (pos + 2) := by
        simpa [encodeFixedLE] using hsplit2
      rw [hds3_head]; dsimp only [decodeShifted3]
      have hu := readCoord_unary_loop (stopBit := false) hslice hfail hbuf hB_lt
        (B - (pos + 2)) (pos + 2) (BitVec.ofNat 64 2) s2 (by omega) hpc2 hx5_2
        ((hpres2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)) hx13_2
        ((hpres2 .x14 (by decide)).trans ((hr1 .x14).trans hx14)) (hx30_2 rfl)
      rw [hmb2, decodeUnaryStop_false] at hu
      cases hdu : decodeUnary ((memBits s packedPtr B).drop (pos + 2)) with
      | none =>
        rw [hdu] at hu; dsimp only at hu ⊢
        obtain ⟨sf, rf, hpcf, hmf, hpresf⟩ := hu
        exact ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact rf)).mono
            (by omega) (by omega),
          hpcf, hmf.trans hm2_all, fun r hr => (hpresf r hr).trans ((hpres2 r hr).trans (hr1 r))⟩
      | some kr =>
        rcases kr with ⟨k, bs1⟩
        rw [hdu] at hu; dsimp only at hu ⊢
        obtain ⟨hfit3, rfl, s3, r3, hpc3, hm3, hx5_3, hx13_3, hx28_3, hpres3⟩ := hu
        have hm3_all : s3.mem = s.mem := hm3.trans hm2_all
        have hmb3 : memBits s3 packedPtr B = memBits s packedPtr B :=
          memBits_congr fun i _ => by unfold rdW MachineState.getMem; rw [hm3_all]
        have hx5_k3 : s3.getReg .x5 = BitVec.ofNat 64 (k + 3) := by
          rw [hx5_3, bv64_add]; congr 1; omega
        rcases readCoord_rem hslice hfail hbuf hB_lt hsh hfit3 (by omega) hpc3 hx5_k3
            ((hpres3 .x12 (by decide)).trans ((hpres2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)))
            hx13_3
            ((hpres3 .x14 (by decide)).trans ((hpres2 .x14 (by decide)).trans ((hr1 .x14).trans hx14)))
            (hx28_3.trans hx28_2') with
          ⟨hov, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit4, rem, sf, _, hdec_r, r_rem, hpcf, hmf, hx10f, hx13f, hpresf⟩
        · have hnone : decodeFixedLE cp.shift ((memBits s packedPtr B).drop (pos + 2 + k + 1)) = none := by
            cases hd : decodeFixedLE cp.shift ((memBits s packedPtr B).drop (pos + 2 + k + 1)) with
            | none => rfl
            | some rr =>
              rcases rr with ⟨rv, rest'⟩
              obtain ⟨_, hbs⟩ := encodeFixedLE_of_decodeFixedLE cp.shift _ rv rest' hd
              have := congrArg List.length hbs
              rw [List.length_drop, memBits_length, List.length_append, encodeFixedLE_length] at this; omega
          rw [hnone]
          exact ⟨sf, ((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo
              (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
            hpcf, hmf.trans hm3_all,
            fun r hr => (hpresf r hr).trans ((hpres3 r hr).trans ((hpres2 r hr).trans (hr1 r)))⟩
        · rw [hmb3] at hdec_r; rw [hdec_r]; dsimp only
          refine ⟨pos + 2 + k + 1 + cp.shift, by omega, hfit4, rfl, sf,
            ((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo r_rem).mono
              (by omega) (by omega),
            hpcf, hmf.trans hm3_all, hx10f, hx13f,
            fun r hr => (hpresf r hr).trans ((hpres3 r hr).trans ((hpres2 r hr).trans (hr1 r)))⟩

/-- **Master `readCoord2MCode` Specification (Exact Match with `decodeCoord2M` on ALL Inputs):**
- If `decodeCoord2M cp ((memBits s packedPtr B).drop pos) = none`:
  jumps to `base + failRel` in `≤ 43 + 10 * (B - pos)` cycles, ZERO memory writes!
- If `decodeCoord2M cp ((memBits s packedPtr B).drop pos) = some (u, rest)`:
  falls through to `base + 58` in `≤ 43 + 10 * (pos' - pos - cp.shift - 1)` cycles,
  with `x10 = BitVec.ofNat 64 u`, `x13 = BitVec.ofNat 64 pos'`, `rest = (memBits s packedPtr B).drop pos'`,
  ZERO memory writes! -/
theorem readCoord2M_spec {regions : MemoryRegions} {image : Image}
    {base failRel packedPtr B pos : Nat} {cp : RiceCoordParam} {s : State}
    (hslice : SliceAt image base (readCoord2MCode failRel))
    (hfail : failRel ≤ 500)
    (hbuf : BufOk regions image packedPtr (wordsPerVec B) false)
    (hB_lt : B < 2 ^ 58) (hsh : cp.shift < 64) (hpos_le : pos ≤ B)
    (hpc : s.pc = pcAt base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 packedPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 pos)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 B)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 cp.shift)
    (hx29 : s.getReg .x29 = match cp.mode with | .unary => 0#64 | .shifted3 => 1#64) :
    match decodeCoord2M cp ((memBits s packedPtr B).drop pos) with
    | none =>
      ∃ sf : State,
        GuardedRunsLe regions image s sf (43 + 10 * (B - pos)) (43 + 10 * (B - pos)) ∧
        sf.pc = pcAt (base + failRel) ∧ sf.mem = s.mem ∧
        (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r)
    | some (u, rest) =>
      ∃ pos' : Nat, pos + cp.shift + 1 ≤ pos' ∧ pos' ≤ B ∧
        rest = (memBits s packedPtr B).drop pos' ∧
        ∃ sf : State,
          GuardedRunsLe regions image s sf
            (43 + 10 * (pos' - pos - cp.shift - 1)) (43 + 10 * (pos' - pos - cp.shift - 1)) ∧
          sf.pc = pcAt (base + 58) ∧ sf.mem = s.mem ∧
          sf.getReg .x10 = BitVec.ofNat 64 u ∧
          sf.getReg .x13 = BitVec.ofNat 64 pos' ∧
          (∀ r, ReadCoordPreserved r → sf.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  cases hmode : cp.mode with
  | unary =>
    unfold decodeCoord2M; rw [hmode] at hx29 ⊢; dsimp only
    have heq : s.getReg .x29 = s.getReg .x0 := by rw [hx29, getReg_x0]
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_bne_nt_ex (regions := regions) (rcFetch hslice 0 (by decide) hpc0) hpc0 heq
    obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ :=
      step_li12_ex (regions := regions) (rcFetch hslice 1 (by decide) hpc1) hpc1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
      step_li12_ex (regions := regions) (rcFetch hslice 2 (by decide) hpc2) hpc2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
      step_j_ex (regions := regions) (rcFetch hslice 3 (by decide) hpc3)
        hpc3 (pcAt_add_signExtend21_rel (base := base) (fromIdx := 3) (toIdx := 24) (by omega) (by omega))
    have hm4_all : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hmb4 : memBits s4 packedPtr B = memBits s packedPtr B :=
      memBits_congr fun i _ => by unfold rdW MachineState.getMem; rw [hm4_all]
    have hpres4 : ∀ r, ReadCoordPreserved r → s4.getReg r = s.getReg r := fun r hr =>
      (hr4 r).trans ((hr3 r hr.1).trans ((hr2 r hr.2.2.2.2.2.2.2.1).trans (hr1 r)))
    have r4_all : GuardedRuns regions image s s4 4 4 := ((r1.thenDo r2).thenDo r3).thenDo r4
    have hu := readCoord_unary_loop (stopBit := true) hslice hfail hbuf hB_lt (B - pos) pos
      (BitVec.ofInt 64 (-1)) s4 (by omega) hpc4
      (by rw [hr4 .x5, hx5_3, sext12_neg1]) ((hpres4 .x12 (by decide)).trans hx12)
      ((hr4 .x13).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13).trans hx13))))
      ((hpres4 .x14 (by decide)).trans hx14)
      (by rw [hr4 .x30, hr3 .x30 (by decide), hx30_2, sext12_one]; rfl)
    rw [hmb4, decodeUnaryStop_true] at hu
    cases hdu : decodeUnary0 ((memBits s packedPtr B).drop pos) with
    | none =>
      rw [hdu] at hu; dsimp only at hu ⊢
      obtain ⟨sf, rf, hpcf, hmf, hpresf⟩ := hu
      exact ⟨sf, (GuardedRunsLe.of_exact (r4_all.thenDo rf)).mono (by omega) (by omega),
        hpcf, hmf.trans hm4_all, fun r hr => (hpresf r hr).trans (hpres4 r hr)⟩
    | some qr =>
      rcases qr with ⟨Q, bs1⟩
      rw [hdu] at hu; dsimp only at hu ⊢
      obtain ⟨hfit1, rfl, s5, r5, hpc5, hm5, hx5_5, hx13_5, hx28_5, hpres5⟩ := hu
      have hm5_all : s5.mem = s.mem := hm5.trans hm4_all
      have hmb5 : memBits s5 packedPtr B = memBits s packedPtr B :=
        memBits_congr fun i _ => by unfold rdW MachineState.getMem; rw [hm5_all]
      have hx5_Q : s5.getReg .x5 = BitVec.ofNat 64 Q := by
        rw [hx5_5]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 from by decide,
            bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
        omega
      have hx28_5' : s5.getReg .x28 = BitVec.ofNat 64 cp.shift :=
        hx28_5.trans ((hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))))
      rcases readCoord_rem hslice hfail hbuf hB_lt hsh hfit1 (by omega) hpc5 hx5_Q
          ((hpres5 .x12 (by decide)).trans ((hpres4 .x12 (by decide)).trans hx12)) hx13_5
          ((hpres5 .x14 (by decide)).trans ((hpres4 .x14 (by decide)).trans hx14)) hx28_5' with
        ⟨hov, sf, rf, hpcf, hmf, hpresf⟩ | ⟨hfit2, rem, sf, _, hdec_r, r_rem, hpcf, hmf, hx10f, hx13f, hpresf⟩
      · have hnone : decodeFixedLE cp.shift ((memBits s packedPtr B).drop (pos + Q + 1)) = none := by
          cases hd : decodeFixedLE cp.shift ((memBits s packedPtr B).drop (pos + Q + 1)) with
          | none => rfl
          | some rr =>
            rcases rr with ⟨rv, rest'⟩
            obtain ⟨_, hbs⟩ := encodeFixedLE_of_decodeFixedLE cp.shift _ rv rest' hd
            have := congrArg List.length hbs
            rw [List.length_drop, memBits_length, List.length_append, encodeFixedLE_length] at this; omega
        rw [hnone]
        exact ⟨sf, (GuardedRunsLe.of_exact ((r4_all.thenDo r5).thenDo rf)).mono (by omega) (by omega),
          hpcf, hmf.trans hm5_all, fun r hr => (hpresf r hr).trans ((hpres5 r hr).trans (hpres4 r hr))⟩
      · rw [hmb5] at hdec_r; rw [hdec_r]; dsimp only
        refine ⟨pos + Q + 1 + cp.shift, by omega, hfit2, rfl, sf,
          ((GuardedRunsLe.of_exact (r4_all.thenDo r5)).thenDo r_rem).mono (by omega) (by omega),
          hpcf, hmf.trans hm5_all, hx10f, hx13f,
          fun r hr => (hpresf r hr).trans ((hpres5 r hr).trans (hpres4 r hr))⟩
  | shifted3 =>
    rw [hmode] at hx29
    exact readCoord2M_shifted3 hslice hfail hbuf hB_lt hsh hpos_le hmode hpc hx12 hx13 hx14 hx28 hx29

end Compressor.Babai
