import Submission.Compressor.Adapters.JalrWrap

/-!
# Relocatable RV64IM `CellLayout64` `Digit32 → uint64` Two's-Complement Unpacker

Exact verified unpacker matching `fe0049483:submission/dim-1024/Submission/{CellLayout64,Digit32Cell}.lean`:
- Sign-magnitude little-endian radix-`2^32` cell at digit payload pointer `ptr` (`16 ≤ ptr`, 8-byte aligned):
  - `ptr - 16`: `usedLength` (unsigned 64-bit word, `1 ≤ usedLength ≤ capacity`),
  - `ptr - 8`:  `sign` (`0` = non-negative, `1` = negative; canonical zero has `usedLength = 1, sign = 0, d_0 = 0`),
  - `ptr + 8 * i` (`0 ≤ i < usedLength`): `i`-th 32-bit unsigned digit `< 2^32` stored in a 64-bit word.
- `digit32UnpackCode` (`jalrWrapCode digit32UnpackBodyCode`, 37 RV64IM instructions, 0 stack, 0 scratch RAM):
  - Args: `x10 = dst`, `x11 = ptr`, `x12 = L_out`.
  - Packs adjacent pairs `(d_{2j}, d_{2j+1})` into 64-bit limbs `d_{2j} | (d_{2j+1} << 32)`,
    zero-extends to `L_out` limbs, and applies in-place two's-complement negation if `sign ≠ 0`.
  - Preserves ALL `IsNotTemp` registers (hence **`sp` + all 13 `IsCalleeSaved`** via `IsFullCalleeSaved`!),
    returns cleanly to ANY 4-byte-aligned `retPC : BitVec 64` via `JALR x0, ra, 0`, touches ONLY
    `MemOnlyIn s sf dst (dst + 8 * L_out)`, runs in `≤ 9 + 30 * L_out` cycles, and proves exact
    `getS sf dst L_out = cellIntVal s ptr`!
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Exact Verified `CellLayout64` Constants & `Digit32Cell` Semantics
-- =====================================================================

/-- Exact `CellLayout64` capacities & strides from `fe0049483:Submission/CellLayout64.lean`. -/
def cellLayout64Dim           : Nat := 1024
def cellLayout64DetCapacity   : Nat := 35137
def cellLayout64NuCapacity    : Nat := 35137
def cellLayout64BasisCapacity : Nat := 19
def cellLayout64Stride (cap : Nat) : Nat := 16 + 8 * cap
def cellLayout64DetStride     : Nat := cellLayout64Stride cellLayout64DetCapacity   -- 281112
def cellLayout64NuStride      : Nat := cellLayout64Stride cellLayout64NuCapacity    -- 281112
def cellLayout64BasisStride   : Nat := cellLayout64Stride cellLayout64BasisCapacity -- 168

/-- Header `usedLength` word at `ptr - 16` (matching `Digit32Cell.usedLength`). -/
def cellUsedLen (s : State) (ptr : Nat) : Nat :=
  (rdW s (ptr - 16)).toNat

/-- Header `sign` word at `ptr - 8` (`0` = non-negative, `1` = negative; matching `Digit32Cell.sign`). -/
def cellSignNeg (s : State) (ptr : Nat) : Bool :=
  rdW s (ptr - 8) != 0#64

/-- Unsigned little-endian radix-`2^32` magnitude of the first `m` digits at `ptr`. -/
def digit32PrefixMag (s : State) (ptr m : Nat) : Nat :=
  ∑ i ∈ Finset.range m, (rdW s (ptr + 8 * i)).toNat * 2 ^ (32 * i)

/-- Full unsigned radix-`2^32` magnitude of the `Digit32` cell at `ptr` (matching `Digit32.value`). -/
def digit32Mag (s : State) (ptr : Nat) : Nat :=
  digit32PrefixMag s ptr (cellUsedLen s ptr)

/-- Signed integer value of a `CellLayout64` `Digit32` cell at digit payload pointer `ptr`
(matching `Digit32Cell.value`). -/
def cellIntVal (s : State) (ptr : Nat) : Int :=
  if cellSignNeg s ptr then -(digit32Mag s ptr : Int) else (digit32Mag s ptr : Int)

/-- Validity predicate for a `CellLayout64` `Digit32` cell at digit payload pointer `ptr`. -/
structure Digit32CellValid (s : State) (ptr cap : Nat) : Prop where
  hptr_ge   : 16 ≤ ptr
  hlen_pos  : 1 ≤ cellUsedLen s ptr
  hlen_le   : cellUsedLen s ptr ≤ cap
  hdigits   : ∀ i, i < cellUsedLen s ptr → (rdW s (ptr + 8 * i)).toNat < 2 ^ 32
  hsign_bit : rdW s (ptr - 8) = 0#64 ∨ rdW s (ptr - 8) = 1#64

/-- Read buffer validity covering both headers `[ptr - 16, ptr)` and `cap` digit words
`[ptr, ptr + 8 * cap)`. -/
def Digit32CellBufOk (regions : MemoryRegions) (image : Image) (ptr cap : Nat) : Prop :=
  16 ≤ ptr ∧ BufOk regions image (ptr - 16) (2 + cap) false

theorem digit32PrefixMag_zero (s : State) (ptr : Nat) : digit32PrefixMag s ptr 0 = 0 := by
  unfold digit32PrefixMag; exact Finset.sum_range_zero _

theorem digit32PrefixMag_succ (s : State) (ptr m : Nat) :
    digit32PrefixMag s ptr (m + 1) =
      digit32PrefixMag s ptr m + (rdW s (ptr + 8 * m)).toNat * 2 ^ (32 * m) := by
  unfold digit32PrefixMag; exact Finset.sum_range_succ _ m

theorem digit32PrefixMag_congr {s s' : State} {ptr m : Nat}
    (h : ∀ i, i < m → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    digit32PrefixMag s' ptr m = digit32PrefixMag s ptr m := by
  unfold digit32PrefixMag
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem cellIntVal_congr {s s' : State} {ptr : Nat}
    (hhdr : rdW s' (ptr - 16) = rdW s (ptr - 16) ∧ rdW s' (ptr - 8) = rdW s (ptr - 8))
    (hdig : ∀ i, i < cellUsedLen s ptr → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    cellIntVal s' ptr = cellIntVal s ptr := by
  unfold cellIntVal cellSignNeg digit32Mag cellUsedLen
  rw [hhdr.1, hhdr.2]
  have hcon := digit32PrefixMag_congr (s := s) (s' := s') (ptr := ptr) (m := (rdW s (ptr - 16)).toNat) hdig
  rw [hcon]

/-- Canonical cells whose magnitude fits in `< 2^(64 * L_out)` automatically satisfy
`usedLength ≤ 2 * L_out` (so no digits are ever dropped). -/
theorem canonical_usedLen_le_of_mag_lt {s : State} {ptr L_out : Nat}
    (hL : 1 ≤ L_out)
    (hpos : 1 ≤ cellUsedLen s ptr)
    (hcanon : cellUsedLen s ptr = 1 ∨ (rdW s (ptr + 8 * (cellUsedLen s ptr - 1))).toNat ≠ 0)
    (hmag : digit32Mag s ptr < 2 ^ (64 * L_out)) :
    cellUsedLen s ptr ≤ 2 * L_out := by
  rcases hcanon with h1 | hnz
  · omega
  · by_contra hgt
    have hge : 2 * L_out ≤ cellUsedLen s ptr - 1 := by omega
    have hsplit : digit32Mag s ptr =
        digit32PrefixMag s ptr (cellUsedLen s ptr - 1) +
        (rdW s (ptr + 8 * (cellUsedLen s ptr - 1))).toNat * 2 ^ (32 * (cellUsedLen s ptr - 1)) := by
      unfold digit32Mag
      conv_lhs => rw [show cellUsedLen s ptr = (cellUsedLen s ptr - 1) + 1 by omega, digit32PrefixMag_succ]
    have hpow : 2 ^ (64 * L_out) ≤ 2 ^ (32 * (cellUsedLen s ptr - 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 1 * 2 ^ (32 * (cellUsedLen s ptr - 1)) ≤
        (rdW s (ptr + 8 * (cellUsedLen s ptr - 1))).toNat * 2 ^ (32 * (cellUsedLen s ptr - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

-- =====================================================================
-- Section 2: Relocatable `digit32UnpackBodyCode` (36 instrs) & `digit32UnpackCode` (37 instrs)
-- =====================================================================

/-- Relocatable 36-instruction body unpacking a `CellLayout64` `Digit32` cell at `x11 = ptr`
into `x12 = L_out` signed 64-bit two's-complement limbs at `x10 = dst`.
Writes ONLY temporary registers `x5, x6, x7, x28, x29, x30` (preserving ALL `IsNotTemp`!). -/
def digit32UnpackBodyCode : List Instruction :=
  -- Loop 1 (0..21): pack pairs (d_{2j}, d_{2j+1}) into 64-bit limbs & zero-extend to L_out
  [ .base (.LD   .x6  .x11 (BitVec.ofInt 12 (-16)))   -- 0:  usedLen = mem[ptr - 16]
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))           -- 1:  j = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 2 22))       -- 2:  if j >= L_out goto 22
  , .base (.SLLI .x7  .x5  (1#6))                     -- 3:  idx = 2 * j
  , .base (.ADDI .x28 .x0  (0 : BitVec 12))           -- 4:  d_lo = 0
  , .base (.BGEU .x7  .x6  (relBranchOff 5 9))        -- 5:  if 2*j >= usedLen goto 9
  , .base (.SLLI .x30 .x7  (3#6))                     -- 6:  8 * (2*j)
  , .base (.ADD  .x30 .x11 .x30)                      -- 7:  ptr + 8*(2*j)
  , .base (.LD   .x28 .x30 (0 : BitVec 12))           -- 8:  d_lo = ptr[2*j]
  , .base (.ADDI .x7  .x7  (1 : BitVec 12))           -- 9:  idx = 2*j + 1
  , .base (.ADDI .x29 .x0  (0 : BitVec 12))           -- 10: d_hi = 0
  , .base (.BGEU .x7  .x6  (relBranchOff 11 15))      -- 11: if 2*j+1 >= usedLen goto 15
  , .base (.SLLI .x30 .x7  (3#6))                     -- 12: 8 * (2*j + 1)
  , .base (.ADD  .x30 .x11 .x30)                      -- 13: ptr + 8*(2*j + 1)
  , .base (.LD   .x29 .x30 (0 : BitVec 12))           -- 14: d_hi = ptr[2*j + 1]
  , .base (.SLLI .x29 .x29 (32#6))                    -- 15: d_hi << 32
  , .base (.OR   .x28 .x28 .x29)                      -- 16: w = d_lo | (d_hi << 32)
  , .base (.SLLI .x30 .x5  (3#6))                     -- 17: 8 * j
  , .base (.ADD  .x30 .x10 .x30)                      -- 18: dst + 8 * j
  , .base (.SD   .x30 .x28 (0 : BitVec 12))           -- 19: dst[j] = w
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))           -- 20: j++
  , .base (.JAL  .x0  (relJalOff 21 2))               -- 21: goto 2
  -- Loop 2 (22..35): conditional in-place two's-complement negation if sign != 0
  , .base (.LD   .x6  .x11 (BitVec.ofInt 12 (-8)))    -- 22: sign = mem[ptr - 8]
  , .base (.BEQ  .x6  .x0  (relBranchOff 23 36))      -- 23: if sign == 0 goto 36
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))           -- 24: j = 0
  , .base (.ADDI .x6  .x0  (1 : BitVec 12))           -- 25: carry = 1
  , .base (.BGEU .x5  .x12 (relBranchOff 26 36))      -- 26: if j >= L_out goto 36
  , .base (.SLLI .x7  .x5  (3#6))                     -- 27: 8 * j
  , .base (.ADD  .x7  .x10 .x7)                       -- 28: dst + 8 * j
  , .base (.LD   .x28 .x7  (0 : BitVec 12))           -- 29: a = dst[j]
  , .base (.XORI .x28 .x28 (BitVec.ofInt 12 (-1)))    -- 30: na = ~a
  , .base (.ADD  .x29 .x28 .x6)                       -- 31: res = na + carry
  , .base (.SLTU .x6  .x29 .x28)                      -- 32: carry' = (res < na)
  , .base (.SD   .x7  .x29 (0 : BitVec 12))           -- 33: dst[j] = res
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))           -- 34: j++
  , .base (.JAL  .x0  (relJalOff 35 26))              -- 35: goto 26
  ]

/-- Full `JALR x0, ra, 0`-wrapped relocatable `Digit32 → uint64` unpacker (37 instrs). -/
def digit32UnpackCode : List Instruction :=
  jalrWrapCode digit32UnpackBodyCode

theorem digit32UnpackBodyCode_length : digit32UnpackBodyCode.length = 36 := rfl
theorem digit32UnpackCode_length : digit32UnpackCode.length = 37 := rfl
theorem digit32UnpackBodyCode_encodable : digit32UnpackBodyCode.all isEncodable = true := by decide
theorem digit32UnpackCode_encodable : digit32UnpackCode.all isEncodable = true :=
  jalrWrapCode_encodable digit32UnpackBodyCode_encodable
theorem digit32UnpackBodyCode_preservesSp : codePreservesSp digit32UnpackBodyCode = true := by decide
theorem digit32UnpackCode_preservesSp : codePreservesSp digit32UnpackCode = true :=
  jalrWrapCode_preservesSp digit32UnpackBodyCode_preservesSp

-- =====================================================================
-- Section 3: Bit-Packing & Arithmetic Helpers
-- =====================================================================

private theorem unpack_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem unpack_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem bv64_add_neg16 {ptr : Nat} (hge : 16 ≤ ptr) (hlt : ptr < 2 ^ 64) :
    BitVec.ofNat 64 ptr + signExtend12 (BitVec.ofInt 12 (-16)) = BitVec.ofNat 64 (ptr - 16) := by
  have hm : signExtend12 (BitVec.ofInt 12 (-16)) = BitVec.ofNat 64 (2 ^ 64 - 16) := by decide
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq hlt, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]
  omega

private theorem bv64_add_neg8 {ptr : Nat} (hge : 8 ≤ ptr) (hlt : ptr < 2 ^ 64) :
    BitVec.ofNat 64 ptr + signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofNat 64 (ptr - 8) := by
  have hm : signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofNat 64 (2 ^ 64 - 8) := by decide
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq hlt, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]
  omega

private theorem bv64_shl3 {x : Nat} (hx : x < 2 ^ 61) :
    BitVec.ofNat 64 x <<< (3#6).toNat = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  change (x <<< 3) % 2 ^ 64 = 8 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shl1 {x : Nat} (hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x <<< (1#6).toNat = BitVec.ofNat 64 (2 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  change (x <<< 1) % 2 ^ 64 = 2 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_ofNat_toNat_eq (w : BitVec 64) : BitVec.ofNat 64 w.toNat = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt w.isLt

/-- Packing two `< 2^32` digits via `d_lo ||| (d_hi <<< 32)` equals `d_lo + d_hi * 2^32`. -/
private theorem bv64_pack32_toNat {dlo dhi : BitVec 64}
    (hlo : dlo.toNat < 2 ^ 32) (hhi : dhi.toNat < 2 ^ 32) :
    (dlo ||| (dhi <<< (32#6).toNat)).toNat = dlo.toNat + dhi.toNat * 2 ^ 32 := by
  have hsh : (dhi <<< (32#6).toNat).toNat = dhi.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, show (32#6).toNat = 32 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  have h2i : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have h232 : 0 < 2 ^ 32 := Nat.pow_pos (by decide)
  rw [BitVec.toNat_or, Nat.testBit_or, hsh]
  by_cases hi : i < 32
  · obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show i + 1 ≤ 32 by omega)
    have hhi0 : (dhi.toNat * 2 ^ 32).testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hc,
          show dhi.toNat * (2 ^ (i + 1) * c) = (2 * (dhi.toNat * c)) * 2 ^ i by
            rw [Nat.pow_succ]; ring,
          Nat.mul_div_cancel _ h2i, Nat.mul_mod_right]
      rfl
    rw [hhi0, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        hc, show dlo.toNat + dhi.toNat * (2 ^ (i + 1) * c) =
          dlo.toNat + (2 * (dhi.toNat * c)) * 2 ^ i by rw [Nat.pow_succ]; ring,
        Nat.add_mul_div_right _ _ h2i, Nat.add_mul_mod_self_left]
  · have hlo0 : dlo.toNat / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
    have hlo_tb : dlo.toNat.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hlo0, Nat.zero_mod]; rfl
    rw [hlo_tb, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) :=
      (congrArg (2 ^ ·) (by omega : i = 32 + (i - 32))).trans (Nat.pow_add 2 32 (i - 32))
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ h232, Nat.div_eq_of_lt hlo, Nat.zero_add,
        Nat.mul_div_cancel _ h232]

private theorem unpack_neg_limb_step (a c : BitVec 64) (hc : c.toNat ≤ 1) :
    let na := a ^^^ signExtend12 (BitVec.ofInt 12 (-1))
    let res := na + c
    let cout := if BitVec.ult res na then 1#64 else 0#64
    cout.toNat ≤ 1 ∧ res.toNat + a.toNat + cout.toNat * 2 ^ 64 = 2 ^ 64 - 1 + c.toNat := by
  dsimp only
  have hna : (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))).toNat = 2 ^ 64 - 1 - a.toNat := by
    have hse : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
    rw [hse, BitVec.xor_allOnes, BitVec.toNat_not]
  have ha := a.isLt
  set na := a ^^^ signExtend12 (BitVec.ofInt 12 (-1))
  have hna_lt := na.isLt
  by_cases h : BitVec.ult (na + c) na = true
  · simp only [h, ↓reduceIte]
    have hlt := BitVec.ult_iff_toNat_lt.mp h
    rw [BitVec.toNat_add] at hlt ⊢
    rw [show (1#64).toNat = 1 from rfl]; omega
  · have hf : BitVec.ult (na + c) na = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hge : na.toNat ≤ (na + c).toNat :=
      Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
    rw [BitVec.toNat_add] at hge ⊢
    rw [show (0#64).toNat = 0 from rfl]; omega

private theorem digit32_buf_word {regions : MemoryRegions} {image : Image} {ptr cap i : Nat}
    (hbuf : Digit32CellBufOk regions image ptr cap) (hi : i < cap) :
    ptr + 8 * i + 8 ≤ MEMORY_BYTES ∧ (ptr + 8 * i) % 8 = 0 ∧
      regions.permits image (ptr + 8 * i) 8 false = true := by
  have hw := hbuf.2.word (i := 2 + i) (by omega)
  have heq : ptr - 16 + 8 * (2 + i) = ptr + 8 * i := by have := hbuf.1; omega
  rwa [heq] at hw

private theorem digit32_buf_len {regions : MemoryRegions} {image : Image} {ptr cap : Nat}
    (hbuf : Digit32CellBufOk regions image ptr cap) :
    ptr - 16 + 8 ≤ MEMORY_BYTES ∧ (ptr - 16) % 8 = 0 ∧
      regions.permits image (ptr - 16) 8 false = true := by
  have hw := hbuf.2.word (i := 0) (by omega)
  rwa [Nat.mul_zero, Nat.add_zero] at hw

private theorem digit32_buf_sign {regions : MemoryRegions} {image : Image} {ptr cap : Nat}
    (hbuf : Digit32CellBufOk regions image ptr cap) :
    ptr - 8 + 8 ≤ MEMORY_BYTES ∧ (ptr - 8) % 8 = 0 ∧
      regions.permits image (ptr - 8) 8 false = true := by
  have hw := hbuf.2.word (i := 1) (by omega)
  have heq : ptr - 16 + 8 * 1 = ptr - 8 := by have := hbuf.1; omega
  rwa [heq] at hw

-- =====================================================================
-- Section 4: Chunked Proofs for Loop 1 (Pack) and Loop 2 (Conditional Negate)
-- =====================================================================

/-- Helper: load optional digit `k` (`4..8` or `10..14`) into `rd`, setting `0` if `k ≥ usedLen`. -/
private theorem unpack_load_digit_lo {regions : MemoryRegions} {image : Image}
    {base ptr cap ulen idx : Nat} {s st : State}
    (hslice : SliceAt image base digit32UnpackBodyCode)
    (hbuf : Digit32CellBufOk regions image ptr cap)
    (hulen_le : ulen ≤ cap) (hidx_lt : idx < 2 ^ 60)
    (hpc : st.pc = pcAt (base + 4))
    (hx6 : st.getReg .x6 = BitVec.ofNat 64 ulen)
    (hx7 : st.getReg .x7 = BitVec.ofNat 64 idx)
    (hx11 : st.getReg .x11 = BitVec.ofNat 64 ptr)
    (hsrc : ∀ i, i < ulen → rdW st (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 5 5 ∧
      st'.pc = pcAt (base + 9) ∧ st'.mem = st.mem ∧
      (∀ r, r ≠ .x28 → r ≠ .x30 → st'.getReg r = st.getReg r) ∧
      st'.getReg .x28 = (if idx < ulen then rdW s (ptr + 8 * idx) else 0#64) := by
  have hcap_lt : ulen < 2 ^ 64 := by have := hbuf.2.lt_pow64; omega
  obtain ⟨t1, rt1, hpt1, hmt1, hx28_1, hrt1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx28_1
  by_cases hlt : idx < ulen
  · have hlt_bv : (t1.getReg .x7).toNat < (t1.getReg .x6).toNat := by
      rw [hrt1 .x7 (by decide), hx7, hrt1 .x6 (by decide), hx6,
          bv64_toNat_eq (by omega), bv64_toNat_eq hcap_lt]; exact hlt
    obtain ⟨t2, rt2, hpt2, hmt2, hrt2⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpt1) hpt1 hlt_bv
    obtain ⟨t3, rt3, hpt3, hmt3, hx30_3, hrt3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpt2) hpt2 (by decide)
    obtain ⟨t4, rt4, hpt4, hmt4, hx30_4, hrt4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpt3) hpt3 (by decide)
    have haddr : t4.getReg .x30 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * idx) := by
      rw [sext12_zero, BitVec.add_zero, hx30_4, hrt3 .x11 (by decide), hrt2 .x11,
          hrt1 .x11 (by decide), hx11, hx30_3, hrt2 .x7, hrt1 .x7 (by decide), hx7,
          bv64_shl3 (by omega), bv64_add]
    have hw := digit32_buf_word hbuf (by omega : idx < cap)
    obtain ⟨t5, rt5, hpt5, hmt5, hx28_5, hrt5⟩ :=
      step_ld_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpt4) hpt4
        haddr hw.1 hw.2.1 hw.2.2 (by decide)
    have hm5 : t5.mem = st.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
    refine ⟨t5, GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5),
      hpt5, hm5,
      fun r h28 h30 => (hrt5 r h28).trans ((hrt4 r h30).trans ((hrt3 r h30).trans ((hrt2 r).trans (hrt1 r h28)))),
      ?_⟩
    simp only [hlt, ↓reduceIte, hx28_5]
    exact (show rdW t4 (ptr + 8 * idx) = rdW st (ptr + 8 * idx) by
      unfold rdW MachineState.getMem; rw [hmt4, hmt3, hmt2, hmt1]).trans (hsrc idx hlt)
  · have hge_bv : (t1.getReg .x6).toNat ≤ (t1.getReg .x7).toNat := by
      rw [hrt1 .x7 (by decide), hx7, hrt1 .x6 (by decide), hx6,
          bv64_toNat_eq hcap_lt, bv64_toNat_eq (by omega)]; omega
    obtain ⟨t2, rt2, hpt2, hmt2, hrt2⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpt1) hpt1
        hge_bv (unpack_pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨t2, (GuardedRunsLe.of_exact (rt1.thenDo rt2)).mono (by omega) (by omega),
      hpt2, hmt2.trans hmt1,
      fun r h28 _ => (hrt2 r).trans (hrt1 r h28),
      by simp only [hlt, ↓reduceIte, hrt2 .x28, hx28_1]⟩

/-- Helper: load optional high digit `2*j + 1` (`10..14`) into `x29`, setting `0` if `≥ usedLen`. -/
private theorem unpack_load_digit_hi {regions : MemoryRegions} {image : Image}
    {base ptr cap ulen idx : Nat} {s st : State}
    (hslice : SliceAt image base digit32UnpackBodyCode)
    (hbuf : Digit32CellBufOk regions image ptr cap)
    (hulen_le : ulen ≤ cap) (hidx_lt : idx < 2 ^ 60)
    (hpc : st.pc = pcAt (base + 10))
    (hx6 : st.getReg .x6 = BitVec.ofNat 64 ulen)
    (hx7 : st.getReg .x7 = BitVec.ofNat 64 idx)
    (hx11 : st.getReg .x11 = BitVec.ofNat 64 ptr)
    (hsrc : ∀ i, i < ulen → rdW st (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 5 5 ∧
      st'.pc = pcAt (base + 15) ∧ st'.mem = st.mem ∧
      (∀ r, r ≠ .x29 → r ≠ .x30 → st'.getReg r = st.getReg r) ∧
      st'.getReg .x29 = (if idx < ulen then rdW s (ptr + 8 * idx) else 0#64) := by
  have hcap_lt : ulen < 2 ^ 64 := by have := hbuf.2.lt_pow64; omega
  obtain ⟨t1, rt1, hpt1, hmt1, hx29_1, hrt1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx29_1
  by_cases hlt : idx < ulen
  · have hlt_bv : (t1.getReg .x7).toNat < (t1.getReg .x6).toNat := by
      rw [hrt1 .x7 (by decide), hx7, hrt1 .x6 (by decide), hx6,
          bv64_toNat_eq (by omega), bv64_toNat_eq hcap_lt]; exact hlt
    obtain ⟨t2, rt2, hpt2, hmt2, hrt2⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpt1) hpt1 hlt_bv
    obtain ⟨t3, rt3, hpt3, hmt3, hx30_3, hrt3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpt2) hpt2 (by decide)
    obtain ⟨t4, rt4, hpt4, hmt4, hx30_4, hrt4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpt3) hpt3 (by decide)
    have haddr : t4.getReg .x30 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (ptr + 8 * idx) := by
      rw [sext12_zero, BitVec.add_zero, hx30_4, hrt3 .x11 (by decide), hrt2 .x11,
          hrt1 .x11 (by decide), hx11, hx30_3, hrt2 .x7, hrt1 .x7 (by decide), hx7,
          bv64_shl3 (by omega), bv64_add]
    have hw := digit32_buf_word hbuf (by omega : idx < cap)
    obtain ⟨t5, rt5, hpt5, hmt5, hx29_5, hrt5⟩ :=
      step_ld_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpt4) hpt4
        haddr hw.1 hw.2.1 hw.2.2 (by decide)
    have hm5 : t5.mem = st.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
    refine ⟨t5, GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5),
      hpt5, hm5,
      fun r h29 h30 => (hrt5 r h29).trans ((hrt4 r h30).trans ((hrt3 r h30).trans ((hrt2 r).trans (hrt1 r h29)))),
      ?_⟩
    simp only [hlt, ↓reduceIte, hx29_5]
    exact (show rdW t4 (ptr + 8 * idx) = rdW st (ptr + 8 * idx) by
      unfold rdW MachineState.getMem; rw [hmt4, hmt3, hmt2, hmt1]).trans (hsrc idx hlt)
  · have hge_bv : (t1.getReg .x6).toNat ≤ (t1.getReg .x7).toNat := by
      rw [hrt1 .x7 (by decide), hx7, hrt1 .x6 (by decide), hx6,
          bv64_toNat_eq hcap_lt, bv64_toNat_eq (by omega)]; omega
    obtain ⟨t2, rt2, hpt2, hmt2, hrt2⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpt1) hpt1
        hge_bv (unpack_pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨t2, (GuardedRunsLe.of_exact (rt1.thenDo rt2)).mono (by omega) (by omega),
      hpt2, hmt2.trans hmt1,
      fun r h29 _ => (hrt2 r).trans (hrt1 r h29),
      by simp only [hlt, ↓reduceIte, hrt2 .x29, hx29_1]⟩

/-- One iteration `j → j + 1` of Loop 1 (`2..21`, `≤ 20` cycles). -/
private theorem unpack_pack_step {regions : MemoryRegions} {image : Image}
    {base dst ptr cap L_out j : Nat} {s st : State}
    (hslice : SliceAt image base digit32UnpackBodyCode)
    (hdst : BufOk regions image dst L_out true)
    (hsrc : Digit32CellBufOk regions image ptr cap)
    (hvalid : Digit32CellValid s ptr cap)
    (hdisj : dst + 8 * L_out ≤ ptr - 16 ∨ ptr + 8 * cap ≤ dst)
    (hL : L_out < 2 ^ 58) (hj : j < L_out)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_out)
    (hpc : st.pc = pcAt (base + 2))
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 j)
    (hx6 : st.getReg .x6 = BitVec.ofNat 64 (cellUsedLen s ptr))
    (hreg : ∀ r, IsNotTemp r → st.getReg r = s.getReg r)
    (hcell_eq : ∀ i, i < cellUsedLen s ptr → rdW st (ptr + 8 * i) = rdW s (ptr + 8 * i))
    (hval : getU st dst j = digit32PrefixMag s ptr (min (2 * j) (cellUsedLen s ptr))) :
    ∃ st' : State, GuardedRunsLe regions image st st' 20 20 ∧
      MemOnlyIn st st' dst (dst + 8 * L_out) ∧
      st'.pc = pcAt (base + 2) ∧
      st'.getReg .x5 = BitVec.ofNat 64 (j + 1) ∧
      st'.getReg .x6 = BitVec.ofNat 64 (cellUsedLen s ptr) ∧
      (∀ r, IsNotTemp r → st'.getReg r = s.getReg r) ∧
      (∀ i, i < cellUsedLen s ptr → rdW st' (ptr + 8 * i) = rdW s (ptr + 8 * i)) ∧
      getU st' dst (j + 1) = digit32PrefixMag s ptr (min (2 * (j + 1)) (cellUsedLen s ptr)) := by
  set ulen := cellUsedLen s ptr
  have hlt_j : (st.getReg .x5).toNat < (st.getReg .x12).toNat := by
    rw [hx5, (hreg .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    exact hj
  obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc) hpc hlt_j
  obtain ⟨a2, ra2, hpa2, hma2, hx7_2, hra2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpa1) hpa1 (by decide)
  have hx7_a2 : a2.getReg .x7 = BitVec.ofNat 64 (2 * j) := by
    rw [hx7_2, hra1 .x5, hx5, bv64_shl1 (by omega)]
  have hma2 : a2.mem = st.mem := hma2.trans hma1
  obtain ⟨b1, rb1, hpb1, hmb1, hrb1, hx28_b1⟩ :=
    unpack_load_digit_lo hslice hsrc hvalid.hlen_le (by omega : 2 * j < 2 ^ 60) hpa2
      ((hra2 .x6 (by decide)).trans ((hra1 .x6).trans hx6)) hx7_a2
      ((hra2 .x11 (by decide)).trans ((hra1 .x11).trans ((hreg .x11 (by decide)).trans hx11)))
      (fun i hi => (show rdW a2 (ptr + 8 * i) = rdW st (ptr + 8 * i) by
        unfold rdW MachineState.getMem; rw [hma2]).trans (hcell_eq i hi))
  obtain ⟨b2, rb2, hpb2, hmb2, hx7_b2, hrb2⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpb1) hpb1
      (by decide) ((hrb1 .x7 (by decide) (by decide)).trans hx7_a2) (by decide)
  have hmb2_st : b2.mem = st.mem := hmb2.trans (hmb1.trans hma2)
  obtain ⟨c1, rc1, hpc1, hmc1, hrc1, hx29_c1⟩ :=
    unpack_load_digit_hi hslice hsrc hvalid.hlen_le (by omega : 2 * j + 1 < 2 ^ 60) hpb2
      ((hrb2 .x6 (by decide)).trans ((hrb1 .x6 (by decide) (by decide)).trans
        ((hra2 .x6 (by decide)).trans ((hra1 .x6).trans hx6))))
      hx7_b2
      ((hrb2 .x11 (by decide)).trans ((hrb1 .x11 (by decide) (by decide)).trans
        ((hra2 .x11 (by decide)).trans ((hra1 .x11).trans ((hreg .x11 (by decide)).trans hx11)))))
      (fun i hi => (show rdW b2 (ptr + 8 * i) = rdW st (ptr + 8 * i) by
        unfold rdW MachineState.getMem; rw [hmb2_st]).trans (hcell_eq i hi))
  obtain ⟨d1, rd1, hpd1, hmd1, hx29_d1, hrd1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx28_d2, hrd2⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx30_d3, hrd3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx30_d4, hrd4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpd3) hpd3 (by decide)
  have hc1_5 : c1.getReg .x5 = BitVec.ofNat 64 j :=
    (hrc1 .x5 (by decide) (by decide)).trans ((hrb2 .x5 (by decide)).trans
      ((hrb1 .x5 (by decide) (by decide)).trans ((hra2 .x5 (by decide)).trans ((hra1 .x5).trans hx5))))
  have hc1_6 : c1.getReg .x6 = BitVec.ofNat 64 ulen :=
    (hrc1 .x6 (by decide) (by decide)).trans ((hrb2 .x6 (by decide)).trans
      ((hrb1 .x6 (by decide) (by decide)).trans ((hra2 .x6 (by decide)).trans ((hra1 .x6).trans hx6))))
  have hc1_nt : ∀ r, IsNotTemp r → c1.getReg r = s.getReg r := fun r hr =>
    (hrc1 r hr.2.2.2.2.1 hr.2.2.2.2.2.1).trans ((hrb2 r hr.2.2.1).trans
      ((hrb1 r hr.2.2.2.1 hr.2.2.2.2.2.1).trans ((hra2 r hr.2.2.1).trans ((hra1 r).trans (hreg r hr)))))
  have hdst_addr : d4.getReg .x30 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx30_d4, hrd3 .x10 (by decide), hrd2 .x10 (by decide),
        hrd1 .x10 (by decide), hc1_nt .x10 (by decide), hx10, hx30_d3, hrd2 .x5 (by decide),
        hrd1 .x5 (by decide), hc1_5, bv64_shl3 (by omega), bv64_add]
  obtain ⟨d5, rd5, hpd5, hwr5, hfr5, hrd5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpd4)
      hpd4 hdst hj hdst_addr
  have hd5_5 : d5.getReg .x5 = BitVec.ofNat 64 j :=
    (hrd5 .x5).trans ((hrd4 .x5 (by decide)).trans ((hrd3 .x5 (by decide)).trans
      ((hrd2 .x5 (by decide)).trans ((hrd1 .x5 (by decide)).trans hc1_5))))
  obtain ⟨d6, rd6, hpd6, hmd6, hx5_d6, hrd6⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpd5) hpd5
      (by decide) hd5_5 (by decide)
  obtain ⟨d7, rd7, hpd7, hmd7, hrd7⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpd6) hpd6
      (unpack_pcAt_jl base (by omega) (by decide) (by decide))
  have hm_pre : d4.mem = st.mem :=
    hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmc1.trans hmb2_st))))
  have hm_post : d7.mem = d5.mem := hmd7.trans hmd6
  have hmem_step : MemOnlyIn st d7 dst (dst + 8 * L_out) := fun a ha hdisj' => by
    calc rdW d7 a = rdW d5 a := by unfold rdW MachineState.getMem; rw [hm_post]
      _ = rdW d4 a := hfr5 a ha (by omega)
      _ = rdW st a := by unfold rdW MachineState.getMem; rw [hm_pre]
  set dlo := if 2 * j < ulen then rdW s (ptr + 8 * (2 * j)) else 0#64
  set dhi := if 2 * j + 1 < ulen then rdW s (ptr + 8 * (2 * j + 1)) else 0#64
  have hdlo_lt : dlo.toNat < 2 ^ 32 := by
    dsimp only [dlo]; split_ifs with h
    · exact hvalid.hdigits (2 * j) h
    · decide
  have hdhi_lt : dhi.toNat < 2 ^ 32 := by
    dsimp only [dhi]; split_ifs with h
    · exact hvalid.hdigits (2 * j + 1) h
    · decide
  have hwr_val : rdW d7 (dst + 8 * j) = dlo ||| (dhi <<< (32#64).toNat) := by
    rw [show rdW d7 (dst + 8 * j) = rdW d5 (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hm_post],
        hwr5, hrd4 .x28 (by decide), hrd3 .x28 (by decide), hx28_d2, hrd1 .x28 (by decide),
        hrc1 .x28 (by decide) (by decide), hrb2 .x28 (by decide), hx28_b1, hx29_d1, hx29_c1]
    rfl
  have hprev : getU d7 dst j = getU st dst j := getU_congr fun q hq => by
    calc rdW d7 (dst + 8 * q) = rdW d5 (dst + 8 * q) := by unfold rdW MachineState.getMem; rw [hm_post]
      _ = rdW d4 (dst + 8 * q) := hfr5 _ (by have := hdst.lt_pow64; omega) (by omega)
      _ = rdW st (dst + 8 * q) := by unfold rdW MachineState.getMem; rw [hm_pre]
  have hgu_next : getU d7 dst (j + 1) = digit32PrefixMag s ptr (min (2 * (j + 1)) ulen) := by
    rw [getU_succ, hprev, hval, hwr_val,
        show (32#64).toNat = (32#6).toNat from rfl, bv64_pack32_toNat hdlo_lt hdhi_lt]
    have hpow2 : 2 ^ (32 * (2 * j)) = 2 ^ (64 * j) := by congr 1; omega
    have hpow3 : 2 ^ (32 * (2 * j + 1)) = 2 ^ 32 * 2 ^ (64 * j) := by
      rw [← Nat.pow_add]; congr 1; omega
    by_cases h1 : 2 * j + 1 < ulen
    · have h0 : 2 * j < ulen := by omega
      have hmin1 : min (2 * j) ulen = 2 * j := Nat.min_eq_left (by omega)
      have hmin2 : min (2 * (j + 1)) ulen = (2 * j + 1) + 1 := Nat.min_eq_left (by omega)
      rw [hmin1, hmin2, digit32PrefixMag_succ, digit32PrefixMag_succ, hpow2, hpow3]
      simp only [dlo, dhi, h0, h1, ↓reduceIte]; ring
    · by_cases h0 : 2 * j < ulen
      · have hmin1 : min (2 * j) ulen = 2 * j := Nat.min_eq_left (by omega)
        have hmin2 : min (2 * (j + 1)) ulen = 2 * j + 1 := by omega
        rw [hmin1, hmin2, digit32PrefixMag_succ, hpow2]
        simp only [dlo, dhi, h0, h1, ↓reduceIte, show (0#64).toNat = 0 from rfl]; ring
      · have hmin1 : min (2 * j) ulen = ulen := Nat.min_eq_right (by omega)
        have hmin2 : min (2 * (j + 1)) ulen = ulen := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2]
        simp only [dlo, dhi, h0, h1, ↓reduceIte, show (0#64).toNat = 0 from rfl]; omega
  have r_tail : GuardedRuns regions image c1 d7 7 7 :=
    (((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7
  have r_all := ((((GuardedRunsLe.of_exact (ra1.thenDo ra2)).thenDo rb1).thenDo
    (GuardedRunsLe.of_exact rb2)).thenDo rc1).thenDo (GuardedRunsLe.of_exact r_tail)
  refine ⟨d7, r_all.mono (by omega) (by omega), hmem_step, hpd7, (hrd7 .x5).trans hx5_d6,
    (hrd7 .x6).trans ((hrd6 .x6 (by decide)).trans ((hrd5 .x6).trans ((hrd4 .x6 (by decide)).trans
      ((hrd3 .x6 (by decide)).trans ((hrd2 .x6 (by decide)).trans ((hrd1 .x6 (by decide)).trans hc1_6)))))),
    fun r hr => (hrd7 r).trans ((hrd6 r hr.1).trans ((hrd5 r).trans ((hrd4 r hr.2.2.2.2.2.1).trans
      ((hrd3 r hr.2.2.2.2.2.1).trans ((hrd2 r hr.2.2.2.1).trans ((hrd1 r hr.2.2.2.2.1).trans (hc1_nt r hr))))))),
    fun i hi => ?_, hgu_next⟩
  have hlt64 : ptr + 8 * i < 2 ^ 64 := by have := hsrc.2.lt_pow64; have := hvalid.hlen_le; omega
  have hdisj_i : ptr + 8 * i < dst ∨ dst + 8 * L_out ≤ ptr + 8 * i := by
    have := hvalid.hlen_le; rcases hdisj with h | h <;> omega
  exact (hmem_step.rdW_eq hlt64 hdisj_i).trans (hcell_eq i hi)

/-- Loop 1 (`0..22`): unpacks & zero-extends magnitude `getU s_mid dst L_out = digit32Mag s ptr`. -/
private theorem unpack_loop1_spec {regions : MemoryRegions} {image : Image}
    {base dst ptr cap L_out : Nat} {s : State}
    (hslice : SliceAt image base digit32UnpackBodyCode)
    (hdst : BufOk regions image dst L_out true)
    (hsrc : Digit32CellBufOk regions image ptr cap)
    (hvalid : Digit32CellValid s ptr cap)
    (hdisj : dst + 8 * L_out ≤ ptr - 16 ∨ ptr + 8 * cap ≤ dst)
    (hL : L_out < 2 ^ 58) (hlen_fit : cellUsedLen s ptr ≤ 2 * L_out)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_out) :
    ∃ sm : State, GuardedRunsLe regions image s sm (3 + 20 * L_out) (3 + 20 * L_out) ∧
      sm.pc = pcAt (base + 22) ∧
      (∀ r, IsNotTemp r → sm.getReg r = s.getReg r) ∧
      MemOnlyIn s sm dst (dst + 8 * L_out) ∧
      getU sm dst L_out = digit32Mag s ptr := by
  have hptr_lt : ptr < 2 ^ 64 := by
    have := hsrc.1; have := hsrc.2.lt_pow64; have := hvalid.hlen_pos; have := hvalid.hlen_le; omega
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  have hwlen := digit32_buf_len hsrc
  obtain ⟨s1, r1, hp1, hm1, hx6_1, hr1⟩ :=
    step_ld_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0
      (by rw [hx11, bv64_add_neg16 hsrc.1 hptr_lt]) hwlen.1 hwlen.2.1 hwlen.2.2 (by decide)
  obtain ⟨s2, r2, hp2, hm2, hx5_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  rw [sext12_zero] at hx5_2
  have hx6_s2 : s2.getReg .x6 = BitVec.ofNat 64 (cellUsedLen s ptr) := by
    rw [hr2 .x6 (by decide), hx6_1]; unfold cellUsedLen; exact (bv64_ofNat_toNat_eq _).symm
  let Inv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (base + 2) ∧
    st.getReg .x5 = BitVec.ofNat 64 j ∧
    st.getReg .x6 = BitVec.ofNat 64 (cellUsedLen s ptr) ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ i, i < cellUsedLen s ptr → rdW st (ptr + 8 * i) = rdW s (ptr + 8 * i)) ∧
    getU st dst j = digit32PrefixMag s ptr (min (2 * j) (cellUsedLen s ptr))
  have h0 : Inv 0 s2 := ⟨hp2, hx5_2, hx6_s2,
    fun r hr => (hr2 r hr.1).trans (hr1 r hr.2.1),
    fun _ _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    by rw [getU_zero, Nat.mul_zero, Nat.zero_min, digit32PrefixMag_zero]⟩
  obtain ⟨s3, rloop, hmloop, hp3, hx5_3, _, hreg3, _, hval3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L_out))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) L_out
      (fun j st hj ⟨h1, h2, h3, h4, h5, h6⟩ =>
        unpack_pack_step hslice hdst hsrc hvalid hdisj hL hj hx10 hx11 hx12 h1 h2 h3 h4 h5 h6) h0
  have hge : (s3.getReg .x12).toNat ≤ (s3.getReg .x5).toNat := by
    rw [hx5_3, (hreg3 .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega)]
  obtain ⟨sm, rm, hpm, hmm, hrm⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp3) hp3
      hge (unpack_pcAt_br base (by omega) (by decide) (by decide))
  refine ⟨sm, (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo
      (GuardedRunsLe.of_exact rm)).mono (by omega) (by omega),
    hpm, fun r hr => (hrm r).trans (hreg3 r hr),
    ((MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq hmm _ _),
    ?_⟩
  have hgu_sm : getU sm dst L_out = getU s3 dst L_out :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmm]
  rw [hgu_sm, hval3, Nat.min_eq_right hlen_fit]
  rfl

/-- One iteration `j → j + 1` of Loop 2 (`26..35`, exact 10 cycles). -/
private theorem unpack_neg_step {regions : MemoryRegions} {image : Image}
    {base dst L_out j : Nat} {sm st : State}
    (hslice : SliceAt image base digit32UnpackBodyCode)
    (hdst : BufOk regions image dst L_out true)
    (hL : L_out < 2 ^ 58) (hj : j < L_out)
    (hx10 : sm.getReg .x10 = BitVec.ofNat 64 dst)
    (hx12 : sm.getReg .x12 = BitVec.ofNat 64 L_out)
    (hpc : st.pc = pcAt (base + 26))
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 j)
    (hc : (st.getReg .x6).toNat ≤ 1)
    (hreg : ∀ r, IsNotTemp r → st.getReg r = sm.getReg r)
    (hrem : ∀ q, j ≤ q → q < L_out → rdW st (dst + 8 * q) = rdW sm (dst + 8 * q))
    (hsum : getU st dst j + getU sm dst j + (st.getReg .x6).toNat * 2 ^ (64 * j) = 2 ^ (64 * j)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 10 10 ∧
      MemOnlyIn st st' dst (dst + 8 * L_out) ∧
      st'.pc = pcAt (base + 26) ∧
      st'.getReg .x5 = BitVec.ofNat 64 (j + 1) ∧
      (st'.getReg .x6).toNat ≤ 1 ∧
      (∀ r, IsNotTemp r → st'.getReg r = sm.getReg r) ∧
      (∀ q, j + 1 ≤ q → q < L_out → rdW st' (dst + 8 * q) = rdW sm (dst + 8 * q)) ∧
      getU st' dst (j + 1) + getU sm dst (j + 1) + (st'.getReg .x6).toNat * 2 ^ (64 * (j + 1)) =
        2 ^ (64 * (j + 1)) := by
  have hlt_j : (st.getReg .x5).toNat < (st.getReg .x12).toNat := by
    rw [hx5, (hreg .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨t1, rt1, hp1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc) hpc hlt_j
  obtain ⟨t2, rt2, hp2, hm2, hx7_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx7_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hp2) hp2 (by decide)
  have haddr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hr2 .x10 (by decide), hr1 .x10,
        (hreg .x10 (by decide)).trans hx10, hx7_2, hr1 .x5, hx5, bv64_shl3 (by omega), bv64_add]
  obtain ⟨t4, rt4, hp4, hm4, hx28_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hp3) hp3 hdst.toRead hj haddr (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx28_5, hr5⟩ :=
    step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx29_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx6_7, hr7⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hp6) hp6 (by decide)
  have haddr_sd : t7.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * j) := by
    rw [hr7 .x7 (by decide), hr6 .x7 (by decide), hr5 .x7 (by decide), hr4 .x7 (by decide)]; exact haddr
  obtain ⟨t8, rt8, hp8, hwr8, hfr8, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hp7) hp7 hdst hj haddr_sd
  have ht8_5 : t8.getReg .x5 = BitVec.ofNat 64 j :=
    (hr8 .x5).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
      ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)))))))
  obtain ⟨t9, rt9, hp9, hm9, hx5_9, hr9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hp8) hp8 (by decide) ht8_5 (by decide)
  obtain ⟨t10, rt10, hp10, hm10, hr10⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hp9) hp9
      (unpack_pcAt_jl base (by omega) (by decide) (by decide))
  set a := rdW sm (dst + 8 * j)
  set c := st.getReg .x6
  have hm_pre : t7.mem = st.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hm_post : t10.mem = t8.mem := hm10.trans hm9
  have ha_eq : t4.getReg .x28 = a := by
    rw [hx28_4]; exact (show rdW t3 (dst + 8 * j) = rdW st (dst + 8 * j) by
      unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]).trans (hrem j le_rfl hj)
  have hna_eq : t5.getReg .x28 = a ^^^ signExtend12 (BitVec.ofInt 12 (-1)) := by rw [hx28_5, ha_eq]
  have hc_eq : t5.getReg .x6 = c := by
    rw [hr5 .x6 (by decide), hr4 .x6 (by decide), hr3 .x6 (by decide), hr2 .x6 (by decide), hr1 .x6]
  have hres_eq : t6.getReg .x29 = (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + c := by rw [hx29_6, hna_eq, hc_eq]
  have hcout_eq : t10.getReg .x6 =
      if BitVec.ult ((a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + c)
          (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) then 1#64 else 0#64 := by
    rw [hr10 .x6, hr9 .x6 (by decide), hr8 .x6, hx6_7, hres_eq, hr6 .x28 (by decide), hna_eq]
  have hwr_eq : rdW t10 (dst + 8 * j) = (a ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + c := by
    rw [show rdW t10 (dst + 8 * j) = rdW t8 (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hm_post],
        hwr8, hr7 .x29 (by decide), hres_eq]
  have hprev : getU t10 dst j = getU st dst j := getU_congr fun q hq => by
    calc rdW t10 (dst + 8 * q) = rdW t8 (dst + 8 * q) := by unfold rdW MachineState.getMem; rw [hm_post]
      _ = rdW t7 (dst + 8 * q) := hfr8 _ (by have := hdst.lt_pow64; omega) (by omega)
      _ = rdW st (dst + 8 * q) := by unfold rdW MachineState.getMem; rw [hm_pre]
  have hstep_arith := unpack_neg_limb_step a c hc
  have r10 := ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10
  refine ⟨t10, GuardedRunsLe.of_exact r10,
    fun addr haddr hdisj' => by
      calc rdW t10 addr = rdW t8 addr := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t7 addr := hfr8 addr haddr (by omega)
        _ = rdW st addr := by unfold rdW MachineState.getMem; rw [hm_pre],
    hp10, (hr10 .x5).trans hx5_9,
    by rw [hcout_eq]; exact hstep_arith.1,
    fun r hr => (hr10 r).trans ((hr9 r hr.1).trans ((hr8 r).trans ((hr7 r hr.2.1).trans
      ((hr6 r hr.2.2.2.2.1).trans ((hr5 r hr.2.2.2.1).trans ((hr4 r hr.2.2.2.1).trans
        ((hr3 r hr.2.2.1).trans ((hr2 r hr.2.2.1).trans ((hr1 r).trans (hreg r hr)))))))))),
    fun q hq1 hq2 => by
      calc rdW t10 (dst + 8 * q) = rdW t8 (dst + 8 * q) := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t7 (dst + 8 * q) := hfr8 _ (by have := hdst.lt_pow64; omega) (by omega)
        _ = rdW st (dst + 8 * q) := by unfold rdW MachineState.getMem; rw [hm_pre]
        _ = rdW sm (dst + 8 * q) := hrem q (by omega) hq2,
    ?_⟩
  rw [getU_succ, getU_succ, hprev, hwr_eq, hcout_eq,
      show 64 * (j + 1) = 64 * j + 64 by omega, Nat.pow_add]
  have hmul := congrArg (· * 2 ^ (64 * j)) hstep_arith.2
  have h264 : (2 ^ 64 - 1 + c.toNat) * 2 ^ (64 * j) + 2 ^ (64 * j) =
      2 ^ (64 * j) * 2 ^ 64 + c.toNat * 2 ^ (64 * j) := by
    have hp : 1 ≤ 2 ^ 64 := by decide
    zify [hp]; ring
  linarith

/-- Loop 2 (`22..36`): conditional in-place two's-complement negation if `sign ≠ 0`. -/
private theorem unpack_loop2_spec {regions : MemoryRegions} {image : Image}
    {base dst ptr cap L_out : Nat} {s sm : State}
    (hslice : SliceAt image base digit32UnpackBodyCode)
    (hdst : BufOk regions image dst L_out true)
    (hsrc : Digit32CellBufOk regions image ptr cap)
    (hcap_pos : 1 ≤ cap) (hL : L_out < 2 ^ 58)
    (hpc : sm.pc = pcAt (base + 22))
    (hx10 : sm.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : sm.getReg .x11 = BitVec.ofNat 64 ptr)
    (hx12 : sm.getReg .x12 = BitVec.ofNat 64 L_out)
    (hsign_eq : rdW sm (ptr - 8) = rdW s (ptr - 8)) :
    ∃ s1 : State, GuardedRunsLe regions image sm s1 (5 + 10 * L_out) (5 + 10 * L_out) ∧
      s1.pc = pcAt (base + 36) ∧
      (∀ r, IsNotTemp r → s1.getReg r = sm.getReg r) ∧
      MemOnlyIn sm s1 dst (dst + 8 * L_out) ∧
      (if cellSignNeg s ptr then
          ((getU s1 dst L_out : Int) + (getU sm dst L_out : Int)) % (2 ^ (64 * L_out) : Int) = 0
        else getU s1 dst L_out = getU sm dst L_out) := by
  have hptr_ge := hsrc.1
  have hptr_lt : ptr < 2 ^ 64 := by have := hsrc.2.lt_pow64; omega
  have hwsgn := digit32_buf_sign hsrc
  obtain ⟨a1, ra1, hpa1, hma1, hx6_1, hra1⟩ :=
    step_ld_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc) hpc
      (by rw [hx11, bv64_add_neg8 (by omega) hptr_lt]) hwsgn.1 hwsgn.2.1 hwsgn.2.2 (by decide)
  by_cases hneg : rdW s (ptr - 8) = 0#64
  · have hsign_f : cellSignNeg s ptr = false := by unfold cellSignNeg; rw [hneg]; rfl
    have heq0 : a1.getReg .x6 = a1.getReg .x0 := by rw [hx6_1, hsign_eq, hneg, getReg_x0]
    obtain ⟨s1, r2, hp2, hm2, hr2⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpa1) hpa1
        heq0 (unpack_pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨s1, (GuardedRunsLe.of_exact (ra1.thenDo r2)).mono (by omega) (by omega),
      hp2, fun r hr => (hr2 r).trans (hra1 r hr.2.1),
      MemOnlyIn.of_mem_eq (hm2.trans hma1) _ _, ?_⟩
    rw [hsign_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2, hma1]
  · have hsign_t : cellSignNeg s ptr = true := by unfold cellSignNeg; exact bne_iff_ne.mpr hneg
    have hne0 : a1.getReg .x6 ≠ a1.getReg .x0 := by rw [hx6_1, hsign_eq, getReg_x0]; exact hneg
    obtain ⟨a2, ra2, hpa2, hma2, hra2⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpa1) hpa1 hne0
    obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpa2) hpa2 (by decide)
    obtain ⟨a4, ra4, hpa4, hma4, hx6_4, hra4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpa3) hpa3 (by decide)
    rw [sext12_zero] at hx5_3; rw [sext12_one] at hx6_4
    have hma4_sm : a4.mem = sm.mem := hma4.trans (hma3.trans (hma2.trans hma1))
    let Inv : Nat → State → Prop := fun j st =>
      st.pc = pcAt (base + 26) ∧ st.getReg .x5 = BitVec.ofNat 64 j ∧ (st.getReg .x6).toNat ≤ 1 ∧
      (∀ r, IsNotTemp r → st.getReg r = sm.getReg r) ∧
      (∀ q, j ≤ q → q < L_out → rdW st (dst + 8 * q) = rdW sm (dst + 8 * q)) ∧
      getU st dst j + getU sm dst j + (st.getReg .x6).toNat * 2 ^ (64 * j) = 2 ^ (64 * j)
    have h0 : Inv 0 a4 := ⟨hpa4, (hra4 .x5 (by decide)).trans hx5_3,
      by rw [hx6_4, show (1#64).toNat = 1 from rfl],
      fun r hr => (hra4 r hr.2.1).trans ((hra3 r hr.1).trans ((hra2 r).trans (hra1 r hr.2.1))),
      fun _ _ _ => by unfold rdW MachineState.getMem; rw [hma4_sm],
      by rw [getU_zero, getU_zero, hx6_4, show (1#64).toNat = 1 from rfl]; decide⟩
    obtain ⟨a5, rloop, hmloop, hpa5, hx5_5, _, hreg5, _, hsum5⟩ :=
      GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L_out))
        (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) L_out
        (fun j st hj ⟨h1, h2, h3, h4, h5, h6⟩ =>
          unpack_neg_step hslice hdst hL hj hx10 hx12 h1 h2 h3 h4 h5 h6) h0
    have hge : (a5.getReg .x12).toNat ≤ (a5.getReg .x5).toNat := by
      rw [hx5_5, (hreg5 .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega)]
    obtain ⟨s1, rex, hp1, hm1, hr1⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpa5) hpa5
        hge (unpack_pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨s1, (((GuardedRunsLe.of_exact (((ra1.thenDo ra2).thenDo ra3).thenDo ra4)).thenDo rloop).thenDo
        (GuardedRunsLe.of_exact rex)).mono (by omega) (by omega),
      hp1, fun r hr => (hr1 r).trans (hreg5 r hr),
      ((MemOnlyIn.of_mem_eq hma4_sm _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq hm1 _ _),
      ?_⟩
    rw [hsign_t]; simp only [↓reduceIte]
    have hgu_s1 : getU s1 dst L_out = getU a5 dst L_out :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm1]
    have hsum_int : (getU a5 dst L_out : Int) + (getU sm dst L_out : Int) =
        (2 ^ (64 * L_out) : Int) * (1 - ((a5.getReg .x6).toNat : Int)) := by
      have hcast : (getU a5 dst L_out : Int) + (getU sm dst L_out : Int) +
          ((a5.getReg .x6).toNat : Int) * (2 ^ (64 * L_out) : Int) = (2 ^ (64 * L_out) : Int) := by
        exact_mod_cast hsum5
      linarith
    rw [hgu_s1, hsum_int, Int.mul_emod_right]

-- =====================================================================
-- Section 5: Master Relocatable Specs for `digit32UnpackCode` (37 instrs)
-- =====================================================================

/-- Exact proven RV64IM cycle upper bound for `digit32UnpackCode`. -/
def digit32UnpackCyc (L_out : Nat) : Nat := 9 + 30 * L_out

/-- **Master Relocatable Spec for `digit32UnpackCode` (37 instrs, `JALR`-wrapped):**
Unpacks ANY valid `CellLayout64` `Digit32` cell at `x11 = ptr` into `x12 = L_out` signed
two's-complement 64-bit limbs at `x10 = dst`, returning to ANY 4-byte-aligned `retPC`,
preserving ALL `IsNotTemp` registers (hence **`sp` + all 13 `IsCalleeSaved`** via
`IsFullCalleeSaved`), touching ONLY `MemOnlyIn s sf dst (dst + 8 * L_out)`, with
exact `getS sf dst L_out = cellIntVal s ptr`! -/
theorem digit32Unpack_spec {regions : MemoryRegions} {image : Image}
    {base dst ptr cap L_out : Nat} {s : State} {retPC : BitVec 64}
    (hslice : SliceAt image base digit32UnpackCode)
    (hdst : BufOk regions image dst L_out true)
    (hsrc : Digit32CellBufOk regions image ptr cap)
    (hvalid : Digit32CellValid s ptr cap)
    (hdisj : dst + 8 * L_out ≤ ptr - 16 ∨ ptr + 8 * cap ≤ dst)
    (hL_pos : 1 ≤ L_out) (hL : L_out < 2 ^ 58)
    (hlen_fit : cellUsedLen s ptr ≤ 2 * L_out)
    (hval_lo : -(2 ^ (64 * L_out - 1) : Int) ≤ cellIntVal s ptr)
    (hval_hi : cellIntVal s ptr < (2 ^ (64 * L_out - 1) : Int))
    (halign : retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt base)
    (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_out) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf (digit32UnpackCyc L_out) (digit32UnpackCyc L_out) ∧
      sf.pc = retPC ∧
      (∀ r, IsNotTemp r → sf.getReg r = s.getReg r) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 8 * L_out) ∧
      getS sf dst L_out = cellIntVal s ptr := by
  have hsl_body : SliceAt image base digit32UnpackBodyCode := jalrWrap_body hslice
  obtain ⟨sm, r1, hpm, hreg1, hmem1, hmag1⟩ :=
    unpack_loop1_spec hsl_body hdst hsrc hvalid hdisj hL hlen_fit hpc hx10 hx11 hx12
  have hsgn_eq : rdW sm (ptr - 8) = rdW s (ptr - 8) :=
    hmem1.rdW_eq (by have := hsrc.1; have := hsrc.2.lt_pow64; omega)
      (by have := hsrc.1; rcases hdisj with h | h <;> omega)
  obtain ⟨s1, r2, hp1, hreg2, hmem2, hres2⟩ :=
    unpack_loop2_spec hsl_body hdst hsrc (by have := hvalid.hlen_pos; have := hvalid.hlen_le; omega) hL hpm
      ((hreg1 .x10 (by decide)).trans hx10) ((hreg1 .x11 (by decide)).trans hx11)
      ((hreg1 .x12 (by decide)).trans hx12) hsgn_eq
  have hnt_s1 : ∀ r, IsNotTemp r → s1.getReg r = s.getReg r := fun r hr =>
    (hreg2 r hr).trans (hreg1 r hr)
  have hfull_s1 : ∀ r, IsFullCalleeSaved r → s1.getReg r = s.getReg r :=
    fullCalleeSaved_of_isNotTemp hnt_s1
  have hmem_s1 : MemOnlyIn s s1 dst (dst + 8 * L_out) := hmem1.trans hmem2
  obtain ⟨sf, rwrap, hpcf, hmf, hrf, hfullf, hmemf⟩ :=
    jalrWrap_spec_memOnlyIn hslice (r1.thenDo r2)
      (by rw [digit32UnpackBodyCode_length]; exact hp1)
      ((hnt_s1 .x1 (by decide)).trans hra) halign hfull_s1 hmem_s1
  have hgetS_sf : getS sf dst L_out = cellIntVal s ptr := by
    have hgu_sf : getU sf dst L_out = getU s1 dst L_out :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
    apply getS_eq_val_of_getU (by omega) hval_lo hval_hi
    rw [hgu_sf]
    unfold cellIntVal
    by_cases hneg : cellSignNeg s ptr = true
    · simp only [hneg, ↓reduceIte] at hres2 ⊢
      rw [hmag1] at hres2
      simpa only [sub_neg_eq_add] using hres2
    · have hf : cellSignNeg s ptr = false := Bool.eq_false_iff.mpr hneg
      rw [hf] at hres2 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hres2 ⊢
      rw [hres2, hmag1, sub_self, Int.zero_emod]
  exact ⟨sf, rwrap.mono (by unfold digit32UnpackCyc; omega) (by unfold digit32UnpackCyc; omega),
    hpcf, fun r hr => (hrf r).trans (hnt_s1 r hr), hfullf, hmemf, hgetS_sf⟩

/-- Convenience specialization of `digit32Unpack_spec` for `retPC = pcAt ret`. -/
theorem digit32Unpack_spec_pcAt {regions : MemoryRegions} {image : Image}
    {base dst ptr cap L_out ret : Nat} {s : State}
    (hslice : SliceAt image base digit32UnpackCode)
    (hdst : BufOk regions image dst L_out true)
    (hsrc : Digit32CellBufOk regions image ptr cap)
    (hvalid : Digit32CellValid s ptr cap)
    (hdisj : dst + 8 * L_out ≤ ptr - 16 ∨ ptr + 8 * cap ≤ dst)
    (hL_pos : 1 ≤ L_out) (hL : L_out < 2 ^ 58)
    (hlen_fit : cellUsedLen s ptr ≤ 2 * L_out)
    (hval_lo : -(2 ^ (64 * L_out - 1) : Int) ≤ cellIntVal s ptr)
    (hval_hi : cellIntVal s ptr < (2 ^ (64 * L_out - 1) : Int))
    (hpc : s.pc = pcAt base)
    (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_out) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf (digit32UnpackCyc L_out) (digit32UnpackCyc L_out) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsNotTemp r → sf.getReg r = s.getReg r) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dst (dst + 8 * L_out) ∧
      getS sf dst L_out = cellIntVal s ptr :=
  digit32Unpack_spec hslice hdst hsrc hvalid hdisj hL_pos hL hlen_fit hval_lo hval_hi
    (pcAt_aligned4 ret) hpc hra hx10 hx11 hx12

end Compressor.Adapters
