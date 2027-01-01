import Submission.Compressor.Adapters.Digit32Unpack
import Submission.Compressor.Adapters.BareissDivRound

/-!
# Relocatable RV64IM `CellLayout64 → Cholesky` Bareiss Converter

Directly consumes `fe0049483` `CellLayout64` sign-magnitude radix-`2^32` `determinant` and `nu`
cell arrays on any strided sub-block `[a, a + k)` of an `n`-dimensional lattice, chaining:
- `digit32UnpackCode` (37 instrs, `Digit32Unpack.lean`),
- `bareissDivRoundSCode` (242 instrs, `BareissDivRound.lean`, reusing audited `biDivRemUCode`),
- `biCopyCode` (10 instrs, mirrored upper/lower `MU_out` write).

## Layout & Calling Convention
- `cellLayout64ToCholeskyCode` (411 RV64IM instructions, `JALR x0, ra, 0` wrapped, zero stack):
  - Input: `x10 = desc_ptr` pointing to 14 contiguous 64-bit descriptor words:
    `[n, a, k, L_in, P_words, L_D, L_MU, det_base, det_stride, nu_base, nu_stride, D_out, MU_out, scratch]`
    where `det_base` / `nu_base` point to the digit payload of cell `0` (so cell `r` has digit
    payload `base + r * stride`, headers at `base + r * stride - 16` / `- 8`, matching
    `CellLayout64`: `det_stride = 281112`, `nu_stride = 281112`).
  - Preserves **`sp` (`x2`) + all 13 `IsCalleeSaved` (`IsFullCalleeSaved`)** and returns to ANY
    4-byte-aligned `retPC : BitVec 64`.
  - Writes ONLY `D_out`, `MU_out`, and `scratch` (`28 + 3 * P_words + 6 * L_in` words).
  - Outputs:
    - `D_out[i]` (`0 ≤ i < k`, `L_D` unsigned limbs): `bareissRoundU P_words D_{a+i+1} D_{a+i}`
    - `MU_out[i, j]` (`0 ≤ j < i < k`) AND mirrored upper-triangular `MU_out[j, i]` (`0 ≤ j < i < k`,
      `L_MU` signed limbs): `bareissRoundS P_words ν_{a+i, a+j} D_{a+j+1}` — directly feeding BOTH
      lower-triangular consumers AND audited `Compressor.Primal` / `Compressor.Dual`!
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

-- =====================================================================
-- Section 1: Code Definition (411 instrs) & Static Properties
-- =====================================================================

def cbOffUnpack : Nat := 132
def cbOffDiv    : Nat := 169
def cbOffCopy   : Nat := cbOffDiv + divOffCopy

/-- 131-instruction body of `cellLayout64ToCholeskyCode`. -/
def cbBodyPart1 : List Instruction :=
  -- Part 1: Prologue (0..25)
  [ .base (.LD   .x5  .x10 (104 : BitVec 12))         -- 0:  scratch_ptr
  , .base (.SD   .x5  .x1  (0 : BitVec 12))           -- 1:  save ra
  , .base (.SD   .x5  .x8  (8 : BitVec 12))           -- 2:  save s0
  , .base (.SD   .x5  .x9  (16 : BitVec 12))          -- 3:  save s1
  , .base (.SD   .x5  .x18 (24 : BitVec 12))          -- 4:  save s2
  , .base (.SD   .x5  .x19 (32 : BitVec 12))          -- 5:  save s3
  , .base (.SD   .x5  .x20 (40 : BitVec 12))          -- 6:  save s4
  , .base (.SD   .x5  .x21 (48 : BitVec 12))          -- 7:  save s5
  , .base (.SD   .x5  .x22 (56 : BitVec 12))          -- 8:  save s6
  , .base (.SD   .x5  .x23 (64 : BitVec 12))          -- 9:  save s7
  , .base (.SD   .x5  .x24 (72 : BitVec 12))          -- 10: save s8
  , .base (.SD   .x5  .x25 (80 : BitVec 12))          -- 11: save s9
  , .base (.SD   .x5  .x26 (88 : BitVec 12))          -- 12: save s10
  , .base (.SD   .x5  .x27 (96 : BitVec 12))          -- 13: save s11
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))           -- 14: s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0 : BitVec 12))           -- 15: s1 = scratch_ptr
  , .base (.LD   .x18 .x8  (0 : BitVec 12))           -- 16: s2 = n
  , .base (.LD   .x19 .x8  (8 : BitVec 12))           -- 17: s3 = a
  , .base (.LD   .x20 .x8  (16 : BitVec 12))          -- 18: s4 = k
  , .base (.LD   .x21 .x8  (24 : BitVec 12))          -- 19: s5 = L_in
  , .base (.LD   .x22 .x8  (32 : BitVec 12))          -- 20: s6 = P_words
  , .base (.LD   .x23 .x8  (40 : BitVec 12))          -- 21: s7 = L_D
  , .base (.LD   .x24 .x8  (48 : BitVec 12))          -- 22: s8 = L_MU
  , .base (.ADDI .x5  .x9  (104 : BitVec 12))         -- 23: tmpNum = scratch + 104
  , .base (.SLLI .x6  .x21 (4#6))                     -- 24: 16 * L_in
  , .base (.ADD  .x25 .x5  .x6)                       -- 25: s9 = divWorkPtr
  -- Part 2: D_out loop (26..60)
  , .base (.ADDI .x26 .x0  (0 : BitVec 12))           -- 26: s10 = i = 0
  , .base (.BGEU .x26 .x20 (relBranchOff 27 61))      -- 27: if i >= k goto 61
  , .base (.ADD  .x5  .x19 .x26)                      -- 28: a + i
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))           -- 29: a + i + 1
  , .base (.LD   .x6  .x8  (64 : BitVec 12))          -- 30: det_stride
  , .base (.MUL  .x5  .x5  .x6)                       -- 31: (a + i + 1) * det_stride
  , .base (.LD   .x7  .x8  (56 : BitVec 12))          -- 32: det_base
  , .base (.ADD  .x11 .x7  .x5)                       -- 33: det_ptr_next
  , .base (.ADDI .x10 .x9  (104 : BitVec 12))         -- 34: tmpNum
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))           -- 35: L_in
  , .base (.JAL  .x1  (relJalOff 36 cbOffUnpack))     -- 36: digit32Unpack(tmpNum, det[a+i+1], L_in)
  , .base (.ADD  .x5  .x19 .x26)                      -- 37: a + i
  , .base (.LD   .x6  .x8  (64 : BitVec 12))          -- 38: det_stride
  , .base (.MUL  .x5  .x5  .x6)                       -- 39: (a + i) * det_stride
  , .base (.LD   .x7  .x8  (56 : BitVec 12))          -- 40: det_base
  , .base (.ADD  .x11 .x7  .x5)                       -- 41: det_ptr_prev
  , .base (.SLLI .x5  .x21 (3#6))                     -- 42: 8 * L_in
  , .base (.ADDI .x6  .x9  (104 : BitVec 12))         -- 43: tmpNum
  , .base (.ADD  .x10 .x6  .x5)                       -- 44: tmpDen
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))           -- 45: L_in
  , .base (.JAL  .x1  (relJalOff 46 cbOffUnpack))     -- 46: digit32Unpack(tmpDen, det[a+i], L_in)
  , .base (.MUL  .x5  .x26 .x23)                      -- 47: i * L_D
  , .base (.SLLI .x5  .x5  (3#6))                     -- 48: 8 * i * L_D
  , .base (.LD   .x6  .x8  (88 : BitVec 12))          -- 49: D_out_ptr
  , .base (.ADD  .x10 .x6  .x5)                       -- 50: out_ptr = D_out[i]
  , .base (.ADDI .x11 .x9  (104 : BitVec 12))         -- 51: tmpNum
  , .base (.SLLI .x5  .x21 (3#6))                     -- 52: 8 * L_in
  , .base (.ADD  .x12 .x11 .x5)                       -- 53: tmpDen
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))           -- 54: L_in
  , .base (.ADDI .x14 .x22 (0 : BitVec 12))           -- 55: P_words
  , .base (.ADDI .x15 .x23 (0 : BitVec 12))           -- 56: L_D
  , .base (.ADDI .x16 .x25 (0 : BitVec 12))           -- 57: divWorkPtr
  , .base (.JAL  .x1  (relJalOff 58 cbOffDiv))        -- 58: bareissDivRoundS
  , .base (.ADDI .x26 .x26 (1 : BitVec 12))           -- 59: i++
  , .base (.JAL  .x0  (relJalOff 60 27))              -- 60: goto 27
  ]

def cbBodyPart2 : List Instruction :=
  -- Part 3: MU_out nested loop (61..117, local indices 0..56)
  [ .base (.ADDI .x26 .x0  (0 : BitVec 12))           -- 61: s10 = i = 0
  , .base (.BGEU .x26 .x20 (relBranchOff 62 118))     -- 62: if i >= k goto 118
  , .base (.ADDI .x27 .x0  (0 : BitVec 12))           -- 63: s11 = j = 0
  , .base (.BGEU .x27 .x26 (relBranchOff 64 116))     -- 64: if j >= i goto 116
  , .base (.ADD  .x5  .x19 .x26)                      -- 65: a + i
  , .base (.ADD  .x6  .x19 .x27)                      -- 66: a + j
  , .base (.MUL  .x5  .x5  .x18)                      -- 67: (a + i) * n
  , .base (.ADD  .x5  .x5  .x6)                       -- 68: (a + i) * n + (a + j)
  , .base (.LD   .x6  .x8  (80 : BitVec 12))          -- 69: nu_stride
  , .base (.MUL  .x5  .x5  .x6)                       -- 70: idx * nu_stride
  , .base (.LD   .x7  .x8  (72 : BitVec 12))          -- 71: nu_base
  , .base (.ADD  .x11 .x7  .x5)                       -- 72: nu_ptr
  , .base (.ADDI .x10 .x9  (104 : BitVec 12))         -- 73: tmpNum
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))           -- 74: L_in
  , .base (.JAL  .x1  (relJalOff 75 cbOffUnpack))     -- 75: digit32Unpack(tmpNum, nu[a+i, a+j], L_in)
  , .base (.ADD  .x5  .x19 .x27)                      -- 76: a + j
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))           -- 77: a + j + 1
  , .base (.LD   .x6  .x8  (64 : BitVec 12))          -- 78: det_stride
  , .base (.MUL  .x5  .x5  .x6)                       -- 79: (a + j + 1) * det_stride
  , .base (.LD   .x7  .x8  (56 : BitVec 12))          -- 80: det_base
  , .base (.ADD  .x11 .x7  .x5)                       -- 81: det_ptr
  , .base (.SLLI .x5  .x21 (3#6))                     -- 82: 8 * L_in
  , .base (.ADDI .x6  .x9  (104 : BitVec 12))         -- 83: tmpNum
  , .base (.ADD  .x10 .x6  .x5)                       -- 84: tmpDen
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))           -- 85: L_in
  , .base (.JAL  .x1  (relJalOff 86 cbOffUnpack))     -- 86: digit32Unpack(tmpDen, det[a+j+1], L_in)
  , .base (.MUL  .x5  .x26 .x20)                      -- 87: i * k
  , .base (.ADD  .x5  .x5  .x27)                      -- 88: i * k + j
  , .base (.MUL  .x5  .x5  .x24)                      -- 89: (i * k + j) * L_MU
  , .base (.SLLI .x5  .x5  (3#6))                     -- 90: 8 * ...
  , .base (.LD   .x6  .x8  (96 : BitVec 12))          -- 91: MU_out_ptr
  , .base (.ADD  .x10 .x6  .x5)                       -- 92: out_lo_ptr = MU_out[i, j]
  , .base (.ADDI .x11 .x9  (104 : BitVec 12))         -- 93: tmpNum
  , .base (.SLLI .x5  .x21 (3#6))                     -- 94: 8 * L_in
  , .base (.ADD  .x12 .x11 .x5)                       -- 95: tmpDen
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))           -- 96: L_in
  , .base (.ADDI .x14 .x22 (0 : BitVec 12))           -- 97: P_words
  , .base (.ADDI .x15 .x24 (0 : BitVec 12))           -- 98: L_MU
  , .base (.ADDI .x16 .x25 (0 : BitVec 12))           -- 99: divWorkPtr
  , .base (.JAL  .x1  (relJalOff 100 cbOffDiv))       -- 100: bareissDivRoundS
  , .base (.MUL  .x5  .x27 .x20)                      -- 101: j * k
  , .base (.ADD  .x5  .x5  .x26)                      -- 102: j * k + i
  , .base (.MUL  .x5  .x5  .x24)                      -- 103: (j * k + i) * L_MU
  , .base (.SLLI .x5  .x5  (3#6))                     -- 104: 8 * ...
  , .base (.LD   .x6  .x8  (96 : BitVec 12))          -- 105: MU_out_ptr
  , .base (.ADD  .x10 .x6  .x5)                       -- 106: out_hi_ptr = MU_out[j, i]
  , .base (.MUL  .x5  .x26 .x20)                      -- 107: i * k
  , .base (.ADD  .x5  .x5  .x27)                      -- 108: i * k + j
  , .base (.MUL  .x5  .x5  .x24)                      -- 109: (i * k + j) * L_MU
  , .base (.SLLI .x5  .x5  (3#6))                     -- 110: 8 * ...
  , .base (.ADD  .x11 .x6  .x5)                       -- 111: out_lo_ptr = MU_out[i, j]
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))           -- 112: L_MU
  , .base (.JAL  .x1  (relJalOff 113 cbOffCopy))      -- 113: biCopy(MU_out[j, i], MU_out[i, j], L_MU)
  , .base (.ADDI .x27 .x27 (1 : BitVec 12))           -- 114: j++
  , .base (.JAL  .x0  (relJalOff 115 64))             -- 115: goto 64
  , .base (.ADDI .x26 .x26 (1 : BitVec 12))           -- 116: i++
  , .base (.JAL  .x0  (relJalOff 117 62))             -- 117: goto 62
  -- Part 4: Epilogue (118..130)
  , .base (.LD   .x1  .x9  (0 : BitVec 12))           -- 118: restore ra
  , .base (.LD   .x8  .x9  (8 : BitVec 12))           -- 119: restore s0
  , .base (.LD   .x18 .x9  (24 : BitVec 12))          -- 120: restore s2
  , .base (.LD   .x19 .x9  (32 : BitVec 12))          -- 121: restore s3
  , .base (.LD   .x20 .x9  (40 : BitVec 12))          -- 122: restore s4
  , .base (.LD   .x21 .x9  (48 : BitVec 12))          -- 123: restore s5
  , .base (.LD   .x22 .x9  (56 : BitVec 12))          -- 124: restore s6
  , .base (.LD   .x23 .x9  (64 : BitVec 12))          -- 125: restore s7
  , .base (.LD   .x24 .x9  (72 : BitVec 12))          -- 126: restore s8
  , .base (.LD   .x25 .x9  (80 : BitVec 12))          -- 127: restore s9
  , .base (.LD   .x26 .x9  (88 : BitVec 12))          -- 128: restore s10
  , .base (.LD   .x27 .x9  (96 : BitVec 12))          -- 129: restore s11
  , .base (.LD   .x9  .x9  (16 : BitVec 12))          -- 130: restore s1 LAST
  ]

/-- 131-instruction body of `cellLayout64ToCholeskyCode` (`cbBodyPart1 ++ cbBodyPart2`). -/
def cellLayout64ToCholeskyBodyCode : List Instruction :=
  cbBodyPart1 ++ cbBodyPart2

/-- Full 411-instruction relocatable `JALR`-returning `CellLayout64 → Cholesky` converter. -/
def cellLayout64ToCholeskyCode : List Instruction :=
  jalrWrapCode cellLayout64ToCholeskyBodyCode ++ digit32UnpackCode ++ bareissDivRoundSCode

theorem cbBodyPart1_length : cbBodyPart1.length = 61 := rfl
theorem cbBodyPart2_length : cbBodyPart2.length = 70 := rfl

theorem cellLayout64ToCholeskyBodyCode_length : cellLayout64ToCholeskyBodyCode.length = 131 := by
  simp only [cellLayout64ToCholeskyBodyCode, List.length_append, cbBodyPart1_length, cbBodyPart2_length]

theorem cellLayout64ToCholeskyCode_length : cellLayout64ToCholeskyCode.length = 411 := by
  simp only [cellLayout64ToCholeskyCode, jalrWrapCode, List.length_append, List.length_singleton,
    cellLayout64ToCholeskyBodyCode_length, digit32UnpackCode_length, bareissDivRoundSCode_length]

theorem cbBodyPart1_encodable : cbBodyPart1.all isEncodable = true := by decide
theorem cbBodyPart2_encodable : cbBodyPart2.all isEncodable = true := by decide

theorem cellLayout64ToCholeskyBodyCode_encodable :
    cellLayout64ToCholeskyBodyCode.all isEncodable = true := by
  unfold cellLayout64ToCholeskyBodyCode
  rw [List.all_append, cbBodyPart1_encodable, cbBodyPart2_encodable]; rfl

theorem cellLayout64ToCholeskyCode_encodable :
    cellLayout64ToCholeskyCode.all isEncodable = true := by
  unfold cellLayout64ToCholeskyCode
  rw [List.all_append, List.all_append,
      jalrWrapCode_encodable cellLayout64ToCholeskyBodyCode_encodable,
      digit32UnpackCode_encodable, bareissDivRoundSCode_encodable]
  rfl

theorem cbBodyPart1_preservesSp : codePreservesSp cbBodyPart1 = true := by decide
theorem cbBodyPart2_preservesSp : codePreservesSp cbBodyPart2 = true := by decide

theorem cellLayout64ToCholeskyBodyCode_preservesSp :
    codePreservesSp cellLayout64ToCholeskyBodyCode = true :=
  codePreservesSp_append cbBodyPart1_preservesSp cbBodyPart2_preservesSp

theorem cellLayout64ToCholeskyCode_preservesSp :
    codePreservesSp cellLayout64ToCholeskyCode = true :=
  codePreservesSp_append
    (codePreservesSp_append (jalrWrapCode_preservesSp cellLayout64ToCholeskyBodyCode_preservesSp)
      digit32UnpackCode_preservesSp)
    bareissDivRoundSCode_preservesSp

/-- Scratch words required by `cellLayout64ToCholeskyCode` (`28 + 3 * P_words + 6 * L_in`). -/
def cellBareissScratchWords (L_in P_words : Nat) : Nat :=
  13 + 2 * L_in + divWorkWords L_in P_words

/-- Proven RV64IM cycle upper bound for `cellLayout64ToCholeskyCode`. -/
def cellBareissCyc (k L_in P_words L_D L_MU : Nat) : Nat :=
  45 + k * (42 + 2 * digit32UnpackCyc L_in + divRoundSCyc L_in P_words L_D) +
    k * k * (65 + 8 * L_MU + 2 * digit32UnpackCyc L_in + divRoundSCyc L_in P_words L_MU)

-- =====================================================================
-- Section 2: Configuration, Addressing & Slice Extractors
-- =====================================================================

/-- Memory configuration for `cellLayout64ToCholeskyCode`. -/
structure CellBareissCfg where
  n          : Nat
  a          : Nat
  k          : Nat
  L_in       : Nat
  P_words    : Nat
  L_D        : Nat
  L_MU       : Nat
  det_base   : Nat
  det_stride : Nat
  det_cap    : Nat
  nu_base    : Nat
  nu_stride  : Nat
  nu_cap     : Nat
  D_out      : Nat
  MU_out     : Nat
  scratch    : Nat
  desc_ptr   : Nat

def CellBareissCfg.detPtr (c : CellBareissCfg) (r : Nat) : Nat :=
  c.det_base + r * c.det_stride

def CellBareissCfg.nuPtr (c : CellBareissCfg) (r col : Nat) : Nat :=
  c.nu_base + (r * c.n + col) * c.nu_stride

def CellBareissCfg.dOutPtr (c : CellBareissCfg) (i : Nat) : Nat :=
  c.D_out + 8 * (i * c.L_D)

def CellBareissCfg.muOutPtr (c : CellBareissCfg) (r col : Nat) : Nat :=
  c.MU_out + 8 * ((r * c.k + col) * c.L_MU)

def CellBareissCfg.tmpNumPtr (c : CellBareissCfg) : Nat :=
  c.scratch + 104

def CellBareissCfg.tmpDenPtr (c : CellBareissCfg) : Nat :=
  c.scratch + 104 + 8 * c.L_in

def CellBareissCfg.divWorkPtr (c : CellBareissCfg) : Nat :=
  c.scratch + 104 + 16 * c.L_in

def CellBareissCfg.ModRange (c : CellBareissCfg) (addr : Nat) : Prop :=
  InRange addr c.D_out (c.D_out + 8 * (c.k * c.L_D)) ∨
  InRange addr c.MU_out (c.MU_out + 8 * (c.k * c.k * c.L_MU)) ∨
  InRange addr c.scratch (c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words)

/-- Descriptor table matching the 14-word ABI at `c.desc_ptr`. -/
def CellBareissCfg.DescMatches (c : CellBareissCfg) (s : State) : Prop :=
  rdW s (c.desc_ptr + 0)   = BitVec.ofNat 64 c.n ∧
  rdW s (c.desc_ptr + 8)   = BitVec.ofNat 64 c.a ∧
  rdW s (c.desc_ptr + 16)  = BitVec.ofNat 64 c.k ∧
  rdW s (c.desc_ptr + 24)  = BitVec.ofNat 64 c.L_in ∧
  rdW s (c.desc_ptr + 32)  = BitVec.ofNat 64 c.P_words ∧
  rdW s (c.desc_ptr + 40)  = BitVec.ofNat 64 c.L_D ∧
  rdW s (c.desc_ptr + 48)  = BitVec.ofNat 64 c.L_MU ∧
  rdW s (c.desc_ptr + 56)  = BitVec.ofNat 64 c.det_base ∧
  rdW s (c.desc_ptr + 64)  = BitVec.ofNat 64 c.det_stride ∧
  rdW s (c.desc_ptr + 72)  = BitVec.ofNat 64 c.nu_base ∧
  rdW s (c.desc_ptr + 80)  = BitVec.ofNat 64 c.nu_stride ∧
  rdW s (c.desc_ptr + 88)  = BitVec.ofNat 64 c.D_out ∧
  rdW s (c.desc_ptr + 96)  = BitVec.ofNat 64 c.MU_out ∧
  rdW s (c.desc_ptr + 104) = BitVec.ofNat 64 c.scratch

/-- Complete memory/validity preconditions for `cellLayout64ToCholeskyCode`. -/
structure CellBareissCfg.Ok (c : CellBareissCfg) (regions : MemoryRegions)
    (image : Image) (s0 : State) : Prop where
  hak       : c.a + c.k ≤ c.n
  hLin_pos  : 1 ≤ c.L_in
  hLD_pos   : 1 ≤ c.L_D
  hLMU_pos  : 1 ≤ c.L_MU
  hL_bnd    : c.L_in + c.P_words + c.L_D + c.L_MU < 2 ^ 20
  hk_bnd    : c.n < 2 ^ 20
  hdesc     : BufOk regions image c.desc_ptr 14 false
  hDout     : BufOk regions image c.D_out (c.k * c.L_D) true
  hMUout    : BufOk regions image c.MU_out (c.k * c.k * c.L_MU) true
  hscratch  : BufOk regions image c.scratch (cellBareissScratchWords c.L_in c.P_words) true
  hdisj_DM  : c.D_out + 8 * (c.k * c.L_D) ≤ c.MU_out ∨ c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.D_out
  hdisj_DS  : c.D_out + 8 * (c.k * c.L_D) ≤ c.scratch ∨ c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.D_out
  hdisj_MS  : c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.scratch ∨ c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.MU_out
  hdisj_dD  : c.desc_ptr + 112 ≤ c.D_out ∨ c.D_out + 8 * (c.k * c.L_D) ≤ c.desc_ptr
  hdisj_dM  : c.desc_ptr + 112 ≤ c.MU_out ∨ c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.desc_ptr
  hdisj_dS  : c.desc_ptr + 112 ≤ c.scratch ∨ c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.desc_ptr
  hdet_buf  : ∀ r, r ≤ c.k → Digit32CellBufOk regions image (c.detPtr (c.a + r)) c.det_cap
  hdet_val  : ∀ r, r ≤ c.k → Digit32CellValid s0 (c.detPtr (c.a + r)) c.det_cap
  hdet_len  : ∀ r, r ≤ c.k → cellUsedLen s0 (c.detPtr (c.a + r)) ≤ 2 * c.L_in
  hdet_pos  : ∀ r, r ≤ c.k → 0 < cellIntVal s0 (c.detPtr (c.a + r))
  hdet_hi   : ∀ r, r ≤ c.k → cellIntVal s0 (c.detPtr (c.a + r)) < (2 ^ (64 * c.L_in - 1) : Int)
  hdet_disj_D : ∀ r, r ≤ c.k → c.D_out + 8 * (c.k * c.L_D) ≤ c.detPtr (c.a + r) - 16 ∨
      c.detPtr (c.a + r) + 8 * c.det_cap ≤ c.D_out
  hdet_disj_M : ∀ r, r ≤ c.k → c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.detPtr (c.a + r) - 16 ∨
      c.detPtr (c.a + r) + 8 * c.det_cap ≤ c.MU_out
  hdet_disj_S : ∀ r, r ≤ c.k → c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.detPtr (c.a + r) - 16 ∨
      c.detPtr (c.a + r) + 8 * c.det_cap ≤ c.scratch
  hnu_buf   : ∀ i j, j < i → i < c.k → Digit32CellBufOk regions image (c.nuPtr (c.a + i) (c.a + j)) c.nu_cap
  hnu_val   : ∀ i j, j < i → i < c.k → Digit32CellValid s0 (c.nuPtr (c.a + i) (c.a + j)) c.nu_cap
  hnu_len   : ∀ i j, j < i → i < c.k → cellUsedLen s0 (c.nuPtr (c.a + i) (c.a + j)) ≤ 2 * c.L_in
  hnu_lo    : ∀ i j, j < i → i < c.k → -(2 ^ (64 * c.L_in - 1) : Int) ≤ cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j))
  hnu_hi    : ∀ i j, j < i → i < c.k → cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)) < (2 ^ (64 * c.L_in - 1) : Int)
  hnu_disj_D : ∀ i j, j < i → i < c.k → c.D_out + 8 * (c.k * c.L_D) ≤ c.nuPtr (c.a + i) (c.a + j) - 16 ∨
      c.nuPtr (c.a + i) (c.a + j) + 8 * c.nu_cap ≤ c.D_out
  hnu_disj_M : ∀ i j, j < i → i < c.k → c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.nuPtr (c.a + i) (c.a + j) - 16 ∨
      c.nuPtr (c.a + i) (c.a + j) + 8 * c.nu_cap ≤ c.MU_out
  hnu_disj_S : ∀ i j, j < i → i < c.k →
      c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.nuPtr (c.a + i) (c.a + j) - 16 ∨
      c.nuPtr (c.a + i) (c.a + j) + 8 * c.nu_cap ≤ c.scratch
  hfit_D    : ∀ i, i < c.k →
      bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs
        (cellIntVal s0 (c.detPtr (c.a + i))).natAbs < 2 ^ (64 * c.L_D)
  hfit_MU   : ∀ i j, j < i → i < c.k →
      bareissRoundU c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j))).natAbs
        (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs < 2 ^ (64 * c.L_MU - 1)

theorem cb_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem cb_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem bv64_shl4 {x : Nat} (hx : x < 2 ^ 60) :
    BitVec.ofNat 64 x <<< (4#6).toNat = BitVec.ofNat 64 (16 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  change (x <<< 4) % 2 ^ 64 = 16 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem getU_eq_natAbs_of_getS_nonneg {s : State} {ptr L : Nat}
    (hnn : 0 ≤ getS s ptr L) :
    getU s ptr L = (getS s ptr L).natAbs ∧ getU s ptr L < 2 ^ (64 * L - 1) := by
  unfold getS at hnn ⊢; dsimp only at hnn ⊢
  have hlt := getU_lt s ptr L
  by_cases h : getU s ptr L < 2 ^ (64 * L - 1)
  · simp only [h, ↓reduceIte] at hnn ⊢; exact ⟨(Int.natAbs_natCast _).symm, trivial⟩
  · simp only [h, ↓reduceIte] at hnn; omega

theorem mu_slot_disj {muBase k L r1 c1 r2 c2 : Nat}
    (hc1 : c1 < k) (hc2 : c2 < k) (hne : r1 ≠ r2 ∨ c1 ≠ c2) :
    (muBase + 8 * ((r1 * k + c1) * L)) + 8 * L ≤ muBase + 8 * ((r2 * k + c2) * L) ∨
    (muBase + 8 * ((r2 * k + c2) * L)) + 8 * L ≤ muBase + 8 * ((r1 * k + c1) * L) := by
  have hidx_ne : r1 * k + c1 ≠ r2 * k + c2 := by
    intro heq
    have hq := congrArg (· / k) heq
    have hr := congrArg (· % k) heq
    have hk : 0 < k := by omega
    rw [Nat.mul_comm r1 k, Nat.mul_comm r2 k, Nat.mul_add_div hk, Nat.mul_add_div hk,
        Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2, Nat.add_zero, Nat.add_zero] at hq
    rw [Nat.mul_comm r1 k, Nat.mul_comm r2 k, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hr
    rcases hne with h | h <;> exact h (by assumption)
  rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
  · left
    have : (r1 * k + c1) * L + L ≤ (r2 * k + c2) * L := by nlinarith
    omega
  · right
    have : (r2 * k + c2) * L + L ≤ (r1 * k + c1) * L := by nlinarith
    omega

theorem cbSlice_body {image : Image} {base : Nat}
    (h : SliceAt image base cellLayout64ToCholeskyCode) :
    SliceAt image base cellLayout64ToCholeskyBodyCode :=
  jalrWrap_body h.left.left

theorem cbSlice_p1 {image : Image} {base : Nat}
    (h : SliceAt image base cellLayout64ToCholeskyCode) :
    SliceAt image base cbBodyPart1 :=
  (cbSlice_body h).left

theorem cbSlice_p2 {image : Image} {base : Nat}
    (h : SliceAt image base cellLayout64ToCholeskyCode) :
    SliceAt image (base + 61) cbBodyPart2 := by
  have hr := (cbSlice_body h).right
  rwa [cbBodyPart1_length] at hr

theorem cbSlice_ret {image : Image} {base : Nat}
    (h : SliceAt image base cellLayout64ToCholeskyCode) :
    SliceAt image (base + 131) [.base (.JALR .x0 .x1 (0 : BitVec 12))] :=
  jalrWrap_ret h.left.left

theorem cbSlice_unpack {image : Image} {base : Nat}
    (h : SliceAt image base cellLayout64ToCholeskyCode) :
    SliceAt image (base + cbOffUnpack) digit32UnpackCode := by
  have hr := h.left.right
  have heq : base + (jalrWrapCode cellLayout64ToCholeskyBodyCode).length = base + cbOffUnpack := by
    simp only [jalrWrapCode, List.length_append, List.length_singleton,
      cellLayout64ToCholeskyBodyCode_length, cbOffUnpack]
  rwa [heq] at hr

theorem cbSlice_div {image : Image} {base : Nat}
    (h : SliceAt image base cellLayout64ToCholeskyCode) :
    SliceAt image (base + cbOffDiv) bareissDivRoundSCode := by
  have hr := h.right
  have heq : base + (jalrWrapCode cellLayout64ToCholeskyBodyCode ++ digit32UnpackCode).length =
      base + cbOffDiv := by
    simp only [jalrWrapCode, List.length_append, List.length_singleton,
      cellLayout64ToCholeskyBodyCode_length, digit32UnpackCode_length, cbOffDiv]
  rwa [heq] at hr

theorem cbSlice_copy {image : Image} {base : Nat}
    (h : SliceAt image base cellLayout64ToCholeskyCode) :
    SliceAt image (base + cbOffCopy) biCopyCode := by
  have hd := divSlice_copy (cbSlice_div h)
  have heq : base + cbOffDiv + divOffCopy = base + cbOffCopy := by
    unfold cbOffCopy; omega
  rwa [heq] at hd

-- =====================================================================
-- Section 3: Context & Loop Invariant for `cellLayout64ToCholeskyBodyCode`
-- =====================================================================

structure CBCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : CellBareissCfg) (s0 : State) : Prop where
  hsl   : SliceAt image base cellLayout64ToCholeskyCode
  hok   : c.Ok regions image s0
  hdesc : c.DescMatches s0
  hbase : 0x1000 + 4 * (base + 411) < 2 ^ 64

structure CBInv (c : CellBareissCfg) (s0 st : State) : Prop where
  hs0   : st.getReg .x8  = BitVec.ofNat 64 c.desc_ptr
  hs1   : st.getReg .x9  = BitVec.ofNat 64 c.scratch
  hs2   : st.getReg .x18 = BitVec.ofNat 64 c.n
  hs3   : st.getReg .x19 = BitVec.ofNat 64 c.a
  hs4   : st.getReg .x20 = BitVec.ofNat 64 c.k
  hs5   : st.getReg .x21 = BitVec.ofNat 64 c.L_in
  hs6   : st.getReg .x22 = BitVec.ofNat 64 c.P_words
  hs7   : st.getReg .x23 = BitVec.ofNat 64 c.L_D
  hs8   : st.getReg .x24 = BitVec.ofNat 64 c.L_MU
  hs9   : st.getReg .x25 = BitVec.ofNat 64 c.divWorkPtr
  hsave : rdW st (c.scratch + 0)  = s0.getReg .x1  ∧ rdW st (c.scratch + 8)  = s0.getReg .x8  ∧
          rdW st (c.scratch + 16) = s0.getReg .x9  ∧ rdW st (c.scratch + 24) = s0.getReg .x18 ∧
          rdW st (c.scratch + 32) = s0.getReg .x19 ∧ rdW st (c.scratch + 40) = s0.getReg .x20 ∧
          rdW st (c.scratch + 48) = s0.getReg .x21 ∧ rdW st (c.scratch + 56) = s0.getReg .x22 ∧
          rdW st (c.scratch + 64) = s0.getReg .x23 ∧ rdW st (c.scratch + 72) = s0.getReg .x24 ∧
          rdW st (c.scratch + 80) = s0.getReg .x25 ∧ rdW st (c.scratch + 88) = s0.getReg .x26 ∧
          rdW st (c.scratch + 96) = s0.getReg .x27
  hmem  : MemExcept s0 st c.ModRange

theorem CBInv.desc_eq {regions image base c s0 st}
    (ctx : CBCtx regions image base c s0) (hinv : CBInv c s0 st) :
    c.DescMatches st := by
  have hr : ∀ i, i < 14 → rdW st (c.desc_ptr + 8 * i) = rdW s0 (c.desc_ptr + 8 * i) := fun i hi =>
    hinv.hmem.rdW_eq (by have := ctx.hok.hdesc.lt_pow64; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases ctx.hok.hdisj_dD with h | h <;> omega
      · rcases ctx.hok.hdisj_dM with h | h <;> omega
      · rcases ctx.hok.hdisj_dS with h | h <;> omega)
  exact ⟨(hr 0 (by decide)).trans ctx.hdesc.1, (hr 1 (by decide)).trans ctx.hdesc.2.1,
    (hr 2 (by decide)).trans ctx.hdesc.2.2.1, (hr 3 (by decide)).trans ctx.hdesc.2.2.2.1,
    (hr 4 (by decide)).trans ctx.hdesc.2.2.2.2.1, (hr 5 (by decide)).trans ctx.hdesc.2.2.2.2.2.1,
    (hr 6 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1, (hr 7 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.1,
    (hr 8 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.1, (hr 9 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.1,
    (hr 10 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.1, (hr 11 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.2.1,
    (hr 12 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.2.2.1, (hr 13 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem CBInv.det_valid_eq {regions image base c s0 st}
    (ctx : CBCtx regions image base c s0) (hinv : CBInv c s0 st) {r : Nat} (hr : r ≤ c.k) :
    Digit32CellValid st (c.detPtr (c.a + r)) c.det_cap ∧
    cellUsedLen st (c.detPtr (c.a + r)) = cellUsedLen s0 (c.detPtr (c.a + r)) ∧
    cellIntVal st (c.detPtr (c.a + r)) = cellIntVal s0 (c.detPtr (c.a + r)) := by
  have hb := ctx.hok.hdet_buf r hr
  have hv := ctx.hok.hdet_val r hr
  have hge := hb.1
  have hlt := hb.2.lt_pow64
  have hword : ∀ a, c.detPtr (c.a + r) - 16 ≤ a → a < c.detPtr (c.a + r) + 8 * c.det_cap →
      rdW st a = rdW s0 a := fun a ha1 ha2 =>
    hinv.hmem.rdW_eq (by omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases ctx.hok.hdet_disj_D r hr with h | h <;> omega
      · rcases ctx.hok.hdet_disj_M r hr with h | h <;> omega
      · rcases ctx.hok.hdet_disj_S r hr with h | h <;> omega)
  have hh1 : rdW st (c.detPtr (c.a + r) - 16) = rdW s0 (c.detPtr (c.a + r) - 16) :=
    hword _ le_rfl (by omega)
  have hh2 : rdW st (c.detPtr (c.a + r) - 8) = rdW s0 (c.detPtr (c.a + r) - 8) :=
    hword _ (by omega) (by omega)
  have hulen : cellUsedLen st (c.detPtr (c.a + r)) = cellUsedLen s0 (c.detPtr (c.a + r)) := by
    unfold cellUsedLen; rw [hh1]
  have hdig : ∀ i, i < cellUsedLen s0 (c.detPtr (c.a + r)) →
      rdW st (c.detPtr (c.a + r) + 8 * i) = rdW s0 (c.detPtr (c.a + r) + 8 * i) := fun i hi =>
    hword _ (by omega) (by have := hv.hlen_le; omega)
  exact ⟨⟨hv.hptr_ge, hulen ▸ hv.hlen_pos, hulen ▸ hv.hlen_le,
    fun i hi => by rw [hulen] at hi; rw [hdig i hi]; exact hv.hdigits i hi,
    hh2 ▸ hv.hsign_bit⟩,
    hulen, cellIntVal_congr ⟨hh1, hh2⟩ hdig⟩

theorem CBInv.nu_valid_eq {regions image base c s0 st}
    (ctx : CBCtx regions image base c s0) (hinv : CBInv c s0 st) {i j : Nat} (hj : j < i) (hi : i < c.k) :
    Digit32CellValid st (c.nuPtr (c.a + i) (c.a + j)) c.nu_cap ∧
    cellUsedLen st (c.nuPtr (c.a + i) (c.a + j)) = cellUsedLen s0 (c.nuPtr (c.a + i) (c.a + j)) ∧
    cellIntVal st (c.nuPtr (c.a + i) (c.a + j)) = cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)) := by
  have hb := ctx.hok.hnu_buf i j hj hi
  have hv := ctx.hok.hnu_val i j hj hi
  have hge := hb.1
  have hlt := hb.2.lt_pow64
  have hword : ∀ a, c.nuPtr (c.a + i) (c.a + j) - 16 ≤ a →
      a < c.nuPtr (c.a + i) (c.a + j) + 8 * c.nu_cap → rdW st a = rdW s0 a := fun a ha1 ha2 =>
    hinv.hmem.rdW_eq (by omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases ctx.hok.hnu_disj_D i j hj hi with h | h <;> omega
      · rcases ctx.hok.hnu_disj_M i j hj hi with h | h <;> omega
      · rcases ctx.hok.hnu_disj_S i j hj hi with h | h <;> omega)
  have hh1 : rdW st (c.nuPtr (c.a + i) (c.a + j) - 16) = rdW s0 (c.nuPtr (c.a + i) (c.a + j) - 16) :=
    hword _ le_rfl (by omega)
  have hh2 : rdW st (c.nuPtr (c.a + i) (c.a + j) - 8) = rdW s0 (c.nuPtr (c.a + i) (c.a + j) - 8) :=
    hword _ (by omega) (by omega)
  have hulen : cellUsedLen st (c.nuPtr (c.a + i) (c.a + j)) = cellUsedLen s0 (c.nuPtr (c.a + i) (c.a + j)) := by
    unfold cellUsedLen; rw [hh1]
  have hdig : ∀ q, q < cellUsedLen s0 (c.nuPtr (c.a + i) (c.a + j)) →
      rdW st (c.nuPtr (c.a + i) (c.a + j) + 8 * q) = rdW s0 (c.nuPtr (c.a + i) (c.a + j) + 8 * q) := fun q hq =>
    hword _ (by omega) (by have := hv.hlen_le; omega)
  exact ⟨⟨hv.hptr_ge, hulen ▸ hv.hlen_pos, hulen ▸ hv.hlen_le,
    fun q hq => by rw [hulen] at hq; rw [hdig q hq]; exact hv.hdigits q hq,
    hh2 ▸ hv.hsign_bit⟩,
    hulen, cellIntVal_congr ⟨hh1, hh2⟩ hdig⟩

theorem CBInv.preserve {c s0 st1 st2} (hinv : CBInv c s0 st1)
    (hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x26 → r ≠ .x27 → st2.getReg r = st1.getReg r)
    (hsave_eq : ∀ q, q < 13 → rdW st2 (c.scratch + 8 * q) = rdW st1 (c.scratch + 8 * q))
    (hstep_mem : MemExcept st1 st2 c.ModRange) :
    CBInv c s0 st2 :=
  { hs0  := (hcs .x8  (by decide) (by decide) (by decide) (by decide)).trans hinv.hs0
    hs1  := (hcs .x9  (by decide) (by decide) (by decide) (by decide)).trans hinv.hs1
    hs2  := (hcs .x18 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs2
    hs3  := (hcs .x19 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs3
    hs4  := (hcs .x20 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs4
    hs5  := (hcs .x21 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs5
    hs6  := (hcs .x22 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs6
    hs7  := (hcs .x23 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs7
    hs8  := (hcs .x24 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs8
    hs9  := (hcs .x25 (by decide) (by decide) (by decide) (by decide)).trans hinv.hs9
    hsave := ⟨(hsave_eq 0 (by decide)).trans hinv.hsave.1,
      (hsave_eq 1 (by decide)).trans hinv.hsave.2.1,
      (hsave_eq 2 (by decide)).trans hinv.hsave.2.2.1,
      (hsave_eq 3 (by decide)).trans hinv.hsave.2.2.2.1,
      (hsave_eq 4 (by decide)).trans hinv.hsave.2.2.2.2.1,
      (hsave_eq 5 (by decide)).trans hinv.hsave.2.2.2.2.2.1,
      (hsave_eq 6 (by decide)).trans hinv.hsave.2.2.2.2.2.2.1,
      (hsave_eq 7 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.1,
      (hsave_eq 8 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.1,
      (hsave_eq 9 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2.1,
      (hsave_eq 10 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2.2.1,
      (hsave_eq 11 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2.2.2.1,
      (hsave_eq 12 (by decide)).trans hinv.hsave.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hmem := hinv.hmem.trans hstep_mem }

theorem CBCtx.buf_tmpNum {regions image base c s0} (ctx : CBCtx regions image base c s0) :
    BufOk regions image c.tmpNumPtr c.L_in true := by
  have h := ctx.hok.hscratch.sub (off := 13) (n := c.L_in)
    (by unfold cellBareissScratchWords divWorkWords; omega)
  exact h

theorem CBCtx.buf_tmpDen {regions image base c s0} (ctx : CBCtx regions image base c s0) :
    BufOk regions image c.tmpDenPtr c.L_in true := by
  have h := ctx.hok.hscratch.sub (off := 13 + c.L_in) (n := c.L_in)
    (by unfold cellBareissScratchWords divWorkWords; omega)
  have heq : c.scratch + 8 * (13 + c.L_in) = c.tmpDenPtr := by
    unfold CellBareissCfg.tmpDenPtr; omega
  rwa [heq] at h

theorem CBCtx.buf_divWork {regions image base c s0} (ctx : CBCtx regions image base c s0) :
    BufOk regions image c.divWorkPtr (divWorkWords c.L_in c.P_words) true := by
  have h := ctx.hok.hscratch.sub (off := 13 + 2 * c.L_in) (n := divWorkWords c.L_in c.P_words)
    (by unfold cellBareissScratchWords; omega)
  have heq : c.scratch + 8 * (13 + 2 * c.L_in) = c.divWorkPtr := by
    unfold CellBareissCfg.divWorkPtr; omega
  rwa [heq] at h

theorem CBCtx.buf_dOut {regions image base c s0} (ctx : CBCtx regions image base c s0)
    {i : Nat} (hi : i < c.k) :
    BufOk regions image (c.dOutPtr i) c.L_D true :=
  ctx.hok.hDout.sub (off := i * c.L_D) (n := c.L_D) (by nlinarith)

theorem CBCtx.buf_muOut {regions image base c s0} (ctx : CBCtx regions image base c s0)
    {r col : Nat} (hr : r < c.k) (hcol : col < c.k) :
    BufOk regions image (c.muOutPtr r col) c.L_MU true := by
  have hidx : r * c.k + col + 1 ≤ c.k * c.k := by nlinarith
  exact ctx.hok.hMUout.sub (off := (r * c.k + col) * c.L_MU) (n := c.L_MU) (by nlinarith)

-- =====================================================================
-- Section 4: Chunked Proofs (Prologue, D Loop, MU Loop, Epilogue)
-- =====================================================================

/-- Part 1a (`0..15`, 16 steps): load `scratch_ptr`, save `ra, s0..s11`, set `s0 = desc, s1 = scratch`. -/
theorem cb_prologue_save {regions image base c s0}
    (ctx : CBCtx regions image base c s0)
    (hpc : s0.pc = pcAt base) (h10 : s0.getReg .x10 = BitVec.ofNat 64 c.desc_ptr) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 16 16 ∧
      s1.pc = pcAt (base + 16) ∧ MemOnlyIn s0 s1 c.scratch (c.scratch + 104) ∧
      s1.getReg .x8 = BitVec.ofNat 64 c.desc_ptr ∧ s1.getReg .x9 = BitVec.ofNat 64 c.scratch ∧
      (rdW s1 (c.scratch + 0)  = s0.getReg .x1  ∧ rdW s1 (c.scratch + 8)  = s0.getReg .x8  ∧
       rdW s1 (c.scratch + 16) = s0.getReg .x9  ∧ rdW s1 (c.scratch + 24) = s0.getReg .x18 ∧
       rdW s1 (c.scratch + 32) = s0.getReg .x19 ∧ rdW s1 (c.scratch + 40) = s0.getReg .x20 ∧
       rdW s1 (c.scratch + 48) = s0.getReg .x21 ∧ rdW s1 (c.scratch + 56) = s0.getReg .x22 ∧
       rdW s1 (c.scratch + 64) = s0.getReg .x23 ∧ rdW s1 (c.scratch + 72) = s0.getReg .x24 ∧
       rdW s1 (c.scratch + 80) = s0.getReg .x25 ∧ rdW s1 (c.scratch + 88) = s0.getReg .x26 ∧
       rdW s1 (c.scratch + 96) = s0.getReg .x27) := by
  have hsl := cbSlice_p1 ctx.hsl
  have hsd_addr : ∀ (q : Nat) (hq : q < 13),
      BitVec.ofNat 64 c.scratch + signExtend12 (BitVec.ofNat 12 (8 * q)) =
        BitVec.ofNat 64 (c.scratch + 8 * q) := fun q hq => bv64_add_sext12_nat (by omega)
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨u0, r0, hp0, hm0, hx5_0, hr0⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 ctx.hok.hdesc (i := 13) (by decide)
    (by rw [h10]; exact bv64_add_sext12_nat (off := 104) (by decide)) (by decide)
  have hx5_v : u0.getReg .x5 = BitVec.ofNat 64 c.scratch := hx5_0.trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs_n : 13 ≤ cellBareissScratchWords c.L_in c.P_words := by unfold cellBareissScratchWords; omega
  obtain ⟨u1, r1, hp1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp0) hp0 ctx.hok.hscratch (i := 0) (by omega) (by rw [hx5_v]; exact hsd_addr 0 (by decide))
  obtain ⟨u2, r2, hp2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp1) hp1 ctx.hok.hscratch (i := 1) (by omega) (by rw [hr1 .x5, hx5_v]; exact hsd_addr 1 (by decide))
  obtain ⟨u3, r3, hp3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp2) hp2 ctx.hok.hscratch (i := 2) (by omega) (by rw [hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 2 (by decide))
  obtain ⟨u4, r4, hp4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp3) hp3 ctx.hok.hscratch (i := 3) (by omega) (by rw [hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 3 (by decide))
  obtain ⟨u5, r5, hp5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp4) hp4 ctx.hok.hscratch (i := 4) (by omega) (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 4 (by decide))
  obtain ⟨u6, r6, hp6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp5) hp5 ctx.hok.hscratch (i := 5) (by omega) (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 5 (by decide))
  obtain ⟨u7, r7, hp7, hw7, hf7, hr7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp6) hp6 ctx.hok.hscratch (i := 6) (by omega) (by rw [hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 6 (by decide))
  obtain ⟨u8, r8, hp8, hw8, hf8, hr8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp7) hp7 ctx.hok.hscratch (i := 7) (by omega) (by rw [hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 7 (by decide))
  obtain ⟨u9, r9, hp9, hw9, hf9, hr9⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp8) hp8 ctx.hok.hscratch (i := 8) (by omega) (by rw [hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 8 (by decide))
  obtain ⟨u10, r10, hp10, hw10, hf10, hr10⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp9) hp9 ctx.hok.hscratch (i := 9) (by omega) (by rw [hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 9 (by decide))
  obtain ⟨u11, r11, hp11, hw11, hf11, hr11⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp10) hp10 ctx.hok.hscratch (i := 10) (by omega) (by rw [hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 10 (by decide))
  obtain ⟨u12, r12, hp12, hw12, hf12, hr12⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp11) hp11 ctx.hok.hscratch (i := 11) (by omega) (by rw [hr11 .x5, hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 11 (by decide))
  obtain ⟨u13, r13, hp13, hw13, hf13, hr13⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp12) hp12 ctx.hok.hscratch (i := 12) (by omega) (by rw [hr12 .x5, hr11 .x5, hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, hx5_v]; exact hsd_addr 12 (by decide))
  have hr_u13 : ∀ r, u13.getReg r = u0.getReg r := fun r =>
    (hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))))))))))
  obtain ⟨v1, rv1, hpv1, hmv1, hx8_1, hrv1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp13) hp13 (by decide)
  obtain ⟨v2, rv2, hpv2, hmv2, hx9_2, hrv2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpv1) hpv1 (by decide)
  have hm_v2 : v2.mem = u13.mem := hmv2.trans hmv1
  have hmem : MemOnlyIn s0 v2 c.scratch (c.scratch + 104) := fun a ha hd => by
    rw [show rdW v2 a = rdW u13 a by unfold rdW MachineState.getMem; rw [hm_v2]]
    rw [hf13 a ha (by omega), hf12 a ha (by omega), hf11 a ha (by omega), hf10 a ha (by omega),
        hf9 a ha (by omega), hf8 a ha (by omega), hf7 a ha (by omega), hf6 a ha (by omega),
        hf5 a ha (by omega), hf4 a ha (by omega), hf3 a ha (by omega), hf2 a ha (by omega),
        hf1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hm0]
  have hsv : ∀ a, rdW v2 a = rdW u13 a := fun a => by unfold rdW MachineState.getMem; rw [hm_v2]
  have r_all : GuardedRuns regions image s0 v2 16 16 :=
    (((((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo rv1).thenDo rv2)
  have hlt_sc : c.scratch + 104 ≤ 2 ^ 64 := by have := ctx.hok.hscratch.lt_pow64; dsimp only [cellBareissScratchWords, divWorkWords] at *; omega
  refine ⟨v2, r_all, hpv2, hmem,
    (hrv2 .x8 (by decide)).trans (hx8_1.trans ((hr_u13 .x10).trans ((hr0 .x10 (by decide)).trans h10))),
    hx9_2.trans ((hrv1 .x5 (by decide)).trans ((hr_u13 .x5).trans hx5_v)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show c.scratch + 0 = c.scratch + 8 * 0 by omega, hw1, hr0 .x1 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show c.scratch + 8 = c.scratch + 8 * 1 by omega, hw2, hr1 .x8, hr0 .x8 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show c.scratch + 16 = c.scratch + 8 * 2 by omega, hw3, hr2 .x9, hr1 .x9, hr0 .x9 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), show c.scratch + 24 = c.scratch + 8 * 3 by omega, hw4, hr3 .x18, hr2 .x18, hr1 .x18, hr0 .x18 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), show c.scratch + 32 = c.scratch + 8 * 4 by omega, hw5, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19, hr0 .x19 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), show c.scratch + 40 = c.scratch + 8 * 5 by omega, hw6, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20, hr0 .x20 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show c.scratch + 48 = c.scratch + 8 * 6 by omega, hw7, hr6 .x21, hr5 .x21, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hr0 .x21 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), show c.scratch + 56 = c.scratch + 8 * 7 by omega, hw8, hr7 .x22, hr6 .x22, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hr0 .x22 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), show c.scratch + 64 = c.scratch + 8 * 8 by omega, hw9, hr8 .x23, hr7 .x23, hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23, hr0 .x23 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), show c.scratch + 72 = c.scratch + 8 * 9 by omega, hw10, hr9 .x24, hr8 .x24, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24, hr0 .x24 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), hf12 _ (by omega) (by omega), show c.scratch + 80 = c.scratch + 8 * 10 by omega, hw11, hr10 .x25, hr9 .x25, hr8 .x25, hr7 .x25, hr6 .x25, hr5 .x25, hr4 .x25, hr3 .x25, hr2 .x25, hr1 .x25, hr0 .x25 (by decide)]
  · rw [hsv, hf13 _ (by omega) (by omega), show c.scratch + 88 = c.scratch + 8 * 11 by omega, hw12, hr11 .x26, hr10 .x26, hr9 .x26, hr8 .x26, hr7 .x26, hr6 .x26, hr5 .x26, hr4 .x26, hr3 .x26, hr2 .x26, hr1 .x26, hr0 .x26 (by decide)]
  · rw [hsv, show c.scratch + 96 = c.scratch + 8 * 12 by omega, hw13, hr12 .x27, hr11 .x27, hr10 .x27, hr9 .x27, hr8 .x27, hr7 .x27, hr6 .x27, hr5 .x27, hr4 .x27, hr3 .x27, hr2 .x27, hr1 .x27, hr0 .x27 (by decide)]

/-- Part 1b (`16..26`, 10 steps): load `n, a, k, L_in, P_words, L_D, L_MU` and compute `s9 = divWorkPtr`. -/
theorem cb_prologue_load {regions image base c s0 s1}
    (ctx : CBCtx regions image base c s0)
    (hpc : s1.pc = pcAt (base + 16)) (hm1 : MemOnlyIn s0 s1 c.scratch (c.scratch + 104))
    (hs0 : s1.getReg .x8 = BitVec.ofNat 64 c.desc_ptr) (hs1 : s1.getReg .x9 = BitVec.ofNat 64 c.scratch)
    (hsave : rdW s1 (c.scratch + 0)  = s0.getReg .x1  ∧ rdW s1 (c.scratch + 8)  = s0.getReg .x8  ∧
             rdW s1 (c.scratch + 16) = s0.getReg .x9  ∧ rdW s1 (c.scratch + 24) = s0.getReg .x18 ∧
             rdW s1 (c.scratch + 32) = s0.getReg .x19 ∧ rdW s1 (c.scratch + 40) = s0.getReg .x20 ∧
             rdW s1 (c.scratch + 48) = s0.getReg .x21 ∧ rdW s1 (c.scratch + 56) = s0.getReg .x22 ∧
             rdW s1 (c.scratch + 64) = s0.getReg .x23 ∧ rdW s1 (c.scratch + 72) = s0.getReg .x24 ∧
             rdW s1 (c.scratch + 80) = s0.getReg .x25 ∧ rdW s1 (c.scratch + 88) = s0.getReg .x26 ∧
             rdW s1 (c.scratch + 96) = s0.getReg .x27) :
    ∃ s2 : State, GuardedRuns regions image s1 s2 10 10 ∧
      s2.pc = pcAt (base + 26) ∧ s2.mem = s1.mem ∧ CBInv c s0 s2 := by
  have hsl := cbSlice_p1 ctx.hsl
  have hld_addr : ∀ (q : Nat) (hq : q < 7),
      BitVec.ofNat 64 c.desc_ptr + signExtend12 (BitVec.ofNat 12 (8 * q)) =
        BitVec.ofNat 64 (c.desc_ptr + 8 * q) := fun q hq => bv64_add_sext12_nat (by omega)
  have hdesc1 : ∀ q, q < 7 → rdW s1 (c.desc_ptr + 8 * q) = rdW s0 (c.desc_ptr + 8 * q) := fun q hq =>
    hm1.rdW_eq (by have := ctx.hok.hdesc.lt_pow64; omega)
      (by rcases ctx.hok.hdisj_dS with h | h <;> (try dsimp only [cellBareissScratchWords, divWorkWords] at h) <;> omega)
  obtain ⟨u1, r1, hp1, hm_1, hx18, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpc) hpc ctx.hok.hdesc (i := 0) (by decide) (by rw [hs0]; exact hld_addr 0 (by decide)) (by decide)
  obtain ⟨u2, r2, hp2, hm_2, hx19, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hp1) hp1 ctx.hok.hdesc (i := 1) (by decide) (by rw [hr1 .x8 (by decide), hs0]; exact hld_addr 1 (by decide)) (by decide)
  obtain ⟨u3, r3, hp3, hm_3, hx20, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hp2) hp2 ctx.hok.hdesc (i := 2) (by decide) (by rw [hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 2 (by decide)) (by decide)
  obtain ⟨u4, r4, hp4, hm_4, hx21, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hp3) hp3 ctx.hok.hdesc (i := 3) (by decide) (by rw [hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 3 (by decide)) (by decide)
  obtain ⟨u5, r5, hp5, hm_5, hx22, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hp4) hp4 ctx.hok.hdesc (i := 4) (by decide) (by rw [hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 4 (by decide)) (by decide)
  obtain ⟨u6, r6, hp6, hm_6, hx23, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hp5) hp5 ctx.hok.hdesc (i := 5) (by decide) (by rw [hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 5 (by decide)) (by decide)
  obtain ⟨u7, r7, hp7, hm_7, hx24, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hp6) hp6 ctx.hok.hdesc (i := 6) (by decide) (by rw [hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hs0]; exact hld_addr 6 (by decide)) (by decide)
  have hu7_9 : u7.getReg .x9 = BitVec.ofNat 64 c.scratch :=
    (hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))))))
  obtain ⟨u8, r8, hp8, hm_8, hx5, hr8⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hp7) hp7 (by decide) hu7_9 (by decide)
  obtain ⟨u9, r9, hp9, hm_9, hx6, hr9⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hp8) hp8 (by decide)
  obtain ⟨u10, r10, hp10, hm_10, hx25, hr10⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp9) hp9 (by decide)
  have hm_all : u10.mem = s1.mem := hm_10.trans (hm_9.trans (hm_8.trans (hm_7.trans (hm_6.trans (hm_5.trans (hm_4.trans (hm_3.trans (hm_2.trans hm_1))))))))
  have hm_u7 : u7.mem = s1.mem := hm_7.trans (hm_6.trans (hm_5.trans (hm_4.trans (hm_3.trans (hm_2.trans hm_1)))))
  have hv_x21 : u4.getReg .x21 = BitVec.ofNat 64 c.L_in := by
    rw [hx21, show rdW u3 (c.desc_ptr + 8 * 3) = rdW s1 (c.desc_ptr + 8 * 3) by unfold rdW MachineState.getMem; rw [hm_3, hm_2, hm_1], hdesc1 3 (by decide)]; exact ctx.hdesc.2.2.2.1
  have hr_tail : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x25 → u10.getReg r = u7.getReg r := fun r h5 h6 h25 =>
    (hr10 r h25).trans ((hr9 r h6).trans (hr8 r h5))
  have r10 := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
  have hmem_ex : MemExcept s0 u10 c.ModRange :=
    (MemExcept.of_memOnlyIn hm1 fun _ h1 h2 => Or.inr (Or.inr ⟨h1, by unfold cellBareissScratchWords divWorkWords; omega⟩)).trans
      (MemExcept.of_mem_eq hm_all _)
  refine ⟨u10, r10, hp10, hm_all,
    { hs0  := (hr_tail .x8 (by decide) (by decide) (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))))))
      hs1  := (hr_tail .x9 (by decide) (by decide) (by decide)).trans hu7_9
      hs2  := (hr_tail .x18 (by decide) (by decide) (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans (hx18.trans ((hdesc1 0 (by decide)).trans ctx.hdesc.1))))))))
      hs3  := (hr_tail .x19 (by decide) (by decide) (by decide)).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans (hx19.trans ((show rdW u1 (c.desc_ptr + 8 * 1) = rdW s1 (c.desc_ptr + 8 * 1) by unfold rdW MachineState.getMem; rw [hm_1]).trans ((hdesc1 1 (by decide)).trans ctx.hdesc.2.1))))))))
      hs4  := (hr_tail .x20 (by decide) (by decide) (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans (hx20.trans ((show rdW u2 (c.desc_ptr + 8 * 2) = rdW s1 (c.desc_ptr + 8 * 2) by unfold rdW MachineState.getMem; rw [hm_2, hm_1]).trans ((hdesc1 2 (by decide)).trans ctx.hdesc.2.2.1)))))))
      hs5  := (hr_tail .x21 (by decide) (by decide) (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hv_x21)))
      hs6  := (hr_tail .x22 (by decide) (by decide) (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans (hx22.trans ((show rdW u4 (c.desc_ptr + 8 * 4) = rdW s1 (c.desc_ptr + 8 * 4) by unfold rdW MachineState.getMem; rw [hm_4, hm_3, hm_2, hm_1]).trans ((hdesc1 4 (by decide)).trans ctx.hdesc.2.2.2.2.1)))))
      hs7  := (hr_tail .x23 (by decide) (by decide) (by decide)).trans ((hr7 .x23 (by decide)).trans (hx23.trans ((show rdW u5 (c.desc_ptr + 8 * 5) = rdW s1 (c.desc_ptr + 8 * 5) by unfold rdW MachineState.getMem; rw [hm_5, hm_4, hm_3, hm_2, hm_1]).trans ((hdesc1 5 (by decide)).trans ctx.hdesc.2.2.2.2.2.1))))
      hs8  := (hr_tail .x24 (by decide) (by decide) (by decide)).trans (hx24.trans ((show rdW u6 (c.desc_ptr + 8 * 6) = rdW s1 (c.desc_ptr + 8 * 6) by unfold rdW MachineState.getMem; rw [hm_6, hm_5, hm_4, hm_3, hm_2, hm_1]).trans ((hdesc1 6 (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1)))
      hs9  := by
        rw [hx25, hr9 .x5 (by decide), hx5, hx6, hr8 .x21 (by decide), hr7 .x21 (by decide),
            hr6 .x21 (by decide), hr5 .x21 (by decide), hv_x21,
            bv64_shl4 (by have := ctx.hok.hL_bnd; omega), bv64_add]; rfl
      hsave := by
        have hm_rd : ∀ a, rdW u10 a = rdW s1 a := fun a => by unfold rdW MachineState.getMem; rw [hm_all]
        simpa only [hm_rd] using hsave
      hmem := hmem_ex }⟩

/-- Part 2a (`27..47`): unpack `det[a+i+1]` into `tmpNum` and `det[a+i]` into `tmpDen`. -/
private theorem cb_d_unpack_pair {regions image base c s0 st i}
    (ctx : CBCtx regions image base c s0) (hi : i < c.k)
    (hpc : st.pc = pcAt (base + 27)) (hx26 : st.getReg .x26 = BitVec.ofNat 64 i)
    (hinv : CBInv c s0 st) :
    ∃ st' : State,
      GuardedRunsLe regions image st st' (22 + 2 * digit32UnpackCyc c.L_in) (22 + 2 * digit32UnpackCyc c.L_in) ∧
      st'.pc = pcAt (base + 47) ∧ st'.getReg .x26 = BitVec.ofNat 64 i ∧
      MemOnlyIn st st' c.tmpNumPtr (c.tmpNumPtr + 16 * c.L_in) ∧
      CBInv c s0 st' ∧
      getS st' c.tmpNumPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + i + 1)) ∧
      getS st' c.tmpDenPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + i)) := by
  have hsl := cbSlice_p1 ctx.hsl
  have hd_eq := hinv.desc_eq ctx
  have hk_lt : c.k < 2 ^ 64 := by have := ctx.hok.hak; have := ctx.hok.hk_bnd; omega
  have hlt_i : (st.getReg .x26).toNat < (st.getReg .x20).toNat := by
    rw [hx26, hinv.hs4, bv64_toNat_eq (by omega), bv64_toNat_eq hk_lt]; exact hi
  obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hpc) hpc hlt_i
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 29) (by decide) hpa2) hpa2 (by decide) (by rw [hx5_2, hra1 .x19, hinv.hs3, hra1 .x26, hx26, bv64_add]) (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx6_4, hra4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 30) (by decide) hpa3) hpa3 ctx.hok.hdesc (i := 8) (by decide) (by rw [hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hinv.hs0]; exact bv64_add_sext12_nat (off := 64) (by decide)) (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx5_5, hra5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 31) (by decide) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx7_6, hra6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 32) (by decide) hpa5) hpa5 ctx.hok.hdesc (i := 7) (by decide) (by rw [hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hinv.hs0]; exact bv64_add_sext12_nat (off := 56) (by decide)) (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx11_7, hra7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 33) (by decide) hpa6) hpa6 (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx10_8, hra8⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 34) (by decide) hpa7) hpa7 (by decide) (by rw [hra7 .x9 (by decide), hra6 .x9 (by decide), hra5 .x9 (by decide), hra4 .x9 (by decide), hra3 .x9 (by decide), hra2 .x9 (by decide), hra1 .x9, hinv.hs1]) (by decide)
  obtain ⟨a9, ra9, hpa9, hma9, hx12_9, hra9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 35) (by decide) hpa8) hpa8 (by decide)
  obtain ⟨a10, ra10, hpa10, hma10, hx1_10, hra10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 36) (by decide) hpa9) hpa9 (cb_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_a10 : a10.mem = st.mem := hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))))
  have ha10_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → a10.getReg r = st.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hra10 r h1).trans ((hra9 r hn.2.2.2.2.2).trans ((hra8 r hn.2.2.2.1).trans ((hra7 r hn.2.2.2.2.1).trans
      ((hra6 r hn.2.2.1).trans ((hra5 r hn.1).trans ((hra4 r hn.2.1).trans ((hra3 r hn.1).trans ((hra2 r hn.1).trans (hra1 r)))))))))
  have ha10_11 : a10.getReg .x11 = BitVec.ofNat 64 (c.detPtr (c.a + i + 1)) := by
    rw [hra10 .x11 (by decide), hra9 .x11 (by decide), hra8 .x11 (by decide), hx11_7, hx7_6,
        show rdW a5 (c.desc_ptr + 8 * 7) = rdW st (c.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hma5, hma4, hma3, hma2, hma1],
        hd_eq.2.2.2.2.2.2.2.1, hra6 .x5 (by decide), hx5_5, hra4 .x5 (by decide), hx5_3, hx6_4,
        show rdW a3 (c.desc_ptr + 8 * 8) = rdW st (c.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hma3, hma2, hma1],
        hd_eq.2.2.2.2.2.2.2.2.1, bv64_mul_nat, bv64_add]; rfl
  have hdv1 := hinv.det_valid_eq ctx (r := i + 1) (by omega)
  have hdv1_a10 : Digit32CellValid a10 (c.detPtr (c.a + i + 1)) c.det_cap ∧
      cellUsedLen a10 (c.detPtr (c.a + i + 1)) = cellUsedLen s0 (c.detPtr (c.a + i + 1)) ∧
      cellIntVal a10 (c.detPtr (c.a + i + 1)) = cellIntVal s0 (c.detPtr (c.a + i + 1)) := by
    have hinv_a10 : CBInv c s0 a10 := hinv.preserve (fun r hr h1 _ _ => ha10_cs r hr h1)
      (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_a10]) (MemExcept.of_mem_eq hm_a10 _)
    simpa only [Nat.add_assoc] using hinv_a10.det_valid_eq ctx (r := i + 1) (by omega)
  have hdisj_un1 : c.tmpNumPtr + 8 * c.L_in ≤ c.detPtr (c.a + i + 1) - 16 ∨
      c.detPtr (c.a + i + 1) + 8 * c.det_cap ≤ c.tmpNumPtr := by
    have hd := ctx.hok.hdet_disj_S (i + 1) (by omega)
    rw [show c.a + (i + 1) = c.a + i + 1 by omega] at hd
    dsimp only [CellBareissCfg.tmpNumPtr, cellBareissScratchWords, divWorkWords] at *
    rcases hd with h | h <;> omega
  obtain ⟨u1, ru1, hpu1, hnt1, _, hmu1, hval1⟩ := digit32Unpack_spec_pcAt (cbSlice_unpack ctx.hsl)
    ctx.buf_tmpNum (by simpa only [Nat.add_assoc] using ctx.hok.hdet_buf (i + 1) (by omega))
    hdv1_a10.1 hdisj_un1 ctx.hok.hLin_pos (by have := ctx.hok.hL_bnd; omega)
    (by rw [hdv1_a10.2.1]; simpa only [Nat.add_assoc] using ctx.hok.hdet_len (i + 1) (by omega))
    (by rw [hdv1_a10.2.2]; have := ctx.hok.hdet_pos (i + 1) (by omega); have hp : (0 : Int) ≤ 2 ^ (64 * c.L_in - 1) := Int.pow_nonneg (by decide); rw [show c.a + (i + 1) = c.a + i + 1 by omega] at this; omega)
    (by rw [hdv1_a10.2.2]; simpa only [Nat.add_assoc] using ctx.hok.hdet_hi (i + 1) (by omega))
    hpa10 (by rw [hx1_10])
    ((hra10 .x10 (by decide)).trans ((hra9 .x10 (by decide)).trans hx10_8))
    ha10_11
    ((hra10 .x12 (by decide)).trans (hx12_9.trans ((hra8 .x21 (by decide)).trans ((hra7 .x21 (by decide)).trans ((hra6 .x21 (by decide)).trans ((hra5 .x21 (by decide)).trans ((hra4 .x21 (by decide)).trans ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21).trans hinv.hs5))))))))))
  have hinv_u1 : CBInv c s0 u1 := hinv.preserve
    (fun r hr h1 _ _ => (hnt1 r (isNotTemp_of_isFullCalleeSaved (Or.inr hr))).trans (ha10_cs r hr h1))
    (fun q hq => (hmu1.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [cellBareissScratchWords, divWorkWords] at *; omega) (by unfold CellBareissCfg.tmpNumPtr; omega)).trans
      (by unfold rdW MachineState.getMem; rw [hm_a10]))
    ((MemExcept.of_mem_eq hm_a10 _).trans (MemExcept.of_memOnlyIn hmu1 fun _ h1 h2 => Or.inr (Or.inr
      ⟨by unfold CellBareissCfg.tmpNumPtr at h1; omega, by unfold CellBareissCfg.tmpNumPtr cellBareissScratchWords divWorkWords at *; omega⟩)))
  have hu1_26 : u1.getReg .x26 = BitVec.ofNat 64 i :=
    (hnt1 .x26 (by decide)).trans ((ha10_cs .x26 (by decide) (by decide)).trans hx26)
  have hd_u1 := hinv_u1.desc_eq ctx
  obtain ⟨b1, rb1, hpb1, hmb1, hx5_b1, hrb1⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 37) (by decide) hpu1) hpu1 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx6_b2, hrb2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 38) (by decide) hpb1) hpb1 ctx.hok.hdesc (i := 8) (by decide) (by rw [hrb1 .x8 (by decide), hinv_u1.hs0]; exact bv64_add_sext12_nat (off := 64) (by decide)) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx5_b3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 39) (by decide) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx7_b4, hrb4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 40) (by decide) hpb3) hpb3 ctx.hok.hdesc (i := 7) (by decide) (by rw [hrb3 .x8 (by decide), hrb2 .x8 (by decide), hrb1 .x8 (by decide), hinv_u1.hs0]; exact bv64_add_sext12_nat (off := 56) (by decide)) (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx11_b5, hrb5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 41) (by decide) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx5_b6, hrb6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 42) (by decide) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx6_b7, hrb7⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 43) (by decide) hpb6) hpb6 (by decide) (by rw [hrb6 .x9 (by decide), hrb5 .x9 (by decide), hrb4 .x9 (by decide), hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9 (by decide), hinv_u1.hs1]) (by decide)
  obtain ⟨b8, rb8, hpb8, hmb8, hx10_b8, hrb8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 44) (by decide) hpb7) hpb7 (by decide)
  obtain ⟨b9, rb9, hpb9, hmb9, hx12_b9, hrb9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 45) (by decide) hpb8) hpb8 (by decide)
  obtain ⟨b10, rb10, hpb10, hmb10, hx1_b10, hrb10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 46) (by decide) hpb9) hpb9 (cb_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_b10 : b10.mem = u1.mem := hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))))
  have hb10_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → b10.getReg r = u1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrb10 r h1).trans ((hrb9 r hn.2.2.2.2.2).trans ((hrb8 r hn.2.2.2.1).trans ((hrb7 r hn.2.1).trans
      ((hrb6 r hn.1).trans ((hrb5 r hn.2.2.2.2.1).trans ((hrb4 r hn.2.2.1).trans ((hrb3 r hn.1).trans ((hrb2 r hn.2.1).trans (hrb1 r hn.1)))))))))
  have hb10_10 : b10.getReg .x10 = BitVec.ofNat 64 c.tmpDenPtr := by
    rw [hrb10 .x10 (by decide), hrb9 .x10 (by decide), hx10_b8, hx6_b7, hrb7 .x5 (by decide), hx5_b6,
        hrb5 .x21 (by decide), hrb4 .x21 (by decide), hrb3 .x21 (by decide), hrb2 .x21 (by decide),
        hrb1 .x21 (by decide), hinv_u1.hs5, slli3_eq_mul8' (by have := ctx.hok.hL_bnd; omega), bv64_add]; rfl
  have hb10_11 : b10.getReg .x11 = BitVec.ofNat 64 (c.detPtr (c.a + i)) := by
    rw [hrb10 .x11 (by decide), hrb9 .x11 (by decide), hrb8 .x11 (by decide), hrb7 .x11 (by decide),
        hrb6 .x11 (by decide), hx11_b5, hx7_b4,
        show rdW b3 (c.desc_ptr + 8 * 7) = rdW u1 (c.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1],
        hd_u1.2.2.2.2.2.2.2.1, hrb4 .x5 (by decide), hx5_b3, hrb2 .x5 (by decide), hx5_b1,
        hinv_u1.hs3, hu1_26, hx6_b2,
        show rdW b1 (c.desc_ptr + 8 * 8) = rdW u1 (c.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hmb1],
        hd_u1.2.2.2.2.2.2.2.2.1, bv64_add, bv64_mul_nat, bv64_add]; rfl
  have hinv_b10 : CBInv c s0 b10 := hinv_u1.preserve (fun r hr h1 _ _ => hb10_cs r hr h1)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b10]) (MemExcept.of_mem_eq hm_b10 _)
  have hdv0 := hinv_b10.det_valid_eq ctx (r := i) (by omega)
  have hdisj_un2 : c.tmpDenPtr + 8 * c.L_in ≤ c.detPtr (c.a + i) - 16 ∨
      c.detPtr (c.a + i) + 8 * c.det_cap ≤ c.tmpDenPtr := by
    have hd := ctx.hok.hdet_disj_S i (by omega)
    dsimp only [CellBareissCfg.tmpDenPtr, cellBareissScratchWords, divWorkWords] at hd ⊢
    rcases hd with h | h <;> omega
  obtain ⟨u2, ru2, hpu2, hnt2, _, hmu2, hval2⟩ := digit32Unpack_spec_pcAt (cbSlice_unpack ctx.hsl)
    ctx.buf_tmpDen (ctx.hok.hdet_buf i (by omega)) hdv0.1 hdisj_un2
    ctx.hok.hLin_pos (by have := ctx.hok.hL_bnd; omega)
    (by rw [hdv0.2.1]; exact ctx.hok.hdet_len i (by omega))
    (by rw [hdv0.2.2]; have := ctx.hok.hdet_pos i (by omega); have hp : (0 : Int) ≤ 2 ^ (64 * c.L_in - 1) := Int.pow_nonneg (by decide); omega)
    (by rw [hdv0.2.2]; exact ctx.hok.hdet_hi i (by omega))
    hpb10 (by rw [hx1_b10]) hb10_10 hb10_11
    ((hrb10 .x12 (by decide)).trans (hx12_b9.trans ((hrb8 .x21 (by decide)).trans ((hrb7 .x21 (by decide)).trans ((hrb6 .x21 (by decide)).trans ((hrb5 .x21 (by decide)).trans ((hrb4 .x21 (by decide)).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans hinv_u1.hs5))))))))))
  have hinv_u2 : CBInv c s0 u2 := hinv_b10.preserve
    (fun r hr _ _ _ => hnt2 r (isNotTemp_of_isFullCalleeSaved (Or.inr hr)))
    (fun q hq => hmu2.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [cellBareissScratchWords, divWorkWords] at *; omega) (by unfold CellBareissCfg.tmpDenPtr; omega))
    (MemExcept.of_memOnlyIn hmu2 fun _ h1 h2 => Or.inr (Or.inr
      ⟨by unfold CellBareissCfg.tmpDenPtr at h1; omega, by unfold CellBareissCfg.tmpDenPtr cellBareissScratchWords divWorkWords at *; omega⟩))
  have hm_tot : MemOnlyIn st u2 c.tmpNumPtr (c.tmpNumPtr + 16 * c.L_in) :=
    ((MemOnlyIn.of_mem_eq hm_a10 _ _).trans (hmu1.mono le_rfl (by omega))).trans
      ((MemOnlyIn.of_mem_eq hm_b10 _ _).trans (hmu2.mono (by unfold CellBareissCfg.tmpNumPtr CellBareissCfg.tmpDenPtr; omega)
        (by unfold CellBareissCfg.tmpNumPtr CellBareissCfg.tmpDenPtr; omega)))
  have hval1_u2 : getS u2 c.tmpNumPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + i + 1)) := by
    have hcon := getS_congr (s := u1) (s' := u2) (ptr := c.tmpNumPtr) (L := c.L_in) fun q hq =>
      (hmu2.rdW_eq (by have := ctx.buf_tmpNum.lt_pow64; dsimp only [CellBareissCfg.tmpNumPtr] at *; omega)
        (by unfold CellBareissCfg.tmpNumPtr CellBareissCfg.tmpDenPtr; omega)).trans
        (by unfold rdW MachineState.getMem; rw [hm_b10])
    rw [hcon, hval1, hdv1_a10.2.2]
  have r_a := ((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10
  have r_b := ((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10
  exact ⟨u2, (((GuardedRunsLe.of_exact r_a).thenDo ru1).thenDo (GuardedRunsLe.of_exact r_b)).thenDo ru2 |>.mono (by omega) (by omega),
    hpu2, (hnt2 .x26 (by decide)).trans ((hb10_cs .x26 (by decide) (by decide)).trans hu1_26),
    hm_tot, hinv_u2, hval1_u2, hval2.trans hdv0.2.2⟩

/-- Part 2b (`47..61`): call `bareissDivRoundS` to write `D_out[i]`, increment `i`, jump to `27`. -/
private theorem cb_d_div_step {regions image base c s0 u2 i}
    (ctx : CBCtx regions image base c s0) (hi : i < c.k)
    (hpc : u2.pc = pcAt (base + 47)) (hx26 : u2.getReg .x26 = BitVec.ofNat 64 i)
    (hinv : CBInv c s0 u2)
    (hnum_v : getS u2 c.tmpNumPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + i + 1)))
    (hden_v : getS u2 c.tmpDenPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + i))) :
    ∃ st' : State,
      GuardedRunsLe regions image u2 st' (15 + divRoundSCyc c.L_in c.P_words c.L_D)
        (15 + divRoundSCyc c.L_in c.P_words c.L_D) ∧
      st'.pc = pcAt (base + 27) ∧ st'.getReg .x26 = BitVec.ofNat 64 (i + 1) ∧
      MemExcept u2 st' (fun a => InRange a (c.dOutPtr i) (c.dOutPtr i + 8 * c.L_D) ∨
        InRange a c.divWorkPtr (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words)) ∧
      CBInv c s0 st' ∧
      getU st' (c.dOutPtr i) c.L_D =
        bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs
          (cellIntVal s0 (c.detPtr (c.a + i))).natAbs := by
  have hsl := cbSlice_p1 ctx.hsl
  have hd_eq := hinv.desc_eq ctx
  obtain ⟨c1, rc1, hpc1, hmc1, hx5_1, hrc1⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 47) (by decide) hpc) hpc (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx5_2, hrc2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 48) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx6_3, hrc3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 49) (by decide) hpc2) hpc2 ctx.hok.hdesc (i := 11) (by decide) (by rw [hrc2 .x8 (by decide), hrc1 .x8 (by decide), hinv.hs0]; exact bv64_add_sext12_nat (off := 88) (by decide)) (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx10_4, hrc4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 50) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx11_5, hrc5⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 51) (by decide) hpc4) hpc4 (by decide) (by rw [hrc4 .x9 (by decide), hrc3 .x9 (by decide), hrc2 .x9 (by decide), hrc1 .x9 (by decide), hinv.hs1]) (by decide)
  obtain ⟨c6, rc6, hpc6, hmc6, hx5_6, hrc6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 52) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨c7, rc7, hpc7, hmc7, hx12_7, hrc7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 53) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨c8, rc8, hpc8, hmc8, hx13_8, hrc8⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 54) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨c9, rc9, hpc9, hmc9, hx14_9, hrc9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 55) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨c10, rc10, hpc10, hmc10, hx15_10, hrc10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 56) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨c11, rc11, hpc11, hmc11, hx16_11, hrc11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 57) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨c12, rc12, hpc12, hmc12, hx1_12, hrc12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 58) (by decide) hpc11) hpc11 (cb_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_c12 : c12.mem = u2.mem := hmc12.trans (hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))))
  have hc12_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → c12.getReg r = u2.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrc12 r h1).trans ((hrc11 r hn.2.2.2.2.2.2.2.2).trans ((hrc10 r hn.2.2.2.2.2.2.2.1).trans
      ((hrc9 r hn.2.2.2.2.2.2.1).trans ((hrc8 r hn.2.2.2.2.2.1).trans ((hrc7 r hn.2.2.2.2.1).trans
        ((hrc6 r hn.1).trans ((hrc5 r hn.2.2.2.1).trans ((hrc4 r hn.2.2.1).trans ((hrc3 r hn.2.1).trans
          ((hrc2 r hn.1).trans (hrc1 r hn.1)))))))))))
  have hc12_10 : c12.getReg .x10 = BitVec.ofNat 64 (c.dOutPtr i) := by
    have hmul_lt : i * c.L_D < 2 ^ 61 := by
      have := ctx.hok.hk_bnd; have := ctx.hok.hak; have := ctx.hok.hL_bnd; nlinarith
    rw [hrc12 .x10 (by decide), hrc11 .x10 (by decide), hrc10 .x10 (by decide), hrc9 .x10 (by decide),
        hrc8 .x10 (by decide), hrc7 .x10 (by decide), hrc6 .x10 (by decide), hrc5 .x10 (by decide),
        hx10_4, hx6_3, show rdW c2 (c.desc_ptr + 8 * 11) = rdW u2 (c.desc_ptr + 8 * 11) by unfold rdW MachineState.getMem; rw [hmc2, hmc1],
        hd_eq.2.2.2.2.2.2.2.2.2.2.2.1, hrc3 .x5 (by decide), hx5_2, hx5_1, hx26, hinv.hs7,
        bv64_mul_nat, slli3_eq_mul8' hmul_lt, bv64_add]; rfl
  have hc12_11 : c12.getReg .x11 = BitVec.ofNat 64 c.tmpNumPtr :=
    (hrc12 .x11 (by decide)).trans ((hrc11 .x11 (by decide)).trans ((hrc10 .x11 (by decide)).trans
      ((hrc9 .x11 (by decide)).trans ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans ((hrc6 .x11 (by decide)).trans hx11_5))))))
  have hc12_12 : c12.getReg .x12 = BitVec.ofNat 64 c.tmpDenPtr := by
    rw [hrc12 .x12 (by decide), hrc11 .x12 (by decide), hrc10 .x12 (by decide), hrc9 .x12 (by decide),
        hrc8 .x12 (by decide), hx12_7, hrc6 .x11 (by decide), hx11_5, hx5_6,
        hrc5 .x21 (by decide), hrc4 .x21 (by decide), hrc3 .x21 (by decide), hrc2 .x21 (by decide),
        hrc1 .x21 (by decide), hinv.hs5, slli3_eq_mul8' (by have := ctx.hok.hL_bnd; omega), bv64_add]; rfl
  have hc12_13 : c12.getReg .x13 = BitVec.ofNat 64 c.L_in :=
    (hrc12 .x13 (by decide)).trans ((hrc11 .x13 (by decide)).trans ((hrc10 .x13 (by decide)).trans
      ((hrc9 .x13 (by decide)).trans (hx13_8.trans ((hrc7 .x21 (by decide)).trans ((hrc6 .x21 (by decide)).trans
        ((hrc5 .x21 (by decide)).trans ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans
          ((hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans hinv.hs5)))))))))))
  have hc12_14 : c12.getReg .x14 = BitVec.ofNat 64 c.P_words :=
    (hrc12 .x14 (by decide)).trans ((hrc11 .x14 (by decide)).trans ((hrc10 .x14 (by decide)).trans
      (hx14_9.trans ((hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans
        ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans
          ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hinv.hs6)))))))))))
  have hc12_15 : c12.getReg .x15 = BitVec.ofNat 64 c.L_D :=
    (hrc12 .x15 (by decide)).trans ((hrc11 .x15 (by decide)).trans
      (hx15_10.trans ((hrc9 .x23 (by decide)).trans ((hrc8 .x23 (by decide)).trans ((hrc7 .x23 (by decide)).trans
        ((hrc6 .x23 (by decide)).trans ((hrc5 .x23 (by decide)).trans ((hrc4 .x23 (by decide)).trans
          ((hrc3 .x23 (by decide)).trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans hinv.hs7)))))))))))
  have hc12_16 : c12.getReg .x16 = BitVec.ofNat 64 c.divWorkPtr :=
    (hrc12 .x16 (by decide)).trans
      (hx16_11.trans ((hrc10 .x25 (by decide)).trans ((hrc9 .x25 (by decide)).trans ((hrc8 .x25 (by decide)).trans
        ((hrc7 .x25 (by decide)).trans ((hrc6 .x25 (by decide)).trans ((hrc5 .x25 (by decide)).trans
          ((hrc4 .x25 (by decide)).trans ((hrc3 .x25 (by decide)).trans ((hrc2 .x25 (by decide)).trans
            ((hrc1 .x25 (by decide)).trans hinv.hs9)))))))))))
  have hnum_c12 : getS c12 c.tmpNumPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + i + 1)) :=
    (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_c12]).trans hnum_v
  have hden_c12_s : getS c12 c.tmpDenPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + i)) :=
    (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_c12]).trans hden_v
  have hden_pos0 : 0 < cellIntVal s0 (c.detPtr (c.a + i)) := ctx.hok.hdet_pos i (by omega)
  have hden_u := getU_eq_natAbs_of_getS_nonneg (by rw [hden_c12_s]; omega)
  have hden_eq : getU c12 c.tmpDenPtr c.L_in = (cellIntVal s0 (c.detPtr (c.a + i))).natAbs := by
    rw [hden_u.1, hden_c12_s]
  have hnum_pos0 : 0 < cellIntVal s0 (c.detPtr (c.a + i + 1)) := by
    have := ctx.hok.hdet_pos (i + 1) (by omega); rwa [← Nat.add_assoc] at this
  have hdisj_ds_i : c.dOutPtr i + 8 * c.L_D ≤ c.scratch ∨
      c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.dOutPtr i := by
    have hle : (i + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right _ (by omega)
    rcases ctx.hok.hdisj_DS with h | h <;> [left; right] <;> dsimp only [CellBareissCfg.dOutPtr] at * <;> nlinarith
  obtain ⟨d1, rd1, hpd1, hfull1, hmem1, hpos1, _⟩ := bareissDivRoundS_spec (cbSlice_div ctx.hsl)
    (ctx.buf_dOut hi) ctx.buf_tmpNum.toRead ctx.buf_tmpDen.toRead ctx.buf_divWork
    (by dsimp only [CellBareissCfg.tmpNumPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ds_i with h | h <;> omega)
    (by dsimp only [CellBareissCfg.tmpDenPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ds_i with h | h <;> omega)
    (by dsimp only [CellBareissCfg.divWorkPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ds_i with h | h <;> omega)
    (Or.inr (by unfold CellBareissCfg.tmpNumPtr CellBareissCfg.divWorkPtr; omega))
    (Or.inr (by unfold CellBareissCfg.tmpDenPtr CellBareissCfg.divWorkPtr; omega))
    ctx.hok.hLin_pos ctx.hok.hLD_pos (by have := ctx.hok.hL_bnd; omega)
    (by have := ctx.hbase; unfold cbOffDiv; omega)
    (by rw [hden_eq]; omega) hden_u.2
    (by rw [hnum_c12, hden_eq]; exact ctx.hok.hfit_D i hi)
    (pcAt_aligned4 (base + 59)) hpc12 (by rw [hx1_12])
    hc12_10 hc12_11 hc12_12 hc12_13 hc12_14 hc12_15 hc12_16
  have hd1_26 : d1.getReg .x26 = BitVec.ofNat 64 i :=
    (hfull1 .x26 (by decide)).trans ((hc12_cs .x26 (by decide) (by decide)).trans hx26)
  obtain ⟨d2, rd2, hpd2, hmd2, hx26_2, hrd2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 59) (by decide) hpd1) hpd1 (by decide) hd1_26 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hrd3⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 60) (by decide) hpd2) hpd2 (cb_pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_step : MemExcept u2 d3 (fun a => InRange a (c.dOutPtr i) (c.dOutPtr i + 8 * c.L_D) ∨
      InRange a c.divWorkPtr (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words)) :=
    ((MemExcept.of_mem_eq hm_c12 _).trans hmem1).trans (MemExcept.of_mem_eq (hmd3.trans hmd2) _)
  have hmem_mod : MemExcept u2 d3 c.ModRange := hmem_step.mono fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨?_, ?_⟩ <;> (dsimp only [CellBareissCfg.dOutPtr] at *; have : (i + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right _ (by omega); nlinarith)
    · right; right; refine ⟨?_, ?_⟩ <;> (dsimp only [CellBareissCfg.divWorkPtr, cellBareissScratchWords] at *; omega)
  have hinv_d3 : CBInv c s0 d3 := hinv.preserve
    (fun r hr h1 h26 _ => (hrd3 r).trans ((hrd2 r h26).trans ((hfull1 r (Or.inr hr)).trans (hc12_cs r hr h1))))
    (fun q hq => hmem_step.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [cellBareissScratchWords, divWorkWords] at *; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · dsimp only [cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ds_i with h | h <;> omega
      · unfold CellBareissCfg.divWorkPtr at h1; omega))
    hmem_mod
  have hgu_d3 : getU d3 (c.dOutPtr i) c.L_D =
      bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs
        (cellIntVal s0 (c.detPtr (c.a + i))).natAbs := by
    have hcon := getU_congr (s := d1) (s' := d3) (ptr := c.dOutPtr i) (L := c.L_D) fun _ _ => by
      unfold rdW MachineState.getMem; rw [hmd3, hmd2]
    rw [hcon, hpos1 (by rw [hnum_c12]; omega), hnum_c12, hden_eq]
  have r_pre := ((((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11).thenDo rc12
  exact ⟨d3, ((GuardedRunsLe.of_exact r_pre).thenDo rd1).thenDo (GuardedRunsLe.of_exact (rd2.thenDo rd3)) |>.mono (by omega) (by omega),
    hpd3, (hrd3 .x26).trans hx26_2, hmem_step, hinv_d3, hgu_d3⟩

/-- Part 2 (`26..61`): full `D_out` loop computing `D_out[0..k-1]`. -/
theorem cb_d_loop {regions image base c s0 s2}
    (ctx : CBCtx regions image base c s0) (hpc : s2.pc = pcAt (base + 26)) (hinv : CBInv c s0 s2) :
    ∃ s3 : State,
      GuardedRunsLe regions image s2 s3
        (2 + c.k * (37 + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_D))
        (2 + c.k * (37 + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_D)) ∧
      s3.pc = pcAt (base + 61) ∧ CBInv c s0 s3 ∧
      ∀ i, i < c.k → getU s3 (c.dOutPtr i) c.L_D =
        bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs
          (cellIntVal s0 (c.detPtr (c.a + i))).natAbs := by
  have hsl := cbSlice_p1 ctx.hsl
  obtain ⟨u0, r0, hp0, hm0, hx26_0, hr0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx26_0
  have hinv0 : CBInv c s0 u0 := hinv.preserve (fun r _ _ h26 _ => hr0 r h26)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm0]) (MemExcept.of_mem_eq hm0 _)
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 27) ∧ st.getReg .x26 = BitVec.ofNat 64 i ∧ CBInv c s0 st ∧
    ∀ q, q < i → getU st (c.dOutPtr q) c.L_D =
      bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + q + 1))).natAbs
        (cellIntVal s0 (c.detPtr (c.a + q))).natAbs
  have h0 : Inv 0 u0 := ⟨hp0, hx26_0, hinv0, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩
  have hstep_d : ∀ i st, i < c.k → Inv i st →
      ∃ sn, GuardedRunsLe regions image st sn
        (37 + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_D)
        (37 + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_D) ∧
        True ∧ Inv (i + 1) sn := fun i st hi ⟨hp, hx, hin, hprev⟩ => by
        obtain ⟨sm, r1, hpm, hx26_m, hmm, hin_m, hnv, hdv⟩ := cb_d_unpack_pair ctx hi hp hx hin
        obtain ⟨sn, r2, hpn, hx26_n, hmn, hin_n, hval_n⟩ := cb_d_div_step ctx hi hpm hx26_m hin_m hnv hdv
        refine ⟨sn, (r1.thenDo r2).mono (by omega) (by omega), trivial, hpn, hx26_n, hin_n, fun q hq => ?_⟩
        by_cases hqi : q = i
        · subst hqi; exact hval_n
        · have hqlt : q < i := by omega
          have hdisj_qi : c.dOutPtr q + 8 * c.L_D ≤ c.dOutPtr i ∨ c.dOutPtr i + 8 * c.L_D ≤ c.dOutPtr q := by
            unfold CellBareissCfg.dOutPtr; left; nlinarith
          have hdisj_qs : c.dOutPtr q + 8 * c.L_D ≤ c.scratch ∨
              c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.dOutPtr q := by
            have : (q + 1) * c.L_D ≤ c.k * c.L_D := Nat.mul_le_mul_right _ (by omega)
            rcases ctx.hok.hdisj_DS with h | h <;> [left; right] <;> dsimp only [CellBareissCfg.dOutPtr] at * <;> nlinarith
          have hcon := getU_congr (s := st) (s' := sn) (ptr := c.dOutPtr q) (L := c.L_D) fun l hl => by
            have hlt64 : c.dOutPtr q + 8 * l < 2 ^ 64 := by have := (ctx.buf_dOut (i := q) (by omega)).lt_pow64; dsimp only [CellBareissCfg.dOutPtr] at *; omega
            have h1 := hmn.rdW_eq hlt64 (by
              rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
              · rcases hdisj_qi with h | h <;> omega
              · dsimp only [CellBareissCfg.divWorkPtr, cellBareissScratchWords] at *; rcases hdisj_qs with h | h <;> omega)
            have h2 := hmm.rdW_eq hlt64 (by
              dsimp only [CellBareissCfg.tmpNumPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_qs with h | h <;> omega)
            exact h1.trans h2
          exact hcon.trans (hprev q hqlt)
  obtain ⟨u1, rloop, _, hp1, hx26_1, hinv1, hD1⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) c.k hstep_d h0
  have hge : (u1.getReg .x20).toNat ≤ (u1.getReg .x26).toNat := by
    rw [hx26_1, hinv1.hs4]
  obtain ⟨u2, rex, hp2, hm2, hr2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hp1) hp1 hge (cb_pcAt_br base (by omega) (by decide) (by decide))
  have hinv2 : CBInv c s0 u2 := hinv1.preserve (fun r _ _ _ _ => hr2 r)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]) (MemExcept.of_mem_eq hm2 _)
  refine ⟨u2, (((GuardedRunsLe.of_exact r0).thenDo rloop).thenDo (GuardedRunsLe.of_exact rex)).mono (by omega) (by omega),
    hp2, hinv2, fun i hi => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]).trans (hD1 i hi)⟩

end Compressor.Adapters
