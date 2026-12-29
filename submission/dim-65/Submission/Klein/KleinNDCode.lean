import Submission.Klein.Klein1DMain

/-!
# `dim-65` Relocatable RV64IM N-Dimensional GPV Klein Sampler (`kleinNDCode`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`,
zero hardcoded PCs, zero `.rodata`, zero `CTZ` opcode, reusing `Submission.Common.mac64x128Code`
verbatim on reverse-`j`-packed `P = 126` `M_Klein` and inlining `klein1DCode` directly.

Matches the locked `#118`/`#119` ABI:
- Inputs: `a0 (x10) = scratchBase (sb)`, `a1 (x11) = m (1 ≤ m ≤ 65)`,
  `a2 (x12) = outZPtr`, `a3 (x13) = shift (0 ≤ shift ≤ 3)`, `ra (x1) = pcAt retIdx`.
- Outputs: `a0 (x10) = 1#64` (success) or `0#64` (abort), `outZPtr[0..m-1]` holds `z_j << shift`,
  `qcnt256` at `sb + 0x464850` updated, preserves `IsCalleeSaved` + `x0, x2, x3, x4`,
  returns via `JALR x0, x1, 0`.

This module defines `kleinNDCode` (`329` instrs), memory invariants, and proves all deterministic
chunk specs (`kleinNDPrologue_spec`, `kleinNDMacLoop_spec`, `kleinNDExtract_spec`,
`kleinNDShift_spec`, `kleinNDEpilogue_spec`). The randomized loop and master theorem
`kleinND_randCps` live in `Submission.Klein.KleinNDRand`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Submission.Klein

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Rand

instance instDecMacPreserved (r : Reg) : Decidable (MacPreserved r) := by
  unfold MacPreserved; infer_instance

-- =====================================================================
-- Section 1: Relocatable `kleinNDCode` Instruction Blocks (329 instrs)
-- =====================================================================

def KND_PROLOGUE_IDX  : Nat := 0
def KND_COORD_IDX     : Nat := 70
def KND_MACBODY_IDX   : Nat := 75
def KND_MAC64_IDX     : Nat := 78
def KND_EXTRACT_IDX   : Nat := 99
def KND_KLEIN1D_IDX   : Nat := 104
def KND_FOOTER_IDX    : Nat := 296
def KND_SHIFT_IDX     : Nat := 302
def KND_SHIFTLOOP_IDX : Nat := 304
def KND_EPILOGUE_IDX  : Nat := 309
def KND_TOTAL_LEN     : Nat := 329

/-- Prologue part 1 `[0..14]` (15 instrs): compute `savePtr = sb + 0x45D000`, save `s0..s11`,
set `x26 (s10) = savePtr`. -/
def kleinNDPrologueSaveCode : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x45D))          -- 0: x5 = 0x45D000
  , .base (.ADD  .x5  .x10 .x5)                         -- 1: x5 = sb + 0x45D000 = savePtr
  , .base (.SD   .x5  .x8  (0  : BitVec 12))            -- 2: save s0
  , .base (.SD   .x5  .x9  (8  : BitVec 12))            -- 3: save s1
  , .base (.SD   .x5  .x18 (16 : BitVec 12))            -- 4: save s2
  , .base (.SD   .x5  .x19 (24 : BitVec 12))            -- 5: save s3
  , .base (.SD   .x5  .x20 (32 : BitVec 12))            -- 6: save s4
  , .base (.SD   .x5  .x21 (40 : BitVec 12))            -- 7: save s5
  , .base (.SD   .x5  .x22 (48 : BitVec 12))            -- 8: save s6
  , .base (.SD   .x5  .x23 (56 : BitVec 12))            -- 9: save s7
  , .base (.SD   .x5  .x24 (64 : BitVec 12))            -- 10: save s8
  , .base (.SD   .x5  .x25 (72 : BitVec 12))            -- 11: save s9
  , .base (.SD   .x5  .x26 (80 : BitVec 12))            -- 12: save s10
  , .base (.SD   .x5  .x27 (88 : BitVec 12))            -- 13: save s11
  , .base (.ADDI .x26 .x5  (0  : BitVec 12))            -- 14: s10 = savePtr
  ]

/-- Prologue part 2 `[15..50]` (36 instrs): materialize `(LN2_FP, INV_E_LO, INV_E_HI)` without
`.rodata` and store at `savePtr + 96, 104, 112`. -/
def kleinNDPrologueConstsCode : List Instruction :=
  li64Code .x5 (BitVec.ofNat 64 LN2_FP) ++
  [ .base (.SD .x26 .x5 (96  : BitVec 12)) ] ++
  li64Code .x5 (BitVec.ofNat 64 INV_E_LO) ++
  [ .base (.SD .x26 .x5 (104 : BitVec 12)) ] ++
  li64Code .x5 (BitVec.ofNat 64 INV_E_HI) ++
  [ .base (.SD .x26 .x5 (112 : BitVec 12)) ]

/-- Prologue part 3 `[51..57]` (7 instrs): load `qcnt256` from `savePtr + 0x7850 = sb + 0x464850`
into `(x20, x21, x22, x23)`. -/
def kleinNDPrologueQcntCode : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 8))              -- 51: 0x8000
  , .base (.ADD  .x5  .x26 .x5)                         -- 52: savePtr + 0x8000
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1968)))   -- 53: savePtr + 0x7850 = qcntPtr
  , .base (.LD   .x20 .x5  (0  : BitVec 12))            -- 54: w0
  , .base (.LD   .x21 .x5  (8  : BitVec 12))            -- 55: w1
  , .base (.LD   .x22 .x5  (16 : BitVec 12))            -- 56: w2
  , .base (.LD   .x23 .x5  (24 : BitVec 12))            -- 57: w3
  ]

/-- Prologue part 4 `[58..69]` (12 instrs): initialize `s0=mPtr`, `s2=outZPtr`, `s3=zEnd`,
`s8=zJPtr`, `s9=shift`, `s1=paramPtr[m-1]`. -/
def kleinNDProloguePtrsCode : List Instruction :=
  [ .base (.LUI  .x8  (BitVec.ofNat 20 0x440))          -- 58: 0x440000
  , .base (.ADD  .x8  .x10 .x8)                         -- 59: s0 = sb + 0x440000 = mPtr
  , .base (.ADDI .x18 .x12 (0  : BitVec 12))            -- 60: s2 = outZPtr
  , .base (.SLLI .x5  .x11 (3#6))                       -- 61: 8 * m
  , .base (.ADD  .x19 .x12 .x5)                         -- 62: s3 = outZPtr + 8 * m = zEnd
  , .base (.ADDI .x24 .x19 (BitVec.ofInt 12 (-8)))      -- 63: s8 = zEnd - 8 = zJPtr
  , .base (.ADDI .x25 .x13 (0  : BitVec 12))            -- 64: s9 = shift
  , .base (.ADDI .x5  .x11 (BitVec.ofInt 12 (-1)))      -- 65: m - 1
  , .base (.SLLI .x5  .x5  (5#6))                       -- 66: 32 * (m - 1)
  , .base (.LUI  .x9  (BitVec.ofNat 20 0x45C))          -- 67: 0x45C000
  , .base (.ADD  .x9  .x10 .x9)                         -- 68: sb + 0x45C000
  , .base (.ADD  .x9  .x9  .x5)                         -- 69: s1 = sb + 0x45C000 + 32*(m-1)
  ]

def kleinNDPrologueCode : List Instruction :=
  kleinNDPrologueSaveCode ++ kleinNDPrologueConstsCode ++
  kleinNDPrologueQcntCode ++ kleinNDProloguePtrsCode

/-- MAC setup `[70..74]` (5 instrs): zero 192-bit `acc`, set `x16 = zJPtr + 8`, skip MAC if empty. -/
def kleinNDMacSetupCode : List Instruction :=
  [ .base (.ADDI .x13 .x0  (0 : BitVec 12))             -- 70: acc0 = 0
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))             -- 71: acc1 = 0
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))             -- 72: acc2 = 0
  , .base (.ADDI .x16 .x24 (8 : BitVec 12))             -- 73: iPtr = zJPtr + 8
  , .base (.BEQ  .x16 .x19 (relBranchOff 74 KND_EXTRACT_IDX)) -- 74: if iPtr == zEnd goto 99
  ]

/-- MAC body `[75..98]` (24 instrs, 28 cyc/iter): `3 LD` + verbatim `mac64x128Code` + pointer bump. -/
def kleinNDMacBodyCode : List Instruction :=
  [ .base (.LD   .x10 .x16 (0  : BitVec 12))            -- 75: w = z[i]
  , .base (.LD   .x11 .x8  (0  : BitVec 12))            -- 76: mlo
  , .base (.LD   .x12 .x8  (8  : BitVec 12))            -- 77: mhi
  ] ++
  mac64x128Code ++                                      -- 78..95 (18 instrs, 22 cyc)
  [ .base (.ADDI .x8  .x8  (16 : BitVec 12))            -- 96: mPtr += 16
  , .base (.ADDI .x16 .x16 (8  : BitVec 12))            -- 97: iPtr += 8
  , .base (.BNE  .x16 .x19 (relBranchOff 98 KND_MACBODY_IDX)) -- 98: loop while iPtr != zEnd
  ]

/-- Extract `z_base` (into `x16`) and `c_fp` (into `x27`) `[99..103]` (5 instrs, 5 cyc). -/
def kleinNDExtractCode : List Instruction :=
  [ .base (.SRLI .x5  .x14 (62#6))                      -- 99: a1 >>> 62
  , .base (.SLLI .x6  .x15 (2#6))                       -- 100: a2 <<< 2
  , .base (.OR   .x16 .x5  .x6)                         -- 101: x16 = z_base
  , .base (.SLLI .x27 .x14 (2#6))                       -- 102: a1 <<< 2
  , .base (.SRLI .x27 .x27 (18#6))                      -- 103: x27 = c_fp
  ]

/-- Coordinate footer `[296..301]` (6 instrs): abort check, store `z_j`, decrement or exit loop. -/
def kleinNDCoordFooterCode : List Instruction :=
  [ .base (.BEQ  .x10 .x0  (relBranchOff 296 KND_EPILOGUE_IDX)) -- 296: abort -> epilogue (x10 = 0)
  , .base (.SD   .x24 .x11 (0  : BitVec 12))                    -- 297: outZPtr[j] = z_j
  , .base (.BEQ  .x24 .x18 (relBranchOff 298 KND_SHIFT_IDX))    -- 298: if j == 0 -> shift
  , .base (.ADDI .x24 .x24 (BitVec.ofInt 12 (-8)))              -- 299: zJPtr -= 8
  , .base (.ADDI .x9  .x9  (BitVec.ofInt 12 (-32)))             -- 300: paramPtr -= 32
  , .base (.JAL  .x0  (relJalOff 301 KND_COORD_IDX))            -- 301: next coord j-1
  ]

/-- Post-loop shift `[302..308]` (7 instrs): if `shift ≠ 0`, multiply `outZPtr[0..m-1]` by `2^shift`. -/
def kleinNDShiftCode : List Instruction :=
  [ .base (.BEQ  .x25 .x0  (relBranchOff 302 KND_EPILOGUE_IDX)) -- 302: if shift == 0 skip
  , .base (.ADDI .x5  .x18 (0 : BitVec 12))                     -- 303: p = outZPtr
  , .base (.LD   .x6  .x5  (0 : BitVec 12))                     -- 304: w = *p
  , .base (.SLL  .x6  .x6  .x25)                                -- 305: w <<= shift
  , .base (.SD   .x5  .x6  (0 : BitVec 12))                     -- 306: *p = w
  , .base (.ADDI .x5  .x5  (8 : BitVec 12))                     -- 307: p += 8
  , .base (.BNE  .x5  .x19 (relBranchOff 308 KND_SHIFTLOOP_IDX))-- 308: loop while p != zEnd
  ]

/-- Epilogue `[309..328]` (20 instrs, 20 cyc): store `qcnt256`, restore `s0..s11` (`x26` last), `RET`. -/
def kleinNDEpilogueCode : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 8))              -- 309: 0x8000
  , .base (.ADD  .x5  .x26 .x5)                         -- 310: savePtr + 0x8000
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1968)))   -- 311: qcntPtr
  , .base (.SD   .x5  .x20 (0  : BitVec 12))            -- 312: store w0
  , .base (.SD   .x5  .x21 (8  : BitVec 12))            -- 313: store w1
  , .base (.SD   .x5  .x22 (16 : BitVec 12))            -- 314: store w2
  , .base (.SD   .x5  .x23 (24 : BitVec 12))            -- 315: store w3
  , .base (.LD   .x8  .x26 (0  : BitVec 12))            -- 316: restore s0
  , .base (.LD   .x9  .x26 (8  : BitVec 12))            -- 317: restore s1
  , .base (.LD   .x18 .x26 (16 : BitVec 12))            -- 318: restore s2
  , .base (.LD   .x19 .x26 (24 : BitVec 12))            -- 319: restore s3
  , .base (.LD   .x20 .x26 (32 : BitVec 12))            -- 320: restore s4
  , .base (.LD   .x21 .x26 (40 : BitVec 12))            -- 321: restore s5
  , .base (.LD   .x22 .x26 (48 : BitVec 12))            -- 322: restore s6
  , .base (.LD   .x23 .x26 (56 : BitVec 12))            -- 323: restore s7
  , .base (.LD   .x24 .x26 (64 : BitVec 12))            -- 324: restore s8
  , .base (.LD   .x25 .x26 (72 : BitVec 12))            -- 325: restore s9
  , .base (.LD   .x27 .x26 (88 : BitVec 12))            -- 326: restore s11 (before x26!)
  , .base (.LD   .x26 .x26 (80 : BitVec 12))            -- 327: restore s10 (last!)
  , .base (.JALR .x0  .x1  (0  : BitVec 12))            -- 328: RET
  ]

/-- Complete relocatable N-dimensional GPV Klein sampler (`329` RV64IM instructions, zero `.rodata`). -/
def kleinNDCode : List Instruction :=
  kleinNDPrologueCode ++
  kleinNDMacSetupCode ++
  kleinNDMacBodyCode ++
  kleinNDExtractCode ++
  klein1DCode ++
  kleinNDCoordFooterCode ++
  kleinNDShiftCode ++
  kleinNDEpilogueCode

private theorem kleinNDPrologueSaveCode_length : kleinNDPrologueSaveCode.length = 15 := rfl
private theorem kleinNDPrologueConstsCode_length : kleinNDPrologueConstsCode.length = 36 := by
  unfold kleinNDPrologueConstsCode; simp only [List.length_append, List.length_cons, List.length_nil]
  rfl
private theorem kleinNDPrologueQcntCode_length : kleinNDPrologueQcntCode.length = 7 := rfl
private theorem kleinNDProloguePtrsCode_length : kleinNDProloguePtrsCode.length = 12 := rfl
private theorem kleinNDPrologueCode_length : kleinNDPrologueCode.length = 70 := by
  unfold kleinNDPrologueCode
  simp only [List.length_append, kleinNDPrologueSaveCode_length, kleinNDPrologueConstsCode_length,
    kleinNDPrologueQcntCode_length, kleinNDProloguePtrsCode_length]
private theorem kleinNDMacSetupCode_length : kleinNDMacSetupCode.length = 5 := rfl
private theorem kleinNDMacBodyCode_length : kleinNDMacBodyCode.length = 24 := by
  unfold kleinNDMacBodyCode; simp only [List.length_append, List.length_cons, List.length_nil]
  rfl
private theorem kleinNDExtractCode_length : kleinNDExtractCode.length = 5 := rfl
private theorem kleinNDCoordFooterCode_length : kleinNDCoordFooterCode.length = 6 := rfl
private theorem kleinNDShiftCode_length : kleinNDShiftCode.length = 7 := rfl
private theorem kleinNDEpilogueCode_length : kleinNDEpilogueCode.length = 20 := rfl

theorem kleinNDCode_length : kleinNDCode.length = 329 := by
  unfold kleinNDCode
  simp only [List.length_append, kleinNDPrologueCode_length, kleinNDMacSetupCode_length,
    kleinNDMacBodyCode_length, kleinNDExtractCode_length, klein1DCode_length,
    kleinNDCoordFooterCode_length, kleinNDShiftCode_length, kleinNDEpilogueCode_length]

theorem kleinNDCode_encodable : kleinNDCode.all isEncodable = true := by
  unfold kleinNDCode kleinNDPrologueCode kleinNDPrologueSaveCode kleinNDPrologueConstsCode
    kleinNDPrologueQcntCode kleinNDProloguePtrsCode kleinNDMacSetupCode kleinNDMacBodyCode
    kleinNDExtractCode kleinNDCoordFooterCode kleinNDShiftCode kleinNDEpilogueCode
  simp only [List.all_append, Bool.and_eq_true, klein1DCode_encodable, mac64x128Code_encodable,
    li64Code_encodable, true_and, and_true]
  decide

-- O(1) structural subslice extractors (`++` is left-associative, zero deep unfolding!):
theorem slice_knd_epilogue {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + KND_EPILOGUE_IDX) kleinNDEpilogueCode := by
  have h1 := h.right
  simp only [List.length_append, kleinNDPrologueCode_length, kleinNDMacSetupCode_length,
    kleinNDMacBodyCode_length, kleinNDExtractCode_length, klein1DCode_length,
    kleinNDCoordFooterCode_length, kleinNDShiftCode_length] at h1
  exact h1

theorem slice_knd_shift {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + KND_SHIFT_IDX) kleinNDShiftCode := by
  have h1 := h.left.right
  simp only [List.length_append, kleinNDPrologueCode_length, kleinNDMacSetupCode_length,
    kleinNDMacBodyCode_length, kleinNDExtractCode_length, klein1DCode_length,
    kleinNDCoordFooterCode_length] at h1
  exact h1

theorem slice_knd_footer {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + KND_FOOTER_IDX) kleinNDCoordFooterCode := by
  have h1 := h.left.left.right
  simp only [List.length_append, kleinNDPrologueCode_length, kleinNDMacSetupCode_length,
    kleinNDMacBodyCode_length, kleinNDExtractCode_length, klein1DCode_length] at h1
  exact h1

theorem slice_knd_klein1D {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + KND_KLEIN1D_IDX) klein1DCode := by
  have h1 := h.left.left.left.right
  simp only [List.length_append, kleinNDPrologueCode_length, kleinNDMacSetupCode_length,
    kleinNDMacBodyCode_length, kleinNDExtractCode_length] at h1
  exact h1

theorem slice_knd_extract {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + KND_EXTRACT_IDX) kleinNDExtractCode := by
  have h1 := h.left.left.left.left.right
  simp only [List.length_append, kleinNDPrologueCode_length, kleinNDMacSetupCode_length,
    kleinNDMacBodyCode_length] at h1
  exact h1

theorem slice_knd_macBody {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + KND_MACBODY_IDX) kleinNDMacBodyCode := by
  have h1 := h.left.left.left.left.left.right
  simp only [List.length_append, kleinNDPrologueCode_length, kleinNDMacSetupCode_length] at h1
  exact h1

theorem slice_knd_mac64 {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + KND_MAC64_IDX) mac64x128Code := by
  have h1 := (slice_knd_macBody h).left.right
  rwa [show ([Instruction.base (.LD .x10 .x16 (0 : BitVec 12)),
              Instruction.base (.LD .x11 .x8 (0 : BitVec 12)),
              Instruction.base (.LD .x12 .x8 (8 : BitVec 12))]).length = 3 from rfl,
       Nat.add_assoc] at h1

theorem slice_knd_macSetup {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + KND_COORD_IDX) kleinNDMacSetupCode := by
  have h1 := h.left.left.left.left.left.left.right
  rwa [kleinNDPrologueCode_length] at h1

theorem slice_knd_prologue {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image base kleinNDPrologueCode :=
  h.left.left.left.left.left.left.left

theorem slice_knd_prologuePtrs {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + 58) kleinNDProloguePtrsCode := by
  have h1 := (slice_knd_prologue h).right
  simp only [List.length_append, kleinNDPrologueSaveCode_length,
    kleinNDPrologueConstsCode_length, kleinNDPrologueQcntCode_length] at h1
  exact h1

theorem slice_knd_prologueQcnt {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + 51) kleinNDPrologueQcntCode := by
  have h1 := (slice_knd_prologue h).left.right
  simp only [List.length_append, kleinNDPrologueSaveCode_length,
    kleinNDPrologueConstsCode_length] at h1
  exact h1

theorem slice_knd_prologueConsts {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + 15) kleinNDPrologueConstsCode := by
  have h1 := (slice_knd_prologue h).left.left.right
  rwa [kleinNDPrologueSaveCode_length] at h1

theorem slice_knd_prologueSave {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + 0) kleinNDPrologueSaveCode := by
  simpa only [Nat.add_zero] using (slice_knd_prologue h).left.left.left

theorem slice_knd_liLn2 {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + 15) (li64Code .x5 (BitVec.ofNat 64 LN2_FP)) :=
  (slice_knd_prologueConsts h).left.left.left.left.left

theorem slice_knd_liInvELo {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + 27) (li64Code .x5 (BitVec.ofNat 64 INV_E_LO)) := by
  have h1 := (slice_knd_prologueConsts h).left.left.left.right
  simp only [List.length_append, List.length_cons, List.length_nil,
    show (li64Code .x5 (BitVec.ofNat 64 LN2_FP)).length = 11 from rfl, Nat.add_assoc] at h1
  exact h1

theorem slice_knd_liInvEHi {image : Image} {base : Nat} (h : SliceAt image base kleinNDCode) :
    SliceAt image (base + 39) (li64Code .x5 (BitVec.ofNat 64 INV_E_HI)) := by
  have h1 := (slice_knd_prologueConsts h).left.right
  simp only [List.length_append, List.length_cons, List.length_nil,
    show (li64Code .x5 (BitVec.ofNat 64 LN2_FP)).length = 11 from rfl,
    show (li64Code .x5 (BitVec.ofNat 64 INV_E_LO)).length = 11 from rfl, Nat.add_assoc] at h1
  exact h1

-- =====================================================================
-- Section 2: Memory Framing, Invariants & Pure BitVec Helpers
-- =====================================================================

/-- Exact set of memory addresses that `kleinNDCode` may write:
`outZPtr[0..m-1]`, the 15-word `saveArea` (`sb + 0x45D000`), and 4-word `qcnt256` (`sb + 0x464850`). -/
def KleinNDWritten (sb outZPtr m a : Nat) : Prop :=
  InRange a outZPtr (outZPtr + 8 * m) ∨
  InRange a (sb + KLEIN_OFF_SAVE) (sb + KLEIN_OFF_SAVE + 120) ∨
  InRange a (sb + KLEIN_OFF_QCNT) (sb + KLEIN_OFF_QCNT + 32)

/-- Registers preserved end-to-end by `kleinNDCode` (`IsCalleeSaved` + `x0, x2, x3, x4`). -/
def KleinNDPreserved (r : Reg) : Prop :=
  r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨
  r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

instance instDecKleinNDPreserved (r : Reg) : Decidable (KleinNDPreserved r) := by
  unfold KleinNDPreserved; infer_instance

theorem kleinNDPreserved_of_isCalleeSaved {r : Reg} (h : IsCalleeSaved r) : KleinNDPreserved r := by
  unfold IsCalleeSaved at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Memory validity predicate for `kleinNDCode` on scratch base `sb`, dimension `1 ≤ m ≤ 65`,
output buffer `outZPtr`, `P = 126` matrix `M`, and per-coordinate table `params`. -/
def KleinNDMemValid (regions : MemoryRegions) (image : Image) (s : State)
    (sb outZPtr m : Nat) (M : Nat → Nat → Int) (params : Nat → KleinCoordParam) : Prop :=
  1 ≤ m ∧ m ≤ 65 ∧
  BufOk regions image (sb + KLEIN_OFF_M) (2 * kleinTriWords m) false ∧
  BufOk regions image (sb + KLEIN_OFF_PARAMS) (4 * m) false ∧
  BufOk regions image (sb + KLEIN_OFF_SAVE) 15 true ∧
  BufOk regions image (sb + KLEIN_OFF_QCNT) 4 true ∧
  BufOk regions image outZPtr m true ∧
  (outZPtr + 8 * m ≤ sb + KLEIN_OFF_M ∨ sb + KLEIN_OFF_QCNT + 32 ≤ outZPtr) ∧
  (∀ j i, j < i → i < m →
    toInt128 (rdW s (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i))
             (rdW s (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8)) = M i j ∧
    -(2 ^ 126 : Int) ≤ M i j ∧ M i j ≤ (2 ^ 126 : Int)) ∧
  (∀ j, j < m →
    rdW s (sb + KLEIN_OFF_PARAMS + 32 * j + 0)  = (params j).invSig2Lo ∧
    rdW s (sb + KLEIN_OFF_PARAMS + 32 * j + 8)  = (params j).invSig2Hi ∧
    rdW s (sb + KLEIN_OFF_PARAMS + 32 * j + 16) = (params j).cMaxFp ∧
    rdW s (sb + KLEIN_OFF_PARAMS + 32 * j + 24) = BitVec.ofNat 64 (params j).m_j)

/-- Helper: `KleinNDMemValid` is preserved by any write inside `KleinNDWritten sb outZPtr m`. -/
theorem KleinNDMemValid.of_memExcept {regions : MemoryRegions} {image : Image}
    {s s' : State} {sb outZPtr m : Nat} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam}
    (h : KleinNDMemValid regions image s sb outZPtr m M params)
    (hmem : MemExcept s s' (KleinNDWritten sb outZPtr m)) :
    KleinNDMemValid regions image s' sb outZPtr m M params := by
  obtain ⟨hm1, hm65, hMbuf, hPbuf, hSbuf, hQbuf, hObuf, hdisj, hMval, hPval⟩ := h
  have hMlt := hMbuf.lt_pow64
  have hPlt := hPbuf.lt_pow64
  have htri_le : kleinTriWords m ≤ 2080 := by
    unfold kleinTriWords
    have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul hm65 (by omega)
    omega
  refine ⟨hm1, hm65, hMbuf, hPbuf, hSbuf, hQbuf, hObuf, hdisj, ?_, ?_⟩
  · intro j i hji him
    have hidx := kleinMIndex_lt_tri hji him
    have hlo : rdW s' (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i) =
        rdW s (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i) :=
      hmem.rdW_eq (by omega) (by
        unfold KleinNDWritten InRange
        unfold KLEIN_OFF_M KLEIN_OFF_QCNT at hdisj
        unfold KLEIN_OFF_M KLEIN_OFF_SAVE KLEIN_OFF_QCNT
        omega)
    have hhi : rdW s' (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8) =
        rdW s (sb + KLEIN_OFF_M + 16 * kleinMIndex m j i + 8) :=
      hmem.rdW_eq (by omega) (by
        unfold KleinNDWritten InRange
        unfold KLEIN_OFF_M KLEIN_OFF_QCNT at hdisj
        unfold KLEIN_OFF_M KLEIN_OFF_SAVE KLEIN_OFF_QCNT
        omega)
    rw [hlo, hhi]; exact hMval j i hji him
  · intro j hjm
    have hnw : ∀ off, off < 32 → ¬KleinNDWritten sb outZPtr m (sb + KLEIN_OFF_PARAMS + 32 * j + off) := by
      intro off hoff
      unfold KleinNDWritten InRange
      unfold KLEIN_OFF_M KLEIN_OFF_QCNT at hdisj
      unfold KLEIN_OFF_PARAMS KLEIN_OFF_SAVE KLEIN_OFF_QCNT
      omega
    rw [hmem.rdW_eq (by omega) (hnw 0 (by decide)),
        hmem.rdW_eq (by omega) (hnw 8 (by decide)),
        hmem.rdW_eq (by omega) (hnw 16 (by decide)),
        hmem.rdW_eq (by omega) (hnw 24 (by decide))]
    exact hPval j hjm

/-- Save-area invariant after prologue: `s0..s11` saved from `s0`, and `(LN2_FP, INV_E_LO, INV_E_HI)` stored. -/
def KleinNDSaveValid (s s0 : State) (sb : Nat) : Prop :=
  rdW s (sb + KLEIN_OFF_SAVE + 0)   = s0.getReg .x8 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 8)   = s0.getReg .x9 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 16)  = s0.getReg .x18 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 24)  = s0.getReg .x19 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 32)  = s0.getReg .x20 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 40)  = s0.getReg .x21 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 48)  = s0.getReg .x22 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 56)  = s0.getReg .x23 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 64)  = s0.getReg .x24 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 72)  = s0.getReg .x25 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 80)  = s0.getReg .x26 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 88)  = s0.getReg .x27 ∧
  rdW s (sb + KLEIN_OFF_SAVE + 96)  = BitVec.ofNat 64 LN2_FP ∧
  rdW s (sb + KLEIN_OFF_SAVE + 104) = BitVec.ofNat 64 INV_E_LO ∧
  rdW s (sb + KLEIN_OFF_SAVE + 112) = BitVec.ofNat 64 INV_E_HI

theorem KleinNDSaveValid.of_memOnlyIn {s s' s0 : State} {sb lo hi : Nat}
    (hs : KleinNDSaveValid s s0 sb)
    (hS : sb + KLEIN_OFF_SAVE + 120 ≤ 2 ^ 64)
    (hdisj : hi ≤ sb + KLEIN_OFF_SAVE ∨ sb + KLEIN_OFF_SAVE + 120 ≤ lo)
    (hm : MemOnlyIn s s' lo hi) :
    KleinNDSaveValid s' s0 sb := by
  have heq : ∀ off, off < 120 → rdW s' (sb + KLEIN_OFF_SAVE + off) = rdW s (sb + KLEIN_OFF_SAVE + off) :=
    fun off hoff => hm.rdW_eq (by omega) (by omega)
  exact ⟨(heq 0 (by decide)).trans hs.1, (heq 8 (by decide)).trans hs.2.1,
    (heq 16 (by decide)).trans hs.2.2.1, (heq 24 (by decide)).trans hs.2.2.2.1,
    (heq 32 (by decide)).trans hs.2.2.2.2.1, (heq 40 (by decide)).trans hs.2.2.2.2.2.1,
    (heq 48 (by decide)).trans hs.2.2.2.2.2.2.1, (heq 56 (by decide)).trans hs.2.2.2.2.2.2.2.1,
    (heq 64 (by decide)).trans hs.2.2.2.2.2.2.2.2.1, (heq 72 (by decide)).trans hs.2.2.2.2.2.2.2.2.2.1,
    (heq 80 (by decide)).trans hs.2.2.2.2.2.2.2.2.2.2.1, (heq 88 (by decide)).trans hs.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq 96 (by decide)).trans hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq 104 (by decide)).trans hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq 112 (by decide)).trans hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem KleinNDMemValid.toKlein1DMemValid {regions : MemoryRegions} {image : Image}
    {s s0 : State} {sb outZPtr m j : Nat} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam}
    (h : KleinNDMemValid regions image s sb outZPtr m M params)
    (hsave : KleinNDSaveValid s s0 sb) (hj : j < m) :
    Klein1DMemValid regions image s (sb + KLEIN_OFF_PARAMS + 32 * j) (sb + KLEIN_OFF_SAVE) (params j) := by
  obtain ⟨_, _, _, hPbuf, hSbuf, _, _, _, _, hPval⟩ := h
  have hPsub : BufOk regions image (sb + KLEIN_OFF_PARAMS + 32 * j) 4 false := by
    have := hPbuf.sub (off := 4 * j) (n := 4) (by omega)
    rwa [show sb + KLEIN_OFF_PARAMS + 8 * (4 * j) = sb + KLEIN_OFF_PARAMS + 32 * j by omega] at this
  have hPv := hPval j hj
  exact ⟨hPsub, hSbuf.toRead, hPv.1, hPv.2.1, hPv.2.2.1, hPv.2.2.2,
    hsave.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsave.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsave.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Pure `BitVec 64` signed left shift exactness for `z ∈ [-2^56, 2^56)` and `sh ≤ 3`. -/
theorem bv64_shl_toInt_of_range56 (z : BitVec 64) {sh : Nat} (hsh : sh ≤ 3)
    (hlo : -(2 ^ 56 : Int) ≤ z.toInt) (hhi : z.toInt < (2 ^ 56 : Int)) :
    (z <<< sh).toInt = z.toInt * (2 ^ sh : Int) ∧
    -(2 ^ (56 + sh) : Int) ≤ (z <<< sh).toInt ∧
    (z <<< sh).toInt < (2 ^ (56 + sh) : Int) := by
  have hpow_le : (2 ^ sh : Nat) ≤ 8 := by
    rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hpow_pos : 0 < (2 ^ sh : Nat) := by positivity
  have hsh_nat : (z <<< sh).toNat = (z.toNat * 2 ^ sh) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hzlt := z.isLt
  have hres : (z <<< sh).toInt = z.toInt * (2 ^ sh : Int) := by
    rw [bv64_toInt_eq z] at hlo hhi ⊢
    rw [bv64_toInt_eq (z <<< sh), hsh_nat]
    by_cases hneg : z.toNat < 2 ^ 63
    · simp only [hneg, ↓reduceIte] at hlo hhi ⊢
      have hz56 : z.toNat < 2 ^ 56 := by omega
      have hmul59 : z.toNat * 2 ^ sh < 2 ^ 63 := by nlinarith
      have hmod : (z.toNat * 2 ^ sh) % 2 ^ 64 = z.toNat * 2 ^ sh := Nat.mod_eq_of_lt (by omega)
      rw [hmod, if_pos hmul59]; push_cast; ring
    · simp only [hneg, ↓reduceIte] at hlo hhi ⊢
      have hz_ge : 2 ^ 64 - 2 ^ 56 ≤ z.toNat := by omega
      have hdiff_le : 2 ^ 64 - z.toNat ≤ 2 ^ 56 := by omega
      have hdiff_pos : 0 < 2 ^ 64 - z.toNat := by omega
      set d := 2 ^ 64 - z.toNat
      have hz_eq : z.toNat = 2 ^ 64 - d := by omega
      have hmul_eq : z.toNat * 2 ^ sh = (2 ^ sh - 1) * 2 ^ 64 + (2 ^ 64 - d * 2 ^ sh) := by
        have h1 : d * 2 ^ sh ≤ 2 ^ 59 := by nlinarith
        have h2 : z.toNat * 2 ^ sh + d * 2 ^ sh = 2 ^ 64 * 2 ^ sh := by
          rw [← Nat.add_mul, hz_eq, Nat.sub_add_cancel (by omega)]
        have h3 : (2 ^ sh - 1) * 2 ^ 64 + 2 ^ 64 = 2 ^ 64 * 2 ^ sh := by
          have := Nat.sub_add_cancel hpow_pos; nlinarith
        omega
      have hrem_lt : 2 ^ 64 - d * 2 ^ sh < 2 ^ 64 := by
        have : 0 < d * 2 ^ sh := Nat.mul_pos hdiff_pos hpow_pos
        omega
      have hrem_ge : 2 ^ 63 ≤ 2 ^ 64 - d * 2 ^ sh := by
        have : d * 2 ^ sh ≤ 2 ^ 59 := by nlinarith
        omega
      have hmod : (z.toNat * 2 ^ sh) % 2 ^ 64 = 2 ^ 64 - d * 2 ^ sh := by
        rw [hmul_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      rw [hmod, if_neg (by omega)]
      have hcast1 : ((2 ^ 64 - d * 2 ^ sh : Nat) : Int) = (2 ^ 64 : Int) - (d : Int) * (2 ^ sh : Int) := by
        have hle : d * 2 ^ sh ≤ 2 ^ 64 := by nlinarith
        rw [Nat.cast_sub hle]; push_cast; ring
      have hcast2 : (d : Int) = (2 ^ 64 : Int) - (z.toNat : Int) := by
        dsimp only [d]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast1, hcast2]; push_cast; ring
  have hp56 : (2 ^ (56 + sh) : Int) = (2 ^ 56 : Int) * (2 ^ sh : Int) := by
    rw [pow_add]
  have hpi : (0 : Int) < (2 ^ sh : Int) := by positivity
  refine ⟨hres, ?_, ?_⟩
  · rw [hres, hp56]; nlinarith
  · rw [hres, hp56]; nlinarith

-- Small LUI / address helpers (zero-overhead `rfl` / `omega`):
private theorem lui_45D :
    (((BitVec.ofNat 20 0x45D).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 KLEIN_OFF_SAVE := rfl

private theorem lui_440 :
    (((BitVec.ofNat 20 0x440).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 KLEIN_OFF_M := rfl

private theorem lui_45C :
    (((BitVec.ofNat 20 0x45C).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 KLEIN_OFF_PARAMS := rfl

theorem lui_8 :
    (((BitVec.ofNat 20 8).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 0x8000 := rfl

theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

theorem bv64_qcnt_addr (sb : Nat) :
    (BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) + BitVec.ofNat 64 0x8000) +
      signExtend12 (BitVec.ofInt 12 (-1968)) = BitVec.ofNat 64 (sb + KLEIN_OFF_QCNT) := by
  rw [bv64_add_ofNat, show signExtend12 (BitVec.ofInt 12 (-1968)) = BitVec.ofInt 64 (-1968) from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.ofInt 64 (-1968)).toNat = 2 ^ 64 - 1968 from rfl]
  unfold KLEIN_OFF_SAVE KLEIN_OFF_QCNT
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have heq : sb + 0x45D000 + 0x8000 + (2 ^ 64 - 1968) = (sb + 0x464850) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right]

theorem bv64_add_sext12_nat (a b : Nat) (hb : b < 2048) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 b) = BitVec.ofNat 64 (a + b) := by
  rw [sext12_ofNat hb, bv64_add_ofNat]

theorem bv64_sub_sext12_nat {a b : Nat} (hle : b ≤ a) (hb : b ≤ 2048) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofInt 12 (-(b : Int))) = BitVec.ofNat 64 (a - b) := by
  have hsext : signExtend12 (BitVec.ofInt 12 (-(b : Int))) = BitVec.ofInt 64 (-(b : Int)) := by
    apply BitVec.eq_of_toInt_eq
    unfold signExtend12
    have h12 : (-(b : Int)).bmod (2 ^ 12) = -(b : Int) := Int.bmod_eq_of_le (by omega) (by omega)
    have h64 : (-(b : Int)).bmod (2 ^ 64) = -(b : Int) := Int.bmod_eq_of_le (by omega) (by omega)
    rw [BitVec.toInt_signExtend, show min 64 12 = 12 from rfl,
        BitVec.toInt_ofInt, BitVec.toInt_ofInt, h12, h64]
    exact h12
  rw [hsext]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  by_cases hb0 : b = 0
  · subst hb0; simp only [Nat.cast_zero, neg_zero, Int.zero_emod, Int.toNat_zero, Nat.add_zero, Nat.mod_mod, Nat.sub_zero]
  · have hm : (-(b : Int)) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) - (b : Int) := by
      rw [← Int.add_emod_right (-(b : Int)) ((2 ^ 64 : Nat) : Int),
          show -(b : Int) + ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) - (b : Int) by ring,
          Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm, show (((2 ^ 64 : Nat) : Int) - (b : Int)).toNat = 2 ^ 64 - b by omega,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a + (2 ^ 64 - b) = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right]

-- =====================================================================
-- Section 3: Deterministic Prologue Spec (`kleinNDPrologue_spec`, 70 cyc)
-- =====================================================================

private theorem prologueSave_spec {regions : MemoryRegions} {image : Image} {base sb : Nat}
    {s : State}
    (hslice : SliceAt image base kleinNDCode)
    (hSbuf : BufOk regions image (sb + KLEIN_OFF_SAVE) 15 true)
    (hpc : s.pc = pcAt base) (hx10 : s.getReg .x10 = BitVec.ofNat 64 sb) :
    ∃ s' : State, GuardedRuns regions image s s' 15 15 ∧
      s'.pc = pcAt (base + 15) ∧
      MemOnlyIn s s' (sb + KLEIN_OFF_SAVE) (sb + KLEIN_OFF_SAVE + 96) ∧
      s'.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) ∧
      (∀ r, r ≠ .x5 → r ≠ .x26 → s'.getReg r = s.getReg r) ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 0)  = s.getReg .x8 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 8)  = s.getReg .x9 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 16) = s.getReg .x18 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 24) = s.getReg .x19 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 32) = s.getReg .x20 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 40) = s.getReg .x21 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 48) = s.getReg .x22 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 56) = s.getReg .x23 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 64) = s.getReg .x24 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 72) = s.getReg .x25 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 80) = s.getReg .x26 ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 88) = s.getReg .x27 := by
  have hs := slice_knd_prologueSave hslice
  have hpc0 : s.pc = pcAt (base + 0 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hs (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hs (k := 1) (by decide) hpc1) hpc1 (by decide)
  have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) := by
    rw [hv2, hr1 .x10 (by decide), hx10, hv1, lui_45D, bv64_add_ofNat]
  have h2_oth : ∀ r, r ≠ .x5 → s2.getReg r = s.getReg r := fun r h5 => (hr2 r h5).trans (hr1 r h5)
  have haddr : ∀ k, k < 12 → s2.getReg .x5 + signExtend12 (BitVec.ofNat 12 (8 * k)) =
      BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE + 8 * k) := fun k hk => by
    rw [h2_5, bv64_add_sext12_nat _ _ (by omega)]
  obtain ⟨s3, r3, hpc3, hw3, hne3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 2) (by decide) hpc2) hpc2 hSbuf (i := 0) (by decide) (haddr 0 (by decide))
  obtain ⟨s4, r4, hpc4, hw4, hne4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 3) (by decide) hpc3) hpc3 hSbuf (i := 1) (by decide) (by rw [hr3]; exact haddr 1 (by decide))
  obtain ⟨s5, r5, hpc5, hw5, hne5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 4) (by decide) hpc4) hpc4 hSbuf (i := 2) (by decide) (by rw [hr4, hr3]; exact haddr 2 (by decide))
  obtain ⟨s6, r6, hpc6, hw6, hne6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 5) (by decide) hpc5) hpc5 hSbuf (i := 3) (by decide) (by rw [hr5, hr4, hr3]; exact haddr 3 (by decide))
  obtain ⟨s7, r7, hpc7, hw7, hne7, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 6) (by decide) hpc6) hpc6 hSbuf (i := 4) (by decide) (by rw [hr6, hr5, hr4, hr3]; exact haddr 4 (by decide))
  obtain ⟨s8, r8, hpc8, hw8, hne8, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 7) (by decide) hpc7) hpc7 hSbuf (i := 5) (by decide) (by rw [hr7, hr6, hr5, hr4, hr3]; exact haddr 5 (by decide))
  obtain ⟨s9, r9, hpc9, hw9, hne9, hr9⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 8) (by decide) hpc8) hpc8 hSbuf (i := 6) (by decide) (by rw [hr8, hr7, hr6, hr5, hr4, hr3]; exact haddr 6 (by decide))
  obtain ⟨s10, r10, hpc10, hw10, hne10, hr10⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 9) (by decide) hpc9) hpc9 hSbuf (i := 7) (by decide) (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3]; exact haddr 7 (by decide))
  obtain ⟨s11, r11, hpc11, hw11, hne11, hr11⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 10) (by decide) hpc10) hpc10 hSbuf (i := 8) (by decide) (by rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3]; exact haddr 8 (by decide))
  obtain ⟨s12, r12, hpc12, hw12, hne12, hr12⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 11) (by decide) hpc11) hpc11 hSbuf (i := 9) (by decide) (by rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3]; exact haddr 9 (by decide))
  obtain ⟨s13, r13, hpc13, hw13, hne13, hr13⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 12) (by decide) hpc12) hpc12 hSbuf (i := 10) (by decide) (by rw [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3]; exact haddr 10 (by decide))
  obtain ⟨s14, r14, hpc14, hw14, hne14, hr14⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hs (k := 13) (by decide) hpc13) hpc13 hSbuf (i := 11) (by decide) (by rw [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3]; exact haddr 11 (by decide))
  obtain ⟨s15, r15, hpc15, hm15, hv15, hr15⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hs (k := 14) (by decide) hpc14) hpc14 (by decide)
  have h14_r : ∀ r, s14.getReg r = s2.getReg r := fun r => by
    rw [hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3]
  have hSlt := hSbuf.lt_pow64
  have hrd15 : ∀ a, rdW s15 a = rdW s14 a := fun a => by unfold rdW MachineState.getMem; rw [hm15]
  have hmo : MemOnlyIn s s15 (sb + KLEIN_OFF_SAVE) (sb + KLEIN_OFF_SAVE + 96) := by
    intro a ha hdisj
    rw [hrd15, hne14 a ha (by omega), hne13 a ha (by omega), hne12 a ha (by omega),
        hne11 a ha (by omega), hne10 a ha (by omega), hne9 a ha (by omega),
        hne8 a ha (by omega), hne7 a ha (by omega), hne6 a ha (by omega),
        hne5 a ha (by omega), hne4 a ha (by omega), hne3 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm2, hm1]
  have hrun : GuardedRuns regions image s s15 15 15 :=
    (((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
      r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15
  refine ⟨s15, hrun, by rw [hpc15]; try congr 1, hmo,
    by rw [hv15, h14_r .x5, h2_5, sext12_zero, BitVec.add_zero],
    fun r h5 h26 => by rw [hr15 r h26, h14_r r, h2_oth r h5],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hne11 _ (by omega) (by omega), hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega),
        hne8 _ (by omega) (by omega), hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega),
        hne5 _ (by omega) (by omega), hne4 _ (by omega) (by omega), hw3, h2_oth .x8 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hne11 _ (by omega) (by omega), hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega),
        hne8 _ (by omega) (by omega), hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega),
        hne5 _ (by omega) (by omega), hw4, hr3, h2_oth .x9 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hne11 _ (by omega) (by omega), hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega),
        hne8 _ (by omega) (by omega), hne7 _ (by omega) (by omega), hne6 _ (by omega) (by omega),
        hw5, hr4, hr3, h2_oth .x18 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hne11 _ (by omega) (by omega), hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega),
        hne8 _ (by omega) (by omega), hne7 _ (by omega) (by omega), hw6, hr5, hr4, hr3, h2_oth .x19 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hne11 _ (by omega) (by omega), hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega),
        hne8 _ (by omega) (by omega), hw7, hr6, hr5, hr4, hr3, h2_oth .x20 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hne11 _ (by omega) (by omega), hne10 _ (by omega) (by omega), hne9 _ (by omega) (by omega),
        hw8, hr7, hr6, hr5, hr4, hr3, h2_oth .x21 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hne11 _ (by omega) (by omega), hne10 _ (by omega) (by omega), hw9, hr8, hr7, hr6, hr5, hr4, hr3, h2_oth .x22 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hne11 _ (by omega) (by omega), hw10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, h2_oth .x23 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega), hne12 _ (by omega) (by omega),
        hw11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, h2_oth .x24 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega), hne13 _ (by omega) (by omega),
        hw12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, h2_oth .x25 (by decide)]
  · rw [hrd15, hne14 _ (by omega) (by omega),
        hw13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, h2_oth .x26 (by decide)]
  · rw [hrd15, hw14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, h2_oth .x27 (by decide)]

private theorem prologueConsts_spec {regions : MemoryRegions} {image : Image} {base sb : Nat}
    {s : State}
    (hslice : SliceAt image base kleinNDCode)
    (hSbuf : BufOk regions image (sb + KLEIN_OFF_SAVE) 15 true)
    (hpc : s.pc = pcAt (base + 15))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE)) :
    ∃ s' : State, GuardedRuns regions image s s' 36 36 ∧
      s'.pc = pcAt (base + 51) ∧
      MemOnlyIn s s' (sb + KLEIN_OFF_SAVE + 96) (sb + KLEIN_OFF_SAVE + 120) ∧
      (∀ r, r ≠ .x5 → s'.getReg r = s.getReg r) ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 96)  = BitVec.ofNat 64 LN2_FP ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 104) = BitVec.ofNat 64 INV_E_LO ∧
      rdW s' (sb + KLEIN_OFF_SAVE + 112) = BitVec.ofNat 64 INV_E_HI := by
  have hSlt := hSbuf.lt_pow64
  have hc := slice_knd_prologueConsts hslice
  -- 1. LN2_FP at [15..26]
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    li64_spec (regions := regions) (by decide) (BitVec.ofNat 64 LN2_FP) (slice_knd_liLn2 hslice) hpc
  have hpc1' : s1.pc = pcAt (base + 15 + 11) := by rw [hpc1]; try congr 1
  obtain ⟨s2, r2, hpc2, hw2, hne2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hc (k := 11) (by decide) hpc1') hpc1' hSbuf (i := 12) (by decide)
      (by rw [hr1 .x26 (by decide), hx26, show signExtend12 (96 : BitVec 12) = BitVec.ofNat 64 96 from rfl, bv64_add_ofNat])
  have hpc2' : s2.pc = pcAt (base + 27) := by rw [hpc2]; try congr 1
  -- 2. INV_E_LO at [27..38]
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    li64_spec (regions := regions) (by decide) (BitVec.ofNat 64 INV_E_LO) (slice_knd_liInvELo hslice) hpc2'
  have hpc3' : s3.pc = pcAt (base + 15 + 23) := by rw [hpc3]; try congr 1
  obtain ⟨s4, r4, hpc4, hw4, hne4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hc (k := 23) (by decide) hpc3') hpc3' hSbuf (i := 13) (by decide)
      (by rw [hr3 .x26 (by decide), hr2, hr1 .x26 (by decide), hx26, show signExtend12 (104 : BitVec 12) = BitVec.ofNat 64 104 from rfl, bv64_add_ofNat])
  have hpc4' : s4.pc = pcAt (base + 39) := by rw [hpc4]; try congr 1
  -- 3. INV_E_HI at [39..50]
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    li64_spec (regions := regions) (by decide) (BitVec.ofNat 64 INV_E_HI) (slice_knd_liInvEHi hslice) hpc4'
  have hpc5' : s5.pc = pcAt (base + 15 + 35) := by rw [hpc5]; try congr 1
  obtain ⟨s6, r6, hpc6, hw6, hne6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hc (k := 35) (by decide) hpc5') hpc5' hSbuf (i := 14) (by decide)
      (by rw [hr5 .x26 (by decide), hr4, hr3 .x26 (by decide), hr2, hr1 .x26 (by decide), hx26, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 from rfl, bv64_add_ofNat])
  have hmo : MemOnlyIn s s6 (sb + KLEIN_OFF_SAVE + 96) (sb + KLEIN_OFF_SAVE + 120) := by
    intro a ha hdisj
    rw [hne6 a ha (by omega)]
    rw [show rdW s5 a = rdW s4 a from by unfold rdW MachineState.getMem; rw [hm5]]
    rw [hne4 a ha (by omega)]
    have h32 : rdW s3 a = rdW s2 a := by unfold rdW MachineState.getMem; rw [hm3]
    rw [h32, hne2 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm1]
  have hrun : GuardedRuns regions image s s6 36 36 :=
    ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  refine ⟨s6, hrun, by rw [hpc6]; try congr 1, hmo,
    fun r h5 => by rw [hr6, hr5 r h5, hr4, hr3 r h5, hr2, hr1 r h5], ?_, ?_, ?_⟩
  · rw [hne6 _ (by omega) (by omega), show rdW s5 _ = rdW s4 _ from by unfold rdW MachineState.getMem; rw [hm5],
        hne4 _ (by omega) (by omega), show rdW s3 _ = rdW s2 _ from by unfold rdW MachineState.getMem; rw [hm3],
        hw2, hv1]
  · rw [hne6 _ (by omega) (by omega), show rdW s5 _ = rdW s4 _ from by unfold rdW MachineState.getMem; rw [hm5],
        hw4, hv3]
  · rw [hw6, hv5]

private theorem prologueQcntPtrs_spec {regions : MemoryRegions} {image : Image} {base sb outZPtr m shift : Nat}
    {s : State}
    (hslice : SliceAt image base kleinNDCode)
    (hQbuf : BufOk regions image (sb + KLEIN_OFF_QCNT) 4 false)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65)
    (hpc : s.pc = pcAt (base + 51))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outZPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 shift)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE)) :
    ∃ s' : State, GuardedRuns regions image s s' 19 19 ∧
      s'.pc = pcAt (base + KND_COORD_IDX) ∧ s'.mem = s.mem ∧
      s'.getReg .x8  = BitVec.ofNat 64 (sb + KLEIN_OFF_M) ∧
      s'.getReg .x9  = BitVec.ofNat 64 (sb + KLEIN_OFF_PARAMS + 32 * (m - 1)) ∧
      s'.getReg .x18 = BitVec.ofNat 64 outZPtr ∧
      s'.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) ∧
      s'.getReg .x20 = rdW s (sb + KLEIN_OFF_QCNT + 0) ∧
      s'.getReg .x21 = rdW s (sb + KLEIN_OFF_QCNT + 8) ∧
      s'.getReg .x22 = rdW s (sb + KLEIN_OFF_QCNT + 16) ∧
      s'.getReg .x23 = rdW s (sb + KLEIN_OFF_QCNT + 24) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (outZPtr + 8 * (m - 1)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 shift ∧
      s'.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) ∧
      (∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 → s'.getReg r = s.getReg r) := by
  -- Part A: load qcnt256 [51..57] (7 steps)
  have hq := slice_knd_prologueQcnt hslice
  have hpc0 : s.pc = pcAt (base + 51 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1', hv1, hr1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hq (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hq (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hq (k := 2) (by decide) hpc2) hpc2 (by decide)
  have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 (sb + KLEIN_OFF_QCNT) := by
    rw [hv3, hv2, hr1 .x26 (by decide), hx26, hv1, lui_8, bv64_qcnt_addr]
  have h3_mem : s3.mem = s.mem := by rw [hm3, hm2, hm1']
  have h3_oth : ∀ r, r ≠ .x5 → s3.getReg r = s.getReg r := fun r h5 => (hr3 r h5).trans ((hr2 r h5).trans (hr1 r h5))
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hq (k := 3) (by decide) hpc3) hpc3 hQbuf (i := 0) (by decide)
      (by rw [h3_5, sext12_zero, BitVec.add_zero]; rfl) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hq (k := 4) (by decide) hpc4) hpc4 hQbuf (i := 1) (by decide)
      (by rw [hr4 .x5 (by decide), h3_5, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hq (k := 5) (by decide) hpc5) hpc5 hQbuf (i := 2) (by decide)
      (by rw [hr5 .x5 (by decide), hr4 .x5 (by decide), h3_5, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hq (k := 6) (by decide) hpc6) hpc6 hQbuf (i := 3) (by decide)
      (by rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), h3_5, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 from rfl, bv64_add_ofNat]) (by decide)
  have h7_mem : s7.mem = s.mem := by rw [hm7, hm6, hm5, hm4, h3_mem]
  have h7_oth : ∀ r, r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → s7.getReg r = s.getReg r :=
    fun r h5 h20 h21 h22 h23 => (hr7 r h23).trans ((hr6 r h22).trans ((hr5 r h21).trans ((hr4 r h20).trans (h3_oth r h5))))
  have h7_q0 : s7.getReg .x20 = rdW s (sb + KLEIN_OFF_QCNT + 0) := by
    rw [hr7 .x20 (by decide), hr6 .x20 (by decide), hr5 .x20 (by decide), hv4]; unfold rdW MachineState.getMem; rw [h3_mem]
  have h7_q1 : s7.getReg .x21 = rdW s (sb + KLEIN_OFF_QCNT + 8) := by
    rw [hr7 .x21 (by decide), hr6 .x21 (by decide), hv5]; unfold rdW MachineState.getMem; rw [hm4, h3_mem]
  have h7_q2 : s7.getReg .x22 = rdW s (sb + KLEIN_OFF_QCNT + 16) := by
    rw [hr7 .x22 (by decide), hv6]; unfold rdW MachineState.getMem; rw [hm5, hm4, h3_mem]
  have h7_q3 : s7.getReg .x23 = rdW s (sb + KLEIN_OFF_QCNT + 24) := by
    rw [hv7]; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, h3_mem]
  -- Part B: init pointers [58..69] (12 steps)
  have hp := slice_knd_prologuePtrs hslice
  have hpc7' : s7.pc = pcAt (base + 58 + 0) := by rw [hpc7]; try congr 1
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hp (k := 0) (by decide) hpc7') hpc7' (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hv9, hr9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hp (k := 1) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hp (k := 2) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hv11, hr11⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hp (k := 3) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hv12, hr12⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hp (k := 4) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hv13, hr13⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hp (k := 5) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hv14, hr14⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hp (k := 6) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hv15, hr15⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hp (k := 7) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hv16, hr16⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hp (k := 8) (by decide) hpc15) hpc15 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hv17, hr17⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hp (k := 9) (by decide) hpc16) hpc16 (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hv18, hr18⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hp (k := 10) (by decide) hpc17) hpc17 (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hv19, hr19⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hp (k := 11) (by decide) hpc18) hpc18 (by decide)
  have h19_m : s19.mem = s.mem := by
    rw [hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, h7_mem]
  have h8m : BitVec.ofNat 64 m <<< (3#6).toNat = BitVec.ofNat 64 (8 * m) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (3#6).toNat = 3 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h32m : BitVec.ofNat 64 (m - 1) <<< (5#6).toNat = BitVec.ofNat 64 (32 * (m - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (5#6).toNat = 5 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h19_8 : s19.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M) := by
    rw [hr19 .x8 (by decide), hr18 .x8 (by decide), hr17 .x8 (by decide), hr16 .x8 (by decide),
        hr15 .x8 (by decide), hr14 .x8 (by decide), hr13 .x8 (by decide), hr12 .x8 (by decide),
        hr11 .x8 (by decide), hr10 .x8 (by decide), hv9, hr8 .x10 (by decide),
        h7_oth .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10, hv8, lui_440, bv64_add_ofNat]
  have h12_19 : s12.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) := by
    rw [hv12, hr11 .x12 (by decide), hr10 .x12 (by decide), hr9 .x12 (by decide), hr8 .x12 (by decide),
        h7_oth .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hx12,
        hv11, hr10 .x11 (by decide), hr9 .x11 (by decide), hr8 .x11 (by decide),
        h7_oth .x11 (by decide) (by decide) (by decide) (by decide) (by decide), hx11, h8m, bv64_add_ofNat]
  have h16_5 : s16.getReg .x5 = BitVec.ofNat 64 (32 * (m - 1)) := by
    rw [hv16, hv15, hr14 .x11 (by decide), hr13 .x11 (by decide), hr12 .x11 (by decide), hr11 .x11 (by decide),
        hr10 .x11 (by decide), hr9 .x11 (by decide), hr8 .x11 (by decide),
        h7_oth .x11 (by decide) (by decide) (by decide) (by decide) (by decide), hx11,
        show BitVec.ofInt 12 (-1) = BitVec.ofInt 12 (-((1 : Nat) : Int)) from rfl,
        bv64_sub_sext12_nat hm1 (by decide), h32m]
  have h19_9 : s19.getReg .x9 = BitVec.ofNat 64 (sb + KLEIN_OFF_PARAMS + 32 * (m - 1)) := by
    rw [hv19, hv18, hr17 .x10 (by decide), hr16 .x10 (by decide), hr15 .x10 (by decide), hr14 .x10 (by decide),
        hr13 .x10 (by decide), hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide),
        hr9 .x10 (by decide), hr8 .x10 (by decide),
        h7_oth .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10,
        hv17, lui_45C, bv64_add_ofNat, hr18 .x5 (by decide), hr17 .x5 (by decide), h16_5, bv64_add_ofNat]
  have h19_pres : ∀ r, r ≠ .x5 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x24 → r ≠ .x25 →
      s19.getReg r = s7.getReg r := fun r h5 h8 h9 h18 h19 h24 h25 =>
    (hr19 r h9).trans ((hr18 r h9).trans ((hr17 r h9).trans ((hr16 r h5).trans
      ((hr15 r h5).trans ((hr14 r h25).trans ((hr13 r h24).trans ((hr12 r h19).trans
        ((hr11 r h5).trans ((hr10 r h18).trans ((hr9 r h8).trans (hr8 r h8)))))))))))
  have hrun : GuardedRuns regions image s s19 19 19 :=
    (((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
      r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo
      r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19
  refine ⟨s19, hrun, by rw [hpc19]; try congr 1, h19_m, h19_8, h19_9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr19 .x18 (by decide), hr18 .x18 (by decide), hr17 .x18 (by decide), hr16 .x18 (by decide),
        hr15 .x18 (by decide), hr14 .x18 (by decide), hr13 .x18 (by decide), hr12 .x18 (by decide),
        hr11 .x18 (by decide), hv10, hr9 .x12 (by decide), hr8 .x12 (by decide),
        h7_oth .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hx12, sext12_zero, BitVec.add_zero]
  · rw [hr19 .x19 (by decide), hr18 .x19 (by decide), hr17 .x19 (by decide), hr16 .x19 (by decide),
        hr15 .x19 (by decide), hr14 .x19 (by decide), hr13 .x19 (by decide), h12_19]
  · rw [h19_pres .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7_q0]
  · rw [h19_pres .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7_q1]
  · rw [h19_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7_q2]
  · rw [h19_pres .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7_q3]
  · rw [hr19 .x24 (by decide), hr18 .x24 (by decide), hr17 .x24 (by decide), hr16 .x24 (by decide),
        hr15 .x24 (by decide), hr14 .x24 (by decide), hv13, h12_19,
        show BitVec.ofInt 12 (-8) = BitVec.ofInt 12 (-((8 : Nat) : Int)) from rfl,
        bv64_sub_sext12_nat (by omega) (by decide)]
    congr 1; omega
  · rw [hr19 .x25 (by decide), hr18 .x25 (by decide), hr17 .x25 (by decide), hr16 .x25 (by decide),
        hr15 .x25 (by decide), hv14, hr13 .x13 (by decide), hr12 .x13 (by decide), hr11 .x13 (by decide),
        hr10 .x13 (by decide), hr9 .x13 (by decide), hr8 .x13 (by decide),
        h7_oth .x13 (by decide) (by decide) (by decide) (by decide) (by decide), hx13, sext12_zero, BitVec.add_zero]
  · rw [h19_pres .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h7_oth .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hx26]
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (h19_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (h7_oth _ (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Complete 70-step, 70-cycle prologue specification for `kleinNDCode`. -/
theorem kleinNDPrologue_spec {regions : MemoryRegions} {image : Image} {base sb outZPtr m shift : Nat}
    {s : State} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam}
    (hslice : SliceAt image base kleinNDCode)
    (hmem : KleinNDMemValid regions image s sb outZPtr m M params)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outZPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 shift) :
    ∃ s' : State, GuardedRuns regions image s s' 70 70 ∧
      s'.pc = pcAt (base + KND_COORD_IDX) ∧
      MemOnlyIn s s' (sb + KLEIN_OFF_SAVE) (sb + KLEIN_OFF_SAVE + 120) ∧
      KleinNDSaveValid s' s sb ∧
      s'.getReg .x8  = BitVec.ofNat 64 (sb + KLEIN_OFF_M) ∧
      s'.getReg .x9  = BitVec.ofNat 64 (sb + KLEIN_OFF_PARAMS + 32 * (m - 1)) ∧
      s'.getReg .x18 = BitVec.ofNat 64 outZPtr ∧
      s'.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) ∧
      s'.getReg .x20 = rdW s (sb + KLEIN_OFF_QCNT + 0) ∧
      s'.getReg .x21 = rdW s (sb + KLEIN_OFF_QCNT + 8) ∧
      s'.getReg .x22 = rdW s (sb + KLEIN_OFF_QCNT + 16) ∧
      s'.getReg .x23 = rdW s (sb + KLEIN_OFF_QCNT + 24) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (outZPtr + 8 * (m - 1)) ∧
      s'.getReg .x25 = BitVec.ofNat 64 shift ∧
      s'.getReg .x26 = BitVec.ofNat 64 (sb + KLEIN_OFF_SAVE) ∧
      (∀ r, r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 → s'.getReg r = s.getReg r) := by
  obtain ⟨hm1, hm65, _, _, hSbuf, hQbuf, _, _, _, _⟩ := hmem
  have hSlt := hSbuf.lt_pow64
  have hQlt := hQbuf.lt_pow64
  obtain ⟨s1, r1, hpc1, hmo1, h1_26, hr1, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11⟩ :=
    prologueSave_spec (regions := regions) hslice hSbuf hpc hx10
  obtain ⟨s2, r2, hpc2, hmo2, hr2, hc0, hc1, hc2⟩ :=
    prologueConsts_spec (regions := regions) hslice hSbuf hpc1 h1_26
  obtain ⟨s3, r3, hpc3, hm3, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, hr3⟩ :=
    prologueQcntPtrs_spec (regions := regions) hslice hQbuf.toRead hm1 hm65 hpc2
      ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide) (by decide)).trans hx10))
      ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide) (by decide)).trans hx11))
      ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide) (by decide)).trans hx12))
      ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide) (by decide)).trans hx13))
      ((hr2 .x26 (by decide)).trans h1_26)
  have hmo12 : MemOnlyIn s s2 (sb + KLEIN_OFF_SAVE) (sb + KLEIN_OFF_SAVE + 120) :=
    (hmo1.mono (by omega) (by omega)).trans (hmo2.mono (by omega) (by omega))
  have hmo13 : MemOnlyIn s s3 (sb + KLEIN_OFF_SAVE) (sb + KLEIN_OFF_SAVE + 120) :=
    hmo12.trans (MemOnlyIn.of_mem_eq hm3 _ _)
  have hrd32 : ∀ a, rdW s3 a = rdW s2 a := fun a => by unfold rdW MachineState.getMem; rw [hm3]
  have hqeq : ∀ off, off < 32 → rdW s2 (sb + KLEIN_OFF_QCNT + off) = rdW s (sb + KLEIN_OFF_QCNT + off) :=
    fun off hoff => hmo12.rdW_eq (by omega) (by unfold KLEIN_OFF_SAVE KLEIN_OFF_QCNT; omega)
  have hsave : KleinNDSaveValid s3 s sb := by
    have h21 : ∀ off, off < 96 → rdW s2 (sb + KLEIN_OFF_SAVE + off) = rdW s1 (sb + KLEIN_OFF_SAVE + off) :=
      fun off hoff => hmo2.rdW_eq (by omega) (by omega)
    exact ⟨(hrd32 _).trans ((h21 0 (by decide)).trans hs0),
      (hrd32 _).trans ((h21 8 (by decide)).trans hs1),
      (hrd32 _).trans ((h21 16 (by decide)).trans hs2),
      (hrd32 _).trans ((h21 24 (by decide)).trans hs3),
      (hrd32 _).trans ((h21 32 (by decide)).trans hs4),
      (hrd32 _).trans ((h21 40 (by decide)).trans hs5),
      (hrd32 _).trans ((h21 48 (by decide)).trans hs6),
      (hrd32 _).trans ((h21 56 (by decide)).trans hs7),
      (hrd32 _).trans ((h21 64 (by decide)).trans hs8),
      (hrd32 _).trans ((h21 72 (by decide)).trans hs9),
      (hrd32 _).trans ((h21 80 (by decide)).trans hs10),
      (hrd32 _).trans ((h21 88 (by decide)).trans hs11),
      (hrd32 _).trans hc0, (hrd32 _).trans hc1, (hrd32 _).trans hc2⟩
  refine ⟨s3, (r1.thenDo r2).thenDo r3, hpc3, hmo13, hsave, h8, h9, h18, h19,
    h20.trans (hqeq 0 (by decide)), h21.trans (hqeq 8 (by decide)),
    h22.trans (hqeq 16 (by decide)), h23.trans (hqeq 24 (by decide)), h24, h25, h26, ?_⟩
  intro r hr
  have h1 := hr3 r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    exact h1.trans ((hr2 _ (by decide)).trans (hr1 _ (by decide) (by decide)))

-- =====================================================================
-- Section 4: Deterministic MAC Loop (`mac64x128Code`) & Extract Specs
-- =====================================================================

/-- Registers preserved across `kleinNDMacSetupCode` + `kleinNDMacBodyCode`. -/
def MacLoopPreserved (r : Reg) : Prop :=
  r = .x0 ∨ r = .x1 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨
  r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨
  r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26

instance instDecMacLoopPreserved (r : Reg) : Decidable (MacLoopPreserved r) := by
  unfold MacLoopPreserved; infer_instance

/-- Exact 1-iteration MAC body spec (`24` steps, `28` cyc), reusing `mac64x128_exact` verbatim! -/
private theorem macBodyStep_spec {regions : MemoryRegions} {image : Image} {base sb outZPtr m j t : Nat}
    {s : State} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam}
    {acc : Int}
    (hslice : SliceAt image base kleinNDCode)
    (hmem : KleinNDMemValid regions image s sb outZPtr m M params)
    (hj : j < m) (ht : t < m - 1 - j)
    (hpc : s.pc = pcAt (base + KND_MACBODY_IDX))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * kleinMIndex m j (j + 1 + t)))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (outZPtr + 8 * (j + 1 + t)))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m))
    (hacc : toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) = acc)
    (hlo : -(2 ^ 191 : Int) ≤ acc + (rdW s (outZPtr + 8 * (j + 1 + t))).toInt * M (j + 1 + t) j)
    (hhi : acc + (rdW s (outZPtr + 8 * (j + 1 + t))).toInt * M (j + 1 + t) j < (2 ^ 191 : Int)) :
    ∃ s' : State, GuardedRuns regions image s s' 24 28 ∧
      s'.pc = pcAt (base + if t + 1 < m - 1 - j then KND_MACBODY_IDX else KND_EXTRACT_IDX) ∧
      s'.mem = s.mem ∧
      s'.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * (kleinMIndex m j (j + 1 + t) + 1)) ∧
      s'.getReg .x16 = BitVec.ofNat 64 (outZPtr + 8 * (j + 1 + (t + 1))) ∧
      toInt192 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) =
        acc + (rdW s (outZPtr + 8 * (j + 1 + t))).toInt * M (j + 1 + t) j ∧
      (∀ r, MacLoopPreserved r → s'.getReg r = s.getReg r) := by
  obtain ⟨_, _, hMbuf, _, _, _, hObuf, _, hMval, _⟩ := hmem
  have hidx := kleinMIndex_lt_tri (m := m) (j := j) (i := j + 1 + t) (by omega) (by omega)
  have hMlt := hMbuf.lt_pow64
  have hOlt := hObuf.lt_pow64
  have hmb := slice_knd_macBody hslice
  have hpc0 : s.pc = pcAt (base + KND_MACBODY_IDX + 0) := hpc
  -- 3 loads [75..77]
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hmb (k := 0) (by decide) hpc0) hpc0
      hObuf.toRead (i := j + 1 + t) (by omega)
      (by rw [hx16, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hmb (k := 1) (by decide) hpc1) hpc1
      hMbuf (i := 2 * kleinMIndex m j (j + 1 + t)) (by omega)
      (by rw [hr1 .x8 (by decide), hx8, sext12_zero, BitVec.add_zero]; congr 1; omega) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hmb (k := 2) (by decide) hpc2) hpc2
      hMbuf (i := 2 * kleinMIndex m j (j + 1 + t) + 1) (by omega)
      (by rw [hr2 .x8 (by decide), hr1 .x8 (by decide), hx8, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]; congr 1; omega) (by decide)
  have hpc3' : s3.pc = pcAt (base + KND_MAC64_IDX) := by rw [hpc3]; try congr 1
  have h3_mem : s3.mem = s.mem := by rw [hm3, hm2, hm1]
  have h3_oth : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → s3.getReg r = s.getReg r :=
    fun r h10 h11 h12 => (hr3 r h12).trans ((hr2 r h11).trans (hr1 r h10))
  have h3_10 : s3.getReg .x10 = rdW s (outZPtr + 8 * (j + 1 + t)) := by
    rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hv1]
  have h3_11 : s3.getReg .x11 = rdW s (sb + KLEIN_OFF_M + 16 * kleinMIndex m j (j + 1 + t)) := by
    rw [hr3 .x11 (by decide), hv2]; unfold rdW MachineState.getMem; rw [hm1]; congr 2; omega
  have h3_12 : s3.getReg .x12 = rdW s (sb + KLEIN_OFF_M + 16 * kleinMIndex m j (j + 1 + t) + 8) := by
    rw [hv3]; unfold rdW MachineState.getMem; rw [hm2, hm1]; congr 2; omega
  have h3_m128 : toInt128 (s3.getReg .x11) (s3.getReg .x12) = M (j + 1 + t) j := by
    rw [h3_11, h3_12]; exact (hMval j (j + 1 + t) (by omega) (by omega)).1
  have h3_acc : toInt192 (s3.getReg .x13) (s3.getReg .x14) (s3.getReg .x15) = acc := by
    rw [h3_oth .x13 (by decide) (by decide) (by decide),
        h3_oth .x14 (by decide) (by decide) (by decide),
        h3_oth .x15 (by decide) (by decide) (by decide), hacc]
  -- Verbatim `mac64x128_exact` [78..95] (18 steps, 22 cyc)
  obtain ⟨s4, r4, hpc4, hm4, hr4, h4_acc⟩ :=
    mac64x128_exact (regions := regions) (slice_knd_mac64 hslice) hpc3'
      (by rw [h3_acc, h3_10, h3_m128]; exact hlo)
      (by rw [h3_acc, h3_10, h3_m128]; exact hhi)
  rw [h3_acc, h3_10, h3_m128] at h4_acc
  have hpc4' : s4.pc = pcAt (base + KND_MACBODY_IDX + 21) := by rw [hpc4]; try congr 1
  -- Pointer increments [96..97]
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hmb (k := 21) (by decide) hpc4') hpc4' (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hmb (k := 22) (by decide) hpc5) hpc5 (by decide)
  have hpc6' : s6.pc = pcAt (base + KND_MACBODY_IDX + 23) := by rw [hpc6]; try congr 1
  have hpc6'' : s6.pc = pcAt (base + 98) := by rw [hpc6']; congr 1
  have h6_8 : s6.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * (kleinMIndex m j (j + 1 + t) + 1)) := by
    rw [hr6 .x8 (by decide), hv5, hr4 .x8 (by decide), h3_oth .x8 (by decide) (by decide) (by decide), hx8,
        show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat]
    congr 1
  have h6_16 : s6.getReg .x16 = BitVec.ofNat 64 (outZPtr + 8 * (j + 1 + (t + 1))) := by
    rw [hv6, hr5 .x16 (by decide), hr4 .x16 (by decide), h3_oth .x16 (by decide) (by decide) (by decide), hx16,
        show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]
    congr 1
  have h6_19 : s6.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) := by
    rw [hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide),
        h3_oth .x19 (by decide) (by decide) (by decide), hx19]
  have h6_acc : toInt192 (s6.getReg .x13) (s6.getReg .x14) (s6.getReg .x15) =
      acc + (rdW s (outZPtr + 8 * (j + 1 + t))).toInt * M (j + 1 + t) j := by
    rw [hr6 .x13 (by decide), hr5 .x13 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide),
        hr6 .x15 (by decide), hr5 .x15 (by decide), h4_acc]
  have h6_pres : ∀ r, MacLoopPreserved r → s6.getReg r = s.getReg r := fun r hp => by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hr6 _ (by decide)).trans ((hr5 _ (by decide)).trans ((hr4 _ (by decide)).trans
        (h3_oth _ (by decide) (by decide) (by decide))))
  have h6_mem : s6.mem = s.mem := by rw [hm6, hm5, hm4, h3_mem]
  have hrun6 : GuardedRuns regions image s s6 23 27 :=
    ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  by_cases hnext : t + 1 < m - 1 - j
  · have hne : s6.getReg .x16 ≠ s6.getReg .x19 := by
      rw [h6_16, h6_19]; intro heq
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      by_cases hwrap : outZPtr + 8 * m = 2 ^ 64
      · rw [hwrap, Nat.mod_self] at hnat; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hnat; omega
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hmb (k := 23) (by decide) hpc6') hpc6''
        hne (pcAt_add_signExtend13_rel (by decide) (by decide))
    refine ⟨s7, hrun6.thenDo r7, by rw [if_pos hnext]; exact hpc7, hm7.trans h6_mem,
      by rw [hr7, h6_8], by rw [hr7, h6_16], by rw [hr7, hr7, hr7, h6_acc],
      fun r hp => (hr7 r).trans (h6_pres r hp)⟩
  · have heq : s6.getReg .x16 = s6.getReg .x19 := by
      rw [h6_16, h6_19]; congr 1; omega
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hmb (k := 23) (by decide) hpc6') hpc6'' heq
    refine ⟨s7, hrun6.thenDo r7, by rw [if_neg hnext, hpc7]; congr 1, hm7.trans h6_mem,
      by rw [hr7, h6_8], by rw [hr7, h6_16], by rw [hr7, hr7, hr7, h6_acc],
      fun r hp => (hr7 r).trans (h6_pres r hp)⟩

/-- Complete MAC loop specification for coordinate `j < m` (`5 + 24 * (m - 1 - j)` steps,
`5 + 28 * (m - 1 - j)` cycles). Reads suffix `zSuff` from `outZPtr[j+1..m-1]` and accumulates
`acc = ∑_{t ∈ range (m - 1 - j)} M (j + 1 + t) j * zSuff.getD t 0` in 192-bit two's complement. -/
theorem kleinNDMacLoop_spec {regions : MemoryRegions} {image : Image} {base sb outZPtr m j : Nat}
    {s : State} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam} {zSuff : List Int}
    (hslice : SliceAt image base kleinNDCode)
    (hmem : KleinNDMemValid regions image s sb outZPtr m M params)
    (hj : j < m)
    (hsuff_len : zSuff.length = m - 1 - j)
    (hsuff_mem : ∀ t, t < m - 1 - j → (rdW s (outZPtr + 8 * (j + 1 + t))).toInt = zSuff.getD t 0)
    (hsuff_bd : ∀ t, t < m - 1 - j → -(2 ^ 56 : Int) ≤ zSuff.getD t 0 ∧ zSuff.getD t 0 < 2 ^ 56)
    (hpc : s.pc = pcAt (base + KND_COORD_IDX))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * ((m - 1 - j) * (m - 2 - j) / 2)))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m))
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (outZPtr + 8 * j)) :
    ∃ s' : State, GuardedRuns regions image s s' (5 + 24 * (m - 1 - j)) (5 + 28 * (m - 1 - j)) ∧
      s'.pc = pcAt (base + KND_EXTRACT_IDX) ∧
      s'.mem = s.mem ∧
      s'.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * ((m - j) * (m - 1 - j) / 2)) ∧
      toInt192 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) =
        ∑ t ∈ Finset.range (m - 1 - j), M (j + 1 + t) j * zSuff.getD t 0 ∧
      (∀ r, MacLoopPreserved r → s'.getReg r = s.getReg r) := by
  have ⟨hm1, hm65, _, _, _, _, hObuf, _, hMval, _⟩ := hmem
  have hOlt := hObuf.lt_pow64
  have hms := slice_knd_macSetup hslice
  have hpc0 : s.pc = pcAt (base + KND_COORD_IDX + 0) := hpc
  -- Setup [70..73]
  obtain ⟨s1, r1, hpc1, hm1', hv1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hms (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hms (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hms (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hms (k := 3) (by decide) hpc3) hpc3 (by decide)
  have hpc4' : s4.pc = pcAt (base + KND_COORD_IDX + 4) := by rw [hpc4]; try congr 1
  have hpc4'' : s4.pc = pcAt (base + 74) := by rw [hpc4']; congr 1
  have h4_mem : s4.mem = s.mem := by rw [hm4, hm3, hm2, hm1']
  have h4_oth : ∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → s4.getReg r = s.getReg r :=
    fun r h13 h14 h15 h16 => (hr4 r h16).trans ((hr3 r h15).trans ((hr2 r h14).trans (hr1 r h13)))
  have h4_16 : s4.getReg .x16 = BitVec.ofNat 64 (outZPtr + 8 * (j + 1)) := by
    rw [hv4, hr3 .x24 (by decide), hr2 .x24 (by decide), hr1 .x24 (by decide), hx24,
        show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]
    congr 1
  have h4_19 : s4.getReg .x19 = BitVec.ofNat 64 (outZPtr + 8 * m) := by
    rw [h4_oth .x19 (by decide) (by decide) (by decide) (by decide), hx19]
  have h4_acc0 : toInt192 (s4.getReg .x13) (s4.getReg .x14) (s4.getReg .x15) = 0 := by
    rw [hr4 .x13 (by decide), hr3 .x13 (by decide), hr2 .x13 (by decide), hv1,
        hr4 .x14 (by decide), hr3 .x14 (by decide), hv2, hr4 .x15 (by decide), hv3, sext12_zero]
    decide
  have hrun4 : GuardedRuns regions image s s4 4 4 := ((r1.thenDo r2).thenDo r3).thenDo r4
  by_cases hrem0 : m - 1 - j = 0
  · -- Empty MAC loop (j = m - 1): BEQ taken to 99!
    have heq16 : s4.getReg .x16 = s4.getReg .x19 := by
      rw [h4_16, h4_19]; congr 1; omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hms (k := 4) (by decide) hpc4') hpc4''
        heq16 (pcAt_add_signExtend13_rel (by decide) (by decide))
    refine ⟨s5, by rw [hrem0]; exact hrun4.thenDo r5, hpc5, hm5.trans h4_mem, ?_, ?_, ?_⟩
    · rw [hr5, h4_oth .x8 (by decide) (by decide) (by decide) (by decide), hx8]
      have hz1 : (m - 1 - j) * (m - 2 - j) / 2 = 0 := by rw [hrem0]; simp only [Nat.zero_mul, Nat.zero_div]
      have hz2 : (m - j) * (m - 1 - j) / 2 = 0 := by rw [hrem0]; simp only [Nat.mul_zero, Nat.zero_div]
      rw [hz1, hz2]
    · rw [hr5, hr5, hr5, h4_acc0, hrem0, Finset.sum_range_zero]
    · intro r hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hr5 _).trans (h4_oth _ (by decide) (by decide) (by decide) (by decide))
  · -- Non-empty MAC loop (`m - 1 - j ≥ 1`): BEQ nt to 75, then induction over `n = 1 .. m - 1 - j`!
    have hpos : 0 < m - 1 - j := by omega
    have hne16 : s4.getReg .x16 ≠ s4.getReg .x19 := by
      rw [h4_16, h4_19]; intro heq
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      by_cases hwrap : outZPtr + 8 * m = 2 ^ 64
      · rw [hwrap, Nat.mod_self] at hnat; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hnat; omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hms (k := 4) (by decide) hpc4') hpc4'' hne16
    have hpc5' : s5.pc = pcAt (base + KND_MACBODY_IDX) := by rw [hpc5]; try congr 1
    have h5_mem : s5.mem = s.mem := hm5.trans h4_mem
    have h5_pres : ∀ r, MacLoopPreserved r → s5.getReg r = s.getReg r := fun r hp => by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hr5 _).trans (h4_oth _ (by decide) (by decide) (by decide) (by decide))
    have h5_8 : s5.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * ((m - 1 - j) * (m - 2 - j) / 2 + 0)) := by
      rw [hr5, h4_oth .x8 (by decide) (by decide) (by decide) (by decide), hx8, Nat.add_zero]
    have h5_16 : s5.getReg .x16 = BitVec.ofNat 64 (outZPtr + 8 * (j + 1 + 0)) := by
      rw [hr5, h4_16, Nat.add_zero]
    have h5_acc : toInt192 (s5.getReg .x13) (s5.getReg .x14) (s5.getReg .x15) =
        ∑ t ∈ Finset.range 0, M (j + 1 + t) j * zSuff.getD t 0 := by
      rw [hr5, hr5, hr5, h4_acc0, Finset.sum_range_zero]
    -- Induction on prefix count `k ≤ m - 1 - j`
    have hloop : ∀ k, k ≤ m - 1 - j →
        ∃ sk : State, GuardedRuns regions image s5 sk (24 * k) (28 * k) ∧
          sk.pc = pcAt (base + if k < m - 1 - j then KND_MACBODY_IDX else KND_EXTRACT_IDX) ∧
          sk.mem = s.mem ∧
          sk.getReg .x8 = BitVec.ofNat 64 (sb + KLEIN_OFF_M + 16 * ((m - 1 - j) * (m - 2 - j) / 2 + k)) ∧
          sk.getReg .x16 = BitVec.ofNat 64 (outZPtr + 8 * (j + 1 + k)) ∧
          toInt192 (sk.getReg .x13) (sk.getReg .x14) (sk.getReg .x15) =
            ∑ t ∈ Finset.range k, M (j + 1 + t) j * zSuff.getD t 0 ∧
          (∀ r, MacLoopPreserved r → sk.getReg r = s.getReg r) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨s5, GuardedRuns.zero regions image s5, by rw [if_pos hpos]; exact hpc5', h5_mem, h5_8, h5_16, h5_acc, h5_pres⟩
      | succ k ih =>
        intro hk
        obtain ⟨sk, rk, hpck, hmk, hk8, hk16, hkacc, hkpres⟩ := ih (by omega)
        have hlt : k < m - 1 - j := by omega
        rw [if_pos hlt] at hpck
        have hidx_eq : kleinMIndex m j (j + 1 + k) = (m - 1 - j) * (m - 2 - j) / 2 + k := by
          unfold kleinMIndex; congr 1; omega
        have hmem_k : KleinNDMemValid regions image sk sb outZPtr m M params :=
          hmem.of_memExcept (MemExcept.of_mem_eq hmk _)
        have hsum_bd : ∀ n, n ≤ m - 1 - j →
            -(n * (2 ^ 182 : Int)) ≤ ∑ t ∈ Finset.range n, M (j + 1 + t) j * zSuff.getD t 0 ∧
            ∑ t ∈ Finset.range n, M (j + 1 + t) j * zSuff.getD t 0 ≤ n * (2 ^ 182 : Int) := by
          intro n
          induction n with
          | zero => intro _; simp only [Nat.cast_zero, zero_mul, neg_zero, Finset.sum_range_zero, le_refl, and_self]
          | succ n ihn =>
            intro hn
            obtain ⟨hlo_n, hhi_n⟩ := ihn (by omega)
            rw [Finset.sum_range_succ]
            have ⟨_, hMlo, hMhi⟩ := hMval j (j + 1 + n) (by omega) (by omega)
            have ⟨hzlo, hzhi⟩ := hsuff_bd n (by omega)
            have hprod_lo : -(2 ^ 182 : Int) ≤ M (j + 1 + n) j * zSuff.getD n 0 := by nlinarith
            have hprod_hi : M (j + 1 + n) j * zSuff.getD n 0 ≤ (2 ^ 182 : Int) := by nlinarith
            push_cast; constructor <;> linarith
        have ⟨hlo_s, hhi_s⟩ := hsum_bd (k + 1) hk
        have hterm_eq : (rdW sk (outZPtr + 8 * (j + 1 + k))).toInt = zSuff.getD k 0 := by
          have : rdW sk (outZPtr + 8 * (j + 1 + k)) = rdW s (outZPtr + 8 * (j + 1 + k)) := by
            unfold rdW MachineState.getMem; rw [hmk]
          rw [this]; exact hsuff_mem k hlt
        have hsum_next : (∑ t ∈ Finset.range k, M (j + 1 + t) j * zSuff.getD t 0) +
            (rdW sk (outZPtr + 8 * (j + 1 + k))).toInt * M (j + 1 + k) j =
            ∑ t ∈ Finset.range (k + 1), M (j + 1 + t) j * zSuff.getD t 0 := by
          rw [Finset.sum_range_succ, hterm_eq, mul_comm]
        have hk64 : ((k + 1 : Nat) : Int) ≤ 64 := by omega
        have hlo191 : -(2 ^ 191 : Int) ≤ (∑ t ∈ Finset.range k, M (j + 1 + t) j * zSuff.getD t 0) +
            (rdW sk (outZPtr + 8 * (j + 1 + k))).toInt * M (j + 1 + k) j := by
          rw [hsum_next]; nlinarith
        have hhi191 : (∑ t ∈ Finset.range k, M (j + 1 + t) j * zSuff.getD t 0) +
            (rdW sk (outZPtr + 8 * (j + 1 + k))).toInt * M (j + 1 + k) j < (2 ^ 191 : Int) := by
          rw [hsum_next]; nlinarith
        obtain ⟨sk1, rk1, hpck1, hmk1, hk1_8, hk1_16, hk1_acc, hk1_pres⟩ :=
          macBodyStep_spec (regions := regions) hslice hmem_k hj hlt hpck
            (by rw [hk8, hidx_eq]) hk16 ((hkpres .x19 (by decide)).trans hx19) hkacc hlo191 hhi191
        refine ⟨sk1, ?_, hpck1, hmk1.trans hmk, by rw [hk1_8, hidx_eq]; congr 1, hk1_16,
          by rw [hk1_acc, hsum_next], fun r hp => (hk1_pres r hp).trans (hkpres r hp)⟩
        have hr := rk.thenDo rk1
        rwa [show 24 * k + 24 = 24 * (k + 1) by omega, show 28 * k + 28 = 28 * (k + 1) by omega] at hr
    obtain ⟨sf, rf, hpcf, hmf, hf8, _, hfacc, hfpres⟩ := hloop (m - 1 - j) le_rfl
    rw [if_neg (Nat.lt_irrefl _)] at hpcf
    have hrow : (m - 1 - j) * (m - 2 - j) / 2 + (m - 1 - j) = (m - j) * (m - 1 - j) / 2 := by
      have h := kleinMIndex_row_start_succ (r := m - 1 - j)
      have heq1 : m - 1 - j - 1 = m - 2 - j := by omega
      have heq2 : m - 1 - j + 1 = m - j := by omega
      rw [heq1, heq2] at h; omega
    have hrun := (hrun4.thenDo r5).thenDo rf
    exact ⟨sf, hrun, hpcf, hmf, by rw [hf8, hrow], hfacc, hfpres⟩

/-- Exact 5-step, 5-cycle extraction of `z_base` (into `x16`) and `c_fp` (into `x27`) from 192-bit `acc`. -/
theorem kleinNDExtract_spec {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    {acc : Int}
    (hslice : SliceAt image base kleinNDCode)
    (hpc : s.pc = pcAt (base + KND_EXTRACT_IDX))
    (hacc : toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) = acc)
    (hq_lo : -(2 ^ 63 : Int) ≤ acc / (2 ^ 126 : Int))
    (hq_hi : acc / (2 ^ 126 : Int) < (2 ^ 63 : Int)) :
    ∃ s' : State, GuardedRuns regions image s s' 5 5 ∧
      s'.pc = pcAt (base + KND_KLEIN1D_IDX) ∧
      s'.mem = s.mem ∧
      (s'.getReg .x16).toInt = acc / (2 ^ 126 : Int) ∧
      s'.getReg .x27 = BitVec.ofNat 64 ((acc % (2 ^ 126 : Int)).toNat / 2 ^ 80) ∧
      (acc % (2 ^ 126 : Int)).toNat / 2 ^ 80 < 2 ^ 46 ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x16 → r ≠ .x27 → s'.getReg r = s.getReg r) := by
  have hexSlice := slice_knd_extract hslice
  have hpc0 : s.pc = pcAt (base + KND_EXTRACT_IDX + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hexSlice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hexSlice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hexSlice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hexSlice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hexSlice (k := 4) (by decide) hpc4) hpc4 (by decide)
  have hex := extract_zbase_cfp_arith (s.getReg .x13) (s.getReg .x14) (s.getReg .x15)
    (by rw [hacc]; exact hq_lo) (by rw [hacc]; exact hq_hi)
  rw [hacc] at hex
  have h5_16 : s5.getReg .x16 = (s.getReg .x14 >>> 62) ||| (s.getReg .x15 <<< 2) := by
    rw [hr5 .x16 (by decide), hr4 .x16 (by decide), hv3, hr2 .x5 (by decide), hv1,
        hv2, hr1 .x15 (by decide), show (62#6).toNat = 62 from rfl, show (2#6).toNat = 2 from rfl]
  have h5_27 : s5.getReg .x27 = (s.getReg .x14 <<< 2) >>> 18 := by
    rw [hv5, hv4, hr3 .x14 (by decide), hr2 .x14 (by decide), hr1 .x14 (by decide),
        show (2#6).toNat = 2 from rfl, show (18#6).toNat = 18 from rfl]
  refine ⟨s5, (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5, by rw [hpc5]; try congr 1,
    by rw [hm5, hm4, hm3, hm2, hm1], by rw [h5_16]; exact hex.1, ?_, by rw [← hex.2.1]; exact hex.2.2,
    fun r h5 h6 h16 h27 => by rw [hr5 r h27, hr4 r h27, hr3 r h16, hr2 r h6, hr1 r h5]⟩
  rw [h5_27]
  apply BitVec.eq_of_toNat_eq
  rw [hex.2.1, bv64_toNat_eq (by have := hex.2.2; omega)]

end Submission.Klein
