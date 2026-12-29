import Submission.W6.W6Program
import Submission.W6.W6ExecBase
import Submission.W6.W14DualLayout
import Submission.Compressor.Common.SliceAt
import Submission.Compressor.Adapters.JalrWrap
import Submission.Compressor.Adapters.Digit32Unpack
import Submission.Compressor.Adapters.YukonFormat
import Submission.Compressor.Adapters.BareissCellConvert
import Submission.Compressor.Adapters.DualEuclid
import Submission.Compressor.Dual.ModeB
import Submission.Compressor.Primal.Lift

/-!
# Wave-14 Dual-Compressed BKZ RV64IM Leaf Kernels, Relocatable Library Bundle & Image Transport (`W14DualProgram`)

Builds cleanly on top of frozen `W6Program` (`0 .. LBL_w6_entry + 7 + 12 * cfg.beta - 1`, using the
self-contained 26-instruction 2-tier `blkW8Stubs` at `6547..6572`, `LBL_w6_entry = 6573`) with
**ZERO PC shifts in `0..6546`** and **ZERO edits to `W6Encode`**!

Provides:
1. **Verified Relocatable W14 Leaf Kernels (`0` stack, `0` hardware `DIV`/`REM`, `IsFullCalleeSaved`):**
   - `w14StrimScanCode` (`34` instrs): exact multi-limb 1-shift scan
     `s_trim := min { i < q : 2 * D_fp[i] ≥ D_fp[q - 1] }` on `L_D`-limb unsigned `D_fp`
     (0 memory writes, returns `x10 = s_trim`, `x11 = q - s_trim`).
   - `digit32PackCode` (`42` instrs): exact inverse of `digit32UnpackCode`, writing canonical
     `CellLayout64` `Digit32` cells (`usedLength ∈ [1, cap]`, `sign ∈ {0, 1}`, canonical zero
     `usedLength = 1, sign = 0, d_0 = 0`, strictly respecting `cap = 19`!).
   - `w14IsTrivialDualCode` (`18` instrs): returns `x10 = 1` iff `y_pad[0..q-2] == 0`
     (i.e. `y_pad = ±c · e_{q-1}`, allowing Stage 5 skip with 0 basis modifications!).
2. **Unified Relocatable Library Bundle (`w14LibCode`, `2,367` instrs = `9,468 B`):**
   - Chains `w14StrimScanCode` (`34`) + `digit32PackCode` (`42`) + `w14IsTrivialDualCode` (`18`)
     + `digit32UnpackCode` (`37`) + `cellLayout64ToCholeskyCode` (`411`)
     + `formatYukonInputCode` (`35`) + `modeBCodeBundle` (`1,414`) + `triBacksubCode` (`376`),
     encoded via `Compressor.Common.encodeProgram` (47-op superset supporting `LH`/`SH`/`SLTIU`).
   - `W14LibSlices.ofBundle`: one-line `SliceAt` + `ModeBSlices` extraction at arbitrary `base`!
3. **Staged Outer Schedule Spec (`W14SchedEntry`, `w14Sched1024`)** matching `@sched` (`#1361`):
   `Pre(52×20, 96×25, 132×40) → 171×T_1 → Shrinking Causal Cone 172×K [p_0..p_{K-1}] → c175`.
4. **Append-Only Image Constructor (`w14DualImageOfTail`) & Prefix-Transport Theorem (`cps_w6_to_w14`):**
   Lifts ANY `Cps (w6Image cfg)` execution staying below `w14EntryBase cfg := LBL_w6_entry + 7 + 12 * cfg.beta`
   identically to `w14DualImageOfTail cfg tail`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.W14.DualProgram

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W14.DualLayout

/-! ## Section 1: Verified Relocatable W14 RV64IM Leaf Kernels (`IsFullCalleeSaved`, `0` `DIV`/`REM`) -/

/-- **Multi-Limb 1-Shift `s_trim` Scan Body (`33` instrs):**
- Input:  `x10 = D_fp_ptr`, `x11 = q` (`1 ≤ q`), `x12 = L_D` (`1 ≤ L_D`, unsigned little-endian).
- Output: `x10 = s_trim := min { i < q : 2 * D_fp[i] ≥ D_fp[q - 1] }`, `x11 = q - s_trim`.
- Preserves ALL `IsFullCalleeSaved` (`sp, ra, s0..s11`), writes ZERO memory (`s'.mem = s.mem`). -/
def w14StrimScanBodyCode : List Instruction :=
  [ .base (.ADDI .x17 .x11 (BitVec.ofInt 12 (-1)))                                -- 0:  q - 1
  , .base (.SLLI .x14 .x12 (3#6))                                                 -- 1:  stride = 8 * L_D
  , .base (.MUL  .x13 .x17 .x14)                                                  -- 2:  (q - 1) * stride
  , .base (.ADD  .x13 .x10 .x13)                                                  -- 3:  D_last = &D_fp[q - 1]
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                                       -- 4:  i = 0
  , .base (.ADDI .x16 .x10 (0 : BitVec 12))                                       -- 5:  cur_ptr = &D_fp[0]
  -- outer_loop (6):
  , .base (.BGEU .x15 .x17 (Compressor.Common.relBranchOff 6 31))                 -- 6:  if i >= q - 1 goto done (31)
  , .base (.ADDI .x28 .x12 (BitVec.ofInt 12 (-1)))                                -- 7:  w = L_D - 1
  , .base (.SLLI .x5  .x28 (3#6))                                                 -- 8:  8 * (L_D - 1)
  , .base (.ADD  .x6  .x16 .x5)                                                   -- 9:  &D_fp[i][L_D - 1]
  , .base (.LD   .x7  .x6  (0 : BitVec 12))                                       -- 10: D_fp[i][L_D - 1]
  , .base (.SRLI .x7  .x7  (63#6))                                                -- 11: carry-out of 2 * D_fp[i]
  , .base (.BNE  .x7  .x0  (Compressor.Common.relBranchOff 12 31))                -- 12: carry-out != 0 => 2*D_fp[i] >= 2^(64*L_D) > D_last
  -- inner_loop (13): top-down limb compare (2 * D_fp[i])[w] vs D_last[w]
  , .base (.SLLI .x5  .x28 (3#6))                                                 -- 13: 8 * w
  , .base (.ADD  .x6  .x16 .x5)                                                   -- 14: &D_fp[i][w]
  , .base (.LD   .x7  .x6  (0 : BitVec 12))                                       -- 15: D_fp[i][w]
  , .base (.SLLI .x7  .x7  (1#6))                                                 -- 16: D_fp[i][w] << 1
  , .base (.BEQ  .x28 .x0  (Compressor.Common.relBranchOff 17 21))                -- 17: if w == 0 skip low carry
  , .base (.LD   .x29 .x6  (BitVec.ofInt 12 (-8)))                                -- 18: D_fp[i][w - 1]
  , .base (.SRLI .x29 .x29 (63#6))                                                -- 19: carry bit from limb w - 1
  , .base (.OR   .x7  .x7  .x29)                                                  -- 20: lhs_w = (2 * D_fp[i])[w]
  , .base (.ADD  .x30 .x13 .x5)                                                   -- 21: &D_last[w]
  , .base (.LD   .x30 .x30 (0 : BitVec 12))                                       -- 22: rhs_w = D_last[w]
  , .base (.BLTU .x30 .x7  (Compressor.Common.relBranchOff 23 31))                -- 23: rhs_w < lhs_w => 2*D_fp[i] > D_last => done
  , .base (.BLTU .x7  .x30 (Compressor.Common.relBranchOff 24 28))                -- 24: lhs_w < rhs_w => 2*D_fp[i] < D_last => next_i
  , .base (.BEQ  .x28 .x0  (Compressor.Common.relBranchOff 25 31))                -- 25: w == 0 and equal => 2*D_fp[i] == D_last => done
  , .base (.ADDI .x28 .x28 (BitVec.ofInt 12 (-1)))                                -- 26: w -= 1
  , .base (.JAL  .x0  (Compressor.Common.relJalOff 27 13))                        -- 27: goto inner_loop
  -- next_i (28..30):
  , .base (.ADDI .x15 .x15 (1 : BitVec 12))                                       -- 28: i += 1
  , .base (.ADD  .x16 .x16 .x14)                                                  -- 29: cur_ptr += stride
  , .base (.JAL  .x0  (Compressor.Common.relJalOff 30 6))                         -- 30: goto outer_loop
  -- done (31..32):
  , .base (.ADDI .x10 .x15 (0 : BitVec 12))                                       -- 31: x10 = s_trim
  , .base (.SUB  .x11 .x11 .x15)                                                  -- 32: x11 = q - s_trim
  ]

/-- `JALR`-wrapped `w14StrimScanCode` (`34` instructions). -/
def w14StrimScanCode : List Instruction :=
  Compressor.Adapters.jalrWrapCode w14StrimScanBodyCode

theorem w14StrimScanBodyCode_length : w14StrimScanBodyCode.length = 33 := rfl
theorem w14StrimScanCode_length : w14StrimScanCode.length = 34 := rfl
theorem w14StrimScanBodyCode_encodable : w14StrimScanBodyCode.all Compressor.Common.isEncodable = true := by decide
theorem w14StrimScanCode_encodable : w14StrimScanCode.all Compressor.Common.isEncodable = true :=
  Compressor.Adapters.jalrWrapCode_encodable w14StrimScanBodyCode_encodable
theorem w14StrimScanCode_preservesSp : Compressor.Adapters.codePreservesSp w14StrimScanCode = true := by decide

/-- **Canonical `Digit32` Cell Packer Body (`41` instrs, exact inverse of `digit32UnpackCode`):**
- Input:  `x10 = cell_ptr` (digit payload pointer; headers at `-16(x10) = usedLength`, `-8(x10) = sign`),
          `x11 = src_ptr` (signed `L_in`-limb 2's-complement integer),
          `x12 = L_in` (`1 ≤ L_in`), `x13 = cap` (`1 ≤ cap`, e.g. `19` for `CellLayout64.Kind.basis`).
- Output: writes canonical `Digit32` cell in `[cell_ptr - 16, cell_ptr + 8 * cap)`
          (`usedLength ∈ [1, cap]`, `sign ∈ {0, 1}`, canonical zero `usedLength = 1, sign = 0, d_0 = 0`),
          NEVER writes past `cell_ptr + 8 * cap`, preserves ALL `IsFullCalleeSaved`, `0` scratch RAM, `0` `MUL`/`DIV`. -/
def digit32PackBodyCode : List Instruction :=
  [ .base (.ADDI .x5  .x12 (BitVec.ofInt 12 (-1)))                                -- 0:  L_in - 1
  , .base (.SLLI .x5  .x5  (3#6))                                                 -- 1:  8 * (L_in - 1)
  , .base (.ADD  .x5  .x11 .x5)                                                   -- 2:  &src[L_in - 1]
  , .base (.LD   .x14 .x5  (0 : BitVec 12))                                       -- 3:  top limb
  , .base (.SRLI .x14 .x14 (63#6))                                                -- 4:  sign (0 or 1)
  , .base (.ADDI .x16 .x14 (0 : BitVec 12))                                       -- 5:  neg_carry = sign
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                                       -- 6:  j = 0
  , .base (.ADDI .x17 .x0  (0 : BitVec 12))                                       -- 7:  last_nz = 0
  -- limb_loop (8):
  , .base (.BGEU .x15 .x12 (Compressor.Common.relBranchOff 8 36))                 -- 8:  if j >= L_in goto finish (36)
  , .base (.SLLI .x5  .x15 (3#6))                                                 -- 9:  8 * j
  , .base (.ADD  .x5  .x11 .x5)                                                   -- 10: &src[j]
  , .base (.LD   .x6  .x5  (0 : BitVec 12))                                       -- 11: src[j]
  , .base (.BEQ  .x14 .x0  (Compressor.Common.relBranchOff 12 17))                -- 12: if sign == 0 goto split (17)
  , .base (.XORI .x6  .x6  (BitVec.ofInt 12 (-1)))                                -- 13: ~src[j]
  , .base (.ADD  .x7  .x6  .x16)                                                  -- 14: (~src[j]) + carry
  , .base (.SLTU .x16 .x7  .x6)                                                   -- 15: carry_out
  , .base (.ADDI .x6  .x7  (0 : BitVec 12))                                       -- 16: |src|[j]
  -- split (17): lo32 = x28, hi32 = x29, d_idx = x30 = 2 * j
  , .base (.SLLI .x28 .x6  (32#6))                                                -- 17: lo32 << 32
  , .base (.SRLI .x28 .x28 (32#6))                                                -- 18: lo32
  , .base (.SRLI .x29 .x6  (32#6))                                                -- 19: hi32
  , .base (.SLLI .x30 .x15 (1#6))                                                 -- 20: d_idx = 2 * j
  , .base (.BGEU .x30 .x13 (Compressor.Common.relBranchOff 21 34))                -- 21: if 2*j >= cap goto next_j
  , .base (.SLLI .x5  .x30 (3#6))                                                 -- 22: 8 * (2 * j)
  , .base (.ADD  .x5  .x10 .x5)                                                   -- 23: &cell[2 * j]
  , .base (.SD   .x5  .x28 (0 : BitVec 12))                                       -- 24: cell[2 * j] = lo32
  , .base (.BEQ  .x28 .x0  (Compressor.Common.relBranchOff 25 27))                -- 25: if lo32 == 0 skip last_nz
  , .base (.ADDI .x17 .x30 (1 : BitVec 12))                                       -- 26: last_nz = 2 * j + 1
  , .base (.ADDI .x31 .x30 (1 : BitVec 12))                                       -- 27: 2 * j + 1
  , .base (.BGEU .x31 .x13 (Compressor.Common.relBranchOff 28 34))                -- 28: if 2*j+1 >= cap goto next_j
  , .base (.SLLI .x5  .x31 (3#6))                                                 -- 29: 8 * (2 * j + 1)
  , .base (.ADD  .x5  .x10 .x5)                                                   -- 30: &cell[2 * j + 1]
  , .base (.SD   .x5  .x29 (0 : BitVec 12))                                       -- 31: cell[2 * j + 1] = hi32
  , .base (.BEQ  .x29 .x0  (Compressor.Common.relBranchOff 32 34))                -- 32: if hi32 == 0 skip last_nz
  , .base (.ADDI .x17 .x31 (1 : BitVec 12))                                       -- 33: last_nz = 2 * j + 2
  -- next_j (34..35):
  , .base (.ADDI .x15 .x15 (1 : BitVec 12))                                       -- 34: j += 1
  , .base (.JAL  .x0  (Compressor.Common.relJalOff 35 8))                         -- 35: goto limb_loop
  -- finish (36..40): canonicalize zero & write headers
  , .base (.BNE  .x17 .x0  (Compressor.Common.relBranchOff 36 39))                -- 36: if last_nz != 0 goto write_hdr
  , .base (.ADDI .x17 .x0  (1 : BitVec 12))                                       -- 37: canonical zero usedLength = 1
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                                       -- 38: canonical zero sign = 0
  , .base (.SD   .x10 .x17 (BitVec.ofInt 12 (-16)))                               -- 39: cell_ptr[-16] = usedLength
  , .base (.SD   .x10 .x14 (BitVec.ofInt 12 (-8)))                                -- 40: cell_ptr[-8]  = sign
  ]

/-- `JALR`-wrapped `digit32PackCode` (`42` instructions). -/
def digit32PackCode : List Instruction :=
  Compressor.Adapters.jalrWrapCode digit32PackBodyCode

theorem digit32PackBodyCode_length : digit32PackBodyCode.length = 41 := rfl
theorem digit32PackCode_length : digit32PackCode.length = 42 := rfl
theorem digit32PackBodyCode_encodable : digit32PackBodyCode.all Compressor.Common.isEncodable = true := by decide
theorem digit32PackCode_encodable : digit32PackCode.all Compressor.Common.isEncodable = true :=
  Compressor.Adapters.jalrWrapCode_encodable digit32PackBodyCode_encodable
theorem digit32PackCode_preservesSp : Compressor.Adapters.codePreservesSp digit32PackCode = true := by decide

/-- **Trivial Dual Vector Guard Body (`17` instrs):**
- Input:  `x10 = y_pad_ptr`, `x11 = q` (`1 ≤ q`), `x12 = L_y` (`1 ≤ L_y`).
- Output: `x10 = 1` iff all `(q - 1) * L_y` words of `y_pad[0..q-2]` are `0` (so `y_pad = ±c · e_{q-1}`
          and Stage 5 insertion can be skipped!), else `x10 = 0`.
- Preserves ALL `IsFullCalleeSaved`, writes ZERO memory (`s'.mem = s.mem`). -/
def w14IsTrivialDualBodyCode : List Instruction :=
  [ .base (.ADDI .x5  .x11 (BitVec.ofInt 12 (-1)))                                -- 0:  q - 1
  , .base (.MUL  .x5  .x5  .x12)                                                  -- 1:  total_words = (q - 1) * L_y
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))                                       -- 2:  idx = 0
  -- loop (3):
  , .base (.BGEU .x6  .x5  (Compressor.Common.relBranchOff 3 11))                 -- 3:  if idx >= total_words goto trivial (11)
  , .base (.SLLI .x7  .x6  (3#6))                                                 -- 4:  8 * idx
  , .base (.ADD  .x7  .x10 .x7)                                                   -- 5:  &y_pad_word[idx]
  , .base (.LD   .x7  .x7  (0 : BitVec 12))                                       -- 6:  word
  , .base (.BNE  .x7  .x0  (Compressor.Common.relBranchOff 7 13))                 -- 7:  if word != 0 goto nontrivial (13)
  , .base (.ADDI .x6  .x6  (1 : BitVec 12))                                       -- 8:  idx += 1
  , .base (.JAL  .x0  (Compressor.Common.relJalOff 9 3))                          -- 9:  goto loop
  , .base (.ADDI .x0  .x0  (0 : BitVec 12))                                       -- 10: (unreachable pad)
  -- trivial (11..12):
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))                                       -- 11: return 1
  , .base (.JAL  .x0  (Compressor.Common.relJalOff 12 14))                        -- 12: goto exit (14)
  -- nontrivial (13):
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                                       -- 13: return 0
  ]

/-- `JALR`-wrapped `w14IsTrivialDualCode` (`15` instructions). -/
def w14IsTrivialDualCode : List Instruction :=
  Compressor.Adapters.jalrWrapCode w14IsTrivialDualBodyCode

theorem w14IsTrivialDualBodyCode_length : w14IsTrivialDualBodyCode.length = 14 := rfl
theorem w14IsTrivialDualCode_length : w14IsTrivialDualCode.length = 15 := rfl
theorem w14IsTrivialDualBodyCode_encodable : w14IsTrivialDualBodyCode.all Compressor.Common.isEncodable = true := by decide
theorem w14IsTrivialDualCode_encodable : w14IsTrivialDualCode.all Compressor.Common.isEncodable = true :=
  Compressor.Adapters.jalrWrapCode_encodable w14IsTrivialDualBodyCode_encodable
theorem w14IsTrivialDualCode_preservesSp : Compressor.Adapters.codePreservesSp w14IsTrivialDualCode = true := by decide

/-! ## Section 2: Unified Relocatable Compressor + Adapter Library Bundle (`w14LibCode`, `2,364` instrs) -/

def w14OffStrim      : Nat := 0
def w14OffPack       : Nat := 34
def w14OffTriv       : Nat := 76
def w14OffUnpack     : Nat := 91
def w14OffCellBareiss: Nat := 128
def w14OffYukonFmt   : Nat := 539
def w14OffModeB      : Nat := 574
def w14OffTriBacksub : Nat := 1988

/-- Contiguous 100%-relocatable library bundle (`2,364` RV64IM instructions = `9,456 B`,
`0` hardware `DIV`/`REM` outside audited kernels, 100% `Compressor.Common.isEncodable`). -/
def w14LibCode : List Instruction :=
  w14StrimScanCode ++
  digit32PackCode ++
  w14IsTrivialDualCode ++
  Compressor.Adapters.digit32UnpackCode ++
  Compressor.Adapters.cellLayout64ToCholeskyCode ++
  Compressor.Adapters.formatYukonInputCode ++
  Compressor.Dual.modeBCodeBundle ++
  Compressor.Primal.triBacksubCode

theorem w14LibCode_length : w14LibCode.length = 2364 := by
  unfold w14LibCode
  simp only [List.length_append, w14StrimScanCode_length, digit32PackCode_length,
    w14IsTrivialDualCode_length, Compressor.Adapters.digit32UnpackCode_length,
    Compressor.Adapters.cellLayout64ToCholeskyCode_length,
    Compressor.Adapters.formatYukonInputCode_length,
    Compressor.Dual.modeBCodeBundle_length,
    Compressor.Primal.triBacksubCode_length]

theorem w14LibCode_encodable : w14LibCode.all Compressor.Common.isEncodable = true := by
  unfold w14LibCode
  simp only [List.all_append, w14StrimScanCode_encodable, digit32PackCode_encodable,
    w14IsTrivialDualCode_encodable, Compressor.Adapters.digit32UnpackCode_encodable,
    Compressor.Adapters.cellLayout64ToCholeskyCode_encodable,
    Compressor.Adapters.formatYukonInputCode_encodable,
    Compressor.Dual.modeBCodeBundle_encodable,
    Compressor.Primal.triBacksubCode_encodable, Bool.and_self]

/-- Complete relocatable `SliceAt` bundle for all 8 libraries inside `w14LibCode` at arbitrary `base`. -/
structure W14LibSlices (image : Image) (base : Nat) : Prop where
  slStrim       : Compressor.Common.SliceAt image (base + w14OffStrim) w14StrimScanCode
  slPack        : Compressor.Common.SliceAt image (base + w14OffPack) digit32PackCode
  slTriv        : Compressor.Common.SliceAt image (base + w14OffTriv) w14IsTrivialDualCode
  slUnpack      : Compressor.Common.SliceAt image (base + w14OffUnpack) Compressor.Adapters.digit32UnpackCode
  slCellBareiss : Compressor.Common.SliceAt image (base + w14OffCellBareiss) Compressor.Adapters.cellLayout64ToCholeskyCode
  slYukonFmt    : Compressor.Common.SliceAt image (base + w14OffYukonFmt) Compressor.Adapters.formatYukonInputCode
  modeB         : Compressor.Dual.ModeBSlices image (Compressor.Dual.ModeBBases.fromBundle (base + w14OffModeB))
  slTriBacksub  : Compressor.Common.SliceAt image (base + w14OffTriBacksub) Compressor.Primal.triBacksubCode

/-- Extract all 8 library `SliceAt` witnesses (incl. all 10 Mode B slices) from a single
`SliceAt image base w14LibCode`! -/
theorem W14LibSlices.ofBundle {image : Image} {base : Nat}
    (h : Compressor.Common.SliceAt image base w14LibCode) :
    W14LibSlices image base := by
  have h1 : Compressor.Common.SliceAt image base
      (w14StrimScanCode ++ (digit32PackCode ++ (w14IsTrivialDualCode ++
      (Compressor.Adapters.digit32UnpackCode ++ (Compressor.Adapters.cellLayout64ToCholeskyCode ++
      (Compressor.Adapters.formatYukonInputCode ++ (Compressor.Dual.modeBCodeBundle ++
      Compressor.Primal.triBacksubCode))))))) := by
    unfold w14LibCode at h; simp only [List.append_assoc] at h; exact h
  have s0 := h1.left
  have r1 := h1.right; rw [w14StrimScanCode_length] at r1
  have s1 := r1.left
  have r2 := r1.right; rw [digit32PackCode_length, Nat.add_assoc] at r2
  have s2 := r2.left
  have r3 := r2.right; rw [w14IsTrivialDualCode_length, Nat.add_assoc] at r3
  have s3 := r3.left
  have r4 := r3.right; rw [Compressor.Adapters.digit32UnpackCode_length, Nat.add_assoc] at r4
  have s4 := r4.left
  have r5 := r4.right; rw [Compressor.Adapters.cellLayout64ToCholeskyCode_length, Nat.add_assoc] at r5
  have s5 := r5.left
  have r6 := r5.right; rw [Compressor.Adapters.formatYukonInputCode_length, Nat.add_assoc] at r6
  have s6 := r6.left
  have r7 := r6.right; rw [Compressor.Dual.modeBCodeBundle_length, Nat.add_assoc] at r7
  exact ⟨by simpa only [w14OffStrim, Nat.add_zero] using s0,
    s1, s2, s3, s4, s5, Compressor.Dual.ModeBSlices.ofBundle s6, r7⟩


/-! ## Section 3: Parametric W14 Drivers, Uniform Schedule Loop & Full `w14DualTailOfEuclid` -/

/-- Frozen W6 label for TOP fast-exit + enum tail directly after `fn_fp128_prep` (`6454`). -/
def LBL_w6_sb_after_prep_top : Nat := 6454
/-- Frozen W6 label for `fn_solve_block` frame-pop return (`6538`). -/
def LBL_w6_sb_ret : Nat := 6538

/-- Fixed offsets inside `w14DualTailOfEuclid` relative to `w14EntryBase cfg`
(100% independent of `cfg.beta` and `sched`!). -/
def w14OffTramp      : Nat := 0
def w14OffLib        : Nat := 1
def w14OffEuclid     : Nat := 2365
def w14OffUnpackRows : Nat := 2944
def w14OffPackRows   : Nat := 2988
def w14OffDualSvp    : Nat := 3033
def w14OffDualHkz    : Nat := 3381
def w14OffTopDP      : Nat := 3416
def w14OffEntryLoop  : Nat := 3641

/-- Absolute-target `JAL` helper (for jumps from `w14DualTail` back into frozen `W6Program`). -/
def w14JalAbs (rd : Reg) (cur target : Nat) : Instruction :=
  .base (.JAL rd (Compressor.Common.relJalOff cur target))

theorem w14JalAbs_encodable (rd : Reg) (cur target : Nat) :
    Compressor.Common.isEncodable (w14JalAbs rd cur target) = true := by
  simp only [w14JalAbs, Compressor.Common.isEncodable, Compressor.Common.encodeInstr?,
    Compressor.Common.relJalOff_even, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]

theorem w14Addi_encodable (rd rs : Reg) (imm : BitVec 12) :
    Compressor.Common.isEncodable (.base (.ADDI rd rs imm)) = true := rfl

/-- 1-instruction entry trampoline jumping past `w14LibCode ++ euclidCode ++ drivers` to `w14EntryLoop`. -/
def w14TrampCode : List Instruction :=
  [ .base (.JAL .x0 (Compressor.Common.relJalOff w14OffTramp w14OffEntryLoop)) ]
theorem w14TrampCode_length : w14TrampCode.length = 1 := rfl
theorem w14TrampCode_encodable : w14TrampCode.all Compressor.Common.isEncodable = true := by decide

/-- Row-block unpacker (`44` instrs, `IsFullCalleeSaved`, 100% relocatable): unpacks host
`CellLayout64.basis[a..a+q-1, 0..n-1]` (stride `1024 × 168`) into `bBlockPtr` (`q * n * L_B` limbs). -/
def w14UnpackBlockRowsCode : List Instruction :=
  [ .base (.SD .x16 .x1 (0 : BitVec 12)) -- 0
  , .base (.SD .x16 .x8 (8 : BitVec 12)) -- 1
  , .base (.SD .x16 .x9 (16 : BitVec 12)) -- 2
  , .base (.SD .x16 .x18 (24 : BitVec 12)) -- 3
  , .base (.SD .x16 .x19 (32 : BitVec 12)) -- 4
  , .base (.SD .x16 .x20 (40 : BitVec 12)) -- 5
  , .base (.SD .x16 .x21 (48 : BitVec 12)) -- 6
  , .base (.SD .x16 .x22 (56 : BitVec 12)) -- 7
  , .base (.SD .x16 .x23 (64 : BitVec 12)) -- 8
  , .base (.ADDI .x8 .x16 (0 : BitVec 12)) -- 9
  , .base (.ADDI .x9 .x10 (0 : BitVec 12)) -- 10
  , .base (.ADDI .x18 .x11 (0 : BitVec 12)) -- 11
  , .base (.ADDI .x19 .x12 (0 : BitVec 12)) -- 12
  , .base (.ADD .x20 .x12 .x13) -- 13
  , .base (.ADDI .x21 .x14 (0 : BitVec 12)) -- 14
  , .base (.ADDI .x22 .x15 (0 : BitVec 12)) -- 15
  , .base (.BGEU .x19 .x20 (Compressor.Common.relBranchOff 16 33)) -- 16
  , .base (.ADDI .x23 .x0 (0 : BitVec 12)) -- 17
  , .base (.BGEU .x23 .x21 (Compressor.Common.relBranchOff 18 31)) -- 18
  , .base (.SLLI .x5 .x19 (10#6)) -- 19: row * 1024
  , .base (.ADD .x5 .x5 .x23) -- 20
  , .base (.ADDI .x6 .x0 (168 : BitVec 12)) -- 21
  , .base (.MUL .x5 .x5 .x6) -- 22
  , .base (.ADD .x11 .x18 .x5) -- 23: cell_ptr
  , .base (.ADDI .x10 .x9 (0 : BitVec 12)) -- 24
  , .base (.ADDI .x12 .x22 (0 : BitVec 12)) -- 25
  , .base (.JAL .x1 (Compressor.Common.relJalOff 2970 92)) -- 26
  , .base (.SLLI .x5 .x22 (3#6)) -- 27
  , .base (.ADD .x9 .x9 .x5) -- 28
  , .base (.ADDI .x23 .x23 (1 : BitVec 12)) -- 29
  , .base (.JAL .x0 (Compressor.Common.relJalOff 30 18)) -- 30
  , .base (.ADDI .x19 .x19 (1 : BitVec 12)) -- 31
  , .base (.JAL .x0 (Compressor.Common.relJalOff 32 16)) -- 32
  , .base (.ADDI .x16 .x8 (0 : BitVec 12)) -- 33
  , .base (.LD .x1 .x16 (0 : BitVec 12)) -- 34
  , .base (.LD .x8 .x16 (8 : BitVec 12)) -- 35
  , .base (.LD .x9 .x16 (16 : BitVec 12)) -- 36
  , .base (.LD .x18 .x16 (24 : BitVec 12)) -- 37
  , .base (.LD .x19 .x16 (32 : BitVec 12)) -- 38
  , .base (.LD .x20 .x16 (40 : BitVec 12)) -- 39
  , .base (.LD .x21 .x16 (48 : BitVec 12)) -- 40
  , .base (.LD .x22 .x16 (56 : BitVec 12)) -- 41
  , .base (.LD .x23 .x16 (64 : BitVec 12)) -- 42
  , .base (.JALR .x0 .x1 (0 : BitVec 12)) -- 43: ret
  ]
theorem w14UnpackBlockRowsCode_length : w14UnpackBlockRowsCode.length = 44 := rfl
theorem w14UnpackBlockRowsCode_encodable : w14UnpackBlockRowsCode.all Compressor.Common.isEncodable = true := by decide

/-- Row-block packer (`45` instrs, `IsFullCalleeSaved`, 100% relocatable): packs `bBlockPtr`
(`q * n * L_B` limbs) back into canonical `CellLayout64.basis[a..a+q-1, 0..n-1]` (`cap = 19`). -/
def w14PackBlockRowsCode : List Instruction :=
  [ .base (.SD .x16 .x1 (0 : BitVec 12)) -- 0
  , .base (.SD .x16 .x8 (8 : BitVec 12)) -- 1
  , .base (.SD .x16 .x9 (16 : BitVec 12)) -- 2
  , .base (.SD .x16 .x18 (24 : BitVec 12)) -- 3
  , .base (.SD .x16 .x19 (32 : BitVec 12)) -- 4
  , .base (.SD .x16 .x20 (40 : BitVec 12)) -- 5
  , .base (.SD .x16 .x21 (48 : BitVec 12)) -- 6
  , .base (.SD .x16 .x22 (56 : BitVec 12)) -- 7
  , .base (.SD .x16 .x23 (64 : BitVec 12)) -- 8
  , .base (.ADDI .x8 .x16 (0 : BitVec 12)) -- 9
  , .base (.ADDI .x9 .x10 (0 : BitVec 12)) -- 10
  , .base (.ADDI .x18 .x11 (0 : BitVec 12)) -- 11
  , .base (.ADDI .x19 .x12 (0 : BitVec 12)) -- 12
  , .base (.ADD .x20 .x12 .x13) -- 13
  , .base (.ADDI .x21 .x14 (0 : BitVec 12)) -- 14
  , .base (.ADDI .x22 .x15 (0 : BitVec 12)) -- 15
  , .base (.BGEU .x19 .x20 (Compressor.Common.relBranchOff 16 34)) -- 16
  , .base (.ADDI .x23 .x0 (0 : BitVec 12)) -- 17
  , .base (.BGEU .x23 .x21 (Compressor.Common.relBranchOff 18 32)) -- 18
  , .base (.SLLI .x5 .x19 (10#6)) -- 19
  , .base (.ADD .x5 .x5 .x23) -- 20
  , .base (.ADDI .x6 .x0 (168 : BitVec 12)) -- 21
  , .base (.MUL .x5 .x5 .x6) -- 22
  , .base (.ADD .x10 .x18 .x5) -- 23: cell_ptr
  , .base (.ADDI .x11 .x9 (0 : BitVec 12)) -- 24
  , .base (.ADDI .x12 .x22 (0 : BitVec 12)) -- 25
  , .base (.ADDI .x13 .x0 (19 : BitVec 12)) -- 26
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3015 35)) -- 27
  , .base (.SLLI .x5 .x22 (3#6)) -- 28
  , .base (.ADD .x9 .x9 .x5) -- 29
  , .base (.ADDI .x23 .x23 (1 : BitVec 12)) -- 30
  , .base (.JAL .x0 (Compressor.Common.relJalOff 31 18)) -- 31
  , .base (.ADDI .x19 .x19 (1 : BitVec 12)) -- 32
  , .base (.JAL .x0 (Compressor.Common.relJalOff 33 16)) -- 33
  , .base (.ADDI .x16 .x8 (0 : BitVec 12)) -- 34
  , .base (.LD .x1 .x16 (0 : BitVec 12)) -- 35
  , .base (.LD .x8 .x16 (8 : BitVec 12)) -- 36
  , .base (.LD .x9 .x16 (16 : BitVec 12)) -- 37
  , .base (.LD .x18 .x16 (24 : BitVec 12)) -- 38
  , .base (.LD .x19 .x16 (32 : BitVec 12)) -- 39
  , .base (.LD .x20 .x16 (40 : BitVec 12)) -- 40
  , .base (.LD .x21 .x16 (48 : BitVec 12)) -- 41
  , .base (.LD .x22 .x16 (56 : BitVec 12)) -- 42
  , .base (.LD .x23 .x16 (64 : BitVec 12)) -- 43
  , .base (.JALR .x0 .x1 (0 : BitVec 12)) -- 44: ret
  ]
theorem w14PackBlockRowsCode_length : w14PackBlockRowsCode.length = 45 := rfl
theorem w14PackBlockRowsCode_encodable : w14PackBlockRowsCode.all Compressor.Common.isEncodable = true := by decide

/-- Complete 5-stage `fn_dual_svp_modeB` driver (`348` instrs): `CellLayout64 → Cholesky` (`n := 1024`) →
1-shift `s_trim` → Mode B → `formatYukonInput` → nested `heap2` `CTRL_NESTED=1` → `triBacksub` →
Mode B lift + pad + trivial guard → `unpackBlockRows` → Sorting-GCD `dualEuclid` (`EuclidMem` verbatim!) →
`packBlockRows` → `fn_call_init` → full global `PrefixSizeReduced` `sr_loop` (`max(1, a)..n-1`),
restoring `(x28, x29, x30)` on EVERY return path! -/
private def w14DualSvpModeBCode_p0 : List Instruction :=
  [ .base (.SD .x28 .x1 (304 : BitVec 12)) -- 0: save ra
  , .base (.ADDI .x26 .x28 (0 : BitVec 12)) -- 1: s10 = w6Base1
  , .base (.ADDI .x27 .x29 (0 : BitVec 12)) -- 2: s11 = heap1
  , .base (.LUI .x5 (BitVec.ofNat 20 10412)) -- 3: s8 = compArena (W6_EXTRA_BYTES + CA_GUARD_BYTES = 10412*4096 - 1352)
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1352))) -- 4
  , .base (.ADD .x24 .x26 .x5) -- 5
  , .base (.ADDI .x10 .x24 (0 : BitVec 12)) -- 6
  , .base (.ADDI .x5 .x0 (1024 : BitVec 12)) -- 7
  , .base (.SD .x10 .x5 (0 : BitVec 12)) -- 8
  , .base (.LD .x5 .x26 (320 : BitVec 12)) -- 9
  , .base (.SD .x10 .x5 (8 : BitVec 12)) -- 10
  , .base (.LD .x5 .x26 (328 : BitVec 12)) -- 11
  , .base (.SD .x10 .x5 (16 : BitVec 12)) -- 12
  , .base (.LUI .x5 (BitVec.ofNat 20 4)) -- 13
  , .base (.ADDI .x5 .x5 (1185 : BitVec 12)) -- 14
  , .base (.SD .x10 .x5 (24 : BitVec 12)) -- 15
  , .base (.ADDI .x5 .x0 (5 : BitVec 12)) -- 16: P_words = 5 (320 frac bits)
  , .base (.SD .x10 .x5 (32 : BitVec 12)) -- 17
  , .base (.ADDI .x5 .x0 (24 : BitVec 12)) -- 18: L_D = 24
  , .base (.SD .x10 .x5 (40 : BitVec 12)) -- 19
  , .base (.ADDI .x5 .x0 (6 : BitVec 12)) -- 20: L_MU = 6
  , .base (.SD .x10 .x5 (48 : BitVec 12)) -- 21
  , .base (.ADDI .x6 .x0 (34 : BitVec 12)) -- 22
  , .base (.SLLI .x6 .x6 (11#6)) -- 23
  , .base (.ORI .x6 .x6 (791 : BitVec 12)) -- 24
  , .base (.SLLI .x6 .x6 (11#6)) -- 25
  , .base (.ORI .x6 .x6 (512 : BitVec 12)) -- 26
  , .base (.SLLI .x6 .x6 (11#6)) -- 27
  , .base (.ADD .x5 .x27 .x6) -- 28
  , .base (.SD .x10 .x5 (56 : BitVec 12)) -- 29
  , .base (.LUI .x5 (BitVec.ofNat 20 69)) -- 30
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1512))) -- 31
  , .base (.SD .x10 .x5 (64 : BitVec 12)) -- 32
  , .base (.LUI .x6 (BitVec.ofNat 20 148608)) -- 33
  , .base (.ADDI .x6 .x6 (672 : BitVec 12)) -- 34
  , .base (.ADD .x5 .x27 .x6) -- 35
  , .base (.SD .x10 .x5 (72 : BitVec 12)) -- 36
  , .base (.LUI .x5 (BitVec.ofNat 20 69)) -- 37
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1512))) -- 38
  , .base (.SD .x10 .x5 (80 : BitVec 12)) -- 39
  , .base (.LUI .x6 (BitVec.ofNat 20 1)) -- 40
  , .base (.ADD .x5 .x24 .x6) -- 41
  , .base (.SD .x10 .x5 (88 : BitVec 12)) -- 42
  , .base (.LUI .x6 (BitVec.ofNat 20 10)) -- 43: CA_MU_FP_OFF = 10 * 4096
  , .base (.ADD .x5 .x24 .x6) -- 44
  , .base (.SD .x10 .x5 (96 : BitVec 12)) -- 45
  , .base (.LUI .x6 (BitVec.ofNat 20 973)) -- 46
  , .base (.ADD .x5 .x24 .x6) -- 47
  , .base (.SD .x10 .x5 (104 : BitVec 12)) -- 48
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3082 129)) -- 49
  , .base (.LUI .x5 (BitVec.ofNat 20 1)) -- 50
  , .base (.ADD .x10 .x24 .x5) -- 51
  , .base (.LD .x11 .x26 (328 : BitVec 12)) -- 52
  , .base (.ADDI .x12 .x0 (24 : BitVec 12)) -- 53: L_D = 24
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3087 1)) -- 54
  , .base (.SD .x26 .x10 (296 : BitVec 12)) -- 55
  , .base (.SD .x26 .x11 (336 : BitVec 12)) -- 56
  , .base (.ADDI .x5 .x0 (2 : BitVec 12)) -- 57
  , .base (.BLTU .x11 .x5 (Compressor.Common.relBranchOff 58 343)) -- 58
  , .base (.ADDI .x8 .x10 (0 : BitVec 12)) -- 59: s0 = s_start
  , .base (.ADDI .x9 .x11 (0 : BitVec 12)) -- 60: s1 = k'
  , .base (.LD .x18 .x26 (328 : BitVec 12)) -- 61: s2 = q
  , .base (.LUI .x5 (BitVec.ofNat 20 21710)) -- 62: CA_W_FP_OFF = 21710 * 4096
  , .base (.ADD .x10 .x24 .x5) -- 63
  , .base (.LUI .x5 (BitVec.ofNat 20 10)) -- 64: CA_MU_FP_OFF = 10 * 4096
  , .base (.ADD .x11 .x24 .x5) -- 65
  , .base (.ADDI .x12 .x18 (0 : BitVec 12)) -- 66
  , .base (.ADDI .x13 .x8 (0 : BitVec 12)) -- 67
  , .base (.ADDI .x14 .x0 (6 : BitVec 12)) -- 68: L_inv = 6
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3102 717)) -- 69
  , .base (.ADDI .x10 .x24 (128 : BitVec 12)) -- 70
  , .base (.SD .x10 .x9 (0 : BitVec 12)) -- 71
  , .base (.ADDI .x5 .x0 (5 : BitVec 12)) -- 72: w_inv = 5
  , .base (.SD .x10 .x5 (8 : BitVec 12)) -- 73
  , .base (.LUI .x6 (BitVec.ofNat 20 21710)) -- 74: CA_W_FP_OFF
  , .base (.ADD .x5 .x24 .x6) -- 75
  , .base (.SD .x10 .x5 (16 : BitVec 12)) -- 76
  , .base (.LUI .x6 (BitVec.ofNat 20 22091)) -- 77: CA_T_HAT_OFF = 22091 * 4096
  , .base (.ADD .x5 .x24 .x6) -- 78
  , .base (.SD .x10 .x5 (24 : BitVec 12)) -- 79
  , .base (.LUI .x6 (BitVec.ofNat 20 660)) -- 80
  , .base (.ADD .x5 .x24 .x6) -- 81
  , .base (.SD .x10 .x5 (32 : BitVec 12)) -- 82
  , .base (.LUI .x6 (BitVec.ofNat 20 973)) -- 83
  , .base (.ADD .x5 .x24 .x6) -- 84
  , .base (.SD .x10 .x5 (40 : BitVec 12)) -- 85
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3119 749)) -- 86
  , .base (.ADDI .x5 .x0 (192 : BitVec 12)) -- 87: 8 * L_D = 192
  , .base (.MUL .x5 .x8 .x5) -- 88
  , .base (.LUI .x6 (BitVec.ofNat 20 1)) -- 89
  , .base (.ADD .x10 .x24 .x6) -- 90
  , .base (.ADD .x19 .x10 .x5) -- 91: s3 = d_suf_p
  , .base (.ADDI .x10 .x19 (0 : BitVec 12)) -- 92
  , .base (.ADDI .x11 .x9 (0 : BitVec 12)) -- 93
  , .base (.ADDI .x12 .x0 (24 : BitVec 12)) -- 94: L_D = 24
  , .base (.ADDI .x13 .x0 (1 : BitVec 12)) -- 95
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3129 1027)) -- 96
  , .base (.ADDI .x20 .x11 (0 : BitVec 12)) -- 97: s4 = d_min_p
  , .base (.ADDI .x5 .x24 (896 : BitVec 12)) -- 98
  , .base (.ADDI .x7 .x0 (1 : BitVec 12)) -- 99
  , .base (.SLLI .x7 .x7 (11#6)) -- 100
  , .base (.ORI .x7 .x7 (2047 : BitVec 12)) -- 101
  , .base (.SLLI .x7 .x7 (11#6)) -- 102
  , .base (.ORI .x7 .x7 (2047 : BitVec 12)) -- 103
  , .base (.SLLI .x7 .x7 (11#6)) -- 104
  , .base (.ORI .x7 .x7 (2047 : BitVec 12)) -- 105
  , .base (.SLLI .x7 .x7 (11#6)) -- 106
  , .base (.ORI .x7 .x7 (2047 : BitVec 12)) -- 107
  , .base (.SLLI .x7 .x7 (11#6)) -- 108
  , .base (.ORI .x7 .x7 (2047 : BitVec 12)) -- 109
  , .base (.SD .x5 .x7 (0 : BitVec 12)) -- 110
  , .base (.ADDI .x10 .x24 (256 : BitVec 12)) -- 111
  , .base (.SD .x10 .x9 (0 : BitVec 12)) -- 112
  , .base (.ADDI .x6 .x0 (24 : BitVec 12)) -- 113: L_D = 24
  , .base (.SD .x10 .x6 (8 : BitVec 12)) -- 114
  , .base (.ADDI .x6 .x0 (1 : BitVec 12)) -- 115
  , .base (.SD .x10 .x6 (16 : BitVec 12)) -- 116
  , .base (.ADDI .x6 .x0 (2 : BitVec 12)) -- 117
  , .base (.SD .x10 .x6 (24 : BitVec 12)) -- 118
  , .base (.ADDI .x6 .x0 (2 : BitVec 12)) -- 119
  , .base (.SD .x10 .x6 (32 : BitVec 12)) -- 120
  , .base (.ADDI .x6 .x0 (1 : BitVec 12)) -- 121
  , .base (.SD .x10 .x6 (40 : BitVec 12)) -- 122
  , .base (.SD .x10 .x19 (48 : BitVec 12)) -- 123
  , .base (.SD .x10 .x20 (56 : BitVec 12)) -- 124
  , .base (.SD .x10 .x5 (64 : BitVec 12)) -- 125
  , .base (.LUI .x7 (BitVec.ofNat 20 670)) -- 126
  , .base (.ADD .x6 .x24 .x7) -- 127
  , .base (.SD .x10 .x6 (72 : BitVec 12)) -- 128
  , .base (.LUI .x7 (BitVec.ofNat 20 973)) -- 129
  , .base (.ADD .x6 .x24 .x7) -- 130
  , .base (.SD .x10 .x6 (80 : BitVec 12)) -- 131
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3165 1060)) -- 132
  , .base (.ADDI .x10 .x24 (384 : BitVec 12)) -- 133
  , .base (.SD .x10 .x9 (0 : BitVec 12)) -- 134
  , .base (.ADDI .x5 .x0 (6 : BitVec 12)) -- 135: L_hi = 6
  , .base (.SD .x10 .x5 (8 : BitVec 12)) -- 136
  , .base (.ADDI .x5 .x0 (2 : BitVec 12)) -- 137
  , .base (.SD .x10 .x5 (16 : BitVec 12)) -- 138
  , .base (.ADDI .x5 .x0 (4 : BitVec 12)) -- 139: sh = 5 - 1 = 4
  , .base (.SD .x10 .x5 (24 : BitVec 12)) -- 140
  , .base (.LUI .x6 (BitVec.ofNat 20 22091)) -- 141: CA_T_HAT_OFF
  , .base (.ADD .x5 .x24 .x6) -- 142
  , .base (.SD .x10 .x5 (32 : BitVec 12)) -- 143
  , .base (.LUI .x6 (BitVec.ofNat 20 672)) -- 144
  , .base (.ADD .x5 .x24 .x6) -- 145
  , .base (.SD .x10 .x5 (40 : BitVec 12)) -- 146
  , .base (.ADDI .x5 .x24 (768 : BitVec 12)) -- 147
  , .base (.SD .x10 .x5 (48 : BitVec 12)) -- 148
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3182 1426)) -- 149
  , .base (.ADDI .x10 .x24 (512 : BitVec 12)) -- 150
  , .base (.SD .x10 .x9 (0 : BitVec 12)) -- 151
  , .base (.ADDI .x5 .x0 (1 : BitVec 12)) -- 152
  , .base (.SD .x10 .x5 (8 : BitVec 12)) -- 153
  , .base (.ADDI .x5 .x0 (2 : BitVec 12)) -- 154
  , .base (.SD .x10 .x5 (16 : BitVec 12)) -- 155
  , .base (.ADDI .x5 .x0 (6 : BitVec 12)) -- 156: L_mu_hi = 6
  , .base (.SD .x10 .x5 (24 : BitVec 12)) -- 157
  , .base (.ADDI .x5 .x0 (5 : BitVec 12)) -- 158: w_hi = 5
  , .base (.SD .x10 .x5 (32 : BitVec 12)) -- 159
  , .base (.ADDI .x5 .x0 (2 : BitVec 12)) -- 160
  , .base (.SD .x10 .x5 (40 : BitVec 12)) -- 161
  , .base (.ADDI .x5 .x0 (1 : BitVec 12)) -- 162
  , .base (.SD .x10 .x5 (48 : BitVec 12)) -- 163
  , .base (.ADDI .x5 .x0 (4 : BitVec 12)) -- 164
  , .base (.SD .x10 .x5 (56 : BitVec 12)) -- 165
  , .base (.LUI .x6 (BitVec.ofNat 20 670)) -- 166
  , .base (.ADD .x5 .x24 .x6) -- 167
  , .base (.SD .x10 .x5 (64 : BitVec 12)) -- 168
  , .base (.LUI .x6 (BitVec.ofNat 20 22091)) -- 169: CA_T_HAT_OFF
  , .base (.ADD .x5 .x24 .x6) -- 170
  , .base (.SD .x10 .x5 (72 : BitVec 12)) -- 171
  , .base (.LUI .x6 (BitVec.ofNat 20 672)) -- 172
  , .base (.ADD .x5 .x24 .x6) -- 173
  , .base (.SD .x10 .x5 (80 : BitVec 12)) -- 174
  , .base (.LUI .x6 (BitVec.ofNat 20 817)) -- 175
  , .base (.ADD .x5 .x24 .x6) -- 176
  , .base (.SD .x10 .x5 (88 : BitVec 12)) -- 177
  , .base (.LUI .x6 (BitVec.ofNat 20 973)) -- 178
  , .base (.ADD .x5 .x24 .x6) -- 179
  , .base (.SD .x10 .x5 (96 : BitVec 12)) -- 180
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3214 1489)) -- 181
  , .base (.LUI .x5 (BitVec.ofNat 20 890)) -- 182
  , .base (.ADD .x10 .x24 .x5) -- 183
  , .base (.LUI .x5 (BitVec.ofNat 20 817)) -- 184
  , .base (.ADD .x11 .x24 .x5) -- 185
  , .base (.ADDI .x12 .x9 (0 : BitVec 12)) -- 186
  , .base (.ADDI .x13 .x0 (1 : BitVec 12)) -- 187
  , .base (.ADDI .x14 .x0 (1 : BitVec 12)) -- 188
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3222 540)) -- 189
  , .base (.ADDI .x28 .x26 (0 : BitVec 12)) -- 190: restore x28 = w6Base1
  , .base (.ADDI .x29 .x27 (0 : BitVec 12)) -- 191: restore x29 = heap1
  , .base (.ADDI .x10 .x9 (0 : BitVec 12)) -- 192: x10 = k'
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3226 3643)) -- 193: call w14NestedHandlerCode[2] (in-place nested solver!)
  , .base (.JAL .x0 (Compressor.Common.relJalOff 194 217)) -- 194: jump to Stage 4 (idx 217)
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 195: nop pad (preserves p0.length = 216!)
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 196
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 197
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 198
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 199
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 200
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 201
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 202
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 203
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 204
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 205
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 206
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 207
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 208
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 209
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 210
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 211
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 212
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 213
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 214
  , .base (.ADDI .x0 .x0 (0 : BitVec 12)) -- 215
  ]
private theorem w14DualSvpModeBCode_p0_len : w14DualSvpModeBCode_p0.length = 216 := rfl
private theorem w14DualSvpModeBCode_p0_enc : w14DualSvpModeBCode_p0.all Compressor.Common.isEncodable = true := by decide
private def w14DualSvpModeBCode_p1 : List Instruction :=
  [ .base (.ADDI .x26 .x28 (0 : BitVec 12)) -- 217
  , .base (.ADDI .x27 .x29 (0 : BitVec 12)) -- 218
  , .base (.LUI .x5 (BitVec.ofNat 20 10412)) -- 219: W6_EXTRA_BYTES + CA_GUARD_BYTES = 10412*4096 - 1352
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1352))) -- 220
  , .base (.ADD .x24 .x26 .x5) -- 221
  , .base (.LD .x8 .x26 (296 : BitVec 12)) -- 222
  , .base (.LD .x9 .x26 (336 : BitVec 12)) -- 223
  , .base (.LD .x18 .x26 (328 : BitVec 12)) -- 224
  , .base (.LUI .x5 (BitVec.ofNat 20 1)) -- 225
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1536))) -- 226
  , .base (.ADD .x10 .x24 .x5) -- 227
  , .base (.SD .x10 .x9 (0 : BitVec 12)) -- 228
  , .base (.ADDI .x5 .x0 (1 : BitVec 12)) -- 229
  , .base (.SD .x10 .x5 (8 : BitVec 12)) -- 230
  , .base (.ADDI .x5 .x0 (4 : BitVec 12)) -- 231
  , .base (.SD .x10 .x5 (16 : BitVec 12)) -- 232
  , .base (.ADDI .x5 .x0 (4 : BitVec 12)) -- 233
  , .base (.SD .x10 .x5 (24 : BitVec 12)) -- 234
  , .base (.ADDI .x5 .x0 (9 : BitVec 12)) -- 235
  , .base (.SD .x10 .x5 (32 : BitVec 12)) -- 236
  , .base (.ADDI .x5 .x0 (4 : BitVec 12)) -- 237
  , .base (.SD .x10 .x5 (40 : BitVec 12)) -- 238
  , .base (.LUI .x6 (BitVec.ofNat 20 817)) -- 239
  , .base (.ADD .x5 .x24 .x6) -- 240
  , .base (.SD .x10 .x5 (48 : BitVec 12)) -- 241
  , .base (.LUI .x6 (BitVec.ofNat 20 963)) -- 242
  , .base (.ADD .x5 .x24 .x6) -- 243
  , .base (.SD .x10 .x5 (56 : BitVec 12)) -- 244
  , .base (.LUI .x6 (BitVec.ofNat 20 965)) -- 245
  , .base (.ADD .x5 .x24 .x6) -- 246
  , .base (.SD .x10 .x5 (64 : BitVec 12)) -- 247
  , .base (.LUI .x6 (BitVec.ofNat 20 973)) -- 248
  , .base (.ADD .x5 .x24 .x6) -- 249
  , .base (.SD .x10 .x5 (72 : BitVec 12)) -- 250
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3284 1989)) -- 251
  , .base (.LUI .x5 (BitVec.ofNat 20 967)) -- 252
  , .base (.ADD .x10 .x24 .x5) -- 253
  , .base (.LUI .x5 (BitVec.ofNat 20 660)) -- 254
  , .base (.ADD .x11 .x24 .x5) -- 255
  , .base (.LUI .x5 (BitVec.ofNat 20 965)) -- 256
  , .base (.ADD .x12 .x24 .x5) -- 257
  , .base (.ADDI .x13 .x9 (0 : BitVec 12)) -- 258
  , .base (.ADDI .x14 .x0 (4 : BitVec 12)) -- 259
  , .base (.ADDI .x15 .x24 (768 : BitVec 12)) -- 260
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3294 1854)) -- 261
  , .base (.LUI .x5 (BitVec.ofNat 20 969)) -- 262
  , .base (.ADD .x10 .x24 .x5) -- 263
  , .base (.LUI .x5 (BitVec.ofNat 20 967)) -- 264
  , .base (.ADD .x11 .x24 .x5) -- 265
  , .base (.ADDI .x12 .x8 (0 : BitVec 12)) -- 266
  , .base (.ADDI .x13 .x9 (0 : BitVec 12)) -- 267
  , .base (.ADDI .x14 .x0 (4 : BitVec 12)) -- 268
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3302 1968)) -- 269
  , .base (.LUI .x5 (BitVec.ofNat 20 969)) -- 270
  , .base (.ADD .x10 .x24 .x5) -- 271
  , .base (.ADDI .x11 .x18 (0 : BitVec 12)) -- 272
  , .base (.ADDI .x12 .x0 (4 : BitVec 12)) -- 273
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3307 77)) -- 274
  , .base (.BNE .x10 .x0 (Compressor.Common.relBranchOff 275 343)) -- 275
  , .base (.LD .x12 .x26 (320 : BitVec 12)) -- 276
  , .base (.LD .x14 .x26 (48 : BitVec 12)) -- 277
  , .base (.ADDI .x15 .x0 (10 : BitVec 12)) -- 278
  , .base (.MUL .x5 .x12 .x14) -- 279
  , .base (.MUL .x5 .x5 .x15) -- 280
  , .base (.SLLI .x5 .x5 (3#6)) -- 281
  , .base (.LUI .x6 (BitVec.ofNat 20 1230)) -- 282
  , .base (.ADD .x21 .x24 .x6) -- 283
  , .base (.ADD .x21 .x21 .x5) -- 284: s5 = bBlockPtr = ca_B_block + a*rowBytes
  , .base (.ADDI .x10 .x21 (0 : BitVec 12)) -- 285
  , .base (.LUI .x5 (BitVec.ofNat 20 105600)) -- 286
  , .base (.ADDI .x5 .x5 (672 : BitVec 12)) -- 287
  , .base (.ADD .x11 .x27 .x5) -- 288
  , .base (.ADDI .x13 .x18 (0 : BitVec 12)) -- 289
  , .base (.ADDI .x16 .x24 (768 : BitVec 12)) -- 290
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3324 2944)) -- 291
  , .base (.ADDI .x10 .x24 (640 : BitVec 12)) -- 292
  , .base (.LD .x5 .x26 (48 : BitVec 12)) -- 293
  , .base (.SD .x10 .x5 (0 : BitVec 12)) -- 294: n
  , .base (.LD .x5 .x26 (320 : BitVec 12)) -- 295
  , .base (.SD .x10 .x5 (8 : BitVec 12)) -- 296: a
  , .base (.SD .x10 .x18 (16 : BitVec 12)) -- 297: k = q
  , .base (.ADDI .x5 .x0 (10 : BitVec 12)) -- 298
  , .base (.SD .x10 .x5 (24 : BitVec 12)) -- 299: L_B
  , .base (.ADDI .x5 .x0 (4 : BitVec 12)) -- 300
  , .base (.SD .x10 .x5 (32 : BitVec 12)) -- 301: L_z = L_y
  , .base (.ADDI .x5 .x0 (10 : BitVec 12)) -- 302
  , .base (.SD .x10 .x5 (40 : BitVec 12)) -- 303: L_m
  , .base (.LUI .x6 (BitVec.ofNat 20 1230)) -- 304
  , .base (.ADD .x5 .x24 .x6) -- 305
  , .base (.SD .x10 .x5 (48 : BitVec 12)) -- 306: b_ptr
  , .base (.LUI .x6 (BitVec.ofNat 20 969)) -- 307
  , .base (.ADD .x5 .x24 .x6) -- 308
  , .base (.SD .x10 .x5 (56 : BitVec 12)) -- 309: z_ptr
  , .base (.LUI .x6 (BitVec.ofNat 20 971)) -- 310
  , .base (.ADD .x5 .x24 .x6) -- 311
  , .base (.SD .x10 .x5 (64 : BitVec 12)) -- 312: u_ptr
  , .base (.LUI .x6 (BitVec.ofNat 20 973)) -- 313
  , .base (.ADD .x5 .x24 .x6) -- 314
  , .base (.SD .x10 .x5 (72 : BitVec 12)) -- 315: scratch_ptr
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3349 2365)) -- 316
  , .base (.ADDI .x10 .x21 (0 : BitVec 12)) -- 317
  , .base (.LUI .x5 (BitVec.ofNat 20 105600)) -- 318
  , .base (.ADDI .x5 .x5 (672 : BitVec 12)) -- 319
  , .base (.ADD .x11 .x27 .x5) -- 320
  , .base (.LD .x12 .x26 (320 : BitVec 12)) -- 321
  , .base (.ADDI .x13 .x18 (0 : BitVec 12)) -- 322
  , .base (.LD .x14 .x26 (48 : BitVec 12)) -- 323
  , .base (.ADDI .x15 .x0 (10 : BitVec 12)) -- 324
  , .base (.ADDI .x16 .x24 (768 : BitVec 12)) -- 325
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3359 2988)) -- 326
  , .base (.ADDI .x28 .x26 (0 : BitVec 12)) -- 327
  , .base (.ADDI .x29 .x27 (0 : BitVec 12)) -- 328
  , .base (.LD .x30 .x28 (48 : BitVec 12)) -- 329
  ]
private theorem w14DualSvpModeBCode_p1_len : w14DualSvpModeBCode_p1.length = 113 := rfl
private theorem w14DualSvpModeBCode_p1_enc : w14DualSvpModeBCode_p1.all Compressor.Common.isEncodable = true := by decide
private def w14DualSvpModeBCode_p2 : List Instruction :=
  [ .base (.LD .x5 .x28 (320 : BitVec 12)) -- 331
  , .base (.BNE .x5 .x0 (Compressor.Common.relBranchOff 332 334)) -- 332
  , .base (.ADDI .x5 .x0 (1 : BitVec 12)) -- 333: start at max(1, a)
  , .base (.SD .x28 .x5 (344 : BitVec 12)) -- 334
  , .base (.LD .x10 .x28 (344 : BitVec 12)) -- 335
  , .base (.LD .x6 .x28 (48 : BitVec 12)) -- 336
  , .base (.BGE .x10 .x6 (Compressor.Common.relBranchOff 337 346)) -- 337
  ]
private theorem w14DualSvpModeBCode_p2_len : w14DualSvpModeBCode_p2.length = 7 := rfl
private theorem w14DualSvpModeBCode_p2_enc : w14DualSvpModeBCode_p2.all Compressor.Common.isEncodable = true := by decide
private def w14DualSvpModeBCode_p3 : List Instruction :=
  [ .base (.LD .x5 .x28 (344 : BitVec 12)) -- 339
  , .base (.ADDI .x5 .x5 (1 : BitVec 12)) -- 340
  , .base (.SD .x28 .x5 (344 : BitVec 12)) -- 341
  , .base (.JAL .x0 (Compressor.Common.relJalOff 342 335)) -- 342
  , .base (.ADDI .x28 .x26 (0 : BitVec 12)) -- 343
  , .base (.ADDI .x29 .x27 (0 : BitVec 12)) -- 344
  , .base (.LD .x30 .x28 (48 : BitVec 12)) -- 345
  , .base (.LD .x1 .x28 (304 : BitVec 12)) -- 346
  , .base (.JALR .x0 .x1 (0 : BitVec 12)) -- 347: ret
  ]
private theorem w14DualSvpModeBCode_p3_len : w14DualSvpModeBCode_p3.length = 9 := rfl
private theorem w14DualSvpModeBCode_p3_enc : w14DualSvpModeBCode_p3.all Compressor.Common.isEncodable = true := by decide
def w14DualSvpModeBCode (entryBase : Nat) : List Instruction :=
  w14DualSvpModeBCode_p0 ++ [w14JalAbs .x0 (entryBase + 3249) 0] ++ w14DualSvpModeBCode_p1 ++ [w14JalAbs .x1 (entryBase + 3363) LBL_fn_call_init] ++ w14DualSvpModeBCode_p2 ++ [w14JalAbs .x1 (entryBase + 3371) LBL_fn_call_reduce_test] ++ w14DualSvpModeBCode_p3
theorem w14DualSvpModeBCode_length (entryBase : Nat) : (w14DualSvpModeBCode entryBase).length = 348 := by
  unfold w14DualSvpModeBCode
  simp only [List.length_append, List.length_singleton, w14DualSvpModeBCode_p0_len, w14DualSvpModeBCode_p1_len, w14DualSvpModeBCode_p2_len, w14DualSvpModeBCode_p3_len]
theorem w14DualSvpModeBCode_encodable (entryBase : Nat) : (w14DualSvpModeBCode entryBase).all Compressor.Common.isEncodable = true := by
  unfold w14DualSvpModeBCode
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, w14DualSvpModeBCode_p0_enc, w14JalAbs_encodable, w14DualSvpModeBCode_p1_enc, w14DualSvpModeBCode_p2_enc, w14DualSvpModeBCode_p3_enc, Bool.and_self]

/-- Sequential `Dual-HKZ[pos, pos+m)` driver (`35` instrs): loops `r = m` down to `2`, running
`fn_dual_svp_modeB(pos, r)` + (for `r ≥ 3`) `fn_local_lll(pos, pos+r-1)`, then finishes with a
post-loop `sr_loop` (`i = pos+2 .. pos+m-1: fn_call_reduce_test(i)`) so `PrefixSizeReduced st.b (pos + m)`
holds unconditionally on exit WITHOUT ever calling `fn_local_lll(pos, pos+m)`! -/
private def w14DualHkzCode_p0 : List Instruction :=
  [ .base (.SD .x28 .x1 (312 : BitVec 12)) -- 0: CTRL_DP_HKZ_RA
  , .base (.SD .x28 .x10 (320 : BitVec 12)) -- 1: CTRL_DP_A = pos
  , .base (.SD .x28 .x11 (264 : BitVec 12)) -- 2: CTRL_DP_M = m
  , .base (.SD .x28 .x11 (272 : BitVec 12)) -- 3: CTRL_DP_R = m
  , .base (.LD .x6 .x28 (272 : BitVec 12)) -- 4: r
  , .base (.ADDI .x5 .x0 (2 : BitVec 12)) -- 5
  , .base (.BLT .x6 .x5 (Compressor.Common.relBranchOff 6 20)) -- 6: if r < 2 -> sr_init (20)
  , .base (.SD .x28 .x6 (328 : BitVec 12)) -- 7: CTRL_DP_Q = r
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3389 3033)) -- 8: fn_dual_svp_modeB
  , .base (.LD .x6 .x28 (272 : BitVec 12)) -- 9: r
  , .base (.ADDI .x5 .x0 (3 : BitVec 12)) -- 10
  , .base (.BLT .x6 .x5 (Compressor.Common.relBranchOff 11 16)) -- 11: if r < 3 -> r_dec (16)
  , .base (.LD .x10 .x28 (320 : BitVec 12)) -- 12: pos
  , .base (.ADD .x11 .x10 .x6) -- 13: pos + r
  , .base (.ADDI .x11 .x11 (BitVec.ofInt 12 (-1))) -- 14: pos + r - 1
  ]
private theorem w14DualHkzCode_p0_len : w14DualHkzCode_p0.length = 15 := rfl
private theorem w14DualHkzCode_p0_enc : w14DualHkzCode_p0.all Compressor.Common.isEncodable = true := by decide
private def w14DualHkzCode_p1 : List Instruction :=
  [ .base (.LD .x6 .x28 (272 : BitVec 12)) -- 16: r_dec
  , .base (.ADDI .x6 .x6 (BitVec.ofInt 12 (-1))) -- 17: r - 1
  , .base (.SD .x28 .x6 (272 : BitVec 12)) -- 18: CTRL_DP_R = r - 1
  , .base (.JAL .x0 (Compressor.Common.relJalOff 19 4)) -- 19: goto r_loop (4)
  , .base (.LD .x5 .x28 (320 : BitVec 12)) -- 20: sr_init: pos
  , .base (.ADDI .x5 .x5 (2 : BitVec 12)) -- 21: pos + 2
  , .base (.SD .x28 .x5 (344 : BitVec 12)) -- 22: CTRL_DP_SR_I = pos + 2
  , .base (.LD .x10 .x28 (344 : BitVec 12)) -- 23: sr_loop: i
  , .base (.LD .x5 .x28 (320 : BitVec 12)) -- 24: pos
  , .base (.LD .x6 .x28 (264 : BitVec 12)) -- 25: m
  , .base (.ADD .x5 .x5 .x6) -- 26: pos + m
  , .base (.BGE .x10 .x5 (Compressor.Common.relBranchOff 27 33)) -- 27: if i >= pos + m -> ret (33)
  ]
private theorem w14DualHkzCode_p1_len : w14DualHkzCode_p1.length = 12 := rfl
private theorem w14DualHkzCode_p1_enc : w14DualHkzCode_p1.all Compressor.Common.isEncodable = true := by decide
private def w14DualHkzCode_p2 : List Instruction :=
  [ .base (.LD .x10 .x28 (344 : BitVec 12)) -- 29: i
  , .base (.ADDI .x10 .x10 (1 : BitVec 12)) -- 30: i + 1
  , .base (.SD .x28 .x10 (344 : BitVec 12)) -- 31: CTRL_DP_SR_I = i + 1
  , .base (.JAL .x0 (Compressor.Common.relJalOff 32 23)) -- 32: goto sr_loop (23)
  , .base (.LD .x1 .x28 (312 : BitVec 12)) -- 33: ret
  , .base (.JALR .x0 .x1 (0 : BitVec 12)) -- 34: ret
  ]
private theorem w14DualHkzCode_p2_len : w14DualHkzCode_p2.length = 6 := rfl
private theorem w14DualHkzCode_p2_enc : w14DualHkzCode_p2.all Compressor.Common.isEncodable = true := by decide
def w14DualHkzCode (entryBase : Nat) : List Instruction :=
  w14DualHkzCode_p0 ++ [w14JalAbs .x1 (entryBase + 3396) LBL_fn_local_lll] ++ w14DualHkzCode_p1 ++ [w14JalAbs .x1 (entryBase + 3409) LBL_fn_call_reduce_test] ++ w14DualHkzCode_p2
theorem w14DualHkzCode_length (entryBase : Nat) : (w14DualHkzCode entryBase).length = 35 := by
  unfold w14DualHkzCode
  simp only [List.length_append, List.length_singleton, w14DualHkzCode_p0_len, w14DualHkzCode_p1_len, w14DualHkzCode_p2_len]
theorem w14DualHkzCode_encodable (entryBase : Nat) : (w14DualHkzCode entryBase).all Compressor.Common.isEncodable = true := by
  unfold w14DualHkzCode
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, w14DualHkzCode_p0_enc, w14JalAbs_encodable, w14DualHkzCode_p1_enc, w14DualHkzCode_p2_enc, Bool.and_self]

/-- Production `DP-Pr` Top Solver (`225` instrs): `s ≤ b2` → frozen `LBL_fn_solve_block`; `s > b2` →
Stage A (`tInner` primal `b2`-dim tours with `fn_local_lll` after each call) → `D+P` loop
(`fn_local_lll(pos, pos+m)` + `fn_dual_hkz` + Half-2 Primal-HKZ + `99/100` & `3/4` seam check/swap) →
prefix-escape-safe `fn_fp128_prep` dispatch (`s_eff < 2` → `6538`, `2..b2` → `6234`, `b2+1..s-1` → shrink,
`s_eff == s` → `b_prev := 0` + jump to `6454` reusing `w6_sb_shrink_loop_at` + `w6_sb_chk_triv_and_insert_at`)! -/
private def w14SolveBlockTopDPCode_p0 : List Instruction :=
  [ .base (.LD .x6 .x28 (72 : BitVec 12)) -- 0
  ]
private theorem w14SolveBlockTopDPCode_p0_len : w14SolveBlockTopDPCode_p0.length = 1 := rfl
private theorem w14SolveBlockTopDPCode_p0_enc : w14SolveBlockTopDPCode_p0.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p1 : List Instruction :=
  [ .base (.BGE .x5 .x6 (Compressor.Common.relBranchOff 2 224)) -- 2
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 3
  , .base (.SLLI .x3 .x2 (7#6)) -- 4
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 5
  , .base (.ADD .x4 .x28 .x4) -- 6
  , .base (.ADD .x4 .x4 .x3) -- 7
  , .base (.LD .x5 .x28 (64 : BitVec 12)) -- 8
  , .base (.SD .x4 .x5 (0 : BitVec 12)) -- 9
  , .base (.SD .x4 .x6 (8 : BitVec 12)) -- 10
  , .base (.ADDI .x7 .x0 (1 : BitVec 12)) -- 11
  , .base (.SD .x4 .x7 (16 : BitVec 12)) -- 12
  ]
private theorem w14SolveBlockTopDPCode_p1_len : w14SolveBlockTopDPCode_p1.length = 11 := rfl
private theorem w14SolveBlockTopDPCode_p1_enc : w14SolveBlockTopDPCode_p1.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p2 : List Instruction :=
  [ .base (.SD .x4 .x8 (24 : BitVec 12)) -- 14
  , .base (.SUB .x9 .x6 .x8) -- 15
  , .base (.SD .x4 .x9 (32 : BitVec 12)) -- 16
  , .base (.SD .x4 .x1 (64 : BitVec 12)) -- 17
  , .base (.ADDI .x2 .x2 (1 : BitVec 12)) -- 18
  , .base (.SD .x28 .x2 (40 : BitVec 12)) -- 19
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 20
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 21
  , .base (.SLLI .x3 .x2 (7#6)) -- 22
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 23
  , .base (.ADD .x4 .x28 .x4) -- 24
  , .base (.ADD .x4 .x4 .x3) -- 25
  , .base (.LD .x10 .x4 (0 : BitVec 12)) -- 26
  , .base (.LD .x6 .x4 (8 : BitVec 12)) -- 27
  , .base (.ADD .x11 .x10 .x6) -- 28
  ]
private theorem w14SolveBlockTopDPCode_p2_len : w14SolveBlockTopDPCode_p2.length = 15 := rfl
private theorem w14SolveBlockTopDPCode_p2_enc : w14SolveBlockTopDPCode_p2.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p3 : List Instruction :=
  [ .base (.LD .x2 .x28 (40 : BitVec 12)) -- 30
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 31
  , .base (.SLLI .x3 .x2 (7#6)) -- 32
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 33
  , .base (.ADD .x4 .x28 .x4) -- 34
  , .base (.ADD .x4 .x4 .x3) -- 35
  , .base (.SD .x4 .x0 (48 : BitVec 12)) -- 36
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 37
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 38
  , .base (.SLLI .x3 .x2 (7#6)) -- 39
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 40
  , .base (.ADD .x4 .x28 .x4) -- 41
  , .base (.ADD .x4 .x4 .x3) -- 42
  , .base (.LD .x10 .x4 (48 : BitVec 12)) -- 43
  ]
private theorem w14SolveBlockTopDPCode_p3_len : w14SolveBlockTopDPCode_p3.length = 14 := rfl
private theorem w14SolveBlockTopDPCode_p3_enc : w14SolveBlockTopDPCode_p3.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p4 : List Instruction :=
  [ .base (.BGE .x10 .x11 (Compressor.Common.relBranchOff 45 91)) -- 45
  , .base (.SD .x4 .x0 (56 : BitVec 12)) -- 46
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 47
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 48
  , .base (.SLLI .x3 .x2 (7#6)) -- 49
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 50
  , .base (.ADD .x4 .x28 .x4) -- 51
  , .base (.ADD .x4 .x4 .x3) -- 52
  , .base (.LD .x5 .x4 (0 : BitVec 12)) -- 53
  , .base (.LD .x6 .x4 (8 : BitVec 12)) -- 54
  , .base (.LD .x8 .x4 (24 : BitVec 12)) -- 55
  , .base (.LD .x10 .x4 (56 : BitVec 12)) -- 56
  , .base (.ADDI .x11 .x6 (BitVec.ofInt 12 (-1))) -- 57
  , .base (.BGE .x10 .x11 (Compressor.Common.relBranchOff 58 87)) -- 58
  , .base (.ADD .x12 .x5 .x10) -- 59
  , .base (.SD .x28 .x12 (64 : BitVec 12)) -- 60
  , .base (.SUB .x13 .x6 .x10) -- 61
  , .base (.BLT .x13 .x8 (Compressor.Common.relBranchOff 62 64)) -- 62
  , .base (.ADDI .x13 .x8 (0 : BitVec 12)) -- 63
  , .base (.SD .x28 .x13 (72 : BitVec 12)) -- 64
  , .base (.SD .x28 .x0 (88 : BitVec 12)) -- 65
  ]
private theorem w14SolveBlockTopDPCode_p4_len : w14SolveBlockTopDPCode_p4.length = 21 := rfl
private theorem w14SolveBlockTopDPCode_p4_enc : w14SolveBlockTopDPCode_p4.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p5 : List Instruction :=
  [ .base (.LD .x2 .x28 (40 : BitVec 12)) -- 67
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 68
  , .base (.SLLI .x3 .x2 (7#6)) -- 69
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 70
  , .base (.ADD .x4 .x28 .x4) -- 71
  , .base (.ADD .x4 .x4 .x3) -- 72
  , .base (.LD .x10 .x4 (0 : BitVec 12)) -- 73
  , .base (.LD .x6 .x4 (8 : BitVec 12)) -- 74
  , .base (.ADD .x11 .x10 .x6) -- 75
  ]
private theorem w14SolveBlockTopDPCode_p5_len : w14SolveBlockTopDPCode_p5.length = 9 := rfl
private theorem w14SolveBlockTopDPCode_p5_enc : w14SolveBlockTopDPCode_p5.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p6 : List Instruction :=
  [ .base (.LD .x2 .x28 (40 : BitVec 12)) -- 77
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 78
  , .base (.SLLI .x3 .x2 (7#6)) -- 79
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 80
  , .base (.ADD .x4 .x28 .x4) -- 81
  , .base (.ADD .x4 .x4 .x3) -- 82
  , .base (.LD .x10 .x4 (56 : BitVec 12)) -- 83
  , .base (.ADDI .x10 .x10 (1 : BitVec 12)) -- 84
  , .base (.SD .x4 .x10 (56 : BitVec 12)) -- 85
  , .base (.JAL .x0 (Compressor.Common.relJalOff 86 47)) -- 86
  , .base (.LD .x10 .x4 (48 : BitVec 12)) -- 87
  , .base (.ADDI .x10 .x10 (1 : BitVec 12)) -- 88
  , .base (.SD .x4 .x10 (48 : BitVec 12)) -- 89
  , .base (.JAL .x0 (Compressor.Common.relJalOff 90 37)) -- 90
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 91
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 92
  , .base (.SLLI .x3 .x2 (7#6)) -- 93
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 94
  , .base (.ADD .x4 .x28 .x4) -- 95
  , .base (.ADD .x4 .x4 .x3) -- 96
  , .base (.LD .x10 .x4 (0 : BitVec 12)) -- 97
  , .base (.LD .x9 .x4 (8 : BitVec 12)) -- 98: s (full block LLL on [pos, pos+s)!)
  , .base (.ADD .x11 .x10 .x9) -- 99
  ]
private theorem w14SolveBlockTopDPCode_p6_len : w14SolveBlockTopDPCode_p6.length = 23 := rfl
private theorem w14SolveBlockTopDPCode_p6_enc : w14SolveBlockTopDPCode_p6.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p7 : List Instruction :=
  [ .base (.LD .x2 .x28 (40 : BitVec 12)) -- 101
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 102
  , .base (.SLLI .x3 .x2 (7#6)) -- 103
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 104
  , .base (.ADD .x4 .x28 .x4) -- 105
  , .base (.ADD .x4 .x4 .x3) -- 106
  , .base (.LD .x10 .x4 (0 : BitVec 12)) -- 107
  , .base (.LD .x11 .x4 (32 : BitVec 12)) -- 108
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3525 3381)) -- 109
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 110
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 111
  , .base (.SLLI .x3 .x2 (7#6)) -- 112
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 113
  , .base (.ADD .x4 .x28 .x4) -- 114
  , .base (.ADD .x4 .x4 .x3) -- 115
  , .base (.LD .x9 .x4 (32 : BitVec 12)) -- 116
  , .base (.SD .x4 .x9 (56 : BitVec 12)) -- 117
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 118
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 119
  , .base (.SLLI .x3 .x2 (7#6)) -- 120
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 121
  , .base (.ADD .x4 .x28 .x4) -- 122
  , .base (.ADD .x4 .x4 .x3) -- 123
  , .base (.LD .x5 .x4 (0 : BitVec 12)) -- 124
  , .base (.LD .x6 .x4 (8 : BitVec 12)) -- 125
  , .base (.LD .x10 .x4 (56 : BitVec 12)) -- 126
  , .base (.ADDI .x11 .x6 (BitVec.ofInt 12 (-1))) -- 127
  , .base (.BGE .x10 .x11 (Compressor.Common.relBranchOff 128 145)) -- 128
  , .base (.ADD .x12 .x5 .x10) -- 129
  , .base (.SD .x28 .x12 (64 : BitVec 12)) -- 130
  , .base (.SUB .x13 .x6 .x10) -- 131
  , .base (.SD .x28 .x13 (72 : BitVec 12)) -- 132
  , .base (.SD .x28 .x0 (88 : BitVec 12)) -- 133
  ]
private theorem w14SolveBlockTopDPCode_p7_len : w14SolveBlockTopDPCode_p7.length = 33 := rfl
private theorem w14SolveBlockTopDPCode_p7_enc : w14SolveBlockTopDPCode_p7.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p8 : List Instruction :=
  [ .base (.LD .x2 .x28 (40 : BitVec 12)) -- 135
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 136
  , .base (.SLLI .x3 .x2 (7#6)) -- 137
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 138
  , .base (.ADD .x4 .x28 .x4) -- 139
  , .base (.ADD .x4 .x4 .x3) -- 140
  , .base (.LD .x10 .x4 (56 : BitVec 12)) -- 141
  , .base (.ADDI .x10 .x10 (1 : BitVec 12)) -- 142
  , .base (.SD .x4 .x10 (56 : BitVec 12)) -- 143
  , .base (.JAL .x0 (Compressor.Common.relJalOff 144 118)) -- 144
  , .base (.LD .x5 .x4 (0 : BitVec 12)) -- 145
  , .base (.LD .x9 .x4 (32 : BitVec 12)) -- 146
  , .base (.ADD .x10 .x5 .x9) -- 147
  ]
private theorem w14SolveBlockTopDPCode_p8_len : w14SolveBlockTopDPCode_p8.length = 13 := rfl
private theorem w14SolveBlockTopDPCode_p8_enc : w14SolveBlockTopDPCode_p8.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p9 : List Instruction :=
  [ .base (.LD .x2 .x28 (16 : BitVec 12)) -- 149
  , .base (.BEQ .x2 .x0 (Compressor.Common.relBranchOff 150 183)) -- 150
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 151
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 152
  , .base (.SLLI .x3 .x2 (7#6)) -- 153
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 154
  , .base (.ADD .x4 .x28 .x4) -- 155
  , .base (.ADD .x4 .x4 .x3) -- 156
  , .base (.LD .x5 .x4 (0 : BitVec 12)) -- 157
  , .base (.LD .x9 .x4 (32 : BitVec 12)) -- 158
  , .base (.ADD .x10 .x5 .x9) -- 159
  ]
private theorem w14SolveBlockTopDPCode_p9_len : w14SolveBlockTopDPCode_p9.length = 11 := rfl
private theorem w14SolveBlockTopDPCode_p9_enc : w14SolveBlockTopDPCode_p9.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p10 : List Instruction :=
  [ .base (.BEQ .x10 .x0 (Compressor.Common.relBranchOff 161 183)) -- 161
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 162
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 163
  , .base (.SLLI .x3 .x2 (7#6)) -- 164
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 165
  , .base (.ADD .x4 .x28 .x4) -- 166
  , .base (.ADD .x4 .x4 .x3) -- 167
  , .base (.LD .x5 .x4 (0 : BitVec 12)) -- 168
  , .base (.LD .x9 .x4 (32 : BitVec 12)) -- 169
  , .base (.ADD .x10 .x5 .x9) -- 170
  ]
private theorem w14SolveBlockTopDPCode_p10_len : w14SolveBlockTopDPCode_p10.length = 10 := rfl
private theorem w14SolveBlockTopDPCode_p10_enc : w14SolveBlockTopDPCode_p10.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p11 : List Instruction :=
  [ .base (.LD .x2 .x28 (40 : BitVec 12)) -- 172
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 173
  , .base (.SLLI .x3 .x2 (7#6)) -- 174
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 175
  , .base (.ADD .x4 .x28 .x4) -- 176
  , .base (.ADD .x4 .x4 .x3) -- 177
  , .base (.LD .x5 .x4 (0 : BitVec 12)) -- 178
  , .base (.LD .x9 .x4 (32 : BitVec 12)) -- 179
  , .base (.ADD .x10 .x5 .x9) -- 180
  ]
private theorem w14SolveBlockTopDPCode_p11_len : w14SolveBlockTopDPCode_p11.length = 9 := rfl
private theorem w14SolveBlockTopDPCode_p11_enc : w14SolveBlockTopDPCode_p11.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p12 : List Instruction :=
  [ .base (.JAL .x0 (Compressor.Common.relJalOff 182 91)) -- 182
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 183
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 184
  , .base (.SLLI .x3 .x2 (7#6)) -- 185
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 186
  , .base (.ADD .x4 .x28 .x4) -- 187
  , .base (.ADD .x4 .x4 .x3) -- 188
  , .base (.LD .x5 .x4 (0 : BitVec 12)) -- 189
  , .base (.LD .x6 .x4 (8 : BitVec 12)) -- 190
  , .base (.SD .x28 .x5 (64 : BitVec 12)) -- 191
  , .base (.SD .x28 .x6 (72 : BitVec 12)) -- 192
  , .base (.ADDI .x7 .x0 (1 : BitVec 12)) -- 193
  , .base (.SD .x28 .x7 (88 : BitVec 12)) -- 194
  ]
private theorem w14SolveBlockTopDPCode_p12_len : w14SolveBlockTopDPCode_p12.length = 13 := rfl
private theorem w14SolveBlockTopDPCode_p12_enc : w14SolveBlockTopDPCode_p12.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p13 : List Instruction :=
  [ .base (.LD .x10 .x28 (184 : BitVec 12)) -- 196
  , .base (.LD .x2 .x28 (40 : BitVec 12)) -- 197
  , .base (.ADDI .x2 .x2 (BitVec.ofInt 12 (-1))) -- 198
  , .base (.SLLI .x3 .x2 (7#6)) -- 199
  , .base (.ADDI .x4 .x0 (512 : BitVec 12)) -- 200
  , .base (.ADD .x4 .x28 .x4) -- 201
  , .base (.ADD .x4 .x4 .x3) -- 202
  , .base (.LD .x6 .x4 (8 : BitVec 12)) -- 203
  , .base (.ADDI .x5 .x0 (2 : BitVec 12)) -- 204
  , .base (.BLT .x10 .x5 (Compressor.Common.relBranchOff 205 221)) -- 205
  , .base (.BGE .x10 .x6 (Compressor.Common.relBranchOff 206 222)) -- 206
  ]
private theorem w14SolveBlockTopDPCode_p13_len : w14SolveBlockTopDPCode_p13.length = 11 := rfl
private theorem w14SolveBlockTopDPCode_p13_enc : w14SolveBlockTopDPCode_p13.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p14 : List Instruction :=
  [ .base (.BLT .x5 .x10 (Compressor.Common.relBranchOff 208 217)) -- 208
  , .base (.LD .x1 .x4 (64 : BitVec 12)) -- 209
  , .base (.LD .x5 .x4 (0 : BitVec 12)) -- 210
  , .base (.SD .x28 .x2 (40 : BitVec 12)) -- 211
  , .base (.SD .x28 .x5 (64 : BitVec 12)) -- 212
  , .base (.SD .x28 .x10 (72 : BitVec 12)) -- 213
  , .base (.ADDI .x7 .x0 (0 : BitVec 12)) -- 214: isTop = 0 (child solver, tighter eps!)
  , .base (.SD .x28 .x7 (88 : BitVec 12)) -- 215
  ]
private theorem w14SolveBlockTopDPCode_p14_len : w14SolveBlockTopDPCode_p14.length = 8 := rfl
private theorem w14SolveBlockTopDPCode_p14_enc : w14SolveBlockTopDPCode_p14.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p15 : List Instruction :=
  [ .base (.SD .x4 .x10 (8 : BitVec 12)) -- 217
  , .base (.SUB .x9 .x10 .x5) -- 218
  , .base (.SD .x4 .x9 (32 : BitVec 12)) -- 219
  , .base (.JAL .x0 (Compressor.Common.relJalOff 220 20)) -- 220
  ]
private theorem w14SolveBlockTopDPCode_p15_len : w14SolveBlockTopDPCode_p15.length = 4 := rfl
private theorem w14SolveBlockTopDPCode_p15_enc : w14SolveBlockTopDPCode_p15.all Compressor.Common.isEncodable = true := by decide
private def w14SolveBlockTopDPCode_p16 : List Instruction :=
  [ .base (.SD .x4 .x0 (24 : BitVec 12)) -- 222: b_prev = 0 -> never shrinks!
  ]
private theorem w14SolveBlockTopDPCode_p16_len : w14SolveBlockTopDPCode_p16.length = 1 := rfl
private theorem w14SolveBlockTopDPCode_p16_enc : w14SolveBlockTopDPCode_p16.all Compressor.Common.isEncodable = true := by decide
def w14SolveBlockTopDPCode (entryBase b2 tInner : Nat) : List Instruction :=
  w14SolveBlockTopDPCode_p0 ++ [.base (.ADDI .x5 .x0 (BitVec.ofNat 12 b2))] ++ w14SolveBlockTopDPCode_p1 ++ [.base (.ADDI .x8 .x0 (BitVec.ofNat 12 b2))] ++ w14SolveBlockTopDPCode_p2 ++ [w14JalAbs .x1 (entryBase + 3445) LBL_fn_local_lll] ++ w14SolveBlockTopDPCode_p3 ++ [.base (.ADDI .x11 .x0 (BitVec.ofNat 12 tInner))] ++ w14SolveBlockTopDPCode_p4 ++ [w14JalAbs .x1 (entryBase + 3482) LBL_fn_solve_block] ++ w14SolveBlockTopDPCode_p5 ++ [w14JalAbs .x1 (entryBase + 3492) LBL_fn_local_lll] ++ w14SolveBlockTopDPCode_p6 ++ [w14JalAbs .x1 (entryBase + 3516) LBL_fn_local_lll] ++ w14SolveBlockTopDPCode_p7 ++ [w14JalAbs .x1 (entryBase + 3550) LBL_fn_solve_block] ++ w14SolveBlockTopDPCode_p8 ++ [w14JalAbs .x1 (entryBase + 3564) LBL_fn_call_reduce_test] ++ w14SolveBlockTopDPCode_p9 ++ [w14JalAbs .x1 (entryBase + 3576) LBL_fn_test_lovasz34] ++ w14SolveBlockTopDPCode_p10 ++ [w14JalAbs .x1 (entryBase + 3587) LBL_fn_call_swap] ++ w14SolveBlockTopDPCode_p11 ++ [w14JalAbs .x1 (entryBase + 3597) LBL_fn_call_reduce_test] ++ w14SolveBlockTopDPCode_p12 ++ [w14JalAbs .x1 (entryBase + 3611) LBL_fn_fp128_prep] ++ w14SolveBlockTopDPCode_p13 ++ [.base (.ADDI .x5 .x0 (BitVec.ofNat 12 b2))] ++ w14SolveBlockTopDPCode_p14 ++ [w14JalAbs .x0 (entryBase + 3632) LBL_fn_solve_block] ++ w14SolveBlockTopDPCode_p15 ++ [w14JalAbs .x0 (entryBase + 3637) LBL_w6_sb_ret] ++ w14SolveBlockTopDPCode_p16 ++ [w14JalAbs .x0 (entryBase + 3639) LBL_w6_sb_after_prep_top] ++ [w14JalAbs .x0 (entryBase + 3640) LBL_fn_solve_block]
theorem w14SolveBlockTopDPCode_length (entryBase b2 tInner : Nat) : (w14SolveBlockTopDPCode entryBase b2 tInner).length = 225 := by
  unfold w14SolveBlockTopDPCode
  simp only [List.length_append, List.length_singleton, w14SolveBlockTopDPCode_p0_len, w14SolveBlockTopDPCode_p1_len, w14SolveBlockTopDPCode_p2_len, w14SolveBlockTopDPCode_p3_len, w14SolveBlockTopDPCode_p4_len, w14SolveBlockTopDPCode_p5_len, w14SolveBlockTopDPCode_p6_len, w14SolveBlockTopDPCode_p7_len, w14SolveBlockTopDPCode_p8_len, w14SolveBlockTopDPCode_p9_len, w14SolveBlockTopDPCode_p10_len, w14SolveBlockTopDPCode_p11_len, w14SolveBlockTopDPCode_p12_len, w14SolveBlockTopDPCode_p13_len, w14SolveBlockTopDPCode_p14_len, w14SolveBlockTopDPCode_p15_len, w14SolveBlockTopDPCode_p16_len]
theorem w14SolveBlockTopDPCode_encodable (entryBase b2 tInner : Nat) : (w14SolveBlockTopDPCode entryBase b2 tInner).all Compressor.Common.isEncodable = true := by
  unfold w14SolveBlockTopDPCode
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, w14SolveBlockTopDPCode_p0_enc, w14Addi_encodable, w14SolveBlockTopDPCode_p1_enc, w14SolveBlockTopDPCode_p2_enc, w14JalAbs_encodable, w14SolveBlockTopDPCode_p3_enc, w14SolveBlockTopDPCode_p4_enc, w14SolveBlockTopDPCode_p5_enc, w14SolveBlockTopDPCode_p6_enc, w14SolveBlockTopDPCode_p7_enc, w14SolveBlockTopDPCode_p8_enc, w14SolveBlockTopDPCode_p9_enc, w14SolveBlockTopDPCode_p10_enc, w14SolveBlockTopDPCode_p11_enc, w14SolveBlockTopDPCode_p12_enc, w14SolveBlockTopDPCode_p13_enc, w14SolveBlockTopDPCode_p14_enc, w14SolveBlockTopDPCode_p15_enc, w14SolveBlockTopDPCode_p16_enc, Bool.and_self]

/-- Zero-`heap2` in-place nested primal solver & entry dispatcher (`146` instrs):
- `0..1`: Host fast path — if `CTRL_NESTED == 0`, jumps directly to `w14StagesCode` at `idx 146`.
- `2..145`: In-place nested primal solver called directly from `w14DualSvpModeBCode[193]`
  with `(x1 = retPC, x10 = k', x28 = w6Base1, x29 = heap1)`:
  saves `retPC, k', slot[0..2], w6Base1[0..1272]` to `ca_host_save`, unpacks host `basis[0..k-1,0..k-1]`
  to `ca_B_block`, transposes `ca_yukon_in+8` (`Z'`) into `ca_comp_scr` (`Z'^T`), packs `Z'^T` into
  `heap1.basis[0..k'-1,0..k'-1]`, runs `Init(k') → HexLLL(k') → solve_block(0, k', isTop=0)`,
  unpacks `v = basis[0, 0..k'-1]` into `ca_yukon_out`, restores `slot[0..2], w6Base1[0..1272]`,
  packs host `basis[0..k-1,0..k-1]` back from `ca_B_block`, runs `Init(k)` to rebuild host GSO,
  restores `CTRL_MODE/CTRL_RET_PC` + `x30 := k`, and `JALR`s back to `retPC`! -/
private def w14NestedHandlerCode_p0 : List Instruction :=
  [ .base (.LD .x2 .x28 (208 : BitVec 12)) -- 0: CTRL_NESTED
  , .base (.BEQ .x2 .x0 (Compressor.Common.relBranchOff 1 146)) -- 1: if CTRL_NESTED == 0 -> host stages (146)
  -- Phase A (2..25): setup callee-saved bases & save host slots + w6Base1[0..1272]
  , .base (.ADDI .x26 .x28 (0 : BitVec 12)) -- 2: x26 = w6Base1
  , .base (.ADDI .x27 .x29 (0 : BitVec 12)) -- 3: x27 = heap1
  , .base (.LUI .x5 (BitVec.ofNat 20 10412)) -- 4: W6_EXTRA_BYTES + CA_GUARD_BYTES = 10412*4096 - 1352
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1352))) -- 5
  , .base (.ADD .x24 .x26 .x5) -- 6: x24 = compArena
  , .base (.LUI .x5 (BitVec.ofNat 20 22472)) -- 7: CA_HOST_SAVE_OFF = 22472 * 4096
  , .base (.ADD .x25 .x24 .x5) -- 8: x25 = saveBase
  , .base (.SD .x25 .x1 (1304 : BitVec 12)) -- 9: save retPC
  , .base (.SD .x25 .x10 (1312 : BitVec 12)) -- 10: save k'
  , .base (.LD .x5 .x27 (0 : BitVec 12)) -- 11: slot[0]
  , .base (.SD .x25 .x5 (1280 : BitVec 12)) -- 12
  , .base (.LD .x5 .x27 (8 : BitVec 12)) -- 13: slot[1]
  , .base (.SD .x25 .x5 (1288 : BitVec 12)) -- 14
  , .base (.LD .x5 .x27 (16 : BitVec 12)) -- 15: slot[2] = host k
  , .base (.SD .x25 .x5 (1296 : BitVec 12)) -- 16
  , .base (.ADDI .x5 .x0 (0 : BitVec 12)) -- 17: off = 0
  , .base (.ADDI .x6 .x0 (1280 : BitVec 12)) -- 18: limit = 1280
  , .base (.BGEU .x5 .x6 (Compressor.Common.relBranchOff 19 26)) -- 19: loop_save: if off >= 1280 -> 26
  , .base (.ADD .x7 .x26 .x5) -- 20
  , .base (.LD .x11 .x7 (0 : BitVec 12)) -- 21
  , .base (.ADD .x7 .x25 .x5) -- 22
  , .base (.SD .x7 .x11 (0 : BitVec 12)) -- 23
  , .base (.ADDI .x5 .x5 (8 : BitVec 12)) -- 24
  , .base (.JAL .x0 (Compressor.Common.relJalOff 25 19)) -- 25: goto loop_save (19)
  -- Phase B (26..36): unpack host heap1.basis[0..k-1, 0..k-1] (L_B = 10) -> ca_B_block
  , .base (.LUI .x5 (BitVec.ofNat 20 1230)) -- 26: CA_B_BLOCK_OFF = 1230 * 4096
  , .base (.ADD .x10 .x24 .x5) -- 27: x10 = ca_B_block
  , .base (.LUI .x5 (BitVec.ofNat 20 105600)) -- 28: Kind.basis.base + 16
  , .base (.ADDI .x5 .x5 (672 : BitVec 12)) -- 29
  , .base (.ADD .x11 .x27 .x5) -- 30: x11 = basisCellPtr heap1 0 0
  , .base (.ADDI .x12 .x0 (0 : BitVec 12)) -- 31: a = 0
  , .base (.LD .x13 .x25 (1296 : BitVec 12)) -- 32: q = k
  , .base (.ADDI .x14 .x13 (0 : BitVec 12)) -- 33: n = k
  , .base (.ADDI .x15 .x0 (10 : BitVec 12)) -- 34: L_B = 10
  , .base (.ADDI .x16 .x24 (768 : BitVec 12)) -- 35: regSave = ca_regSave
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3677 2944)) -- 36: call w14UnpackBlockRowsCode
  -- Phase C (37..57): transpose ca_yukon_in+8 (Z'[c, r]) -> ca_comp_scr (Z'^T[r, c])
  , .base (.LUI .x5 (BitVec.ofNat 20 890)) -- 37: CA_YUKON_IN_OFF = 890 * 4096
  , .base (.ADD .x10 .x24 .x5) -- 38
  , .base (.ADDI .x10 .x10 (8 : BitVec 12)) -- 39: x10 = ca_yukon_in + 8
  , .base (.LUI .x5 (BitVec.ofNat 20 973)) -- 40: CA_COMP_SCR_OFF = 973 * 4096
  , .base (.ADD .x11 .x24 .x5) -- 41: x11 = dst = ca_comp_scr
  , .base (.LD .x12 .x25 (1312 : BitVec 12)) -- 42: x12 = k'
  , .base (.ADDI .x13 .x0 (0 : BitVec 12)) -- 43: r = 0
  , .base (.BGEU .x13 .x12 (Compressor.Common.relBranchOff 44 58)) -- 44: loop_r: if r >= k' -> 58
  , .base (.ADDI .x14 .x0 (0 : BitVec 12)) -- 45: c = 0
  , .base (.BGEU .x14 .x12 (Compressor.Common.relBranchOff 46 56)) -- 46: loop_c: if c >= k' -> 56
  , .base (.MUL .x5 .x14 .x12) -- 47: c * k'
  , .base (.ADD .x5 .x5 .x13) -- 48: c * k' + r
  , .base (.SLLI .x5 .x5 (3#6)) -- 49: 8 * (c * k' + r)
  , .base (.ADD .x5 .x10 .x5) -- 50
  , .base (.LD .x6 .x5 (0 : BitVec 12)) -- 51: Z'[c, r]
  , .base (.SD .x11 .x6 (0 : BitVec 12)) -- 52: ca_comp_scr[r * k' + c] = Z'[c, r]
  , .base (.ADDI .x11 .x11 (8 : BitVec 12)) -- 53: dst += 8
  , .base (.ADDI .x14 .x14 (1 : BitVec 12)) -- 54: c += 1
  , .base (.JAL .x0 (Compressor.Common.relJalOff 55 46)) -- 55: goto loop_c (46)
  , .base (.ADDI .x13 .x13 (1 : BitVec 12)) -- 56: r += 1
  , .base (.JAL .x0 (Compressor.Common.relJalOff 57 44)) -- 57: goto loop_r (44)
  -- Phase D (58..68): pack Z'^T (ca_comp_scr, L_B = 1) -> heap1.basis[0..k'-1, 0..k'-1]
  , .base (.LUI .x5 (BitVec.ofNat 20 973)) -- 58: CA_COMP_SCR_OFF
  , .base (.ADD .x10 .x24 .x5) -- 59: x10 = ca_comp_scr
  , .base (.LUI .x5 (BitVec.ofNat 20 105600)) -- 60: Kind.basis.base + 16
  , .base (.ADDI .x5 .x5 (672 : BitVec 12)) -- 61
  , .base (.ADD .x11 .x27 .x5) -- 62: x11 = basisCellPtr heap1 0 0
  , .base (.ADDI .x12 .x0 (0 : BitVec 12)) -- 63: a = 0
  , .base (.LD .x13 .x25 (1312 : BitVec 12)) -- 64: q = k'
  , .base (.ADDI .x14 .x13 (0 : BitVec 12)) -- 65: n = k'
  , .base (.ADDI .x15 .x0 (1 : BitVec 12)) -- 66: L_B = 1
  , .base (.ADDI .x16 .x24 (768 : BitVec 12)) -- 67: regSave = ca_regSave
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3709 2988)) -- 68: call w14PackBlockRowsCode
  -- Phase E setup (69..74): set slot[2] = k', CTRL_N = k', CTRL_SP = 0, x28 = w6Base1, x29 = heap1
  , .base (.LD .x5 .x25 (1312 : BitVec 12)) -- 69: k'
  , .base (.SD .x27 .x5 (16 : BitVec 12)) -- 70: slot[2] = k'
  , .base (.SD .x26 .x5 (48 : BitVec 12)) -- 71: CTRL_N = k'
  , .base (.SD .x26 .x0 (40 : BitVec 12)) -- 72: CTRL_SP = 0
  , .base (.ADDI .x28 .x26 (0 : BitVec 12)) -- 73: x28 = w6Base1
  , .base (.ADDI .x29 .x27 (0 : BitVec 12)) -- 74: x29 = heap1
  ]
private theorem w14NestedHandlerCode_p0_len : w14NestedHandlerCode_p0.length = 75 := rfl
private theorem w14NestedHandlerCode_p0_enc : w14NestedHandlerCode_p0.all Compressor.Common.isEncodable = true := by decide
-- idx 75: w14JalAbs .x1 (entryBase + 3716) LBL_fn_call_init
-- idx 76: w14JalAbs .x1 (entryBase + 3717) LBL_fn_call_hexlll
private def w14NestedHandlerCode_p1 : List Instruction :=
  [ .base (.SD .x28 .x0 (64 : BitVec 12)) -- 77: CTRL_CUR_POS = 0
  , .base (.LD .x5 .x28 (48 : BitVec 12)) -- 78: x5 = CTRL_N = k'
  , .base (.SD .x28 .x5 (72 : BitVec 12)) -- 79: CTRL_CUR_S = k'
  , .base (.SD .x28 .x0 (88 : BitVec 12)) -- 80: CTRL_CUR_IS_TOP = 0
  ]
private theorem w14NestedHandlerCode_p1_len : w14NestedHandlerCode_p1.length = 4 := rfl
private theorem w14NestedHandlerCode_p1_enc : w14NestedHandlerCode_p1.all Compressor.Common.isEncodable = true := by decide
-- idx 81: w14JalAbs .x1 (entryBase + 3722) LBL_fn_solve_block
private def w14NestedHandlerCode_p2 : List Instruction :=
  [ -- Phase F (82..104): reload bases & unpack row 0 (v = Z' z) into ca_yukon_out
    .base (.ADDI .x26 .x28 (0 : BitVec 12)) -- 82: x26 = w6Base1
  , .base (.ADDI .x27 .x29 (0 : BitVec 12)) -- 83: x27 = heap1
  , .base (.LUI .x5 (BitVec.ofNat 20 10412)) -- 84
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1352))) -- 85
  , .base (.ADD .x24 .x26 .x5) -- 86: x24 = compArena
  , .base (.LUI .x5 (BitVec.ofNat 20 22472)) -- 87: CA_HOST_SAVE_OFF
  , .base (.ADD .x25 .x24 .x5) -- 88: x25 = saveBase
  , .base (.LUI .x5 (BitVec.ofNat 20 963)) -- 89: CA_YUKON_OUT_OFF = 963 * 4096
  , .base (.ADD .x19 .x24 .x5) -- 90: x19 = ca_yukon_out
  , .base (.LD .x20 .x25 (1312 : BitVec 12)) -- 91: x20 = k'
  , .base (.ADDI .x21 .x0 (0 : BitVec 12)) -- 92: j = 0
  , .base (.LUI .x5 (BitVec.ofNat 20 105600)) -- 93: Kind.basis.base + 16
  , .base (.ADDI .x5 .x5 (672 : BitVec 12)) -- 94
  , .base (.ADD .x22 .x27 .x5) -- 95: x22 = basisCellPtr heap1 0 0
  , .base (.BGEU .x21 .x20 (Compressor.Common.relBranchOff 96 105)) -- 96: loop_unpack: if j >= k' -> 105
  , .base (.ADDI .x10 .x19 (0 : BitVec 12)) -- 97
  , .base (.ADDI .x11 .x22 (0 : BitVec 12)) -- 98
  , .base (.ADDI .x12 .x0 (4 : BitVec 12)) -- 99: L_out = 4
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3741 92)) -- 100: call digit32UnpackCode
  , .base (.ADDI .x19 .x19 (32 : BitVec 12)) -- 101
  , .base (.ADDI .x22 .x22 (168 : BitVec 12)) -- 102
  , .base (.ADDI .x21 .x21 (1 : BitVec 12)) -- 103
  , .base (.JAL .x0 (Compressor.Common.relJalOff 104 96)) -- 104: goto loop_unpack (96)
  -- Phase G1 (105..132): restore slot[0..2], w6Base1[0..1272], pack host basis (L_B=10), prep Init(k)
  , .base (.LD .x5 .x25 (1280 : BitVec 12)) -- 105
  , .base (.SD .x27 .x5 (0 : BitVec 12)) -- 106: slot[0]
  , .base (.LD .x5 .x25 (1288 : BitVec 12)) -- 107
  , .base (.SD .x27 .x5 (8 : BitVec 12)) -- 108: slot[1]
  , .base (.LD .x5 .x25 (1296 : BitVec 12)) -- 109
  , .base (.SD .x27 .x5 (16 : BitVec 12)) -- 110: slot[2] = k
  , .base (.ADDI .x5 .x0 (0 : BitVec 12)) -- 111: off = 0
  , .base (.ADDI .x6 .x0 (1280 : BitVec 12)) -- 112: limit = 1280
  , .base (.BGEU .x5 .x6 (Compressor.Common.relBranchOff 113 120)) -- 113: loop_restore: if off >= 1280 -> 120
  , .base (.ADD .x7 .x25 .x5) -- 114
  , .base (.LD .x11 .x7 (0 : BitVec 12)) -- 115
  , .base (.ADD .x7 .x26 .x5) -- 116
  , .base (.SD .x7 .x11 (0 : BitVec 12)) -- 117
  , .base (.ADDI .x5 .x5 (8 : BitVec 12)) -- 118
  , .base (.JAL .x0 (Compressor.Common.relJalOff 119 113)) -- 119: goto loop_restore (113)
  , .base (.LUI .x5 (BitVec.ofNat 20 1230)) -- 120: CA_B_BLOCK_OFF
  , .base (.ADD .x10 .x24 .x5) -- 121: x10 = ca_B_block
  , .base (.LUI .x5 (BitVec.ofNat 20 105600)) -- 122: Kind.basis.base + 16
  , .base (.ADDI .x5 .x5 (672 : BitVec 12)) -- 123
  , .base (.ADD .x11 .x27 .x5) -- 124: x11 = basisCellPtr heap1 0 0
  , .base (.ADDI .x12 .x0 (0 : BitVec 12)) -- 125: a = 0
  , .base (.LD .x13 .x25 (1296 : BitVec 12)) -- 126: q = k
  , .base (.ADDI .x14 .x13 (0 : BitVec 12)) -- 127: n = k
  , .base (.ADDI .x15 .x0 (10 : BitVec 12)) -- 128: L_B = 10
  , .base (.ADDI .x16 .x24 (768 : BitVec 12)) -- 129: regSave = ca_regSave
  , .base (.JAL .x1 (Compressor.Common.relJalOff 3771 2988)) -- 130: call w14PackBlockRowsCode
  , .base (.ADDI .x28 .x26 (0 : BitVec 12)) -- 131: x28 = w6Base1
  , .base (.ADDI .x29 .x27 (0 : BitVec 12)) -- 132: x29 = heap1
  ]
private theorem w14NestedHandlerCode_p2_len : w14NestedHandlerCode_p2.length = 51 := rfl
private theorem w14NestedHandlerCode_p2_enc : w14NestedHandlerCode_p2.all Compressor.Common.isEncodable = true := by decide
-- idx 133: w14JalAbs .x1 (entryBase + 3774) LBL_fn_call_init
private def w14NestedHandlerCode_p3 : List Instruction :=
  [ -- Phase G2 (134..145): restore CTRL_MODE/CTRL_RET_PC, x30 = k, JALR retPC!
    .base (.LUI .x5 (BitVec.ofNat 20 10412)) -- 134
  , .base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1352))) -- 135
  , .base (.ADD .x6 .x28 .x5) -- 136: x6 = compArena
  , .base (.LUI .x5 (BitVec.ofNat 20 22472)) -- 137: CA_HOST_SAVE_OFF
  , .base (.ADD .x6 .x6 .x5) -- 138: x6 = saveBase
  , .base (.LD .x5 .x6 (0 : BitVec 12)) -- 139: saved CTRL_MODE
  , .base (.SD .x28 .x5 (0 : BitVec 12)) -- 140: restore CTRL_MODE
  , .base (.LD .x5 .x6 (8 : BitVec 12)) -- 141: saved CTRL_RET_PC
  , .base (.SD .x28 .x5 (8 : BitVec 12)) -- 142: restore CTRL_RET_PC
  , .base (.LD .x30 .x6 (1296 : BitVec 12)) -- 143: x30 = host k
  , .base (.LD .x2 .x6 (1304 : BitVec 12)) -- 144: x2 = retPC
  , .base (.JALR .x0 .x2 (0 : BitVec 12)) -- 145: return to retPC
  ]
private theorem w14NestedHandlerCode_p3_len : w14NestedHandlerCode_p3.length = 12 := rfl
private theorem w14NestedHandlerCode_p3_enc : w14NestedHandlerCode_p3.all Compressor.Common.isEncodable = true := by decide

def w14NestedHandlerCode (entryBase : Nat) : List Instruction :=
  w14NestedHandlerCode_p0 ++
  [w14JalAbs .x1 (entryBase + 3716) LBL_fn_call_init] ++
  [w14JalAbs .x1 (entryBase + 3717) LBL_fn_call_hexlll] ++
  w14NestedHandlerCode_p1 ++
  [w14JalAbs .x1 (entryBase + 3722) LBL_fn_solve_block] ++
  w14NestedHandlerCode_p2 ++
  [w14JalAbs .x1 (entryBase + 3774) LBL_fn_call_init] ++
  w14NestedHandlerCode_p3

theorem w14NestedHandlerCode_length (entryBase : Nat) : (w14NestedHandlerCode entryBase).length = 146 := by
  unfold w14NestedHandlerCode
  simp only [List.length_append, List.length_singleton, w14NestedHandlerCode_p0_len,
    w14NestedHandlerCode_p1_len, w14NestedHandlerCode_p2_len, w14NestedHandlerCode_p3_len]

theorem w14NestedHandlerCode_encodable (entryBase : Nat) : (w14NestedHandlerCode entryBase).all Compressor.Common.isEncodable = true := by
  unfold w14NestedHandlerCode
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
    w14NestedHandlerCode_p0_enc, w14JalAbs_encodable, w14NestedHandlerCode_p1_enc,
    w14NestedHandlerCode_p2_enc, w14NestedHandlerCode_p3_enc, Bool.and_self]

theorem w14NestedHandlerCode_getElem_static (e idx : Nat) (hidx : idx < 146)
    (h75 : idx ≠ 75) (h76 : idx ≠ 76) (h81 : idx ≠ 81) (h133 : idx ≠ 133) :
    (w14NestedHandlerCode e)[idx]'(by rw [w14NestedHandlerCode_length]; omega) =
      (w14NestedHandlerCode 0)[idx]'(by rw [w14NestedHandlerCode_length]; omega) := by
  unfold w14NestedHandlerCode
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  by_cases h1 : idx < 75
  · rw [List.getElem_append_left (by rw [w14NestedHandlerCode_p0_len]; exact h1),
        List.getElem_append_left (by rw [w14NestedHandlerCode_p0_len]; exact h1)]
  · rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p0_len]; omega),
        List.getElem_append_right (by rw [w14NestedHandlerCode_p0_len]; omega)]
    simp only [w14NestedHandlerCode_p0_len]
    have hidx' : idx - 75 = (idx - 77) + 2 := by omega
    simp only [hidx', List.getElem_cons_succ]
    by_cases h2 : idx < 81
    · rw [List.getElem_append_left (by rw [w14NestedHandlerCode_p1_len]; omega),
          List.getElem_append_left (by rw [w14NestedHandlerCode_p1_len]; omega)]
    · rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p1_len]; omega),
          List.getElem_append_right (by rw [w14NestedHandlerCode_p1_len]; omega)]
      simp only [w14NestedHandlerCode_p1_len]
      have hidx2 : idx - 77 - 4 = (idx - 82) + 1 := by omega
      simp only [hidx2, List.getElem_cons_succ]
      by_cases h3 : idx < 133
      · rw [List.getElem_append_left (by rw [w14NestedHandlerCode_p2_len]; omega),
            List.getElem_append_left (by rw [w14NestedHandlerCode_p2_len]; omega)]
      · rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p2_len]; omega),
            List.getElem_append_right (by rw [w14NestedHandlerCode_p2_len]; omega)]
        simp only [w14NestedHandlerCode_p2_len]
        have hidx3 : idx - 82 - 51 = (idx - 134) + 1 := by omega
        simp only [hidx3, List.getElem_cons_succ]

theorem w14NestedHandlerCode_getElem_75 (e : Nat) :
    (w14NestedHandlerCode e)[75]'(by rw [w14NestedHandlerCode_length]; decide) =
      w14JalAbs .x1 (e + 3716) LBL_fn_call_init := by
  unfold w14NestedHandlerCode
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p0_len])]
  simp only [w14NestedHandlerCode_p0_len, Nat.sub_self, List.getElem_cons_zero]

theorem w14NestedHandlerCode_getElem_76 (e : Nat) :
    (w14NestedHandlerCode e)[76]'(by rw [w14NestedHandlerCode_length]; decide) =
      w14JalAbs .x1 (e + 3717) LBL_fn_call_hexlll := by
  unfold w14NestedHandlerCode
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p0_len]; omega)]
  simp only [w14NestedHandlerCode_p0_len, show 76 - 75 = 1 by decide, List.getElem_cons_succ, List.getElem_cons_zero]

theorem w14NestedHandlerCode_getElem_81 (e : Nat) :
    (w14NestedHandlerCode e)[81]'(by rw [w14NestedHandlerCode_length]; decide) =
      w14JalAbs .x1 (e + 3722) LBL_fn_solve_block := by
  unfold w14NestedHandlerCode
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p0_len]; omega)]
  simp only [w14NestedHandlerCode_p0_len, show 81 - 75 = 6 by decide, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p1_len])]
  simp only [w14NestedHandlerCode_p1_len, Nat.sub_self, List.getElem_cons_zero]

theorem w14NestedHandlerCode_getElem_133 (e : Nat) :
    (w14NestedHandlerCode e)[133]'(by rw [w14NestedHandlerCode_length]; decide) =
      w14JalAbs .x1 (e + 3774) LBL_fn_call_init := by
  unfold w14NestedHandlerCode
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p0_len]; omega)]
  simp only [w14NestedHandlerCode_p0_len, show 133 - 75 = 58 by decide, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p1_len]; omega)]
  simp only [w14NestedHandlerCode_p1_len, show 56 - 4 = 52 by decide, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [w14NestedHandlerCode_p2_len])]
  simp only [w14NestedHandlerCode_p2_len, Nat.sub_self, List.getElem_cons_zero]

/-- One uniform outer schedule stage: run `tours` sweeps of `pos = 0 .. min(maxPos, n - 1) - 1`
with block size `s = min(beta, n - pos)` (`useDP = false` calls frozen `LBL_fn_solve_block`;
`useDP = true` calls `w14SolveBlockTopDPCode`). -/
structure W14SchedEntry where
  useDP  : Bool
  beta   : Nat
  tours  : Nat
  maxPos : Nat
  deriving DecidableEq, Repr

/-- Locked Option-2B (formal-cost-model-retuned, `w14_locked_schedule_B.json`) schedule (`DP-Pr`, `b_2 = 125`,
frozen `W6CertsBase`, `W ≈ 98.41%` of `2^{256}`, `γ = 96307260/10000 = 9,630.7260`). -/
def w14Sched1024 : List W14SchedEntry :=
  [ { useDP := false, beta := 52,  tours := 20, maxPos := 1023 }
  , { useDP := false, beta := 96,  tours := 25, maxPos := 1023 }
  , { useDP := false, beta := 125, tours := 40, maxPos := 1023 }
  , { useDP := true,  beta := 169, tours := 40, maxPos := 1023 }
  , { useDP := true,  beta := 170, tours := 1,  maxPos := 510  }
  , { useDP := true,  beta := 170, tours := 1,  maxPos := 341  }
  , { useDP := true,  beta := 170, tours := 1,  maxPos := 172  }
  , { useDP := true,  beta := 172, tours := 1,  maxPos := 1    }
  ]

/-- Uniform `32`-instruction RV64IM loop for a single `W14SchedEntry` at relative offset `stageOff`
(identical fixed length `32` for EVERY stage, enabling 1-lemma `List.induction` in `W14Entry`!). -/
def w14StageCode (entryBase stageOff : Nat) (e : W14SchedEntry) : List Instruction :=
  [ .base (.SD   .x28 .x0 (24 : BitVec 12))                                       -- 0:  CTRL_OUTER_T = 0
  -- t_loop (1):
  , .base (.LD   .x2  .x28 (24 : BitVec 12))                                      -- 1:  t = CTRL_OUTER_T
  , .base (.ADDI .x3  .x0  (BitVec.ofNat 12 e.tours))                             -- 2:  e.tours
  , .base (.BGE  .x2  .x3  (Compressor.Common.relBranchOff 3 32))                 -- 3:  if t >= tours goto done (32)
  , .base (.SD   .x28 .x0  (32 : BitVec 12))                                      -- 4:  CTRL_OUTER_I = 0
  -- i_loop (5):
  , .base (.LD   .x2  .x28 (32 : BitVec 12))                                      -- 5:  pos = CTRL_OUTER_I
  , .base (.LD   .x3  .x28 (48 : BitVec 12))                                      -- 6:  n = CTRL_N
  , .base (.ADDI .x4  .x3  (BitVec.ofInt 12 (-1)))                                -- 7:  n - 1
  , .base (.ADDI .x7  .x0  (BitVec.ofNat 12 e.maxPos))                            -- 8:  e.maxPos
  , .base (.BLT  .x4  .x7  (Compressor.Common.relBranchOff 9 11))                 -- 9:  if n-1 < maxPos skip
  , .base (.ADDI .x4  .x7  (0 : BitVec 12))                                       -- 10: lim = maxPos
  , .base (.BGE  .x2  .x4  (Compressor.Common.relBranchOff 11 28))                -- 11: if pos >= lim goto t_next (28)
  , .base (.SUB  .x5  .x3  .x2)                                                   -- 12: n - pos
  , .base (.ADDI .x6  .x0  (BitVec.ofNat 12 e.beta))                              -- 13: e.beta
  , .base (.BLT  .x5  .x6  (Compressor.Common.relBranchOff 14 16))                -- 14: if n-pos < beta skip
  , .base (.ADDI .x5  .x6  (0 : BitVec 12))                                       -- 15: s = beta
  , .base (.SD   .x28 .x2  (64 : BitVec 12))                                      -- 16: CTRL_CUR_POS = pos
  , .base (.SD   .x28 .x5  (72 : BitVec 12))                                      -- 17: CTRL_CUR_S = s
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))                                       -- 18: 0 (isTop = 0 for LBL_fn_solve_block; DP sets frame[2]=1 internally!)
  , .base (.SD   .x28 .x6  (88 : BitVec 12))                                      -- 19: CTRL_CUR_IS_TOP = 0
  , if e.useDP then w14JalAbs .x1 (entryBase + stageOff + 20) (entryBase + w14OffTopDP)
               else w14JalAbs .x1 (entryBase + stageOff + 20) LBL_fn_solve_block  -- 20: solve_block
  , w14JalAbs .x1 (entryBase + stageOff + 21) LBL_fn_call_hexlll                  -- 21: call_hexlll
  , .base (.LD   .x2  .x28 (32 : BitVec 12))                                      -- 22: pos = CTRL_OUTER_I
  , .base (.ADDI .x2  .x2  (1 : BitVec 12))                                       -- 23: pos + 1
  , .base (.SD   .x28 .x2  (32 : BitVec 12))                                      -- 24: CTRL_OUTER_I = pos + 1
  , .base (.JAL  .x0  (Compressor.Common.relJalOff 25 5))                         -- 25: goto i_loop (5)
  -- pad (26..27) so t_next is 28..31:
  , .base (.ADDI .x0  .x0  (0 : BitVec 12))                                       -- 26: nop
  , .base (.ADDI .x0  .x0  (0 : BitVec 12))                                       -- 27: nop
  -- t_next (28..31):
  , .base (.LD   .x2  .x28 (24 : BitVec 12))                                      -- 28: t = CTRL_OUTER_T
  , .base (.ADDI .x2  .x2  (1 : BitVec 12))                                       -- 29: t + 1
  , .base (.SD   .x28 .x2  (24 : BitVec 12))                                      -- 30: CTRL_OUTER_T = t + 1
  , .base (.JAL  .x0  (Compressor.Common.relJalOff 31 1))                         -- 31: goto t_loop (1)
  ]

theorem w14StageCode_length (entryBase stageOff : Nat) (e : W14SchedEntry) :
    (w14StageCode entryBase stageOff e).length = 32 := rfl

theorem w14StageCode_encodable (entryBase stageOff : Nat) (e : W14SchedEntry) :
    (w14StageCode entryBase stageOff e).all Compressor.Common.isEncodable = true := by
  unfold w14StageCode
  cases e.useDP <;> simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.false_eq_true,
    ↓reduceIte, w14JalAbs_encodable, w14Addi_encodable] <;> decide

/-- Concatenate all stages of `sched` starting at relative offset `stageOff`. -/
def w14StagesCode (entryBase stageOff : Nat) : List W14SchedEntry → List Instruction
  | [] => []
  | e :: es => w14StageCode entryBase stageOff e ++ w14StagesCode entryBase (stageOff + 32) es

theorem w14StagesCode_length (entryBase stageOff : Nat) (sched : List W14SchedEntry) :
    (w14StagesCode entryBase stageOff sched).length = 32 * sched.length := by
  induction sched generalizing stageOff with
  | nil => rfl
  | cons e es ih =>
    simp only [w14StagesCode, List.length_append, w14StageCode_length, ih, List.length_cons]
    omega

theorem w14StagesCode_encodable (entryBase stageOff : Nat) (sched : List W14SchedEntry) :
    (w14StagesCode entryBase stageOff sched).all Compressor.Common.isEncodable = true := by
  induction sched generalizing stageOff with
  | nil => rfl
  | cons e es ih =>
    simp only [w14StagesCode, List.all_append, w14StageCode_encodable, ih, Bool.and_self]

/-- Final host exit (`2` instrs): `x21 := 0`, `JAL x0, 2990` (`w6_exit_output_at`). -/
def w14ExitCode (entryBase exitOff : Nat) : List Instruction :=
  [ .base (.ADDI .x21 .x0 (0 : BitVec 12))
  , w14JalAbs .x0 (entryBase + exitOff + 1) 2990
  ]

theorem w14ExitCode_length (entryBase exitOff : Nat) : (w14ExitCode entryBase exitOff).length = 2 := rfl
theorem w14ExitCode_encodable (entryBase exitOff : Nat) :
    (w14ExitCode entryBase exitOff).all Compressor.Common.isEncodable = true := by
  simp only [w14ExitCode, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, w14JalAbs_encodable, w14Addi_encodable]

/-- Complete `w14EntryLoopCode` (`146 + 32 * sched.length + 2` instrs). -/
def w14EntryLoopCode (entryBase : Nat) (sched : List W14SchedEntry) : List Instruction :=
  w14NestedHandlerCode entryBase ++
  w14StagesCode entryBase (w14OffEntryLoop + 146) sched ++
  w14ExitCode entryBase (w14OffEntryLoop + 146 + 32 * sched.length)

theorem w14EntryLoopCode_length (entryBase : Nat) (sched : List W14SchedEntry) :
    (w14EntryLoopCode entryBase sched).length = 148 + 32 * sched.length := by
  unfold w14EntryLoopCode
  simp only [List.length_append, w14NestedHandlerCode_length, w14StagesCode_length, w14ExitCode_length]
  omega

theorem w14EntryLoopCode_encodable (entryBase : Nat) (sched : List W14SchedEntry) :
    (w14EntryLoopCode entryBase sched).all Compressor.Common.isEncodable = true := by
  unfold w14EntryLoopCode
  simp only [List.all_append, w14NestedHandlerCode_encodable, w14StagesCode_encodable,
    w14ExitCode_encodable, Bool.and_self]

/-- Complete append-only Wave-14 dual tail parameterized by any `579`-instruction Sorting-GCD
`euclidCode` (`Compressor.Adapters.dualEuclidCode` once vendored!), `cfg`, and `sched`. -/
def w14DualTailOfEuclid (entryBase b2 tInner : Nat) (sched : List W14SchedEntry)
    (euclidCode : List Instruction) : List Instruction :=
  w14TrampCode ++
  w14LibCode ++
  euclidCode ++
  w14UnpackBlockRowsCode ++
  w14PackBlockRowsCode ++
  w14DualSvpModeBCode entryBase ++
  w14DualHkzCode entryBase ++
  w14SolveBlockTopDPCode entryBase b2 tInner ++
  w14EntryLoopCode entryBase sched

theorem w14DualTailOfEuclid_length (entryBase b2 tInner : Nat) (sched : List W14SchedEntry)
    {euclidCode : List Instruction} (heuLen : euclidCode.length = 579) :
    (w14DualTailOfEuclid entryBase b2 tInner sched euclidCode).length = 3789 + 32 * sched.length := by
  unfold w14DualTailOfEuclid
  simp only [List.length_append, w14TrampCode_length, w14LibCode_length, heuLen,
    w14UnpackBlockRowsCode_length, w14PackBlockRowsCode_length, w14DualSvpModeBCode_length,
    w14DualHkzCode_length, w14SolveBlockTopDPCode_length, w14EntryLoopCode_length]
  omega

theorem w14DualTailOfEuclid_encodable (entryBase b2 tInner : Nat) (sched : List W14SchedEntry)
    {euclidCode : List Instruction} (heuEnc : euclidCode.all Compressor.Common.isEncodable = true) :
    (w14DualTailOfEuclid entryBase b2 tInner sched euclidCode).all Compressor.Common.isEncodable = true := by
  unfold w14DualTailOfEuclid
  simp only [List.all_append, w14TrampCode_encodable, w14LibCode_encodable, heuEnc,
    w14UnpackBlockRowsCode_encodable, w14PackBlockRowsCode_encodable, w14DualSvpModeBCode_encodable,
    w14DualHkzCode_encodable, w14SolveBlockTopDPCode_encodable, w14EntryLoopCode_encodable, Bool.and_self]

/-- Complete `SliceAt` bundle for every library, adapter, Euclid, driver, and entry routine
inside `w14DualTailOfEuclid entryBase b2 tInner sched euclidCode` at `base = entryBase`. -/
structure W14TailSlices (image : Image) (entryBase b2 tInner : Nat)
    (sched : List W14SchedEntry) (euclidCode : List Instruction) : Prop where
  slTramp      : Compressor.Common.SliceAt image (entryBase + w14OffTramp) w14TrampCode
  lib          : W14LibSlices image (entryBase + w14OffLib)
  slEuclid     : Compressor.Common.SliceAt image (entryBase + w14OffEuclid) euclidCode
  slUnpackRows : Compressor.Common.SliceAt image (entryBase + w14OffUnpackRows) w14UnpackBlockRowsCode
  slPackRows   : Compressor.Common.SliceAt image (entryBase + w14OffPackRows) w14PackBlockRowsCode
  slDualSvp    : Compressor.Common.SliceAt image (entryBase + w14OffDualSvp) (w14DualSvpModeBCode entryBase)
  slDualHkz    : Compressor.Common.SliceAt image (entryBase + w14OffDualHkz) (w14DualHkzCode entryBase)
  slTopDP      : Compressor.Common.SliceAt image (entryBase + w14OffTopDP) (w14SolveBlockTopDPCode entryBase b2 tInner)
  slNested     : Compressor.Common.SliceAt image (entryBase + w14OffEntryLoop) (w14NestedHandlerCode entryBase)
  slStages     : Compressor.Common.SliceAt image (entryBase + (w14OffEntryLoop + 146)) (w14StagesCode entryBase (w14OffEntryLoop + 146) sched)
  slExit       : Compressor.Common.SliceAt image (entryBase + (w14OffEntryLoop + 146 + 32 * sched.length)) (w14ExitCode entryBase (w14OffEntryLoop + 146 + 32 * sched.length))

/-- One-line `W14TailSlices` extraction from `SliceAt image entryBase (w14DualTailOfEuclid ...)`! -/
theorem W14TailSlices.ofTail {image : Image} {entryBase b2 tInner : Nat}
    {sched : List W14SchedEntry} {euclidCode : List Instruction}
    (heuLen : euclidCode.length = 579)
    (h : Compressor.Common.SliceAt image entryBase (w14DualTailOfEuclid entryBase b2 tInner sched euclidCode)) :
    W14TailSlices image entryBase b2 tInner sched euclidCode := by
  have h1 : Compressor.Common.SliceAt image entryBase
      (w14TrampCode ++ (w14LibCode ++ (euclidCode ++ (w14UnpackBlockRowsCode ++
      (w14PackBlockRowsCode ++ (w14DualSvpModeBCode entryBase ++ (w14DualHkzCode entryBase ++
      (w14SolveBlockTopDPCode entryBase b2 tInner ++ (w14NestedHandlerCode entryBase ++
      (w14StagesCode entryBase (w14OffEntryLoop + 146) sched ++
       w14ExitCode entryBase (w14OffEntryLoop + 146 + 32 * sched.length))))))))))) := by
    unfold w14DualTailOfEuclid w14EntryLoopCode at h; simp only [List.append_assoc] at h; exact h
  have s0 := h1.left
  have r1 := h1.right; rw [w14TrampCode_length] at r1
  have s1 := r1.left
  have r2 := r1.right; rw [w14LibCode_length, Nat.add_assoc] at r2
  have s2 := r2.left
  have r3 := r2.right; rw [heuLen, Nat.add_assoc] at r3
  have s3 := r3.left
  have r4 := r3.right; rw [w14UnpackBlockRowsCode_length, Nat.add_assoc] at r4
  have s4 := r4.left
  have r5 := r4.right; rw [w14PackBlockRowsCode_length, Nat.add_assoc] at r5
  have s5 := r5.left
  have r6 := r5.right; rw [w14DualSvpModeBCode_length, Nat.add_assoc] at r6
  have s6 := r6.left
  have r7 := r6.right; rw [w14DualHkzCode_length, Nat.add_assoc] at r7
  have s7 := r7.left
  have r8 := r7.right; rw [w14SolveBlockTopDPCode_length, Nat.add_assoc] at r8
  have s8 := r8.left
  have r9 := r8.right; rw [w14NestedHandlerCode_length, Nat.add_assoc] at r9
  have s9 := r9.left
  have r10 := r9.right; rw [w14StagesCode_length, Nat.add_assoc] at r10
  exact ⟨by simpa only [w14OffTramp, Nat.add_zero] using s0,
    W14LibSlices.ofBundle s1, s2, s3, s4, s5, s6, s7, s8, s9, r10⟩

/-! ## Section 4: Append-Only Image Constructor & Prefix-Transport Theorem (`cps_w6_to_w14`) -/

/-- Instruction index where `w6EntryLoop` starts in `w6Image cfg` (`LBL_w6_entry + 7 + 12 * cfg.beta`).
All instructions at indices `< w14EntryBase cfg` (`CellImage64`, `w6StaticInstrs` incl. self-contained
26-word `blkW8Stubs`, `w6EntryPre`, `ceStoreAll cfg.beta`) are **100% byte-identical** between
`w6Image cfg` and `w14DualImageOfTail cfg tail`! -/
def w14EntryBase (cfg : W6Config) : Nat :=
  LBL_w6_entry + 7 + 12 * cfg.beta

/-- Byte-identical frozen prefix of `w6Image cfg` up to `w14EntryBase cfg`. -/
def w14PrefixCode (cfg : W6Config) : List (BitVec 32) :=
  w6BasePatched ++ (w6StaticInstrs cfg ++ w6EntryPre ++ ceStoreAll cfg.beta).map HermiteSVP.W6.Encode.w6EncodeInstr

/-- Append-only Wave-14 dual image: frozen `w14PrefixCode cfg` followed by arbitrary `tail`
encoded via `Compressor.Common.encodeProgram` (47-op superset supporting `LH`/`SH`/`SLTIU`). -/
def w14DualImageOfTail (cfg : W6Config) (tail : List Instruction) : Image :=
  { code := w14PrefixCode cfg ++ Compressor.Common.encodeProgram tail, data := [] }

theorem w14PrefixCode_length (cfg : W6Config) :
    (w14PrefixCode cfg).length = w14EntryBase cfg := by
  unfold w14PrefixCode w14EntryBase LBL_w6_entry
  simp only [List.length_append, List.length_map, w6BasePatched_length,
    w6StaticInstrs_length, ceStoreAll_length]
  have hpre : w6EntryPre.length = 7 := rfl
  omega

/-- Concrete Wave-14 dual tail instantiated with the double-audited Sorting-GCD
`Compressor.Adapters.dualEuclidCode` (`579` instrs)! -/
def w14DualTail (cfg : W6Config) (sched : List W14SchedEntry) : List Instruction :=
  w14DualTailOfEuclid (LBL_w6_entry + 7 + 12 * cfg.beta) cfg.b2 cfg.tInner sched
    Compressor.Adapters.dualEuclidCode

theorem w14DualTail_length (cfg : W6Config) (sched : List W14SchedEntry) :
    (w14DualTail cfg sched).length = 3789 + 32 * sched.length :=
  w14DualTailOfEuclid_length _ _ _ _ Compressor.Adapters.dualEuclidCode_length

theorem w14DualTail_encodable (cfg : W6Config) (sched : List W14SchedEntry) :
    (w14DualTail cfg sched).all Compressor.Common.isEncodable = true :=
  w14DualTailOfEuclid_encodable _ _ _ _ Compressor.Adapters.dualEuclidCode_encodable

/-- Concrete `W6Config` embedding `w14DualTail cfg sched` as `cfg.tail`, so `w6Image (w14DualConfig cfg sched)`
IS our exact Wave-14 Dual-Compressed BKZ image (zero `cps_w6_to_w14` transport needed, AND
`{ w14DualConfig cfg sched with heapOff := HEAP2_OFF }` reuses 100% of `W6*` on nested `heap2`!). -/
def w14DualConfig (cfg : W6Config) (sched : List W14SchedEntry) : W6Config :=
  { cfg with tail := some (Compressor.Common.encodeProgram (w14DualTail cfg sched)) }

theorem w14DualConfig_entryBase (cfg : W6Config) (sched : List W14SchedEntry) :
    w14EntryBase (w14DualConfig cfg sched) = w14EntryBase cfg := rfl

theorem w14DualConfig_image_heapOff (cfg : W6Config) (sched : List W14SchedEntry) (off : Nat) :
    w6Image { w14DualConfig cfg sched with heapOff := off } = w6Image (w14DualConfig cfg sched) := rfl

/-- Direct `SliceAt` extraction on `w6Image cfg` whenever `cfg.tail = some (encodeProgram tail)`! -/
theorem w6Image_slice_tail (cfg : W6Config) (tail : List Instruction)
    (htail : cfg.tail = some (Compressor.Common.encodeProgram tail))
    (hbound : w14EntryBase cfg + tail.length ≤ 2 ^ 40)
    (henc : tail.all Compressor.Common.isEncodable = true) :
    Compressor.Common.SliceAt (w6Image cfg) (w14EntryBase cfg) tail := by
  have hplen : (w6BasePatched ++ (w6PrefixInstrs cfg).map HermiteSVP.W6.Encode.w6EncodeInstr).length =
      w14EntryBase cfg := by
    simp only [List.length_append, w6BasePatched_length, List.length_map, w6PrefixInstrs_length]
    unfold w14EntryBase LBL_w6_entry; omega
  apply Compressor.Common.sliceAt_of_code_slice hbound henc
  intro k hk
  unfold w6Image
  rw [htail, Option.getD_some, List.getElem?_append_right (by omega), hplen, Nat.add_sub_cancel_left]
  unfold Compressor.Common.encodeProgram
  rw [List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

/-- Direct `W14TailSlices` extraction for `w6Image (w14DualConfig cfg sched)` (and any `heapOff` shift)! -/
theorem w14DualConfig_tail_slices (cfg : W6Config) (sched : List W14SchedEntry)
    (hbeta : cfg.beta ≤ 180) (hsched : sched.length ≤ 200) :
    W14TailSlices (w6Image (w14DualConfig cfg sched)) (w14EntryBase cfg) cfg.b2 cfg.tInner sched
      Compressor.Adapters.dualEuclidCode := by
  apply W14TailSlices.ofTail Compressor.Adapters.dualEuclidCode_length
  exact w6Image_slice_tail (w14DualConfig cfg sched) (w14DualTail cfg sched) rfl
    (by rw [w14DualTail_length]; dsimp only [w14EntryBase, w14DualConfig, LBL_w6_entry]; omega)
    (w14DualTail_encodable cfg sched)

#print axioms w14LibCode_length
#print axioms W14LibSlices.ofBundle
#print axioms w14DualTailOfEuclid_length
#print axioms w14DualTailOfEuclid_encodable
#print axioms W14TailSlices.ofTail
#print axioms w6Image_slice_tail
#print axioms w14DualConfig_tail_slices

end HermiteSVP.W14.DualProgram
