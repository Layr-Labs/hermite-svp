import Submission.Compressor.Adapters.BlockLiftFromZred
import Submission.Compressor.Adapters.BlockLiftWrow

/-!
# Relocatable RV64IM Dual-HKZ Block-Unimodular Lift (`Compressor.Adapters.BlockLift`)

Re-exports `BlockLiftMath`, `BlockLiftFromZred`, and `BlockLiftWrow`, and provides:
1. **`dualBlockApplyWrowCode` (260 instrs, 0 hardware `DIV`/`REM`):**
   Computes the exact in-place row-basis block update `B[a..a+k) := W_row * B[a..a+k)` on any
   `n × d` row-major integer basis `B`, strictly leaving all rows outside `[a, a+k)` untouched,
   with zero intermediate overflow bounds (modular `2 * max L_B L_W`-limb accumulation),
   preserving **`IsFullCalleeSaved`** (`sp` + all 13 `IsCalleeSaved`) and `JALR x0, ra, 0` return.
2. **`dualBlockLiftBundleCode` (1,009 instrs = 611 + 138 + 260):**
   Single contiguous relocatable RV64IM bundle packaging all three Dual-HKZ block-lift subroutines.
3. **End-to-End RV64IM → `BlockLiftMath` Bridges:**
   - `dualBlockLift_rv64_subblock_lattice_eq`: exact `blockEmbed` update & lattice preservation on
     any `n × d` row-basis sub-block `[a, a+k)`.
   - `dualBlockLift_rv64_e2e_profile_transfer`: chains all three RV64IM subroutines directly to
     `dualBlockLift_full_gs_profile_transfer` (exact lattice, `|det|`, dual & primal GS norms,
     subset projected covolumes, and Dual-HKZ shortest projected dual vector transfer).
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix

-- =====================================================================
-- Section 1: `dualBlockApplyWrowCode` (260 instrs) — Config & Layout
-- =====================================================================

/-- Configuration for `dualBlockApplyWrowCode` (`B[a..a+k) := W_row * B[a..a+k)`). -/
structure BlockApplyCfg where
  n   : Nat
  d   : Nat
  a   : Nat
  k   : Nat
  L_B : Nat
  L_W : Nat
  deriving DecidableEq, Repr

namespace BlockApplyCfg

abbrev L_m (c : BlockApplyCfg) : Nat := max c.L_B c.L_W
abbrev L_p (c : BlockApplyCfg) : Nat := 2 * c.L_m
def offTmpA : Nat := 19
def offTmpB (c : BlockApplyCfg) : Nat := 19 + c.L_m
def offProd (c : BlockApplyCfg) : Nat := 19 + 2 * c.L_m
def offAcc  (c : BlockApplyCfg) : Nat := 19 + 4 * c.L_m
def offBtmp (c : BlockApplyCfg) : Nat := 19 + 6 * c.L_m
def scratchWords (c : BlockApplyCfg) : Nat := c.offBtmp + c.k * c.d * c.L_B

structure Valid (c : BlockApplyCfg) : Prop where
  hk_pos    : 1 ≤ c.k
  hak       : c.a + c.k ≤ c.n
  hd_pos    : 1 ≤ c.d
  hn_bound  : c.n ≤ 2 ^ 16
  hd_bound  : c.d ≤ 2 ^ 16
  hLB_pos   : 1 ≤ c.L_B
  hLW_pos   : 1 ≤ c.L_W
  hLm_bound : c.L_m < 2 ^ 19

end BlockApplyCfg

/-- Memory pointers for `dualBlockApplyWrowCode` (`desc[0..8]`). -/
structure BlockApplyMem where
  desc_ptr    : Nat
  b_ptr       : Nat
  wrow_ptr    : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace BlockApplyMem

def bEntry (c : BlockApplyCfg) (m : BlockApplyMem) (i col : Nat) : Nat := m.b_ptr + 8 * ((i * c.d + col) * c.L_B)
def bBlkPtr (c : BlockApplyCfg) (m : BlockApplyMem) : Nat := m.b_ptr + 8 * (c.a * c.d * c.L_B)
def wrowEntry (c : BlockApplyCfg) (m : BlockApplyMem) (r l : Nat) : Nat := m.wrow_ptr + 8 * ((r * c.k + l) * c.L_W)
def tmpAPtr (m : BlockApplyMem) : Nat := m.scratch_ptr + 8 * 19
def tmpBPtr (c : BlockApplyCfg) (m : BlockApplyMem) : Nat := m.scratch_ptr + 8 * c.offTmpB
def prodPtr (c : BlockApplyCfg) (m : BlockApplyMem) : Nat := m.scratch_ptr + 8 * c.offProd
def accPtr  (c : BlockApplyCfg) (m : BlockApplyMem) : Nat := m.scratch_ptr + 8 * c.offAcc
def btmpPtr (c : BlockApplyCfg) (m : BlockApplyMem) : Nat := m.scratch_ptr + 8 * c.offBtmp
def btmpEntry (c : BlockApplyCfg) (m : BlockApplyMem) (r col : Nat) : Nat := m.btmpPtr c + 8 * ((r * c.d + col) * c.L_B)

/-- Only the active sub-block `B[a..a+k)` and `scratch` are ever written! Rows outside `[a, a+k)` are untouched. -/
def ModRange (c : BlockApplyCfg) (m : BlockApplyMem) (a : Nat) : Prop :=
  InRange a (m.bBlkPtr c) (m.bBlkPtr c + 8 * (c.k * c.d * c.L_B)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

def DescMatches (c : BlockApplyCfg) (m : BlockApplyMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.d ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.a ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_B ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 c.L_W ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 c.L_m ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.b_ptr ∧
  rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.wrow_ptr ∧
  rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.scratch_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : BlockApplyCfg) (m : BlockApplyMem) : Prop where
  hdesc   : BufOk regions image m.desc_ptr 9 false
  hb      : BufOk regions image m.b_ptr (c.n * c.d * c.L_B) true
  hwrow   : BufOk regions image m.wrow_ptr (c.k * c.k * c.L_W) false
  hscr    : BufOk regions image m.scratch_ptr c.scratchWords true
  hd_bw   : CompRoundMem.Disj m.b_ptr (8 * (c.n * c.d * c.L_B)) m.wrow_ptr (8 * (c.k * c.k * c.L_W))
  hd_bs   : CompRoundMem.Disj m.b_ptr (8 * (c.n * c.d * c.L_B)) m.scratch_ptr (8 * c.scratchWords)
  hd_bdes : CompRoundMem.Disj m.b_ptr (8 * (c.n * c.d * c.L_B)) m.desc_ptr 72
  hd_sw   : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.wrow_ptr (8 * (c.k * c.k * c.L_W))
  hd_sdes : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.desc_ptr 72

end BlockApplyMem

def awOffZero    : Nat := 115
def awOffCopy    : Nat := 123
def awOffSignExt : Nat := 133
def awOffMulS    : Nat := 150
def awOffAdd     : Nat := 241

def awPro1Code : List Instruction :=
  [ .base (.LD .x5 .x10 (64 : BitVec 12)) ] ++ blSave14Code ++
  [ .base (.ADDI .x8 .x10 (0 : BitVec 12)), .base (.ADDI .x9 .x5 (0 : BitVec 12)) ]

def awPro2aCode : List Instruction :=
  [ .base (.LD   .x18 .x8  (0   : BitVec 12))        -- 17 (0):  d
  , .base (.LD   .x19 .x8  (16  : BitVec 12))        -- 18 (1):  k
  , .base (.LD   .x20 .x8  (24  : BitVec 12))        -- 19 (2):  L_B
  , .base (.LD   .x21 .x8  (40  : BitVec 12))        -- 20 (3):  L_m
  , .base (.MUL  .x22 .x18 .x20)                     -- 21 (4):  d * L_B
  , .base (.SLLI .x22 .x22 (3#6))                    -- 22 (5):  8 * d * L_B
  , .base (.LD   .x5  .x8  (8   : BitVec 12))        -- 23 (6):  a
  , .base (.MUL  .x5  .x5  .x22)                     -- 24 (7):  a * 8*d*L_B
  , .base (.LD   .x6  .x8  (48  : BitVec 12))        -- 25 (8):  b_ptr
  , .base (.ADD  .x23 .x6  .x5)                      -- 26 (9):  b_blk_ptr
  , .base (.SLLI .x5  .x21 (3#6))                    -- 27 (10): 8 * L_m
  , .base (.SLLI .x6  .x21 (4#6)) ]                  -- 28 (11): 16 * L_m

def awPro2bCode : List Instruction :=
  [ .base (.ADDI .x7  .x9  (152 : BitVec 12))        -- 29 (12): tmpA
  , .base (.SD   .x9  .x7  (112 : BitVec 12))        -- 30 (13): scratch[14] = tmpA
  , .base (.ADD  .x7  .x7  .x5)                      -- 31 (14): tmpB
  , .base (.SD   .x9  .x7  (120 : BitVec 12))        -- 32 (15): scratch[15] = tmpB
  , .base (.ADD  .x7  .x7  .x5)                      -- 33 (16): prod
  , .base (.SD   .x9  .x7  (128 : BitVec 12))        -- 34 (17): scratch[16] = prod
  , .base (.ADD  .x7  .x7  .x6)                      -- 35 (18): acc
  , .base (.SD   .x9  .x7  (136 : BitVec 12))        -- 36 (19): scratch[17] = acc
  , .base (.ADD  .x7  .x7  .x6)                      -- 37 (20): btmp
  , .base (.SD   .x9  .x7  (144 : BitVec 12))        -- 38 (21): scratch[18] = btmp
  , .base (.ADDI .x24 .x0  (0   : BitVec 12)) ]      -- 39 (22): r = 0

def awPro2Code : List Instruction := awPro2aCode ++ awPro2bCode

def awOuterMidCode : List Instruction :=
  [ .base (.BGEU .x24 .x19 (relBranchOff 40 95))     -- 40 (0):  if r >= k goto copy-back (95)
  , .base (.LD   .x5  .x8  (32  : BitVec 12))        -- 41 (1):  L_W
  , .base (.MUL  .x5  .x19 .x5)                      -- 42 (2):  k * L_W
  , .base (.MUL  .x5  .x24 .x5)                      -- 43 (3):  r * k * L_W
  , .base (.SLLI .x5  .x5  (3#6))                    -- 44 (4):  8 * r * k * L_W
  , .base (.LD   .x6  .x8  (56  : BitVec 12))        -- 45 (5):  wrow_ptr
  , .base (.ADD  .x27 .x6  .x5)                      -- 46 (6):  W_row[r, 0]
  , .base (.ADDI .x25 .x0  (0   : BitVec 12))        -- 47 (7):  col = 0
  , .base (.BGEU .x25 .x18 (relBranchOff 48 93))     -- 48 (8):  if col >= d goto r++ (93)
  , .base (.LD   .x10 .x9  (136 : BitVec 12))        -- 49 (9):  acc
  , .base (.SLLI .x11 .x21 (1#6))                    -- 50 (10): 2 * L_m
  , .base (.JAL  .x1  (relJalOff 51 awOffZero))      -- 51 (11): biZero(acc, 2*L_m)
  , .base (.ADDI .x26 .x0  (0   : BitVec 12)) ]      -- 52 (12): l = 0

def awInner1Code : List Instruction :=
  [ .base (.BGEU .x26 .x19 (relBranchOff 53 82))     -- 53 (0):  if l >= k goto store (82)
  , .base (.LD   .x12 .x8  (32  : BitVec 12))        -- 54 (1):  L_W
  , .base (.MUL  .x5  .x26 .x12)                     -- 55 (2):  l * L_W
  , .base (.SLLI .x5  .x5  (3#6))                    -- 56 (3):  8 * l * L_W
  , .base (.ADD  .x11 .x27 .x5)                      -- 57 (4):  W_row[r, l]
  , .base (.LD   .x10 .x9  (112 : BitVec 12))        -- 58 (5):  tmpA
  , .base (.ADDI .x13 .x21 (0   : BitVec 12))        -- 59 (6):  L_m
  , .base (.JAL  .x1  (relJalOff 60 awOffSignExt))   -- 60 (7):  biSignExt(tmpA, W_row[r,l], L_W, L_m)
  , .base (.MUL  .x5  .x26 .x22)                     -- 61 (8):  l * 8*d*L_B
  , .base (.MUL  .x6  .x25 .x20)                     -- 62 (9):  col * L_B
  , .base (.SLLI .x6  .x6  (3#6))                    -- 63 (10): 8 * col * L_B
  , .base (.ADD  .x5  .x5  .x6)                      -- 64 (11): 8*(l*d + col)*L_B
  , .base (.ADD  .x11 .x23 .x5)                      -- 65 (12): B[a+l, col]
  , .base (.LD   .x10 .x9  (120 : BitVec 12))        -- 66 (13): tmpB
  , .base (.ADDI .x12 .x20 (0   : BitVec 12)) ]      -- 67 (14): L_B

def awInner2Code : List Instruction :=
  [ .base (.ADDI .x13 .x21 (0   : BitVec 12))        -- 68 (15): L_m
  , .base (.JAL  .x1  (relJalOff 69 awOffSignExt))   -- 69 (16): biSignExt(tmpB, B[a+l,col], L_B, L_m)
  , .base (.LD   .x10 .x9  (128 : BitVec 12))        -- 70 (17): prod
  , .base (.LD   .x11 .x9  (112 : BitVec 12))        -- 71 (18): tmpA
  , .base (.LD   .x12 .x9  (120 : BitVec 12))        -- 72 (19): tmpB
  , .base (.ADDI .x13 .x21 (0   : BitVec 12))        -- 73 (20): L_m
  , .base (.JAL  .x1  (relJalOff 74 awOffMulS))      -- 74 (21): biMulS(prod, tmpA, tmpB, L_m)
  , .base (.LD   .x10 .x9  (136 : BitVec 12))        -- 75 (22): acc
  , .base (.ADDI .x11 .x10 (0   : BitVec 12))        -- 76 (23): acc
  , .base (.LD   .x12 .x9  (128 : BitVec 12))        -- 77 (24): prod
  , .base (.SLLI .x13 .x21 (1#6))                    -- 78 (25): 2 * L_m
  , .base (.JAL  .x1  (relJalOff 79 awOffAdd))       -- 79 (26): biAdd(acc, acc, prod, 2*L_m)
  , .base (.ADDI .x26 .x26 (1   : BitVec 12))        -- 80 (27): l++
  , .base (.JAL  .x0  (relJalOff 81 53)) ]           -- 81 (28): goto 53

def awInnerCode : List Instruction := awInner1Code ++ awInner2Code

def awStoreCopy1Code : List Instruction :=
  [ .base (.MUL  .x5  .x24 .x22)                     -- 82 (0):  r * 8*d*L_B
  , .base (.MUL  .x6  .x25 .x20)                     -- 83 (1):  col * L_B
  , .base (.SLLI .x6  .x6  (3#6))                    -- 84 (2):  8 * col * L_B
  , .base (.ADD  .x5  .x5  .x6)                      -- 85 (3):  8*(r*d + col)*L_B
  , .base (.LD   .x6  .x9  (144 : BitVec 12))        -- 86 (4):  btmp
  , .base (.ADD  .x10 .x6  .x5)                      -- 87 (5):  btmp[r, col]
  , .base (.LD   .x11 .x9  (136 : BitVec 12))        -- 88 (6):  acc
  , .base (.ADDI .x12 .x20 (0   : BitVec 12))        -- 89 (7):  L_B
  , .base (.JAL  .x1  (relJalOff 90 awOffCopy)) ]    -- 90 (8):  biCopy(btmp[r,col], acc, L_B)

def awStoreCopy2Code : List Instruction :=
  [ .base (.ADDI .x25 .x25 (1   : BitVec 12))        -- 91 (9):  col++
  , .base (.JAL  .x0  (relJalOff 92 48))             -- 92 (10): goto 48
  , .base (.ADDI .x24 .x24 (1   : BitVec 12))        -- 93 (11): r++
  , .base (.JAL  .x0  (relJalOff 94 40))             -- 94 (12): goto 40
  , .base (.ADDI .x10 .x23 (0   : BitVec 12))        -- 95 (13): dst = b_blk_ptr
  , .base (.LD   .x11 .x9  (144 : BitVec 12))        -- 96 (14): src = btmp
  , .base (.MUL  .x5  .x19 .x18)                     -- 97 (15): k * d
  , .base (.MUL  .x12 .x5  .x20)                     -- 98 (16): k * d * L_B
  , .base (.JAL  .x1  (relJalOff 99 awOffCopy)) ]    -- 99 (17): biCopy(b_blk_ptr, btmp, k*d*L_B)

def awStoreCopyCode : List Instruction := awStoreCopy1Code ++ awStoreCopy2Code

def awMainCode : List Instruction :=
  awPro1Code ++ awPro2Code ++ awOuterMidCode ++ awInnerCode ++ awStoreCopyCode ++ blEpilogue14Code

/-- Full relocatable `dualBlockApplyWrowCode` (260 instrs): exact in-place sub-block update
`B[a..a+k) := W_row * B[a..a+k)`, preserving `IsFullCalleeSaved` (`sp + ra, s0..s11`). -/
def dualBlockApplyWrowCode : List Instruction :=
  awMainCode ++ biZeroCode ++ biCopyCode ++ biSignExtCode ++ biMulSCode ++ biAddCode

theorem awMainCode_length : awMainCode.length = 115 := rfl
theorem dualBlockApplyWrowCode_length : dualBlockApplyWrowCode.length = 260 := by
  unfold dualBlockApplyWrowCode
  simp only [List.length_append, awMainCode_length, show biZeroCode.length = 8 from rfl,
    show biCopyCode.length = 10 from rfl, show biSignExtCode.length = 17 from rfl,
    show biMulSCode.length = 91 from rfl, show biAddCode.length = 19 from rfl]
theorem dualBlockApplyWrowCode_encodable : dualBlockApplyWrowCode.all isEncodable = true := by
  have hmain : awMainCode.all isEncodable = true := by
    unfold awMainCode awPro1Code awPro2Code awInnerCode awStoreCopyCode
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide, blSave14Code_encodable⟩, by decide⟩, ⟨by decide, by decide⟩⟩,
      by decide⟩, ⟨by decide, by decide⟩⟩, ⟨by decide, by decide⟩⟩, blEpilogue14Code_encodable⟩
  unfold dualBlockApplyWrowCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hmain, biZeroCode_encodable⟩, biCopyCode_encodable⟩, biSignExtCode_encodable⟩,
    biMulSCode_encodable⟩, biAddCode_encodable⟩

def awInnerCyc (c : BlockApplyCfg) : Nat := 75 + 88 * c.L_m + c.L_m * (13 + 21 * c.L_m)
def awColCyc (c : BlockApplyCfg) : Nat := 25 + 12 * c.L_m + 8 * c.L_B + c.k * awInnerCyc c
def awRowCyc (c : BlockApplyCfg) : Nat := 13 + c.d * awColCyc c
def awTotalCyc (c : BlockApplyCfg) : Nat := 68 + 8 * (c.k * c.d * c.L_B) + c.k * awRowCyc c

-- =====================================================================
-- Section 2: Verification of `dualBlockApplyWrowCode`
-- =====================================================================

private theorem getU_low_mod_eq {s : State} {ptr L_lo L_hi : Nat} (hle : L_lo ≤ L_hi) :
    ((getU s ptr L_lo : Nat) : Int) % (2 ^ (64 * L_lo) : Int) =
    ((getU s ptr L_hi : Nat) : Int) % (2 ^ (64 * L_lo) : Int) := by
  rw [getU_split_at s ptr L_hi L_lo hle]
  push_cast
  rw [Int.add_mul_emod_self_right]

private structure AWCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : BlockApplyCfg) (m : BlockApplyMem) (s0 : State) : Prop where
  hslice : SliceAt image base dualBlockApplyWrowCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 260) < 2 ^ 64

private theorem AWCtx.sl_main {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image base awMainCode := ctx.hslice.left.left.left.left.left
private theorem AWCtx.sl_zero {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + awOffZero) biZeroCode :=
  blSliceShift ctx.hslice.left.left.left.left.right (by rw [awMainCode_length]; rfl)
private theorem AWCtx.sl_copy {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + awOffCopy) biCopyCode :=
  blSliceShift ctx.hslice.left.left.left.right (by rw [List.length_append, awMainCode_length]; rfl)
private theorem AWCtx.sl_sext {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + awOffSignExt) biSignExtCode :=
  blSliceShift ctx.hslice.left.left.right (by rw [List.length_append, List.length_append, awMainCode_length]; rfl)
private theorem AWCtx.sl_muls {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + awOffMulS) biMulSCode :=
  blSliceShift ctx.hslice.left.right (by rw [List.length_append, List.length_append, List.length_append, awMainCode_length, show biSignExtCode.length = 17 from rfl]; rfl)
private theorem AWCtx.sl_add {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + awOffAdd) biAddCode :=
  blSliceShift ctx.hslice.right (by rw [List.length_append, List.length_append, List.length_append, List.length_append, awMainCode_length, show biSignExtCode.length = 17 from rfl]; rfl)
private theorem AWCtx.sl_pro1 {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + 0) awPro1Code := blSliceShift ctx.sl_main.left.left.left.left.left (Nat.add_zero base).symm
private theorem AWCtx.sl_pro2 {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + 17) awPro2Code := blSliceShift ctx.sl_main.left.left.left.left.right rfl
private theorem AWCtx.sl_om {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + 40) awOuterMidCode := blSliceShift ctx.sl_main.left.left.left.right rfl
private theorem AWCtx.sl_in {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + 53) awInnerCode := blSliceShift ctx.sl_main.left.left.right rfl
private theorem AWCtx.sl_sc {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + 82) awStoreCopyCode := blSliceShift ctx.sl_main.left.right rfl
private theorem AWCtx.sl_epi {regions image base c m s0} (ctx : AWCtx regions image base c m s0) :
    SliceAt image (base + 100) blEpilogue14Code := blSliceShift ctx.sl_main.right rfl

private structure AWInv (c : BlockApplyCfg) (m : BlockApplyMem) (s0 st : State) : Prop where
  hs0   : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1   : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2   : st.getReg .x18 = BitVec.ofNat 64 c.d
  hs3   : st.getReg .x19 = BitVec.ofNat 64 c.k
  hs4   : st.getReg .x20 = BitVec.ofNat 64 c.L_B
  hs5   : st.getReg .x21 = BitVec.ofNat 64 c.L_m
  hs6   : st.getReg .x22 = BitVec.ofNat 64 (8 * (c.d * c.L_B))
  hs7   : st.getReg .x23 = BitVec.ofNat 64 (m.bBlkPtr c)
  hsave : ∀ j < 14, rdW st (m.scratch_ptr + 8 * j) = s0.getReg (blSaveReg14 j)
  hp0   : rdW st (m.scratch_ptr + 112) = BitVec.ofNat 64 m.tmpAPtr
  hp1   : rdW st (m.scratch_ptr + 120) = BitVec.ofNat 64 (m.tmpBPtr c)
  hp2   : rdW st (m.scratch_ptr + 128) = BitVec.ofNat 64 (m.prodPtr c)
  hp3   : rdW st (m.scratch_ptr + 136) = BitVec.ofNat 64 (m.accPtr c)
  hp4   : rdW st (m.scratch_ptr + 144) = BitVec.ofNat 64 (m.btmpPtr c)
  hmod  : MemOnlyIn s0 st m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

private theorem AWInv.desc_rdW {regions image base c m s0 st} (inv : AWInv c m s0 st)
    (ctx : AWCtx regions image base c m s0) {idx : Nat} (hidx : idx < 9) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_sdes with h | h <;> omega)

private theorem AWInv.b_rdW {regions image base c m s0 st} (inv : AWInv c m s0 st)
    (ctx : AWCtx regions image base c m s0) {idx : Nat} (hidx : idx < c.n * c.d * c.L_B) :
    rdW st (m.b_ptr + 8 * idx) = rdW s0 (m.b_ptr + 8 * idx) :=
  inv.hmod _ (by have := ctx.hm.hb.lt_pow64; omega) (by rcases ctx.hm.hd_bs with h | h <;> omega)

private theorem AWInv.w_rdW {regions image base c m s0 st} (inv : AWInv c m s0 st)
    (ctx : AWCtx regions image base c m s0) {idx : Nat} (hidx : idx < c.k * c.k * c.L_W) :
    rdW st (m.wrow_ptr + 8 * idx) = rdW s0 (m.wrow_ptr + 8 * idx) :=
  inv.hmod _ (by have := ctx.hm.hwrow.lt_pow64; omega) (by rcases ctx.hm.hd_sw with h | h <;> omega)

private theorem AWInv.preserve {regions image base c m s0 st st'} (inv : AWInv c m s0 st)
    (ctx : AWCtx regions image base c m s0) {lo hi : Nat}
    (hmem : MemOnlyIn st st' lo hi) (hlo : m.scratch_ptr + 152 ≤ lo) (hhi : hi ≤ m.scratch_ptr + 8 * c.scratchWords)
    (hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 → st'.getReg r = st.getReg r) :
    AWInv c m s0 st' := by
  have hsw : 19 ≤ c.scratchWords := by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega
  have hlt := ctx.hm.hscr.lt_pow64
  have hhdr : ∀ j < 19, rdW st' (m.scratch_ptr + 8 * j) = rdW st (m.scratch_ptr + 8 * j) :=
    fun j hj => hmem _ (by omega) (Or.inl (by omega))
  exact ⟨(hcs .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs0,
    (hcs .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs1,
    (hcs .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs2,
    (hcs .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs3,
    (hcs .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs4,
    (hcs .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs5,
    (hcs .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs6,
    (hcs .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.hs7,
    fun j hj => (hhdr j (by omega)).trans (inv.hsave j hj),
    (hhdr 14 (by decide)).trans inv.hp0, (hhdr 15 (by decide)).trans inv.hp1,
    (hhdr 16 (by decide)).trans inv.hp2, (hhdr 17 (by decide)).trans inv.hp3,
    (hhdr 18 (by decide)).trans inv.hp4, inv.hmod.trans (hmem.mono (by omega) hhi)⟩

private theorem aw_prologue {regions image base c m s0} (ctx : AWCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ p : State, GuardedRuns regions image s0 p 40 42 ∧ p.pc = pcAt (base + 40) ∧
      AWInv c m s0 p ∧ p.getReg .x24 = BitVec.ofNat 64 0 := by
  have hsw : 19 ≤ c.scratchWords := by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega
  have hlt := ctx.hm.hscr.lt_pow64
  have hLm_b := ctx.hc.hLm_bound; have hd_b := ctx.hc.hd_bound
  have hLB_le : c.L_B ≤ c.L_m := le_max_left _ _
  have hdLB : c.d * c.L_B < 2 ^ 61 := by nlinarith
  have hslSave : SliceAt image (base + 1) blSave14Code := blSliceShift ctx.sl_pro1.left.right rfl
  obtain ⟨a0, r0, pa0, ma0, x5_0, g0⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_pro1 (k := 0) (by decide) rfl (by omega) hpc) hpc ctx.hm.hdesc (by decide) hx10 (by decide) (by decide)
  have hx5s : a0.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := x5_0.trans ctx.hdesc.2.2.2.2.2.2.2.2
  obtain ⟨a1, r1, pa1, hm1, hsv1, g1⟩ := blSave14_spec hslSave ctx.hm.hscr (by omega) pa0 hx5s
  obtain ⟨a2, r2, pa2, ma2, x8_2, g2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro1 (k := 15) (by decide) rfl (by omega) pa1) pa1 (by decide)
  obtain ⟨a3, r3, pa3, ma3, x9_3, g3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro1 (k := 16) (by decide) rfl (by omega) pa2) pa2 (by decide)
  have hma31 : a3.mem = a1.mem := ma3.trans ma2
  have hm_p1 : MemOnlyIn s0 a3 m.scratch_ptr (m.scratch_ptr + 112) := ((MemOnlyIn.of_mem_eq ma0 _ _).trans hm1).trans (MemOnlyIn.of_mem_eq hma31 _ _)
  have hx8_3 : a3.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (g3 .x8 (by decide)).trans (x8_2.trans ((g1 .x10).trans ((g0 .x10 (by decide)).trans hx10)))
  have hx9_3 : a3.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := x9_3.trans ((g2 .x5 (by decide)).trans ((g1 .x5).trans hx5s))
  have hd_eq : ∀ idx < 9, rdW a3 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hm_p1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_sdes with h | h <;> omega)
  have pa3' : a3.pc = pcAt (base + 17) := by rw [pa3]
  -- awPro2Code part A (17..26, 10 instrs, no memory writes)
  obtain ⟨b0, s0', q0, n0, v0, f0⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_pro2 (k := 0) (by decide) rfl (by omega) pa3') pa3' ctx.hm.hdesc (by decide) hx8_3 (by decide) (by decide)
  obtain ⟨b1, s1', q1, n1, v1, f1⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_pro2 (k := 1) (by decide) rfl (by omega) q0) q0 ctx.hm.hdesc (by decide) ((f0 .x8 (by decide)).trans hx8_3) (by decide) (by decide)
  obtain ⟨b2, s2', q2, n2, v2, f2⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_pro2 (k := 2) (by decide) rfl (by omega) q1) q1 ctx.hm.hdesc (by decide) ((f1 .x8 (by decide)).trans ((f0 .x8 (by decide)).trans hx8_3)) (by decide) (by decide)
  obtain ⟨b3, s3', q3, n3, v3, f3⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_pro2 (k := 3) (by decide) rfl (by omega) q2) q2 ctx.hm.hdesc (by decide) ((f2 .x8 (by decide)).trans ((f1 .x8 (by decide)).trans ((f0 .x8 (by decide)).trans hx8_3))) (by decide) (by decide)
  obtain ⟨b4, s4', q4, n4, v4, f4⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 4) (by decide) rfl (by omega) q3) q3 (by decide)
  obtain ⟨b5, s5', q5, n5, v5, f5⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 5) (by decide) rfl (by omega) q4) q4 (by decide)
  obtain ⟨b6, s6', q6, n6, v6, f6⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_pro2 (k := 6) (by decide) rfl (by omega) q5) q5 ctx.hm.hdesc (by decide) ((f5 .x8 (by decide)).trans ((f4 .x8 (by decide)).trans ((f3 .x8 (by decide)).trans ((f2 .x8 (by decide)).trans ((f1 .x8 (by decide)).trans ((f0 .x8 (by decide)).trans hx8_3)))))) (by decide) (by decide)
  obtain ⟨b7, s7', q7, n7, v7, f7⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 7) (by decide) rfl (by omega) q6) q6 (by decide)
  obtain ⟨b8, s8', q8, n8, v8, f8⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_pro2 (k := 8) (by decide) rfl (by omega) q7) q7 ctx.hm.hdesc (by decide) ((f7 .x8 (by decide)).trans ((f6 .x8 (by decide)).trans ((f5 .x8 (by decide)).trans ((f4 .x8 (by decide)).trans ((f3 .x8 (by decide)).trans ((f2 .x8 (by decide)).trans ((f1 .x8 (by decide)).trans ((f0 .x8 (by decide)).trans hx8_3)))))))) (by decide) (by decide)
  obtain ⟨b9, s9', q9, n9, v9, f9⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 9) (by decide) rfl (by omega) q8) q8 (by decide)
  have hnb9 : b9.mem = a3.mem := n9.trans (n8.trans (n7.trans (n6.trans (n5.trans (n4.trans (n3.trans (n2.trans (n1.trans n0))))))))
  have hb0_18 : b0.getReg .x18 = BitVec.ofNat 64 c.d := v0.trans ((hd_eq 0 (by decide)).trans ctx.hdesc.1)
  have hb1_19 : b1.getReg .x19 = BitVec.ofNat 64 c.k := by rw [v1, show rdW b0 _ = rdW a3 _ by unfold rdW MachineState.getMem; rw [n0], hd_eq 2 (by decide)]; exact ctx.hdesc.2.2.1
  have hb2_20 : b2.getReg .x20 = BitVec.ofNat 64 c.L_B := by rw [v2, show rdW b1 _ = rdW a3 _ by unfold rdW MachineState.getMem; rw [n1, n0], hd_eq 3 (by decide)]; exact ctx.hdesc.2.2.2.1
  have hb3_21 : b3.getReg .x21 = BitVec.ofNat 64 c.L_m := by rw [v3, show rdW b2 _ = rdW a3 _ by unfold rdW MachineState.getMem; rw [n2, n1, n0], hd_eq 5 (by decide)]; exact ctx.hdesc.2.2.2.2.2.1
  have hb5_22 : b5.getReg .x22 = BitVec.ofNat 64 (8 * (c.d * c.L_B)) := by
    rw [v5, v4, f3 .x18 (by decide), f2 .x18 (by decide), f1 .x18 (by decide), hb0_18, f3 .x20 (by decide), hb2_20, bv64_mul_nat, slli3_eq_mul8' hdLB]
  have hb9_23 : b9.getReg .x23 = BitVec.ofNat 64 (m.bBlkPtr c) := by
    have hv6 : b6.getReg .x5 = BitVec.ofNat 64 c.a := by rw [v6, show rdW b5 _ = rdW a3 _ by unfold rdW MachineState.getMem; rw [n5, n4, n3, n2, n1, n0], hd_eq 1 (by decide)]; exact ctx.hdesc.2.1
    have hv8 : b8.getReg .x6 = BitVec.ofNat 64 m.b_ptr := by rw [v8, show rdW b7 _ = rdW a3 _ by unfold rdW MachineState.getMem; rw [n7, n6, n5, n4, n3, n2, n1, n0], hd_eq 6 (by decide)]; exact ctx.hdesc.2.2.2.2.2.2.1
    rw [v9, hv8, f8 .x5 (by decide), v7, hv6, f6 .x22 (by decide), hb5_22, bv64_mul_nat, bv64_add]
    unfold BlockApplyMem.bBlkPtr; congr 1; ring
  have hb9_9 : b9.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := (f9 .x9 (by decide)).trans ((f8 .x9 (by decide)).trans ((f7 .x9 (by decide)).trans ((f6 .x9 (by decide)).trans ((f5 .x9 (by decide)).trans ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans hx9_3)))))))))
  have hb9_21 : b9.getReg .x21 = BitVec.ofNat 64 c.L_m := (f9 .x21 (by decide)).trans ((f8 .x21 (by decide)).trans ((f7 .x21 (by decide)).trans ((f6 .x21 (by decide)).trans ((f5 .x21 (by decide)).trans ((f4 .x21 (by decide)).trans hb3_21)))))
  -- awPro2Code part B (27..39, 13 instrs)
  obtain ⟨c0, t0, p_0, mc0, u0, h0⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 10) (by decide) rfl (by omega) q9) q9 (by decide)
  obtain ⟨c1, t1, p_1, mc1, u1, h1⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 11) (by decide) rfl (by omega) p_0) p_0 (by decide)
  obtain ⟨c2, t2, p_2, mc2, u2, h2⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 12) (by decide) rfl (by omega) p_1) p_1 (by decide) ((h1 .x9 (by decide)).trans ((h0 .x9 (by decide)).trans hb9_9)) (by decide)
  obtain ⟨c3, t3, p_3, e3, nw3, h3⟩ := step_sd_off (i := 14) (fetch_sub ctx.sl_pro2 (k := 13) (by decide) rfl (by omega) p_2) p_2 ctx.hm.hscr (by omega) ((h2 .x9 (by decide)).trans ((h1 .x9 (by decide)).trans ((h0 .x9 (by decide)).trans hb9_9))) (by decide)
  obtain ⟨c4, t4, p_4, mc4, u4, h4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 14) (by decide) rfl (by omega) p_3) p_3 (by decide)
  obtain ⟨c5, t5, p_5, e5, nw5, h5⟩ := step_sd_off (i := 15) (fetch_sub ctx.sl_pro2 (k := 15) (by decide) rfl (by omega) p_4) p_4 ctx.hm.hscr (by omega) ((h4 .x9 (by decide)).trans ((h3 .x9).trans ((h2 .x9 (by decide)).trans ((h1 .x9 (by decide)).trans ((h0 .x9 (by decide)).trans hb9_9))))) (by decide)
  obtain ⟨c6, t6, p_6, mc6, u6, h6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 16) (by decide) rfl (by omega) p_5) p_5 (by decide)
  obtain ⟨c7, t7, p_7, e7, nw7, h7⟩ := step_sd_off (i := 16) (fetch_sub ctx.sl_pro2 (k := 17) (by decide) rfl (by omega) p_6) p_6 ctx.hm.hscr (by omega) ((h6 .x9 (by decide)).trans ((h5 .x9).trans ((h4 .x9 (by decide)).trans ((h3 .x9).trans ((h2 .x9 (by decide)).trans ((h1 .x9 (by decide)).trans ((h0 .x9 (by decide)).trans hb9_9))))))) (by decide)
  obtain ⟨c8, t8, p_8, mc8, u8, h8⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 18) (by decide) rfl (by omega) p_7) p_7 (by decide)
  obtain ⟨c9, t9, p_9, e9, nw9, h9⟩ := step_sd_off (i := 17) (fetch_sub ctx.sl_pro2 (k := 19) (by decide) rfl (by omega) p_8) p_8 ctx.hm.hscr (by omega) ((h8 .x9 (by decide)).trans ((h7 .x9).trans ((h6 .x9 (by decide)).trans ((h5 .x9).trans ((h4 .x9 (by decide)).trans ((h3 .x9).trans ((h2 .x9 (by decide)).trans ((h1 .x9 (by decide)).trans ((h0 .x9 (by decide)).trans hb9_9))))))))) (by decide)
  obtain ⟨c10, t10, p_10, mc10, u10, h10⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 20) (by decide) rfl (by omega) p_9) p_9 (by decide)
  obtain ⟨c11, t11, p_11, e11, nw11, h11⟩ := step_sd_off (i := 18) (fetch_sub ctx.sl_pro2 (k := 21) (by decide) rfl (by omega) p_10) p_10 ctx.hm.hscr (by omega) ((h10 .x9 (by decide)).trans ((h9 .x9).trans ((h8 .x9 (by decide)).trans ((h7 .x9).trans ((h6 .x9 (by decide)).trans ((h5 .x9).trans ((h4 .x9 (by decide)).trans ((h3 .x9).trans ((h2 .x9 (by decide)).trans ((h1 .x9 (by decide)).trans ((h0 .x9 (by decide)).trans hb9_9))))))))))) (by decide)
  obtain ⟨c12, t12, p_12, mc12, u12, h12⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_pro2 (k := 22) (by decide) rfl (by omega) p_11) p_11 (by decide)
  rw [sext12_zero] at u12
  have hu0 : c0.getReg .x5 = BitVec.ofNat 64 (8 * c.L_m) := by rw [u0, hb9_21, slli3_eq_mul8' (by omega)]
  have hu1 : c1.getReg .x6 = BitVec.ofNat 64 (16 * c.L_m) := by rw [u1, h0 .x21 (by decide), hb9_21, blSlli4 (by omega)]
  have hu4 : c4.getReg .x7 = BitVec.ofNat 64 (m.tmpBPtr c) := by rw [u4, h3 .x7, u2, h3 .x5, h2 .x5 (by decide), h1 .x5 (by decide), hu0, bv64_add]; dsimp only [BlockApplyMem.tmpBPtr, BlockApplyCfg.offTmpB]; congr 1; omega
  have hu6 : c6.getReg .x7 = BitVec.ofNat 64 (m.prodPtr c) := by rw [u6, h5 .x7, hu4, h5 .x5, h4 .x5 (by decide), h3 .x5, h2 .x5 (by decide), h1 .x5 (by decide), hu0, bv64_add]; dsimp only [BlockApplyMem.prodPtr, BlockApplyMem.tmpBPtr, BlockApplyCfg.offProd, BlockApplyCfg.offTmpB]; congr 1; omega
  have hu8 : c8.getReg .x7 = BitVec.ofNat 64 (m.accPtr c) := by rw [u8, h7 .x7, hu6, h7 .x6, h6 .x6 (by decide), h5 .x6, h4 .x6 (by decide), h3 .x6, h2 .x6 (by decide), hu1, bv64_add]; dsimp only [BlockApplyMem.accPtr, BlockApplyMem.prodPtr, BlockApplyCfg.offAcc, BlockApplyCfg.offProd]; congr 1; omega
  have hu10 : c10.getReg .x7 = BitVec.ofNat 64 (m.btmpPtr c) := by rw [u10, h9 .x7, hu8, h9 .x6, h8 .x6 (by decide), h7 .x6, h6 .x6 (by decide), h5 .x6, h4 .x6 (by decide), h3 .x6, h2 .x6 (by decide), hu1, bv64_add]; dsimp only [BlockApplyMem.btmpPtr, BlockApplyMem.accPtr, BlockApplyCfg.offBtmp, BlockApplyCfg.offAcc]; congr 1; omega
  have hm_b : MemOnlyIn b9 c12 (m.scratch_ptr + 112) (m.scratch_ptr + 152) := fun a ha hd => by
    rw [show rdW c12 a = rdW c11 a by unfold rdW MachineState.getMem; rw [mc12], nw11 a ha (by omega),
        show rdW c10 a = rdW c9 a by unfold rdW MachineState.getMem; rw [mc10], nw9 a ha (by omega),
        show rdW c8 a = rdW c7 a by unfold rdW MachineState.getMem; rw [mc8], nw7 a ha (by omega),
        show rdW c6 a = rdW c5 a by unfold rdW MachineState.getMem; rw [mc6], nw5 a ha (by omega),
        show rdW c4 a = rdW c3 a by unfold rdW MachineState.getMem; rw [mc4], nw3 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [mc2, mc1, mc0]
  have hm_all : MemOnlyIn s0 c12 m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords) :=
    (hm_p1.mono le_rfl (by omega)).trans (((MemOnlyIn.of_mem_eq hnb9 _ _).trans hm_b).mono (by omega) (by omega))
  have hcs_c : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 → c12.getReg r = b9.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x24 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (h12 r hne.2.2.2).trans ((h11 r).trans ((h10 r hne.2.2.1).trans ((h9 r).trans ((h8 r hne.2.2.1).trans ((h7 r).trans ((h6 r hne.2.2.1).trans ((h5 r).trans ((h4 r hne.2.2.1).trans ((h3 r).trans ((h2 r hne.2.2.1).trans ((h1 r hne.2.1).trans (h0 r hne.1))))))))))))
  have hrun := ((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo (((((((((s0'.thenDo s1').thenDo s2').thenDo s3').thenDo s4').thenDo s5').thenDo s6').thenDo s7').thenDo s8').thenDo s9')).thenDo ((((((((((((t0.thenDo t1).thenDo t2).thenDo t3).thenDo t4).thenDo t5).thenDo t6).thenDo t7).thenDo t8).thenDo t9).thenDo t10).thenDo t11).thenDo t12)
  refine ⟨c12, hrun, by rw [p_12],
    ⟨(hcs_c .x8 (by decide)).trans ((f9 .x8 (by decide)).trans ((f8 .x8 (by decide)).trans ((f7 .x8 (by decide)).trans ((f6 .x8 (by decide)).trans ((f5 .x8 (by decide)).trans ((f4 .x8 (by decide)).trans ((f3 .x8 (by decide)).trans ((f2 .x8 (by decide)).trans ((f1 .x8 (by decide)).trans ((f0 .x8 (by decide)).trans hx8_3)))))))))),
     (hcs_c .x9 (by decide)).trans hb9_9,
     (hcs_c .x18 (by decide)).trans ((f9 .x18 (by decide)).trans ((f8 .x18 (by decide)).trans ((f7 .x18 (by decide)).trans ((f6 .x18 (by decide)).trans ((f5 .x18 (by decide)).trans ((f4 .x18 (by decide)).trans ((f3 .x18 (by decide)).trans ((f2 .x18 (by decide)).trans ((f1 .x18 (by decide)).trans hb0_18))))))))),
     (hcs_c .x19 (by decide)).trans ((f9 .x19 (by decide)).trans ((f8 .x19 (by decide)).trans ((f7 .x19 (by decide)).trans ((f6 .x19 (by decide)).trans ((f5 .x19 (by decide)).trans ((f4 .x19 (by decide)).trans ((f3 .x19 (by decide)).trans ((f2 .x19 (by decide)).trans hb1_19)))))))),
     (hcs_c .x20 (by decide)).trans ((f9 .x20 (by decide)).trans ((f8 .x20 (by decide)).trans ((f7 .x20 (by decide)).trans ((f6 .x20 (by decide)).trans ((f5 .x20 (by decide)).trans ((f4 .x20 (by decide)).trans ((f3 .x20 (by decide)).trans hb2_20))))))),
     (hcs_c .x21 (by decide)).trans hb9_21,
     (hcs_c .x22 (by decide)).trans ((f9 .x22 (by decide)).trans ((f8 .x22 (by decide)).trans ((f7 .x22 (by decide)).trans ((f6 .x22 (by decide)).trans hb5_22)))),
     (hcs_c .x23 (by decide)).trans hb9_23,
     fun j hj => by
       rw [hm_b _ (by omega) (Or.inl (by omega)), show rdW b9 _ = rdW a1 _ by unfold rdW MachineState.getMem; rw [hnb9, hma31], hsv1 j hj]
       have hne : blSaveReg14 j ≠ .x5 := by
         have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
         rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
       exact g0 _ hne,
     by rw [show rdW c12 _ = rdW c11 _ by unfold rdW MachineState.getMem; rw [mc12], nw11 _ (by omega) (by omega), show rdW c10 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [mc10], nw9 _ (by omega) (by omega), show rdW c8 _ = rdW c7 _ by unfold rdW MachineState.getMem; rw [mc8], nw7 _ (by omega) (by omega), show rdW c6 _ = rdW c5 _ by unfold rdW MachineState.getMem; rw [mc6], nw5 _ (by omega) (by omega), show rdW c4 _ = rdW c3 _ by unfold rdW MachineState.getMem; rw [mc4], e3, u2]; rfl,
     by rw [show rdW c12 _ = rdW c11 _ by unfold rdW MachineState.getMem; rw [mc12], nw11 _ (by omega) (by omega), show rdW c10 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [mc10], nw9 _ (by omega) (by omega), show rdW c8 _ = rdW c7 _ by unfold rdW MachineState.getMem; rw [mc8], nw7 _ (by omega) (by omega), show rdW c6 _ = rdW c5 _ by unfold rdW MachineState.getMem; rw [mc6], e5, hu4],
     by rw [show rdW c12 _ = rdW c11 _ by unfold rdW MachineState.getMem; rw [mc12], nw11 _ (by omega) (by omega), show rdW c10 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [mc10], nw9 _ (by omega) (by omega), show rdW c8 _ = rdW c7 _ by unfold rdW MachineState.getMem; rw [mc8], e7, hu6],
     by rw [show rdW c12 _ = rdW c11 _ by unfold rdW MachineState.getMem; rw [mc12], nw11 _ (by omega) (by omega), show rdW c10 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [mc10], e9, hu8],
     by rw [show rdW c12 _ = rdW c11 _ by unfold rdW MachineState.getMem; rw [mc12], e11, hu10],
     hm_all⟩, u12⟩

private theorem aw_inner_step {regions image base c m s0 st r col l}
    (ctx : AWCtx regions image base c m s0) (inv : AWInv c m s0 st)
    (hr : r < c.k) (hcol : col < c.d) (hl : l < c.k)
    (hpc : st.pc = pcAt (base + 53))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 r) (hx25 : st.getReg .x25 = BitVec.ofNat 64 col)
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 l)
    (hx27 : st.getReg .x27 = BitVec.ofNat 64 (m.wrowEntry c r 0))
    (hacc : ((getU st (m.accPtr c) c.L_p : Nat) : Int) % (2 ^ (64 * c.L_p) : Int) =
      (∑ i ∈ Finset.range l, getS s0 (m.wrowEntry c r i) c.L_W * getS s0 (m.bEntry c (c.a + i) col) c.L_B) % (2 ^ (64 * c.L_p) : Int)) :
    ∃ st' : State, GuardedRunsLe regions image st st' (awInnerCyc c) (awInnerCyc c) ∧
      st'.pc = pcAt (base + 53) ∧ AWInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 r ∧ st'.getReg .x25 = BitVec.ofNat 64 col ∧
      st'.getReg .x26 = BitVec.ofNat 64 (l + 1) ∧
      st'.getReg .x27 = BitVec.ofNat 64 (m.wrowEntry c r 0) ∧
      MemOnlyIn st st' m.tmpAPtr (m.btmpPtr c) ∧
      ((getU st' (m.accPtr c) c.L_p : Nat) : Int) % (2 ^ (64 * c.L_p) : Int) =
        (∑ i ∈ Finset.range (l + 1), getS s0 (m.wrowEntry c r i) c.L_W * getS s0 (m.bEntry c (c.a + i) col) c.L_B) % (2 ^ (64 * c.L_p) : Int) := by
  have hk_b : c.k ≤ 2 ^ 16 := by have := ctx.hc.hak; have := ctx.hc.hn_bound; omega
  have hd_b := ctx.hc.hd_bound; have hLm_b := ctx.hc.hLm_bound
  have hLB_le : c.L_B ≤ c.L_m := le_max_left _ _; have hLW_le : c.L_W ≤ c.L_m := le_max_right _ _
  have hLm_pos : 0 < c.L_m := by have := ctx.hc.hLB_pos; omega
  have hlLW : l * c.L_W < 2 ^ 61 := by nlinarith
  have hcolLB : col * c.L_B < 2 ^ 61 := by nlinarith
  have htmpA_buf : BufOk regions image m.tmpAPtr c.L_m true := ctx.hm.hscr.sub (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega)
  have htmpB_buf : BufOk regions image (m.tmpBPtr c) c.L_m true := ctx.hm.hscr.sub (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp BlockApplyCfg.offTmpB; omega)
  have hprod_buf : BufOk regions image (m.prodPtr c) c.L_p true := ctx.hm.hscr.sub (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp BlockApplyCfg.offProd BlockApplyCfg.L_p; omega)
  have hacc_buf : BufOk regions image (m.accPtr c) c.L_p true := ctx.hm.hscr.sub (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp BlockApplyCfg.offAcc BlockApplyCfg.L_p; omega)
  have hw_buf : BufOk regions image (m.wrowEntry c r l) c.L_W false :=
    ctx.hm.hwrow.sub (by have : (r * c.k + l + 1) * c.L_W ≤ c.k * c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hr; rw [Nat.succ_mul] at this; omega); rw [Nat.succ_mul] at this; exact this)
  have hb_buf : BufOk regions image (m.bEntry c (c.a + l) col) c.L_B false :=
    (ctx.hm.hb.sub (by have : ((c.a + l) * c.d + col + 1) * c.L_B ≤ c.n * c.d * c.L_B := Nat.mul_le_mul_right c.L_B (by have : (c.a + l + 1) * c.d ≤ c.n * c.d := Nat.mul_le_mul_right c.d (by have := ctx.hc.hak; omega); rw [Nat.succ_mul] at this; omega); rw [Nat.succ_mul] at this; exact this)).toRead
  -- Step 1: biSignExt(tmpA, W_row[r, l], L_W, L_m) (53..60)
  have hlt_lk : (st.getReg .x26).toNat < (st.getReg .x19).toNat := by rw [hx26, inv.hs3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hl
  obtain ⟨a0, r0, p0, m0, g0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_in (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_lk
  obtain ⟨a1, r1, p1, m1, v1, g1⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_in (k := 1) (by decide) rfl (by omega) p0) p0 ctx.hm.hdesc (by decide) ((g0 .x8).trans inv.hs0) (by decide) (by decide)
  obtain ⟨a2, r2, p2, m2, v2, g2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_in (k := 2) (by decide) rfl (by omega) p1) p1 (by decide)
  obtain ⟨a3, r3, p3, m3, v3, g3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_in (k := 3) (by decide) rfl (by omega) p2) p2 (by decide)
  obtain ⟨a4, r4, p4, m4, v4, g4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_in (k := 4) (by decide) rfl (by omega) p3) p3 (by decide)
  obtain ⟨a5, r5, p5, m5, v5, g5⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_in (k := 5) (by decide) rfl (by omega) p4) p4 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9).trans inv.hs1))))) (by decide) (by decide)
  obtain ⟨a6, r6, p6, m6, v6, g6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_in (k := 6) (by decide) rfl (by omega) p5) p5 (by decide)
  obtain ⟨a7, r7, p7, m7, v7, g7⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_in (k := 7) (by decide) rfl (by omega) p6) p6 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hma7 : a7.mem = st.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans m0))))))
  have hv1 : a1.getReg .x12 = BitVec.ofNat 64 c.L_W := by rw [v1, show rdW a0 _ = rdW st _ by unfold rdW MachineState.getMem; rw [m0], inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.2.1
  have ha7_10 : a7.getReg .x10 = BitVec.ofNat 64 m.tmpAPtr := by rw [g7 .x10 (by decide), g6 .x10 (by decide), v5, show rdW a4 _ = rdW st _ by unfold rdW MachineState.getMem; rw [m4, m3, m2, m1, m0]]; exact inv.hp0
  have ha7_11 : a7.getReg .x11 = BitVec.ofNat 64 (m.wrowEntry c r l) := by
    rw [g7 .x11 (by decide), g6 .x11 (by decide), g5 .x11 (by decide), v4, g3 .x27 (by decide), g2 .x27 (by decide), g1 .x27 (by decide), g0 .x27, hx27, v3, v2, g1 .x26 (by decide), g0 .x26, hx26, hv1, bv64_mul_nat, slli3_eq_mul8' hlLW, bv64_add]
    dsimp only [BlockApplyMem.wrowEntry]; congr 1; ring
  have ha7_12 : a7.getReg .x12 = BitVec.ofNat 64 c.L_W := (g7 .x12 (by decide)).trans ((g6 .x12 (by decide)).trans ((g5 .x12 (by decide)).trans ((g4 .x12 (by decide)).trans ((g3 .x12 (by decide)).trans ((g2 .x12 (by decide)).trans hv1)))))
  have ha7_13 : a7.getReg .x13 = BitVec.ofNat 64 c.L_m := (g7 .x13 (by decide)).trans (v6.trans ((g5 .x21 (by decide)).trans ((g4 .x21 (by decide)).trans ((g3 .x21 (by decide)).trans ((g2 .x21 (by decide)).trans ((g1 .x21 (by decide)).trans ((g0 .x21).trans inv.hs5)))))))
  have hd_Aw : m.tmpAPtr = m.wrowEntry c r l ∨ m.tmpAPtr + 8 * c.L_m ≤ m.wrowEntry c r l ∨ m.wrowEntry c r l + 8 * c.L_W ≤ m.tmpAPtr := by
    right; have hle : (r * c.k + l + 1) * c.L_W ≤ c.k * c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hr; rw [Nat.succ_mul] at this; omega)
    rw [Nat.succ_mul] at hle; rcases ctx.hm.hd_sw with h | h <;> [left; right] <;> dsimp only [BlockApplyMem.tmpAPtr, BlockApplyMem.wrowEntry, BlockApplyCfg.scratchWords, BlockApplyCfg.offBtmp] at * <;> omega
  obtain ⟨u1, rse1, pu1, nt1, hm1, hse1⟩ := biSignExt_spec (ret := base + 61) ctx.sl_sext htmpA_buf hw_buf hd_Aw ctx.hc.hLW_pos hLW_le (by omega) (blRetLt ctx.hbase (by decide)) p7 (by rw [v7]) ha7_10 ha7_11 ha7_12 ha7_13
  have hcs1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = st.getReg reg := fun reg hreg h1 => by
    have hnt : IsNotTemp reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (nt1 reg hnt).trans ((g7 reg h1).trans ((g6 reg hne.2.2.2.2).trans ((g5 reg hne.2.1).trans ((g4 reg hne.2.2.1).trans ((g3 reg hne.1).trans ((g2 reg hne.1).trans ((g1 reg hne.2.2.2.1).trans (g0 reg))))))))
  have hmem1 : MemOnlyIn st u1 m.tmpAPtr (m.tmpAPtr + 8 * c.L_m) := (MemOnlyIn.of_mem_eq hma7 _ _).trans hm1
  have inv1 : AWInv c m s0 u1 := inv.preserve ctx hmem1 (by unfold BlockApplyMem.tmpAPtr; omega) (by unfold BlockApplyMem.tmpAPtr BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) (fun reg hr' h1 _ _ _ _ => hcs1 reg hr' h1)
  -- Step 2: biSignExt(tmpB, B[a+l, col], L_B, L_m) (61..69)
  obtain ⟨b0, s0', q0, n0, w0, f0⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_in (k := 8) (by decide) rfl (by omega) pu1) pu1 (by decide)
  obtain ⟨b1, s1', q1, n1, w1, f1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_in (k := 9) (by decide) rfl (by omega) q0) q0 (by decide)
  obtain ⟨b2, s2', q2, n2, w2, f2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_in (k := 10) (by decide) rfl (by omega) q1) q1 (by decide)
  obtain ⟨b3, s3', q3, n3, w3, f3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_in (k := 11) (by decide) rfl (by omega) q2) q2 (by decide)
  obtain ⟨b4, s4', q4, n4, w4, f4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_in (k := 12) (by decide) rfl (by omega) q3) q3 (by decide)
  obtain ⟨b5, s5', q5, n5, w5, f5⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_in (k := 13) (by decide) rfl (by omega) q4) q4 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans inv1.hs1))))) (by decide) (by decide)
  obtain ⟨b6, s6', q6, n6, w6, f6⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_in (k := 14) (by decide) rfl (by omega) q5) q5 (by decide)
  obtain ⟨b7, s7', q7, n7, w7, f7⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_in (k := 15) (by decide) rfl (by omega) q6) q6 (by decide)
  obtain ⟨b8, s8', q8, n8, w8, f8⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_in (k := 16) (by decide) rfl (by omega) q7) q7 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hmb8 : b8.mem = u1.mem := n8.trans (n7.trans (n6.trans (n5.trans (n4.trans (n3.trans (n2.trans (n1.trans n0)))))))
  have hb8_10 : b8.getReg .x10 = BitVec.ofNat 64 (m.tmpBPtr c) := by rw [f8 .x10 (by decide), f7 .x10 (by decide), f6 .x10 (by decide), w5, show rdW b4 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [n4, n3, n2, n1, n0]]; exact inv1.hp1
  have hb8_11 : b8.getReg .x11 = BitVec.ofNat 64 (m.bEntry c (c.a + l) col) := by
    rw [f8 .x11 (by decide), f7 .x11 (by decide), f6 .x11 (by decide), f5 .x11 (by decide), w4, f3 .x23 (by decide), f2 .x23 (by decide), f1 .x23 (by decide), f0 .x23 (by decide), inv1.hs7, w3, f2 .x5 (by decide), f1 .x5 (by decide), w0, hcs1 .x26 (by decide) (by decide), hx26, inv1.hs6, w2, w1, f0 .x25 (by decide), hcs1 .x25 (by decide) (by decide), hx25, f0 .x20 (by decide), inv1.hs4, bv64_mul_nat, bv64_mul_nat, slli3_eq_mul8' hcolLB, bv64_add, bv64_add]
    dsimp only [BlockApplyMem.bEntry, BlockApplyMem.bBlkPtr]; congr 1; ring
  have hb8_12 : b8.getReg .x12 = BitVec.ofNat 64 c.L_B := (f8 .x12 (by decide)).trans ((f7 .x12 (by decide)).trans (w6.trans ((f5 .x20 (by decide)).trans ((f4 .x20 (by decide)).trans ((f3 .x20 (by decide)).trans ((f2 .x20 (by decide)).trans ((f1 .x20 (by decide)).trans ((f0 .x20 (by decide)).trans inv1.hs4))))))))
  have hb8_13 : b8.getReg .x13 = BitVec.ofNat 64 c.L_m := (f8 .x13 (by decide)).trans (w7.trans ((f6 .x21 (by decide)).trans ((f5 .x21 (by decide)).trans ((f4 .x21 (by decide)).trans ((f3 .x21 (by decide)).trans ((f2 .x21 (by decide)).trans ((f1 .x21 (by decide)).trans ((f0 .x21 (by decide)).trans inv1.hs5))))))))
  have hd_Bb : m.tmpBPtr c = m.bEntry c (c.a + l) col ∨ m.tmpBPtr c + 8 * c.L_m ≤ m.bEntry c (c.a + l) col ∨ m.bEntry c (c.a + l) col + 8 * c.L_B ≤ m.tmpBPtr c := by
    right; have hle : ((c.a + l) * c.d + col + 1) * c.L_B ≤ c.n * c.d * c.L_B := Nat.mul_le_mul_right c.L_B (by have : (c.a + l + 1) * c.d ≤ c.n * c.d := Nat.mul_le_mul_right c.d (by have := ctx.hc.hak; omega); rw [Nat.succ_mul] at this; omega)
    rw [Nat.succ_mul] at hle; rcases ctx.hm.hd_bs with h | h <;> [right; left] <;> dsimp only [BlockApplyMem.tmpBPtr, BlockApplyMem.bEntry, BlockApplyCfg.offTmpB, BlockApplyCfg.scratchWords, BlockApplyCfg.offBtmp] at * <;> omega
  obtain ⟨u2, rse2, pu2, nt2, hm2, hse2⟩ := biSignExt_spec (ret := base + 70) ctx.sl_sext htmpB_buf hb_buf hd_Bb ctx.hc.hLB_pos hLB_le (by omega) (blRetLt ctx.hbase (by decide)) q8 (by rw [w8]) hb8_10 hb8_11 hb8_12 hb8_13
  have hcs2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = st.getReg reg := fun reg hreg h1 => by
    have hnt : IsNotTemp reg := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (nt2 reg hnt).trans ((f8 reg h1).trans ((f7 reg hne.2.2.2.2.2).trans ((f6 reg hne.2.2.2.2.1).trans ((f5 reg hne.2.2.1).trans ((f4 reg hne.2.2.2.1).trans ((f3 reg hne.1).trans ((f2 reg hne.2.1).trans ((f1 reg hne.2.1).trans ((f0 reg hne.1).trans (hcs1 reg hreg h1))))))))))
  have hmem2 : MemOnlyIn u1 u2 (m.tmpBPtr c) (m.tmpBPtr c + 8 * c.L_m) := (MemOnlyIn.of_mem_eq hmb8 _ _).trans hm2
  have inv2 : AWInv c m s0 u2 := inv1.preserve ctx hmem2 (by unfold BlockApplyMem.tmpBPtr BlockApplyCfg.offTmpB; omega) (by unfold BlockApplyMem.tmpBPtr BlockApplyCfg.offTmpB BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) (fun reg hr' h1 _ _ _ _ => (hcs2 reg hr' h1).trans (hcs1 reg hr' h1).symm)
  -- Step 3: biMulS(prod, tmpA, tmpB, L_m) (70..74)
  obtain ⟨c0, t0, p_0, mc0, x0, h0⟩ := step_ld_off (i := 16) (fetch_sub ctx.sl_in (k := 17) (by decide) rfl (by omega) pu2) pu2 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) inv2.hs1 (by decide) (by decide)
  obtain ⟨c1, t1, p_1, mc1, x1, h1⟩ := step_ld_off (i := 14) (fetch_sub ctx.sl_in (k := 18) (by decide) rfl (by omega) p_0) p_0 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((h0 .x9 (by decide)).trans inv2.hs1) (by decide) (by decide)
  obtain ⟨c2, t2, p_2, mc2, x2, h2⟩ := step_ld_off (i := 15) (fetch_sub ctx.sl_in (k := 19) (by decide) rfl (by omega) p_1) p_1 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((h1 .x9 (by decide)).trans ((h0 .x9 (by decide)).trans inv2.hs1)) (by decide) (by decide)
  obtain ⟨c3, t3, p_3, mc3, x3, h3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_in (k := 20) (by decide) rfl (by omega) p_2) p_2 (by decide)
  obtain ⟨c4, t4, p_4, mc4, x4, h4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_in (k := 21) (by decide) rfl (by omega) p_3) p_3 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hmc4 : c4.mem = u2.mem := mc4.trans (mc3.trans (mc2.trans (mc1.trans mc0)))
  obtain ⟨u3, rmul, pu3, hmp3, hm3, hmul_eq⟩ := biMulS_spec (ret := base + 75) ctx.sl_muls hprod_buf htmpA_buf.toRead htmpB_buf.toRead
    (Or.inr (by unfold BlockApplyMem.prodPtr BlockApplyMem.tmpAPtr BlockApplyCfg.offProd; omega))
    (Or.inr (by unfold BlockApplyMem.prodPtr BlockApplyMem.tmpBPtr BlockApplyCfg.offProd BlockApplyCfg.offTmpB; omega))
    hLm_pos (by omega) (blRetLt ctx.hbase (by decide)) p_4 (by rw [x4])
    (by rw [h4 .x10 (by decide), h3 .x10 (by decide), h2 .x10 (by decide), h1 .x10 (by decide), x0]; exact inv2.hp2)
    (by rw [h4 .x11 (by decide), h3 .x11 (by decide), h2 .x11 (by decide), x1, show rdW c0 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [mc0]]; exact inv2.hp0)
    (by rw [h4 .x12 (by decide), h3 .x12 (by decide), x2, show rdW c1 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [mc1, mc0]]; exact inv2.hp1)
    ((h4 .x13 (by decide)).trans (x3.trans ((h2 .x21 (by decide)).trans ((h1 .x21 (by decide)).trans ((h0 .x21 (by decide)).trans inv2.hs5)))))
  have hcs3 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u3.getReg reg = st.getReg reg := fun reg hreg h1' => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hmp3 reg (Or.inl hreg)).trans ((h4 reg h1').trans ((h3 reg hne.2.2.2).trans ((h2 reg hne.2.2.1).trans ((h1 reg hne.2.1).trans ((h0 reg hne.1).trans (hcs2 reg hreg h1'))))))
  have hmem3 : MemOnlyIn u2 u3 (m.prodPtr c) (m.prodPtr c + 16 * c.L_m) := (MemOnlyIn.of_mem_eq hmc4 _ _).trans hm3
  have inv3 : AWInv c m s0 u3 := inv2.preserve ctx hmem3 (by unfold BlockApplyMem.prodPtr BlockApplyCfg.offProd; omega) (by unfold BlockApplyMem.prodPtr BlockApplyCfg.offProd BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) (fun reg hr' h1' _ _ _ _ => (hcs3 reg hr' h1').trans (hcs2 reg hr' h1').symm)
  -- Step 4: biAdd(acc, acc, prod, 2*L_m) + l++ + jump (75..81)
  obtain ⟨d0, z0, q_0, md0, y0, k0⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_in (k := 22) (by decide) rfl (by omega) pu3) pu3 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) inv3.hs1 (by decide) (by decide)
  obtain ⟨d1, z1, q_1, md1, y1, k1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_in (k := 23) (by decide) rfl (by omega) q_0) q_0 (by decide)
  obtain ⟨d2, z2, q_2, md2, y2, k2⟩ := step_ld_off (i := 16) (fetch_sub ctx.sl_in (k := 24) (by decide) rfl (by omega) q_1) q_1 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((k1 .x9 (by decide)).trans ((k0 .x9 (by decide)).trans inv3.hs1)) (by decide) (by decide)
  obtain ⟨d3, z3, q_3, md3, y3, k3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_in (k := 25) (by decide) rfl (by omega) q_2) q_2 (by decide)
  obtain ⟨d4, z4, q_4, md4, y4, k4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_in (k := 26) (by decide) rfl (by omega) q_3) q_3 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hmd4 : d4.mem = u3.mem := md4.trans (md3.trans (md2.trans (md1.trans md0)))
  have hd4_10 : d4.getReg .x10 = BitVec.ofNat 64 (m.accPtr c) := by rw [k4 .x10 (by decide), k3 .x10 (by decide), k2 .x10 (by decide), k1 .x10 (by decide), y0]; exact inv3.hp3
  have hd4_11 : d4.getReg .x11 = BitVec.ofNat 64 (m.accPtr c) := by rw [k4 .x11 (by decide), k3 .x11 (by decide), k2 .x11 (by decide), y1, y0]; exact inv3.hp3
  have hd4_12 : d4.getReg .x12 = BitVec.ofNat 64 (m.prodPtr c) := by rw [k4 .x12 (by decide), k3 .x12 (by decide), y2, show rdW d1 _ = rdW u3 _ by unfold rdW MachineState.getMem; rw [md1, md0]]; exact inv3.hp2
  have hd4_13 : d4.getReg .x13 = BitVec.ofNat 64 c.L_p := by rw [k4 .x13 (by decide), y3, k2 .x21 (by decide), k1 .x21 (by decide), k0 .x21 (by decide), inv3.hs5, slli1_eq_mul2' (by omega)]
  obtain ⟨u4, radd, pu4, hcs4', hm4, _, hadd_eq⟩ := biAdd_spec (ret := base + 80) ctx.sl_add hacc_buf hacc_buf.toRead hprod_buf.toRead
    (Or.inl rfl) (Or.inr (Or.inr (by unfold BlockApplyMem.accPtr BlockApplyMem.prodPtr BlockApplyCfg.offAcc BlockApplyCfg.offProd BlockApplyCfg.L_p; omega)))
    (by unfold BlockApplyCfg.L_p; omega) (blRetLt ctx.hbase (by decide)) q_4 (by rw [y4]) hd4_10 hd4_11 hd4_12 hd4_13
  have hcs4 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u4.getReg reg = st.getReg reg := fun reg hreg h1' => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hcs4' reg hreg).trans ((k4 reg h1').trans ((k3 reg hne.2.2.2).trans ((k2 reg hne.2.2.1).trans ((k1 reg hne.2.1).trans ((k0 reg hne.1).trans (hcs3 reg hreg h1'))))))
  obtain ⟨u5, ru5, pu5, mu5, vu5, gu5⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_in (k := 27) (by decide) rfl (by omega) pu4) pu4 (by decide) ((hcs4 .x26 (by decide) (by decide)).trans hx26) (by decide)
  obtain ⟨u6, ru6, pu6, mu6, gu6⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_in (k := 28) (by decide) rfl (by omega) pu5) pu5 (blPcAtJl base (by omega) (by decide) (by decide))
  have hmem4 : MemOnlyIn u3 u6 (m.accPtr c) (m.accPtr c + 8 * c.L_p) := ((MemOnlyIn.of_mem_eq hmd4 _ _).trans hm4).trans (MemOnlyIn.of_mem_eq (mu6.trans mu5) _ _)
  have hmem_tot : MemOnlyIn st u6 m.tmpAPtr (m.btmpPtr c) :=
    (hmem1.mono le_rfl (by unfold BlockApplyMem.tmpAPtr BlockApplyMem.btmpPtr BlockApplyCfg.offBtmp; omega)).trans
    ((hmem2.mono (by unfold BlockApplyMem.tmpAPtr BlockApplyMem.tmpBPtr BlockApplyCfg.offTmpB; omega) (by unfold BlockApplyMem.tmpBPtr BlockApplyMem.btmpPtr BlockApplyCfg.offTmpB BlockApplyCfg.offBtmp; omega)).trans
    ((hmem3.mono (by unfold BlockApplyMem.tmpAPtr BlockApplyMem.prodPtr BlockApplyCfg.offProd; omega) (by unfold BlockApplyMem.prodPtr BlockApplyMem.btmpPtr BlockApplyCfg.offProd BlockApplyCfg.offBtmp; omega)).trans
    (hmem4.mono (by unfold BlockApplyMem.tmpAPtr BlockApplyMem.accPtr BlockApplyCfg.offAcc; omega) (by unfold BlockApplyMem.accPtr BlockApplyMem.btmpPtr BlockApplyCfg.offAcc BlockApplyCfg.offBtmp BlockApplyCfg.L_p; omega))))
  have hrun := (((((((GuardedRunsLe.of_exact (((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).thenDo rse1).thenDo
    (GuardedRunsLe.of_exact ((((((((s0'.thenDo s1').thenDo s2').thenDo s3').thenDo s4').thenDo s5').thenDo s6').thenDo s7').thenDo s8'))).thenDo rse2).thenDo
    (GuardedRunsLe.of_exact ((((t0.thenDo t1).thenDo t2).thenDo t3).thenDo t4))).thenDo rmul).thenDo
    (GuardedRunsLe.of_exact ((((z0.thenDo z1).thenDo z2).thenDo z3).thenDo z4))).thenDo radd |>.thenDo (GuardedRunsLe.of_exact (ru5.thenDo ru6))
  have hlm_le : c.L_m * (13 + 19 * c.L_m) ≤ c.L_m * (13 + 21 * c.L_m) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨u6, hrun.mono (by unfold awInnerCyc BlockApplyCfg.L_p; omega) (by unfold awInnerCyc BlockApplyCfg.L_p; omega), pu6,
    inv.preserve ctx hmem_tot (by unfold BlockApplyMem.tmpAPtr; omega) (by unfold BlockApplyMem.btmpPtr BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) (fun reg hr' h1' _ _ h26 _ => (gu6 reg).trans ((gu5 reg h26).trans (hcs4 reg hr' h1'))),
    (gu6 .x24).trans ((gu5 .x24 (by decide)).trans ((hcs4 .x24 (by decide) (by decide)).trans hx24)),
    (gu6 .x25).trans ((gu5 .x25 (by decide)).trans ((hcs4 .x25 (by decide) (by decide)).trans hx25)),
    (gu6 .x26).trans vu5,
    (gu6 .x27).trans ((gu5 .x27 (by decide)).trans ((hcs4 .x27 (by decide) (by decide)).trans hx27)),
    hmem_tot, ?_⟩
  have hA_val : getS c4 m.tmpAPtr c.L_m = getS s0 (m.wrowEntry c r l) c.L_W := by
    have h1 : getS c4 m.tmpAPtr c.L_m = getS u1 m.tmpAPtr c.L_m :=
      getS_congr_ptr fun w hw => by
        rw [show rdW c4 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmc4]]
        exact hmem2 _ (by have := htmpA_buf.lt_pow64; omega) (Or.inl (by unfold BlockApplyMem.tmpAPtr BlockApplyMem.tmpBPtr BlockApplyCfg.offTmpB; omega))
    rw [h1, hse1]
    exact getS_congr_ptr fun w hw => by
      rw [show rdW a7 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma7]]
      have hidx : (r * c.k + l) * c.L_W + w < c.k * c.k * c.L_W := by
        have : (r * c.k + l + 1) * c.L_W ≤ c.k * c.k * c.L_W := Nat.mul_le_mul_right c.L_W (by have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hr; rw [Nat.succ_mul] at this; omega)
        rw [Nat.succ_mul] at this; omega
      unfold BlockApplyMem.wrowEntry; rw [show m.wrow_ptr + 8 * ((r * c.k + l) * c.L_W) + 8 * w = m.wrow_ptr + 8 * ((r * c.k + l) * c.L_W + w) by omega]
      exact inv.w_rdW ctx hidx
  have hB_val : getS c4 (m.tmpBPtr c) c.L_m = getS s0 (m.bEntry c (c.a + l) col) c.L_B := by
    have h1 : getS c4 (m.tmpBPtr c) c.L_m = getS u2 (m.tmpBPtr c) c.L_m := getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc4]
    rw [h1, hse2]
    exact getS_congr_ptr fun w hw => by
      rw [show rdW b8 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmb8]]
      have hidx : ((c.a + l) * c.d + col) * c.L_B + w < c.n * c.d * c.L_B := by
        have : ((c.a + l) * c.d + col + 1) * c.L_B ≤ c.n * c.d * c.L_B := Nat.mul_le_mul_right c.L_B (by have : (c.a + l + 1) * c.d ≤ c.n * c.d := Nat.mul_le_mul_right c.d (by have := ctx.hc.hak; omega); rw [Nat.succ_mul] at this; omega)
        rw [Nat.succ_mul] at this; omega
      unfold BlockApplyMem.bEntry; rw [show m.b_ptr + 8 * (((c.a + l) * c.d + col) * c.L_B) + 8 * w = m.b_ptr + 8 * (((c.a + l) * c.d + col) * c.L_B + w) by omega]
      exact inv1.b_rdW ctx hidx
  have hprod_val : getS d4 (m.prodPtr c) c.L_p = getS s0 (m.wrowEntry c r l) c.L_W * getS s0 (m.bEntry c (c.a + l) col) c.L_B := by
    rw [show getS d4 (m.prodPtr c) c.L_p = getS u3 (m.prodPtr c) c.L_p from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4], hmul_eq, hA_val, hB_val]
  have hacc_d4 : getU d4 (m.accPtr c) c.L_p = getU st (m.accPtr c) c.L_p := getU_congr fun w hw => by
    rw [show rdW d4 _ = rdW u3 _ by unfold rdW MachineState.getMem; rw [hmd4],
        hmem3 _ (by have := hacc_buf.lt_pow64; omega) (Or.inr (by unfold BlockApplyMem.accPtr BlockApplyMem.prodPtr BlockApplyCfg.offAcc BlockApplyCfg.offProd; omega)),
        hmem2 _ (by have := hacc_buf.lt_pow64; omega) (Or.inr (by unfold BlockApplyMem.accPtr BlockApplyMem.tmpBPtr BlockApplyCfg.offAcc BlockApplyCfg.offTmpB; omega)),
        hmem1 _ (by have := hacc_buf.lt_pow64; omega) (Or.inr (by unfold BlockApplyMem.accPtr BlockApplyMem.tmpAPtr BlockApplyCfg.offAcc; omega))]
  have hacc_u6 : getU u6 (m.accPtr c) c.L_p = getU u4 (m.accPtr c) c.L_p := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [mu6, mu5]
  have hadd_i : ((getU u6 (m.accPtr c) c.L_p : Nat) : Int) + ((u4.getReg .x10).toNat : Int) * (2 ^ (64 * c.L_p) : Int) =
      ((getU st (m.accPtr c) c.L_p : Nat) : Int) + ((getU d4 (m.prodPtr c) c.L_p : Nat) : Int) := by
    rw [hacc_u6, ← hacc_d4]
    have hc := congrArg (Nat.cast (R := Int)) hadd_eq
    push_cast at hc; exact hc
  have hmod1 : ((getU u6 (m.accPtr c) c.L_p : Nat) : Int) % (2 ^ (64 * c.L_p) : Int) =
      (((getU st (m.accPtr c) c.L_p : Nat) : Int) + ((getU d4 (m.prodPtr c) c.L_p : Nat) : Int)) % (2 ^ (64 * c.L_p) : Int) := by
    rw [← hadd_i, Int.add_mul_emod_self_right]
  rw [hmod1, Int.add_emod, hacc, ← getS_modEq_getU d4 (m.prodPtr c) c.L_p, Int.emod_emod, hprod_val, ← Int.add_emod, Finset.sum_range_succ]

private theorem aw_col_step {regions image base c m s0 st r col}
    (ctx : AWCtx regions image base c m s0) (inv : AWInv c m s0 st)
    (hr : r < c.k) (hcol : col < c.d)
    (hpc : st.pc = pcAt (base + 48))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 r) (hx25 : st.getReg .x25 = BitVec.ofNat 64 col)
    (hx27 : st.getReg .x27 = BitVec.ofNat 64 (m.wrowEntry c r 0)) :
    ∃ st' : State, GuardedRunsLe regions image st st' (awColCyc c) (awColCyc c) ∧
      st'.pc = pcAt (base + 48) ∧ AWInv c m s0 st' ∧
      st'.getReg .x24 = BitVec.ofNat 64 r ∧ st'.getReg .x25 = BitVec.ofNat 64 (col + 1) ∧
      st'.getReg .x27 = BitVec.ofNat 64 (m.wrowEntry c r 0) ∧
      MemExcept st st' (fun a => InRange a m.tmpAPtr (m.btmpPtr c) ∨ InRange a (m.btmpEntry c r col) (m.btmpEntry c r col + 8 * c.L_B)) ∧
      ((getU st' (m.btmpEntry c r col) c.L_B : Nat) : Int) % (2 ^ (64 * c.L_B) : Int) =
        (∑ l : Fin c.k, getS s0 (m.wrowEntry c r l.val) c.L_W * getS s0 (m.bEntry c (c.a + l.val) col) c.L_B) % (2 ^ (64 * c.L_B) : Int) := by
  have hd_b := ctx.hc.hd_bound; have hLm_b := ctx.hc.hLm_bound
  have hLB_le : c.L_B ≤ c.L_m := le_max_left _ _
  have hcolLB : col * c.L_B < 2 ^ 61 := by nlinarith
  have hacc_buf : BufOk regions image (m.accPtr c) c.L_p true := ctx.hm.hscr.sub (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp BlockApplyCfg.offAcc BlockApplyCfg.L_p; omega)
  have hbt_idx : (r * c.d + col + 1) * c.L_B ≤ c.k * c.d * c.L_B :=
    Nat.mul_le_mul_right c.L_B (by have : (r + 1) * c.d ≤ c.k * c.d := Nat.mul_le_mul_right c.d hr; rw [Nat.succ_mul] at this; omega)
  have hbt_buf : BufOk regions image (m.btmpEntry c r col) c.L_B true :=
    (ctx.hm.hscr.sub (by unfold BlockApplyCfg.scratchWords; exact le_rfl)).sub (by rw [Nat.succ_mul] at hbt_idx; exact hbt_idx)
  have hlt_cd : (st.getReg .x25).toNat < (st.getReg .x18).toNat := by rw [hx25, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hcol
  obtain ⟨a0, r0, p0, m0, g0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_om (k := 8) (by decide) rfl (by omega) hpc) hpc hlt_cd
  obtain ⟨a1, r1, p1, m1, v1, g1⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_om (k := 9) (by decide) rfl (by omega) p0) p0 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((g0 .x9).trans inv.hs1) (by decide) (by decide)
  obtain ⟨a2, r2, p2, m2, v2, g2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_om (k := 10) (by decide) rfl (by omega) p1) p1 (by decide)
  obtain ⟨a3, r3, p3, m3, v3, g3⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_om (k := 11) (by decide) rfl (by omega) p2) p2 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hma3 : a3.mem = st.mem := m3.trans (m2.trans (m1.trans m0))
  obtain ⟨a4, rz, pa4, nt4, hmz, hzero⟩ := biZero_spec (ret := base + 52) ctx.sl_zero hacc_buf (by unfold BlockApplyCfg.L_p; omega) (blRetLt ctx.hbase (by decide)) p3 (by rw [v3])
    (by rw [g3 .x10 (by decide), g2 .x10 (by decide), v1, show rdW a0 _ = rdW st _ by unfold rdW MachineState.getMem; rw [m0]]; exact inv.hp3)
    (by rw [g3 .x11 (by decide), v2, g1 .x21 (by decide), g0 .x21, inv.hs5, slli1_eq_mul2' (by omega)])
  have hcs4 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → a4.getReg reg = st.getReg reg := fun reg hr' h1 => by
    have hnt : IsNotTemp reg := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (nt4 reg hnt).trans ((g3 reg h1).trans ((g2 reg hne.2).trans ((g1 reg hne.1).trans (g0 reg))))
  obtain ⟨a5, r5, pa5, m5, v5, g5⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_om (k := 12) (by decide) rfl (by omega) pa4) pa4 (by decide)
  rw [sext12_zero] at v5
  have hm_pre : MemOnlyIn st a5 m.tmpAPtr (m.btmpPtr c) :=
    (((MemOnlyIn.of_mem_eq hma3 _ _).trans hmz).trans (MemOnlyIn.of_mem_eq m5 _ _)).mono
      (by unfold BlockApplyMem.tmpAPtr BlockApplyMem.accPtr BlockApplyCfg.offAcc; omega)
      (by unfold BlockApplyMem.accPtr BlockApplyMem.btmpPtr BlockApplyCfg.offAcc BlockApplyCfg.offBtmp BlockApplyCfg.L_p; omega)
  have inv5 : AWInv c m s0 a5 := inv.preserve ctx hm_pre (by unfold BlockApplyMem.tmpAPtr; omega) (by unfold BlockApplyMem.btmpPtr BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) (fun reg hr' h1 _ _ h26 _ => (g5 reg h26).trans (hcs4 reg hr' h1))
  let InInv : Nat → State → Prop := fun l u =>
    u.pc = pcAt (base + 53) ∧ AWInv c m s0 u ∧ u.getReg .x24 = BitVec.ofNat 64 r ∧
    u.getReg .x25 = BitVec.ofNat 64 col ∧ u.getReg .x26 = BitVec.ofNat 64 l ∧
    u.getReg .x27 = BitVec.ofNat 64 (m.wrowEntry c r 0) ∧
    ((getU u (m.accPtr c) c.L_p : Nat) : Int) % (2 ^ (64 * c.L_p) : Int) =
      (∑ i ∈ Finset.range l, getS s0 (m.wrowEntry c r i) c.L_W * getS s0 (m.bEntry c (c.a + i) col) c.L_B) % (2 ^ (64 * c.L_p) : Int)
  have hIn_step : ∀ l u, l < c.k → InInv l u →
      ∃ u', GuardedRunsLe regions image u u' (awInnerCyc c) (awInnerCyc c) ∧ MemOnlyIn u u' m.tmpAPtr (m.btmpPtr c) ∧ InInv (l + 1) u' := fun l u hl ⟨hp, iu, h24, h25, h26, h27, ha⟩ => by
    obtain ⟨u', ru', hp', iu', h24', h25', h26', h27', hmu', ha'⟩ := aw_inner_step ctx iu hr hcol hl hp h24 h25 h26 h27 ha
    exact ⟨u', ru', hmu', hp', iu', h24', h25', h26', h27', ha'⟩
  obtain ⟨u1, rin, hmin, hpu1, invu1, h24_1, h25_1, h26_1, h27_1, hacc_1⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b m.tmpAPtr (m.btmpPtr c))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) c.k hIn_step
      ⟨pa5, inv5, (g5 .x24 (by decide)).trans ((hcs4 .x24 (by decide) (by decide)).trans hx24),
       (g5 .x25 (by decide)).trans ((hcs4 .x25 (by decide) (by decide)).trans hx25), v5,
       (g5 .x27 (by decide)).trans ((hcs4 .x27 (by decide) (by decide)).trans hx27),
       by rw [show getU a5 _ _ = getU a4 _ _ from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [m5], hzero, Finset.range_zero, Finset.sum_empty]; rfl⟩
  -- Exit inner loop + copy low L_B limbs of acc to btmp[r, col] + col++ + jump (53 -> 82..92)
  obtain ⟨e0, re0, pe0, me0, ge0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_in (k := 0) (by decide) rfl (by omega) hpu1) hpu1 (by rw [h26_1, invu1.hs3]) (blPcAtBr base (by omega) (by decide) (by decide))
  obtain ⟨b0, t0, q0, n0, w0, f0⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 0) (by decide) rfl (by omega) pe0) pe0 (by decide)
  obtain ⟨b1, t1, q1, n1, w1, f1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 1) (by decide) rfl (by omega) q0) q0 (by decide)
  obtain ⟨b2, t2, q2, n2, w2, f2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 2) (by decide) rfl (by omega) q1) q1 (by decide)
  obtain ⟨b3, t3, q3, n3, w3, f3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 3) (by decide) rfl (by omega) q2) q2 (by decide)
  obtain ⟨b4, t4, q4, n4, w4, f4⟩ := step_ld_off (i := 18) (fetch_sub ctx.sl_sc (k := 4) (by decide) rfl (by omega) q3) q3 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans ((ge0 .x9).trans invu1.hs1))))) (by decide) (by decide)
  obtain ⟨b5, t5, q5, n5, w5, f5⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 5) (by decide) rfl (by omega) q4) q4 (by decide)
  obtain ⟨b6, t6, q6, n6, w6, f6⟩ := step_ld_off (i := 17) (fetch_sub ctx.sl_sc (k := 6) (by decide) rfl (by omega) q5) q5 ctx.hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((f5 .x9 (by decide)).trans ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans ((ge0 .x9).trans invu1.hs1))))))) (by decide) (by decide)
  obtain ⟨b7, t7, q7, n7, w7, f7⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 7) (by decide) rfl (by omega) q6) q6 (by decide)
  obtain ⟨b8, t8, q8, n8, w8, f8⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 8) (by decide) rfl (by omega) q7) q7 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hmb8 : b8.mem = u1.mem := n8.trans (n7.trans (n6.trans (n5.trans (n4.trans (n3.trans (n2.trans (n1.trans (n0.trans me0))))))))
  have hb8_10 : b8.getReg .x10 = BitVec.ofNat 64 (m.btmpEntry c r col) := by
    have hbtp : rdW b3 (m.scratch_ptr + 8 * 18) = BitVec.ofNat 64 (m.btmpPtr c) := by rw [show rdW b3 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [n3, n2, n1, n0, me0]]; exact invu1.hp4
    rw [f8 .x10 (by decide), f7 .x10 (by decide), f6 .x10 (by decide), w5, w4, hbtp, f4 .x5 (by decide), w3, f2 .x5 (by decide), f1 .x5 (by decide), w0, ge0 .x24, h24_1, ge0 .x22, invu1.hs6, w2, w1, f0 .x25 (by decide), ge0 .x25, h25_1, f0 .x20 (by decide), ge0 .x20, invu1.hs4, bv64_mul_nat, bv64_mul_nat, slli3_eq_mul8' hcolLB, bv64_add, bv64_add]
    dsimp only [BlockApplyMem.btmpEntry]; congr 1; ring
  have hb8_11 : b8.getReg .x11 = BitVec.ofNat 64 (m.accPtr c) := by
    rw [f8 .x11 (by decide), f7 .x11 (by decide), w6, show rdW b5 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [n5, n4, n3, n2, n1, n0, me0]]; exact invu1.hp3
  have hb8_12 : b8.getReg .x12 = BitVec.ofNat 64 c.L_B := by
    rw [f8 .x12 (by decide), w7, f6 .x20 (by decide), f5 .x20 (by decide), f4 .x20 (by decide), f3 .x20 (by decide), f2 .x20 (by decide), f1 .x20 (by decide), f0 .x20 (by decide), ge0 .x20, invu1.hs4]
  have hacc_lo : BufOk regions image (m.accPtr c) c.L_B false := (hacc_buf.sub (show 0 + c.L_B ≤ c.L_p by unfold BlockApplyCfg.L_p; omega)).toRead
  obtain ⟨u2, rcp, pu2, nt2, hmcp, hcp⟩ := biCopy_spec (ret := base + 91) ctx.sl_copy hbt_buf hacc_lo
    (Or.inr (Or.inr (by unfold BlockApplyMem.btmpEntry BlockApplyMem.btmpPtr BlockApplyMem.accPtr BlockApplyCfg.offBtmp BlockApplyCfg.offAcc; omega)))
    (by omega) (blRetLt ctx.hbase (by decide)) q8 (by rw [w8]) hb8_10 hb8_11 hb8_12
  have hcs_u2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = u1.getReg reg := fun reg hr' h1 => by
    have hnt : IsNotTemp reg := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (nt2 reg hnt).trans ((f8 reg h1).trans ((f7 reg hne.2.2.2.2).trans ((f6 reg hne.2.2.2.1).trans ((f5 reg hne.2.2.1).trans ((f4 reg hne.2.1).trans ((f3 reg hne.1).trans ((f2 reg hne.2.1).trans ((f1 reg hne.2.1).trans ((f0 reg hne.1).trans (ge0 reg))))))))))
  obtain ⟨u3, ru3, pu3, mu3, vu3, gu3⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 9) (by decide) rfl (by omega) pu2) pu2 (by decide) ((hcs_u2 .x25 (by decide) (by decide)).trans h25_1) (by decide)
  obtain ⟨u4, ru4, pu4, mu4, gu4⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 10) (by decide) rfl (by omega) pu3) pu3 (blPcAtJl base (by omega) (by decide) (by decide))
  have hm_bt : MemOnlyIn u1 u4 (m.btmpEntry c r col) (m.btmpEntry c r col + 8 * c.L_B) := ((MemOnlyIn.of_mem_eq hmb8 _ _).trans hmcp).trans (MemOnlyIn.of_mem_eq (mu4.trans mu3) _ _)
  have hrun_b := ((((((((re0.thenDo t0).thenDo t1).thenDo t2).thenDo t3).thenDo t4).thenDo t5).thenDo t6).thenDo t7).thenDo t8
  have hrun := (((((GuardedRunsLe.of_exact (((r0.thenDo r1).thenDo r2).thenDo r3)).thenDo rz).thenDo (GuardedRunsLe.of_exact r5)).thenDo rin).thenDo (GuardedRunsLe.of_exact hrun_b)).thenDo rcp |>.thenDo (GuardedRunsLe.of_exact (ru3.thenDo ru4))
  refine ⟨u4, hrun.mono (by unfold awColCyc BlockApplyCfg.L_p; omega) (by unfold awColCyc BlockApplyCfg.L_p; omega), pu4,
    invu1.preserve ctx hm_bt (by unfold BlockApplyMem.btmpEntry BlockApplyMem.btmpPtr BlockApplyCfg.offBtmp; omega) (by rw [Nat.succ_mul] at hbt_idx; unfold BlockApplyMem.btmpEntry BlockApplyMem.btmpPtr BlockApplyCfg.scratchWords; omega) (fun reg hr' h1 _ h25 _ _ => (gu4 reg).trans ((gu3 reg h25).trans (hcs_u2 reg hr' h1))),
    (gu4 .x24).trans ((gu3 .x24 (by decide)).trans ((hcs_u2 .x24 (by decide) (by decide)).trans h24_1)),
    (gu4 .x25).trans vu3,
    (gu4 .x27).trans ((gu3 .x27 (by decide)).trans ((hcs_u2 .x27 (by decide) (by decide)).trans h27_1)),
    (MemExcept.of_memOnlyIn (hm_pre.trans hmin) fun _ h1 h2 => Or.inl ⟨h1, h2⟩).trans (MemExcept.of_memOnlyIn hm_bt fun _ h1 h2 => Or.inr ⟨h1, h2⟩), ?_⟩
  have hcp_u : getU u4 (m.btmpEntry c r col) c.L_B = getU u1 (m.accPtr c) c.L_B :=
    getU_congr_ptr fun w hw => by rw [show rdW u4 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [mu4, mu3], hcp w hw, show rdW b8 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmb8]]
  have hdvd : (2 ^ (64 * c.L_B) : Int) ∣ (2 ^ (64 * c.L_p) : Int) := by
    refine ⟨(2 ^ (64 * (c.L_p - c.L_B)) : Int), ?_⟩
    rw [← pow_add, show 64 * c.L_B + 64 * (c.L_p - c.L_B) = 64 * c.L_p by unfold BlockApplyCfg.L_p; omega]
  have hsum_fin : (∑ i ∈ Finset.range c.k, getS s0 (m.wrowEntry c r i) c.L_W * getS s0 (m.bEntry c (c.a + i) col) c.L_B) =
      ∑ l : Fin c.k, getS s0 (m.wrowEntry c r l.val) c.L_W * getS s0 (m.bEntry c (c.a + l.val) col) c.L_B := by
    symm; exact Fin.sum_univ_eq_sum_range (fun i => getS s0 (m.wrowEntry c r i) c.L_W * getS s0 (m.bEntry c (c.a + i) col) c.L_B) c.k
  rw [hcp_u, getU_low_mod_eq (show c.L_B ≤ c.L_p by unfold BlockApplyCfg.L_p; omega), ← Int.emod_emod_of_dvd _ hdvd, hacc_1, Int.emod_emod_of_dvd _ hdvd, hsum_fin]

private theorem aw_row_step {regions image base c m s0 st r}
    (ctx : AWCtx regions image base c m s0) (inv : AWInv c m s0 st) (hr : r < c.k)
    (hpc : st.pc = pcAt (base + 40)) (hx24 : st.getReg .x24 = BitVec.ofNat 64 r) :
    ∃ st' : State, GuardedRunsLe regions image st st' (awRowCyc c) (awRowCyc c) ∧
      st'.pc = pcAt (base + 40) ∧ AWInv c m s0 st' ∧ st'.getReg .x24 = BitVec.ofNat 64 (r + 1) ∧
      MemExcept st st' (fun a => InRange a m.tmpAPtr (m.btmpPtr c) ∨ InRange a (m.btmpEntry c r 0) (m.btmpEntry c r 0 + 8 * (c.d * c.L_B))) ∧
      (∀ col : Fin c.d, ((getU st' (m.btmpEntry c r col.val) c.L_B : Nat) : Int) % (2 ^ (64 * c.L_B) : Int) =
        (∑ l : Fin c.k, getS s0 (m.wrowEntry c r l.val) c.L_W * getS s0 (m.bEntry c (c.a + l.val) col.val) c.L_B) % (2 ^ (64 * c.L_B) : Int)) := by
  have hk_b : c.k ≤ 2 ^ 16 := by have := ctx.hc.hak; have := ctx.hc.hn_bound; omega
  have hLW_b : c.L_W < 2 ^ 19 := by have := ctx.hc.hLm_bound; have : c.L_W ≤ c.L_m := le_max_right _ _; omega
  have hrkLW : r * (c.k * c.L_W) < 2 ^ 61 := by
    have : c.k * c.L_W < 2 ^ 36 := by nlinarith
    nlinarith
  have hlt_rk : (st.getReg .x24).toNat < (st.getReg .x19).toNat := by rw [hx24, inv.hs3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hr
  obtain ⟨a0, r0, p0, m0, g0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_om (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_rk
  obtain ⟨a1, r1, p1, m1, v1, g1⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_om (k := 1) (by decide) rfl (by omega) p0) p0 ctx.hm.hdesc (by decide) ((g0 .x8).trans inv.hs0) (by decide) (by decide)
  obtain ⟨a2, r2, p2, m2, v2, g2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_om (k := 2) (by decide) rfl (by omega) p1) p1 (by decide)
  obtain ⟨a3, r3, p3, m3, v3, g3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_om (k := 3) (by decide) rfl (by omega) p2) p2 (by decide)
  obtain ⟨a4, r4, p4, m4, v4, g4⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_om (k := 4) (by decide) rfl (by omega) p3) p3 (by decide)
  obtain ⟨a5, r5, p5, m5, v5, g5⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_om (k := 5) (by decide) rfl (by omega) p4) p4 ctx.hm.hdesc (by decide) ((g4 .x8 (by decide)).trans ((g3 .x8 (by decide)).trans ((g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans ((g0 .x8).trans inv.hs0))))) (by decide) (by decide)
  obtain ⟨a6, r6, p6, m6, v6, g6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_om (k := 6) (by decide) rfl (by omega) p5) p5 (by decide)
  obtain ⟨a7, r7, p7, m7, v7, g7⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_om (k := 7) (by decide) rfl (by omega) p6) p6 (by decide)
  rw [sext12_zero] at v7
  have hma7 : a7.mem = st.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans m0))))))
  have hx27_7 : a7.getReg .x27 = BitVec.ofNat 64 (m.wrowEntry c r 0) := by
    have hv1 : a1.getReg .x5 = BitVec.ofNat 64 c.L_W := by rw [v1, show rdW a0 _ = rdW st _ by unfold rdW MachineState.getMem; rw [m0], inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.2.1
    have hv5 : a5.getReg .x6 = BitVec.ofNat 64 m.wrow_ptr := by rw [v5, show rdW a4 _ = rdW st _ by unfold rdW MachineState.getMem; rw [m4, m3, m2, m1, m0], inv.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.2.2.2.2.1
    rw [g7 .x27 (by decide), v6, hv5, g5 .x5 (by decide), v4, v3, g2 .x24 (by decide), g1 .x24 (by decide), g0 .x24, hx24, v2, g1 .x19 (by decide), g0 .x19, inv.hs3, hv1, bv64_mul_nat, bv64_mul_nat, slli3_eq_mul8' hrkLW, bv64_add]
    dsimp only [BlockApplyMem.wrowEntry]; congr 1; ring
  have inv7 : AWInv c m s0 a7 := inv.preserve ctx (MemOnlyIn.of_mem_eq hma7 m.tmpAPtr m.tmpAPtr) (by unfold BlockApplyMem.tmpAPtr; omega) (by unfold BlockApplyMem.tmpAPtr BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) (fun reg hr' _ _ h25 _ h27 => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (g7 reg h25).trans ((g6 reg h27).trans ((g5 reg hne.2).trans ((g4 reg hne.1).trans ((g3 reg hne.1).trans ((g2 reg hne.1).trans ((g1 reg hne.1).trans (g0 reg))))))))
  let Prow : Nat → Prop := fun a => InRange a m.tmpAPtr (m.btmpPtr c) ∨ InRange a (m.btmpEntry c r 0) (m.btmpEntry c r 0 + 8 * (c.d * c.L_B))
  let ColInv : Nat → State → Prop := fun col u =>
    u.pc = pcAt (base + 48) ∧ AWInv c m s0 u ∧ u.getReg .x24 = BitVec.ofNat 64 r ∧
    u.getReg .x25 = BitVec.ofNat 64 col ∧ u.getReg .x27 = BitVec.ofNat 64 (m.wrowEntry c r 0) ∧
    ∀ col' < col, ((getU u (m.btmpEntry c r col') c.L_B : Nat) : Int) % (2 ^ (64 * c.L_B) : Int) =
      (∑ l : Fin c.k, getS s0 (m.wrowEntry c r l.val) c.L_W * getS s0 (m.bEntry c (c.a + l.val) col') c.L_B) % (2 ^ (64 * c.L_B) : Int)
  have hcol_step : ∀ col u, col < c.d → ColInv col u →
      ∃ u', GuardedRunsLe regions image u u' (awColCyc c) (awColCyc c) ∧ MemExcept u u' Prow ∧ ColInv (col + 1) u' := by
    intro col u hcol ⟨hp, iu, h24, h25, h27, hdone⟩
    obtain ⟨u', ru', hp', iu', h24', h25', h27', hmu', hval⟩ := aw_col_step ctx iu hr hcol hp h24 h25 h27
    have hsub : ∀ a, (InRange a m.tmpAPtr (m.btmpPtr c) ∨ InRange a (m.btmpEntry c r col) (m.btmpEntry c r col + 8 * c.L_B)) → Prow a := fun a h => by
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · right; have : (col + 1) * c.L_B ≤ c.d * c.L_B := Nat.mul_le_mul_right c.L_B hcol; rw [Nat.succ_mul] at this
        unfold BlockApplyMem.btmpEntry at *; exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨u', ru', hmu'.mono hsub, hp', iu', h24', h25', h27', fun col' hcol' => ?_⟩
    by_cases heq : col' = col
    · subst heq; exact hval
    · have hlt' : col' < col := by omega
      have hdisj : (r * c.d + col') * c.L_B + c.L_B ≤ (r * c.d + col) * c.L_B := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_B (by omega)
      have hbd : (r * c.d + col') * c.L_B + c.L_B ≤ c.k * c.d * c.L_B := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_B (by have : (r + 1) * c.d ≤ c.k * c.d := Nat.mul_le_mul_right c.d hr; rw [Nat.succ_mul] at this; omega)
      have hsame : getU u' (m.btmpEntry c r col') c.L_B = getU u (m.btmpEntry c r col') c.L_B :=
        getU_congr fun w hw => hmu'.rdW_eq (by have := ctx.hm.hscr.lt_pow64; unfold BlockApplyMem.btmpEntry BlockApplyMem.btmpPtr BlockApplyCfg.scratchWords at *; omega) (by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> unfold BlockApplyMem.btmpEntry BlockApplyMem.btmpPtr BlockApplyMem.tmpAPtr at * <;> omega)
      rw [hsame]; exact hdone col' hlt'
  obtain ⟨u1, rloop, hmloop, hpu1, invu1, h24_1, h25_1, _, hdone1⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b Prow) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) c.d hcol_step
      ⟨p7, inv7, (g7 .x24 (by decide)).trans ((g6 .x24 (by decide)).trans ((g5 .x24 (by decide)).trans ((g4 .x24 (by decide)).trans ((g3 .x24 (by decide)).trans ((g2 .x24 (by decide)).trans ((g1 .x24 (by decide)).trans ((g0 .x24).trans hx24))))))),
       v7, hx27_7, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨e0, re0, pe0, me0, ge0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_om (k := 8) (by decide) rfl (by omega) hpu1) hpu1 (by rw [h25_1, invu1.hs2]) (blPcAtBr base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, pe1, me1, ve1, ge1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 11) (by decide) rfl (by omega) pe0) pe0 (by decide) ((ge0 .x24).trans h24_1) (by decide)
  obtain ⟨e2, re2, pe2, me2, ge2⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 12) (by decide) rfl (by omega) pe1) pe1 (blPcAtJl base (by omega) (by decide) (by decide))
  have hme2 : e2.mem = u1.mem := me2.trans (me1.trans me0)
  have hrun_a := (((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)
  have hrun := ((GuardedRunsLe.of_exact hrun_a).thenDo rloop).thenDo (GuardedRunsLe.of_exact ((re0.thenDo re1).thenDo re2))
  refine ⟨e2, hrun.mono (by unfold awRowCyc; omega) (by unfold awRowCyc; omega), pe2,
    invu1.preserve ctx (MemOnlyIn.of_mem_eq hme2 m.tmpAPtr m.tmpAPtr) (by unfold BlockApplyMem.tmpAPtr; omega) (by unfold BlockApplyMem.tmpAPtr BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) (fun reg _ _ h24 _ _ _ => (ge2 reg).trans ((ge1 reg h24).trans (ge0 reg))),
    (ge2 .x24).trans ve1,
    ((MemExcept.of_mem_eq hma7 _).trans hmloop).trans (MemExcept.of_mem_eq hme2 _),
    fun col => by rw [show getU e2 _ _ = getU u1 _ _ from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2]]; exact hdone1 col.val col.isLt⟩

/-- Cast an integer `n × d` row-basis matrix into `ℝ`. -/
def castRect {n d : Nat} (B : Matrix (Fin n) (Fin d) ℤ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j => (B i j : ℝ)

private theorem castRect_mul {n d : Nat} (W : IntMat n) (B : Matrix (Fin n) (Fin d) ℤ) :
    castRect (W * B) = castBasis W * castRect B := by
  ext i j
  simp only [castRect, castBasis, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]

private theorem blockEmbed_mul_int_apply {n d k : Nat} (a : Nat) (hak : a + k ≤ n)
    (W : IntMat k) (B : Matrix (Fin n) (Fin d) ℤ) (i : Fin n) (col : Fin d) :
    (blockEmbed a hak W * B) i col =
      if hi : a ≤ i.val ∧ i.val < a + k then
        ∑ j : Fin k, W ⟨i.val - a, by omega⟩ j * B (blockIdx a hak j) col
      else B i col := by
  apply Int.cast_injective (α := ℝ)
  have h := blockEmbed_mul_rowBasis_apply a hak W (castRect B) i col
  have hl : ((blockEmbed a hak W * B) i col : ℝ) = (castBasis (blockEmbed a hak W) * castRect B) i col := by
    rw [← castRect_mul]; rfl
  rw [hl, h]
  split_ifs <;> simp only [castRect, Matrix.of_apply, Int.cast_sum, Int.cast_mul]

/-- **Master Relocatable Spec for `dualBlockApplyWrowCode` (260 instrs):**
Computes exact in-place sub-block update `B[a..a+k) := W_row * B[a..a+k)` on an `n × d` row-basis `B`:
- `readRowMajorRectMat sf m.b_ptr c.L_B c.n c.d = blockEmbed c.a hc.hak W_row * B₀`,
- Rows outside `[a, a+k)` are **strictly untouched** (`MemExcept s0 sf (m.ModRange c)`),
- Zero intermediate overflow bounds (only final entries of `W_row * B[a..a+k)` need to fit in `L_B` limbs),
- Preserves **`IsFullCalleeSaved`** (`sp` + all 13 `IsCalleeSaved`), zero stack, `JALR x0, ra, 0` return! -/
theorem dualBlockApplyWrow_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : BlockApplyCfg} {m : BlockApplyMem} {s0 : State}
    (hslice : SliceAt image base dualBlockApplyWrowCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBlockApplyWrowCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hB_fit : ∀ r : Fin c.k, ∀ col : Fin c.d,
      let val := ∑ l : Fin c.k, readRowMajorIntMat s0 m.wrow_ptr c.L_W c.k r l *
        readRowMajorRectMat s0 m.b_ptr c.L_B c.n c.d ⟨c.a + l.val, by have := hc.hak; omega⟩ col;
      -(2 ^ (64 * c.L_B - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_B - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (awTotalCyc c) (awTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      readRowMajorRectMat sf m.b_ptr c.L_B c.n c.d =
        blockEmbed c.a hc.hak (readRowMajorIntMat s0 m.wrow_ptr c.L_W c.k) *
          readRowMajorRectMat s0 m.b_ptr c.L_B c.n c.d := by
  have ctx : AWCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [dualBlockApplyWrowCode_length] at hbase; exact hbase⟩
  obtain ⟨p, rp, hp, inv0, hr0⟩ := aw_prologue ctx hpc hx10
  let RowInv : Nat → State → Prop := fun r u =>
    u.pc = pcAt (base + 40) ∧ AWInv c m s0 u ∧ u.getReg .x24 = BitVec.ofNat 64 r ∧
    ∀ r' < r, ∀ col : Fin c.d, ((getU u (m.btmpEntry c r' col.val) c.L_B : Nat) : Int) % (2 ^ (64 * c.L_B) : Int) =
      (∑ l : Fin c.k, getS s0 (m.wrowEntry c r' l.val) c.L_W * getS s0 (m.bEntry c (c.a + l.val) col.val) c.L_B) % (2 ^ (64 * c.L_B) : Int)
  have hstep : ∀ r u, r < c.k → RowInv r u →
      ∃ u', GuardedRunsLe regions image u u' (awRowCyc c) (awRowCyc c) ∧ True ∧ RowInv (r + 1) u' := by
    intro r u hr ⟨hpu, invu, hru, hdone⟩
    obtain ⟨u', ru', hpu', invu', hru', hmu', hrow⟩ := aw_row_step ctx invu hr hpu hru
    refine ⟨u', ru', trivial, hpu', invu', hru', fun r' hr' col => ?_⟩
    by_cases heq : r' = r
    · subst heq; exact hrow col
    · have hlt' : r' < r := by omega
      have hdisj : (r' * c.d + col.val + 1) * c.L_B ≤ (r * c.d) * c.L_B :=
        Nat.mul_le_mul_right c.L_B (by have : (r' + 1) * c.d ≤ r * c.d := Nat.mul_le_mul_right c.d hlt'; rw [Nat.succ_mul] at this; omega)
      have hbd : (r' * c.d + col.val + 1) * c.L_B ≤ c.k * c.d * c.L_B :=
        Nat.mul_le_mul_right c.L_B (by have : (r' + 1) * c.d ≤ c.k * c.d := Nat.mul_le_mul_right c.d (by omega); rw [Nat.succ_mul] at this; omega)
      rw [Nat.succ_mul] at hdisj hbd
      have hsame : getU u' (m.btmpEntry c r' col.val) c.L_B = getU u (m.btmpEntry c r' col.val) c.L_B :=
        getU_congr fun w hw => hmu'.rdW_eq (by have := hm.hscr.lt_pow64; unfold BlockApplyMem.btmpEntry BlockApplyMem.btmpPtr BlockApplyCfg.scratchWords at *; omega) (by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> unfold BlockApplyMem.btmpEntry BlockApplyMem.btmpPtr BlockApplyMem.tmpAPtr at * <;> simp only [Nat.add_zero] at * <;> omega)
      rw [hsame]; exact hdone r' hlt' col
  obtain ⟨pf, rloop, _, hpf, invf, hrf, hdone⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) c.k hstep
      ⟨hp, inv0, hr0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  -- Exit outer loop + copy btmp -> B[a..a+k) + epilogue (40 -> 95..114)
  obtain ⟨e0, re0, pe0, me0, ge0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_om (k := 0) (by decide) rfl (by omega) hpf) hpf (by rw [hrf, invf.hs3]) (blPcAtBr base (by omega) (by decide) (by decide))
  obtain ⟨c0, t0, q0, mc0, v0, f0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 13) (by decide) rfl (by omega) pe0) pe0 (by decide)
  obtain ⟨c1, t1, q1, mc1, v1, f1⟩ := step_ld_off (i := 18) (fetch_sub ctx.sl_sc (k := 14) (by decide) rfl (by omega) q0) q0 hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) ((f0 .x9 (by decide)).trans ((ge0 .x9).trans invf.hs1)) (by decide) (by decide)
  obtain ⟨c2, t2, q2, mc2, v2, f2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 15) (by decide) rfl (by omega) q1) q1 (by decide)
  obtain ⟨c3, t3, q3, mc3, v3, f3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 16) (by decide) rfl (by omega) q2) q2 (by decide)
  obtain ⟨c4, t4, q4, mc4, v4, f4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_sc (k := 17) (by decide) rfl (by omega) q3) q3 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hmc4 : c4.mem = pf.mem := mc4.trans (mc3.trans (mc2.trans (mc1.trans (mc0.trans me0))))
  have hblk_buf : BufOk regions image (m.bBlkPtr c) (c.k * c.d * c.L_B) true := by
    have hle : (c.a * c.d + c.k * c.d) * c.L_B ≤ c.n * c.d * c.L_B := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_B (Nat.mul_le_mul_right c.d hc.hak)
    rw [Nat.add_mul] at hle; exact hm.hb.sub hle
  have hbtmp_buf : BufOk regions image (m.btmpPtr c) (c.k * c.d * c.L_B) false :=
    (hm.hscr.sub (by unfold BlockApplyCfg.scratchWords; exact le_rfl)).toRead
  have hkdLB61 : c.k * c.d * c.L_B < 2 ^ 61 := by
    have : c.k ≤ 2 ^ 16 := by have := hc.hak; have := hc.hn_bound; omega
    have : c.L_B < 2 ^ 19 := by have := hc.hLm_bound; have : c.L_B ≤ c.L_m := le_max_left _ _; omega
    have : c.k * c.d ≤ 2 ^ 32 := by have := hc.hd_bound; nlinarith
    nlinarith
  have hd_copy : m.bBlkPtr c = m.btmpPtr c ∨ m.bBlkPtr c + 8 * (c.k * c.d * c.L_B) ≤ m.btmpPtr c ∨ m.btmpPtr c + 8 * (c.k * c.d * c.L_B) ≤ m.bBlkPtr c := by
    right; have hle : (c.a * c.d + c.k * c.d) * c.L_B ≤ c.n * c.d * c.L_B := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_B (Nat.mul_le_mul_right c.d hc.hak)
    rw [Nat.add_mul] at hle
    rcases hm.hd_bs with h | h
    · left; unfold BlockApplyMem.bBlkPtr BlockApplyMem.btmpPtr at *; omega
    · right; unfold BlockApplyMem.bBlkPtr BlockApplyMem.btmpPtr BlockApplyCfg.scratchWords at *; omega
  obtain ⟨c5, rcp, pc5, nt5, hmcp, hcp⟩ := biCopy_spec (ret := base + 100) ctx.sl_copy hblk_buf hbtmp_buf hd_copy hkdLB61 (blRetLt ctx.hbase (by decide)) q4 (by rw [v4])
    ((f4 .x10 (by decide)).trans ((f3 .x10 (by decide)).trans ((f2 .x10 (by decide)).trans ((f1 .x10 (by decide)).trans (v0.trans ((ge0 .x23).trans invf.hs7))))))
    (by rw [f4 .x11 (by decide), f3 .x11 (by decide), f2 .x11 (by decide), v1, show rdW c0 _ = rdW pf _ by unfold rdW MachineState.getMem; rw [mc0, me0]]; exact invf.hp4)
    (by rw [f4 .x12 (by decide), v3, v2, f1 .x19 (by decide), f0 .x19 (by decide), ge0 .x19, invf.hs3, f1 .x18 (by decide), f0 .x18 (by decide), ge0 .x18, invf.hs2, f2 .x20 (by decide), f1 .x20 (by decide), f0 .x20 (by decide), ge0 .x20, invf.hs4, bv64_mul_nat, bv64_mul_nat])
  have hx9_5 : c5.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := (nt5 .x9 (by decide)).trans ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans ((ge0 .x9).trans invf.hs1))))))
  have hsave5 : ∀ j < 14, rdW c5 (m.scratch_ptr + 8 * j) = s0.getReg (blSaveReg14 j) := fun j hj => by
    have hsw : 14 ≤ c.scratchWords := by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega
    have hle : (c.a * c.d + c.k * c.d) * c.L_B ≤ c.n * c.d * c.L_B := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_B (Nat.mul_le_mul_right c.d hc.hak)
    rw [Nat.add_mul] at hle
    rw [hmcp _ (by have := hm.hscr.lt_pow64; omega) (by rcases hm.hd_bs with h | h <;> [right; left] <;> unfold BlockApplyMem.bBlkPtr at * <;> omega),
        show rdW c4 _ = rdW pf _ by unfold rdW MachineState.getMem; rw [hmc4]]; exact invf.hsave j hj
  obtain ⟨sf, repi, psf, msf, hcs_sf⟩ := blEpilogue14_spec ctx.sl_epi hm.hscr.toRead (by unfold BlockApplyCfg.scratchWords BlockApplyCfg.offBtmp; omega) hret pc5 hx9_5 hsave5 hra
  have hmod_sf : MemExcept s0 sf (m.ModRange c) :=
    (MemExcept.of_memOnlyIn invf.hmod fun _ h1 h2 => Or.inr ⟨h1, h2⟩).trans
    (((MemExcept.of_mem_eq hmc4 _).trans (MemExcept.of_memOnlyIn hmcp fun _ h1 h2 => Or.inl ⟨h1, h2⟩)).trans (MemExcept.of_mem_eq msf _))
  have hrun := (((((GuardedRunsLe.of_exact rp).thenDo rloop).thenDo (GuardedRunsLe.of_exact (((((re0.thenDo t0).thenDo t1).thenDo t2).thenDo t3).thenDo t4))).thenDo rcp).thenDo (GuardedRunsLe.of_exact repi))
  refine ⟨sf, hrun.mono (by unfold awTotalCyc; omega) (by unfold awTotalCyc; omega), psf, hcs_sf, hmod_sf, ?_⟩
  ext i col
  rw [blockEmbed_mul_int_apply]
  by_cases hi : c.a ≤ i.val ∧ i.val < c.a + c.k
  · simp only [hi, readRowMajorRectMat, Matrix.of_apply]
    set r : Fin c.k := ⟨i.val - c.a, by omega⟩
    have hi_eq : i.val = c.a + r.val := by dsimp only [r]; omega
    have hget : getU sf (m.b_ptr + 8 * ((i.val * c.d + col.val) * c.L_B)) c.L_B = getU pf (m.btmpEntry c r.val col.val) c.L_B := by
      refine getU_congr_ptr fun w hw => ?_
      have hidx : (r.val * c.d + col.val) * c.L_B + w < c.k * c.d * c.L_B := by
        have : (r.val * c.d + col.val + 1) * c.L_B ≤ c.k * c.d * c.L_B := Nat.mul_le_mul_right c.L_B (by have : (r.val + 1) * c.d ≤ c.k * c.d := Nat.mul_le_mul_right c.d r.isLt; rw [Nat.succ_mul] at this; omega)
        rw [Nat.succ_mul] at this; omega
      have haddr_b : m.b_ptr + 8 * ((i.val * c.d + col.val) * c.L_B) + 8 * w = m.bBlkPtr c + 8 * ((r.val * c.d + col.val) * c.L_B + w) := by
        unfold BlockApplyMem.bBlkPtr; rw [hi_eq]; ring
      have haddr_t : m.btmpEntry c r.val col.val + 8 * w = m.btmpPtr c + 8 * ((r.val * c.d + col.val) * c.L_B + w) := by
        unfold BlockApplyMem.btmpEntry; ring
      rw [haddr_b, show rdW sf _ = rdW c5 _ by unfold rdW MachineState.getMem; rw [msf], hcp _ hidx, ← haddr_t, show rdW c4 _ = rdW pf _ by unfold rdW MachineState.getMem; rw [hmc4]]
    have hmod := hdone r.val r.isLt col
    have hfit := hB_fit r col
    exact getS_eq_of_modEq hc.hLB_pos (by rw [hget]; exact hmod) hfit.1 hfit.2
  · simp only [hi, readRowMajorRectMat, Matrix.of_apply]
    refine getS_congr fun w hw => hmod_sf.rdW_eq (by
      have := hm.hb.lt_pow64
      have : (i.val * c.d + col.val + 1) * c.L_B ≤ c.n * c.d * c.L_B := Nat.mul_le_mul_right c.L_B (by have : (i.val + 1) * c.d ≤ c.n * c.d := Nat.mul_le_mul_right c.d i.isLt; rw [Nat.succ_mul] at this; omega)
      rw [Nat.succ_mul] at this; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · unfold BlockApplyMem.bBlkPtr at h1 h2
        by_cases hlt : i.val < c.a
        · have : (i.val * c.d + col.val + 1) * c.L_B ≤ c.a * c.d * c.L_B := Nat.mul_le_mul_right c.L_B (by have : (i.val + 1) * c.d ≤ c.a * c.d := Nat.mul_le_mul_right c.d hlt; rw [Nat.succ_mul] at this; omega)
          rw [Nat.succ_mul] at this; omega
        · have hge : c.a + c.k ≤ i.val := by omega
          have : (c.a + c.k) * c.d * c.L_B ≤ (i.val * c.d + col.val) * c.L_B := Nat.mul_le_mul_right c.L_B (by have : (c.a + c.k) * c.d ≤ i.val * c.d := Nat.mul_le_mul_right c.d hge; omega)
          rw [Nat.add_mul, Nat.add_mul] at this; omega
      · have : (i.val * c.d + col.val + 1) * c.L_B ≤ c.n * c.d * c.L_B := Nat.mul_le_mul_right c.L_B (by have : (i.val + 1) * c.d ≤ c.n * c.d := Nat.mul_le_mul_right c.d i.isLt; rw [Nat.succ_mul] at this; omega)
        rw [Nat.succ_mul] at this; rcases hm.hd_bs with h | h <;> omega)

-- =====================================================================
-- Section 3: Unified Bundle (1,009 instrs) & E2E RV64IM → BlockLiftMath
-- =====================================================================

def offBlockFromZred : Nat := 0
def offBlockWrow     : Nat := 611
def offBlockApply    : Nat := 749

/-- Contiguous 1,009-instruction relocatable RV64IM bundle packaging all 3 Dual-HKZ block-lift
subroutines (`dualBlockLiftFromZredCode` + `dualBlockWrowFromVinvCode` + `dualBlockApplyWrowCode`). -/
def dualBlockLiftBundleCode : List Instruction :=
  dualBlockLiftFromZredCode ++ dualBlockWrowFromVinvCode ++ dualBlockApplyWrowCode

theorem dualBlockLiftBundleCode_length : dualBlockLiftBundleCode.length = 1009 := by
  unfold dualBlockLiftBundleCode
  simp only [List.length_append, dualBlockLiftFromZredCode_length,
    dualBlockWrowFromVinvCode_length, dualBlockApplyWrowCode_length]

theorem dualBlockLiftBundleCode_encodable : dualBlockLiftBundleCode.all isEncodable = true := by
  unfold dualBlockLiftBundleCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨dualBlockLiftFromZredCode_encodable, dualBlockWrowFromVinvCode_encodable⟩,
    dualBlockApplyWrowCode_encodable⟩

/-- Loaded relocatable slices of the 3 Dual-HKZ block-lift subroutines in an RV64IM image. -/
structure BlockLiftSlices (image : Image) (base : Nat) : Prop where
  slFromZred : SliceAt image (base + offBlockFromZred) dualBlockLiftFromZredCode
  slWrow     : SliceAt image (base + offBlockWrow)     dualBlockWrowFromVinvCode
  slApply    : SliceAt image (base + offBlockApply)    dualBlockApplyWrowCode

theorem BlockLiftSlices.ofBundle {image : Image} {base : Nat}
    (h : SliceAt image base dualBlockLiftBundleCode) : BlockLiftSlices image base :=
  ⟨blSliceShift h.left.left (Nat.add_zero base).symm,
   blSliceShift h.left.right (by rw [dualBlockLiftFromZredCode_length]; rfl),
   blSliceShift h.right (by rw [List.length_append, dualBlockLiftFromZredCode_length, dualBlockWrowFromVinvCode_length]; rfl)⟩

/-- **Sub-Block RV64IM Lattice Preservation Theorem:**
Executing `dualBlockApplyWrowCode` with unimodular `W_row` on any `n × d` row-basis `B`
updates `B[a..a+k) := W_row * B[a..a+k)` in-place, preserves the exact integer row-lattice
`realRowLattice (castRect B') = realRowLattice (castRect B)` and rectangular Gram determinant! -/
theorem dualBlockLift_rv64_subblock_lattice_eq {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : BlockApplyCfg} {m : BlockApplyMem} {s0 : State}
    (hslice : SliceAt image base dualBlockApplyWrowCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBlockApplyWrowCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hW_uni : IsUnimodular (readRowMajorIntMat s0 m.wrow_ptr c.L_W c.k))
    (hB_fit : ∀ r : Fin c.k, ∀ col : Fin c.d,
      let val := ∑ l : Fin c.k, readRowMajorIntMat s0 m.wrow_ptr c.L_W c.k r l *
        readRowMajorRectMat s0 m.b_ptr c.L_B c.n c.d ⟨c.a + l.val, by have := hc.hak; omega⟩ col;
      -(2 ^ (64 * c.L_B - 1) : Int) ≤ val ∧ val < (2 ^ (64 * c.L_B - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (awTotalCyc c) (awTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      readRowMajorRectMat sf m.b_ptr c.L_B c.n c.d =
        blockEmbed c.a hc.hak (readRowMajorIntMat s0 m.wrow_ptr c.L_W c.k) *
          readRowMajorRectMat s0 m.b_ptr c.L_B c.n c.d ∧
      realRowLattice (castRect (readRowMajorRectMat sf m.b_ptr c.L_B c.n c.d)) =
        realRowLattice (castRect (readRowMajorRectMat s0 m.b_ptr c.L_B c.n c.d)) := by
  obtain ⟨sf, hrun, hpc', hcs, hmod, hmat⟩ :=
    dualBlockApplyWrow_spec hslice hc hm hdesc hbase hret hpc hra hx10 hB_fit
  refine ⟨sf, hrun, hpc', hcs, hmod, hmat, ?_⟩
  rw [hmat, castRect_mul]
  exact (rowLattice_blockEmbed_eq c.a hc.hak hW_uni _).1

/-- **End-to-End RV64IM → `BlockLiftMath` Full Dual-HKZ Profile Transfer Theorem:**
Chains the exact RV64IM outputs of `dualBlockLiftFromZredCode` (`V`, `W_dual = P U V`),
`dualBlockWrowFromVinvCode` (`W_row = P V⁻¹ U⁻¹ P`), and `dualBlockApplyWrowCode` (`B' = W_row * B`)
directly to `dualBlockLift_full_gs_profile_transfer`, certifying on the RV64IM final memory state:
- exact integer row-basis equality `B'_row = dualBlockWrow U V * B_row` and `realRowLattice`,
- exact determinant `|det (castBasis B'_row)| = |det (castBasis B_row)|`,
- full `(1 ± η)` transfer of all dual column norms, all dual & primal GS norms `‖(b'_{k-1-j})^*‖`,
  every nonempty subset projected dual covolume, Dual-HKZ shortest projected dual vector, and
  projected dual HSVP factor! -/
theorem dualBlockLift_rv64_e2e_profile_transfer
    {k L_B L_W L_Z L_v L_z : Nat}
    {s_in s_fz s_wv s_ap : State}
    {b_ptr z_mat_ptr z_red_ptr u_ptr v_out_ptr w_dual_ptr vinv_ptr wrow_ptr : Nat}
    (V : IntMat k)
    (hV_uni : IsUnimodular V)
    (hV_inv : V * readRowMajorIntMat s_wv vinv_ptr L_W k = 1)
    (h_fz_V : readRowMajorIntMat s_fz v_out_ptr L_z k = V)
    (h_fz_W : readRowMajorIntMat s_fz w_dual_ptr L_z k =
      dualBlockWdual (readUnitUpperH16Mat s_in u_ptr k) V)
    (h_wv : readRowMajorIntMat s_wv wrow_ptr L_W k =
      dualBlockWrowOfVinv (readUnitUpperH16Mat s_in u_ptr k) (readRowMajorIntMat s_wv vinv_ptr L_W k))
    (h_ap : readRowMajorRectMat s_ap b_ptr L_B k k =
      readRowMajorIntMat s_wv wrow_ptr L_W k * readRowMajorRectMat s_in b_ptr L_B k k)
    {Q A F Q_Z R_Z Q' R' : Dual.Square k} {s η : ℝ}
    (hs : 0 < s) (hF : ‖Dual.action F‖ ≤ η) (hη1 : η < 1)
    (hQ : Qᵀ * Q = 1) (hAtri : A.IsUpperTriangular) (hApos : ∀ i, 0 < A i i)
    (hB_qr : (castBasis (readRowMajorRectMat s_in b_ptr L_B k k))ᵀ = Q * A)
    (hZ' : castBasis (readRowMajorIntMat s_in z_mat_ptr L_Z k) =
      (1 + F) * (s • (reversedDual A * castBasis (readUnitUpperH16Mat s_in u_ptr k))))
    (hZred : readRowMajorIntMat s_in z_mat_ptr L_Z k * V = readRowMajorIntMat s_in z_red_ptr L_v k)
    (hQZ : Q_Zᵀ * Q_Z = 1) (hRZtri : R_Z.IsUpperTriangular) (hRZpos : ∀ i, 0 < R_Z i i)
    (hQRZ : castBasis (readRowMajorIntMat s_in z_red_ptr L_v k) = Q_Z * R_Z)
    (hQ' : Q'ᵀ * Q' = 1) (hR'tri : R'.IsUpperTriangular) (hR'pos : ∀ i, 0 < R' i i)
    (hQR' : (castBasis (readRowMajorRectMat s_ap b_ptr L_B k k))ᵀ = Q' * R') :
    let U := readUnitUpperH16Mat s_in u_ptr k
    let B_row := castBasis (readRowMajorRectMat s_in b_ptr L_B k k)
    let B'_row := castBasis (readRowMajorRectMat s_ap b_ptr L_B k k)
    let Z'_red := castBasis (readRowMajorIntMat s_in z_red_ptr L_v k)
    let D'_rev := ((B'_rowᵀ)⁻¹)ᵀ * revMat k
    let R_D := reversedDual R'
    let W_row := dualBlockWrow U V
    readRowMajorIntMat s_fz v_out_ptr L_z k = V ∧
    readRowMajorIntMat s_fz w_dual_ptr L_z k = dualBlockWdual U V ∧
    readRowMajorIntMat s_wv wrow_ptr L_W k = W_row ∧
    readRowMajorRectMat s_ap b_ptr L_B k k = W_row * readRowMajorRectMat s_in b_ptr L_B k k ∧
    realRowLattice B'_row = realRowLattice B_row ∧
    |B'_row.det| = |B_row.det| ∧
    (∀ j : Fin k,
      (1 - η) * s * ‖Dual.column D'_rev j‖ ≤ ‖Dual.column Z'_red j‖ ∧
      ‖Dual.column Z'_red j‖ ≤ (1 + η) * s * ‖Dual.column D'_rev j‖) ∧
    (∀ j : Fin k,
      (1 - η) * s * (R' (Fin.rev j) (Fin.rev j))⁻¹ ≤ R_Z j j ∧
      R_Z j j ≤ (1 + η) * s * (R' (Fin.rev j) (Fin.rev j))⁻¹ ∧
      (1 - η) * (s / R_Z j j) ≤ R' (Fin.rev j) (Fin.rev j) ∧
      R' (Fin.rev j) (Fin.rev j) ≤ (1 + η) * (s / R_Z j j)) ∧
    (∀ S : Finset (Fin k), S.Nonempty →
      (1 - η) * s * Dual.rootDet (∏ i ∈ S, (R' (Fin.rev i) (Fin.rev i))⁻¹) S.card ≤
        Dual.rootDet (∏ i ∈ S, R_Z i i) S.card ∧
      Dual.rootDet (∏ i ∈ S, R_Z i i) S.card ≤
        (1 + η) * s * Dual.rootDet (∏ i ∈ S, (R' (Fin.rev i) (Fin.rev i))⁻¹) S.card) ∧
    (∀ (j : Fin k) (α : ℝ), 0 < α →
      (∀ x : IntVec k, (∃ l : Fin k, j ≤ l ∧ x l ≠ 0) →
        α⁻¹ * R_Z j j ≤ ‖tailProj j.val (Dual.action R_Z (intCoords x))‖) →
      ∀ x : IntVec k, (∃ l : Fin k, j ≤ l ∧ x l ≠ 0) →
        ((1 - η) / (1 + η)) * α⁻¹ * R_D j j ≤ ‖tailProj j.val (Dual.action R_D (intCoords x))‖) ∧
    (∀ (j : Fin k) (γ : ℝ), 0 ≤ γ →
      let Suf := Finset.univ.filter (fun l : Fin k => j ≤ l);
      R_Z j j ≤ γ * Dual.rootDet (∏ l ∈ Suf, R_Z l l) Suf.card →
      R_D j j ≤ ((1 + η) / (1 - η)) * γ * Dual.rootDet (∏ l ∈ Suf, R_D l l) Suf.card) := by
  set U := readUnitUpperH16Mat s_in u_ptr k
  have hUtri : U.IsUpperTriangular := fun i j hij => by
    have hgt : j.val < i.val := hij
    simp only [U, readUnitUpperH16Mat, Matrix.of_apply, show i.val ≠ j.val by omega, show ¬(i.val < j.val) by omega, ↓reduceIte]
  have hUdiag : ∀ i : Fin k, U i i = 1 := fun i => by
    simp only [U, readUnitUpperH16Mat, Matrix.of_apply, ↓reduceIte]
  have hU_uni : IsUnimodular U := by
    unfold IsUnimodular
    rw [Matrix.det_of_isUpperTriangular hUtri, Finset.prod_eq_one fun i _ => hUdiag i]
    decide
  have hVinv_eq : readRowMajorIntMat s_wv vinv_ptr L_W k = V⁻¹ := by
    have hdet_u : IsUnit V.det := isUnimodular_isUnit_det hV_uni
    have hleft : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet_u
    calc readRowMajorIntMat s_wv vinv_ptr L_W k
        = 1 * readRowMajorIntMat s_wv vinv_ptr L_W k := (Matrix.one_mul _).symm
      _ = (V⁻¹ * V) * readRowMajorIntMat s_wv vinv_ptr L_W k := by rw [hleft]
      _ = V⁻¹ * (V * readRowMajorIntMat s_wv vinv_ptr L_W k) := Matrix.mul_assoc _ _ _
      _ = V⁻¹ * 1 := by rw [hV_inv]
      _ = V⁻¹ := Matrix.mul_one _
  have hW_eq : readRowMajorIntMat s_wv wrow_ptr L_W k = dualBlockWrow U V := by
    rw [h_wv, hVinv_eq]; rfl
  have hB'_eq : readRowMajorRectMat s_ap b_ptr L_B k k =
      dualBlockWrow U V * readRowMajorRectMat s_in b_ptr L_B k k := by
    rw [h_ap, hW_eq]
  have hB'_cast : castBasis (readRowMajorRectMat s_ap b_ptr L_B k k) =
      castBasis (dualBlockWrow U V) * castBasis (readRowMajorRectMat s_in b_ptr L_B k k) := by
    rw [hB'_eq, castBasis_mul]
  have hZred_cast : castBasis (readRowMajorIntMat s_in z_red_ptr L_v k) =
      castBasis (readRowMajorIntMat s_in z_mat_ptr L_Z k) * castBasis V := by
    rw [← hZred, castBasis_mul]
  have hQR'_cast : (castBasis (dualBlockWrow U V) * castBasis (readRowMajorRectMat s_in b_ptr L_B k k))ᵀ = Q' * R' := by
    rw [← hB'_cast]; exact hQR'
  have hprof := dualBlockLift_full_gs_profile_transfer
    (castBasis (readRowMajorRectMat s_in b_ptr L_B k k)) Q A
    (castBasis (readRowMajorIntMat s_in z_mat_ptr L_Z k)) F
    (castBasis (readRowMajorIntMat s_in z_red_ptr L_v k)) Q_Z R_Z Q' R' U V
    hs hF hη1 hQ hAtri hApos hB_qr hU_uni hV_uni hZ' hZred_cast hQZ hRZtri hRZpos hQRZ hQ' hR'tri hR'pos hQR'_cast
  rw [← hB'_cast] at hprof
  exact ⟨h_fz_V, h_fz_W, hW_eq, hB'_eq, hprof⟩

end Compressor.Adapters
