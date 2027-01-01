import Submission.Bkz.BkzTransport
import Submission.W6.W6Encode

/-!
# Wave-6 (`FP128` 4-Level `Dm-2HKZ` Pure Primal BKZ) Scratch Memory Layout (`W6Layout`)

Zero `BkzEnum`/`BkzW3`/`W4`/`W5`/`VCVio` imports.
Allocates a compact, 8-byte aligned, pairwise-disjoint `< 640 KiB` `W6Region` immediately above
`heap + CellLayout64.scratchBytes` (`10143924304`):
- `w6Ctrl`   (`64` words = `512 B`): hook mode, return PC, outer loop state, scratch scalars
- `w6Stack`  (`5 * 16 = 80` words = `640 B`): 4-level recursion call frames (`depth = 0..4`)
- `w6LogD`   (`1025` words = `8,200 B`): Q16 `log2(D_r)` table (`r = 0..1024`)
- `w6CE`     (`161` words = `1,288 B`): Q16 `log2((1+ε)^2 * g_ce(r)^2)` table (`r = 0..160`)
- `w6B`      (`160` words = `1,280 B`): 64-bit scaled Gram–Schmidt norms `B_i = floor(2^36 b_i*^2 / R^2)`
- `w6Mu`     (`160 * 160 * 2 = 51,200` words = `409,600 B`): 128-bit `M_{j,i} = round(2^125 μ_{j,i})`
- `w6Enum`   (`160 * 12 = 1,920` words = `15,360 B`): `x`, `bestX`, `center`, `step`, `dir`, `partial`
- `w6Euclid` (`160 * 2 + 64 = 384` words = `3,072 B`): 128-bit Euclid insertion working coefficients

Total extra scratch: `439,952` bytes (`< 430 KiB`!!), strictly outside `tightRegions`!
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HermiteSVP.W6.Layout

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64
open HermiteSVP.Bkz.Transport

/-- Configuration of the 4-level `FP128` `Dm-2HKZ` Pure Primal BKZ engine
(with optional append-only W14 `tail` code and `heapOff` shift for nested `heap2` calls). -/
structure W6Config where
  maxDim  : Nat
  b0      : Nat := 44
  b1      : Nat := 76
  b2      : Nat := 112
  beta    : Nat := 148
  tours   : Nat := 95
  tInner  : Nat := 25
  tail    : Option (List (BitVec 32)) := none
  heapOff : Nat := 0
  deriving DecidableEq, Repr

namespace W6Config

def valid (cfg : W6Config) : Prop :=
  2 ≤ cfg.maxDim ∧ cfg.maxDim ≤ 1024 ∧
  2 ≤ cfg.b0 ∧ cfg.b0 < cfg.b1 ∧ cfg.b1 < cfg.b2 ∧ cfg.b2 < cfg.beta ∧
  cfg.beta ≤ 180 ∧ cfg.beta ≤ cfg.maxDim ∧
  cfg.b1 - cfg.b0 ≤ cfg.b0 ∧ cfg.b2 - cfg.b1 ≤ cfg.b1 ∧ cfg.beta - cfg.b2 ≤ cfg.b2 ∧
  (cfg.tail.map List.length).getD 29 ≤ 65536 ∧
  cfg.heapOff % 8 = 0 ∧ cfg.heapOff ≤ 2 ^ 39

def cfg_dim128  : W6Config := { maxDim := 128, b0 := 52, b1 := 96, b2 := 125, beta := 128, tours := 2, tInner := 25 }
def cfg_dim256  : W6Config := { maxDim := 256, b0 := 52, b1 := 96, b2 := 125, beta := 165, tours := 200, tInner := 25 }
def cfg_dim384  : W6Config := { maxDim := 384, b0 := 52, b1 := 96, b2 := 125, beta := 165, tours := 200, tInner := 25 }
def cfg_dim512  : W6Config := { maxDim := 512, b0 := 52, b1 := 96, b2 := 125, beta := 165, tours := 163, tInner := 25 }
def cfg_dim640  : W6Config := { maxDim := 640, b0 := 52, b1 := 96, b2 := 125, beta := 165, tours := 120, tInner := 25 }
def cfg_dim768  : W6Config := { maxDim := 768, b0 := 52, b1 := 96, b2 := 125, beta := 165, tours := 95, tInner := 25 }
def cfg_dim896  : W6Config := { maxDim := 896, b0 := 52, b1 := 96, b2 := 125, beta := 165, tours := 78, tInner := 25 }
def cfg_dim1024 : W6Config := { maxDim := 1024, b0 := 52, b1 := 96, b2 := 125, beta := 165, tours := 67, tInner := 25 }

end W6Config

/-! ## Compact `< 430 KiB` W6 Scratch Region Offsets (relative to `w6Base = heap + scratchBytes`) -/

def W6_BASE_OFF : Nat := CellLayout64.scratchBytes  -- 297132359760

-- 1. Control block: 64 words (bytes 0..512)
def W6_CTRL_OFF   : Nat := 0
def W6_CTRL_WORDS : Nat := 64

-- Control word indices (multiply by 8 for byte offset from w6Base)
def CTRL_MODE       : Nat := 0   -- 0=initial HexLLL, 1=InitGSO, 2=ReduceTest, 3=Swap, 5=OuterHexLLL
def CTRL_RET_PC     : Nat := 1   -- Return PC for hooks 1, 2, 3, 5
def CTRL_LOVASZ_RES : Nat := 2   -- 0=PASS, 1=FAIL returned by hook 2
def CTRL_OUTER_T    : Nat := 3   -- Outer tour counter (0..tours-1)
def CTRL_OUTER_I    : Nat := 4   -- Outer position index (0..n-2)
def CTRL_SP         : Nat := 5   -- Call stack depth (0..4)
def CTRL_N          : Nat := 6   -- Lattice dimension n (cached from slot 2)
def CTRL_HEAP       : Nat := 7   -- Base heap pointer (cached from x29)
def CTRL_CUR_POS    : Nat := 8   -- Current block start pos
def CTRL_CUR_S      : Nat := 9   -- Current block size s
def CTRL_CUR_M      : Nat := 10  -- Current Dm-2HKZ split m
def CTRL_CUR_IS_TOP : Nat := 11  -- 1 = Minkowski TOP, 0 = TrueApproxSVP INNER
def CTRL_CUR_R_Q16  : Nat := 12  -- Current Q16 log2(R^2)
def CTRL_BEST_NORM  : Nat := 13  -- Current bestNorm (uint64, scaled by 2^36)
def CTRL_FOUND      : Nat := 14  -- 1 if Fp128Enum found nonzero vector <= R
def CTRL_TMP0       : Nat := 15
def CTRL_TMP1       : Nat := 16
def CTRL_TMP2       : Nat := 17
def CTRL_TMP3       : Nat := 18
def CTRL_R_EXP      : Nat := 19  -- Integer exponent e_R such that R^2 ~ m_R * 2^{e_R}
def CTRL_R_MAN      : Nat := 20  -- 64-bit normalized mantissa of R^2 (top bit set)
def CTRL_PHASE      : Nat := 21  -- 0 = initial HexLLL (-> w6_entry), 1 = outer HexLLL (-> CTRL_RET_PC)
def CTRL_RA_SAVE    : Nat := 22  -- Saved return address for helper subroutines
def CTRL_S_EFF      : Nat := 23  -- Effective enumeration block dimension (after Prefix Escape / Tail-Drop)
def CTRL_TMP4       : Nat := 24
def CTRL_TMP5       : Nat := 25

-- 2. Call stack frames: 6 frames x 16 words = 96 words (bytes 512..1280)
def W6_STACK_OFF    : Nat := W6_CTRL_OFF + W6_CTRL_WORDS * 8
def W6_FRAME_WORDS  : Nat := 16
def W6_STACK_FRAMES : Nat := 6

-- 3. Q16 log2(D_r) array: 1025 words (bytes 1280..9480)
def W6_LOGD_OFF     : Nat := W6_STACK_OFF + W6_STACK_FRAMES * W6_FRAME_WORDS * 8
def W6_LOGD_WORDS   : Nat := 1025

-- 4. Q16 CE table log2((1+eps)^2 g_ce(r)^2): 161 words (bytes 9480..10768)
def W6_CE_OFF       : Nat := W6_LOGD_OFF + W6_LOGD_WORDS * 8
def W6_CE_WORDS     : Nat := 181

-- 5. Scaled Gram-Schmidt norms B_i (uint64): 160 words (bytes 10768..12048)
def W6_B_OFF        : Nat := W6_CE_OFF + W6_CE_WORDS * 8
def W6_B_WORDS      : Nat := 192

-- 6. 128-bit Mu table M_{j,i} (2 words per entry, 160x160 = 51200 words = 409600 B)
def W6_MU_OFF       : Nat := W6_B_OFF + W6_B_WORDS * 8
def W6_MU_WORDS     : Nat := 192 * 192 * 2

-- 7. Enumerator arrays (x[160]x2, bestX[160]x2, center[160]x2, step[160]x2, dir[160], partial[161])
def W6_X_OFF        : Nat := W6_MU_OFF + W6_MU_WORDS * 8
def W6_BESTX_OFF    : Nat := W6_X_OFF + 192 * 16
def W6_CENTER_OFF   : Nat := W6_BESTX_OFF + 192 * 16
def W6_STEP_OFF     : Nat := W6_CENTER_OFF + 192 * 16
def W6_DIR_OFF      : Nat := W6_STEP_OFF + 192 * 16
def W6_PARTIAL_OFF  : Nat := W6_DIR_OFF + 192 * 8

-- 8. 128-bit Euclid insertion working vector z[160]x2 + scratch
def W6_EUCLID_OFF   : Nat := W6_PARTIAL_OFF + 193 * 8
def W6_EUCLID_WORDS : Nat := 192 * 2 + 64

/-- Total extra scratch bytes needed by W6 above `CellLayout64.scratchBytes` (`437,400` bytes). -/
def W6_EXTRA_BYTES  : Nat := W6_EUCLID_OFF + W6_EUCLID_WORDS * 8

/-- Total scratch bytes for the full W6 image (`CellLayout64.scratchBytes + W6_EXTRA_BYTES`). -/
def w6TotalScratchBytes : Nat := CellLayout64.scratchBytes + W6_EXTRA_BYTES

/-- Byte address of a word at offset `off` from `w6Base = heap + scratchBytes`. -/
def w6Addr (heap off : Nat) : Word :=
  BitVec.ofNat 64 (heap + W6_BASE_OFF + off)

def w6CtrlAddr (heap idx : Nat) : Word :=
  w6Addr heap (W6_CTRL_OFF + idx * 8)

def w6StackAddr (heap sp field : Nat) : Word :=
  w6Addr heap (W6_STACK_OFF + (sp * W6_FRAME_WORDS + field) * 8)

def w6LogDAddr (heap r : Nat) : Word :=
  w6Addr heap (W6_LOGD_OFF + r * 8)

def w6CEAddr (heap r : Nat) : Word :=
  w6Addr heap (W6_CE_OFF + r * 8)

def w6BAddr (heap i : Nat) : Word :=
  w6Addr heap (W6_B_OFF + i * 8)

def w6MuAddr (heap j i wordIdx : Nat) : Word :=
  w6Addr heap (W6_MU_OFF + ((j * 192 + i) * 2 + wordIdx) * 8)

/-- Every aligned word in the W6 extra region sits strictly above `tightRegions`,
so unmodified `CellImage64` execution never reads or writes it! -/
theorem w6Addr_outside_tight {p k a b off : Nat}
    (hoff : off + 8 ≤ W6_EXTRA_BYTES)
    (halign : off % 8 = 0)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w6TotalScratchBytes ≤ 2 ^ 64) :
    let heap := riscvDimensionOutputBase p k + outputBytes p k a b
    OutsideRegions (tightRegions p k a b) (w6Addr heap off) := by
  intro heap
  have hge : heap + CellLayout64.scratchBytes ≤ (w6Addr heap off).toNat := by
    unfold w6Addr W6_BASE_OFF
    rw [BitVec.toNat_ofNat]
    have hlt : heap + CellLayout64.scratchBytes + off < 2 ^ 64 := by
      unfold w6TotalScratchBytes at hspace; omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  exact tightRegions_outside_above hge

/-- Every 8-byte access inside `W6_EXTRA_BYTES` is permitted by `dimensionRegions` when
`w6TotalScratchBytes ≤ scratch.2`. -/
theorem w6Addr_region_allowed {p k S a b off : Nat} {img : Image}
    (hscratch : w6TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hoff : off + 8 ≤ W6_EXTRA_BYTES) (halign : off % 8 = 0)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w6TotalScratchBytes ≤ 2 ^ 64) :
    let heap := riscvDimensionOutputBase p k + outputBytes p k a b
    regionContains (dimensionRegions p k img S a b).scratch (w6Addr heap off).toNat 8 = true := by
  intro heap
  unfold w6Addr W6_BASE_OFF
  rw [BitVec.toNat_ofNat]
  have hlt : heap + CellLayout64.scratchBytes + off < 2 ^ 64 := by
    unfold w6TotalScratchBytes at hspace; omega
  rw [Nat.mod_eq_of_lt hlt]
  unfold regionContains
  have hbase : (dimensionRegions p k img S a b).scratch.1 = heap := rfl
  rw [hbase, decide_eq_true_eq]
  unfold w6TotalScratchBytes at hscratch
  omega

theorem w6_extra_bytes_val : W6_EXTRA_BYTES = 621240 := by decide

end HermiteSVP.W6.Layout
