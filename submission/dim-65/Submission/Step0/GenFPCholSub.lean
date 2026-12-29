import Submission.Step0.GenFPGramShift
import Submission.Step0.FPArith65

/-!
# Verified Relocatable 384-Bit Fixed-Point Cholesky Row Engine (`GenFPChol`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
preserving ALL `IsCalleeSaved`, zero hardcoded PCs, zero bare `by simp`:
1. **`fpCholRShift` & `fpCholMUShift`:** Pure mathematical recurrence for arbitrary shifted Gram
   matrix `G i j = rowGram4 B i j * 2^(384 - sh2)`, unifying Step 0 (`sh2 = 0`), Step 1
   (`sh2 = 2 * s_p ≤ 238`, `S11 + B4`), and rectangular `m × k` bases (`m ≤ k ≤ 65`, `B8`)!
2. **`fpCholRowCode`** (`127` instrs): computes `R_row[0..i+mode-1]` (`14` limbs) and
   `MU_row[0..i-1]` (`14` limbs) for both unreduced (`mode = 0`) and reduced (`mode = 1`) passes,
   writing ONLY inside `[sb + OFF_R_ROW, sb + OFF_MU)` and `[sb + OFF_DIVTMP, sb + OFF_DIVTMP + 1920)`.
   Worst-case cycle bound: `≤ 4000000 * (i + mode) + 100`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

theorem chol_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem chol_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem chol_pcAt_jl_small {a src tgt : Nat} (ha : a = src) (hsrc : src < 2 ^ 17) (htgt : tgt < 2 ^ 17) :
    pcAt a + signExtend21 (relJalOff src tgt) = pcAt tgt := by
  rw [ha]
  simpa only [Nat.zero_add] using
    pcAt_add_signExtend21_rel (base := 0) (fromIdx := src) (toIdx := tgt) (by omega) (by omega)

theorem cs_ne_temp {r : Reg} (h : IsCalleeSaved r) (h1 : r ≠ .x1) :
    r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 :=
  ⟨h1, by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem cs_isMulPreserved {r : Reg} (h : IsCalleeSaved r) : MulPreserved r := Or.inl h

theorem cs_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- =====================================================================
-- Section 1: Pure Shifted Cholesky Recurrence (`fpCholRShift` / `fpCholMUShift`)
-- =====================================================================

/-- Exact 384-bit fixed-point Cholesky row recurrence for an arbitrary shifted Gram function `G`. -/
def fpCholRShift (G : Nat → Nat → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (i : Nat) : Nat → Int
  | j =>
    G i j - ∑ l : Fin j,
      ((if j < i then MU j l.val
        else (fpCholRShift G MU D i l.val * (2 : Int) ^ FP_P) / D l.val) *
        fpCholRShift G MU D i l.val) / ((2 : Int) ^ FP_P)
termination_by j => j

def fpCholMUShift (G : Nat → Nat → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (i j : Nat) : Int :=
  (fpCholRShift G MU D i j * (2 : Int) ^ FP_P) / D j

theorem fpCholRShift_eq (G : Nat → Nat → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (i j : Nat) :
    fpCholRShift G MU D i j =
      G i j - ∑ l ∈ Finset.range j,
        ((if j < i then MU j l else fpCholMUShift G MU D i l) *
          fpCholRShift G MU D i l) / ((2 : Int) ^ FP_P) := by
  conv_lhs => rw [fpCholRShift]
  congr 1
  unfold fpCholMUShift
  exact Fin.sum_univ_eq_sum_range (fun l =>
    ((if j < i then MU j l else (fpCholRShift G MU D i l * (2 : Int) ^ FP_P) / D l) *
      fpCholRShift G MU D i l) / ((2 : Int) ^ FP_P)) j

/-- Partial inner-loop accumulator at index `l ≤ j` during Cholesky row `i`, column `j`. -/
def fpCholPart (G : Nat → Nat → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (i j l : Nat) : Int :=
  G i j - ∑ t ∈ Finset.range l,
    ((if j < i then MU j t else fpCholMUShift G MU D i t) *
      fpCholRShift G MU D i t) / ((2 : Int) ^ FP_P)

theorem fpCholPart_zero (G : Nat → Nat → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (i j : Nat) :
    fpCholPart G MU D i j 0 = G i j := by
  unfold fpCholPart; simp only [Finset.range_zero, Finset.sum_empty, sub_zero]

theorem fpCholPart_succ (G : Nat → Nat → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (i j l : Nat) :
    fpCholPart G MU D i j (l + 1) =
      fpCholPart G MU D i j l -
        ((if j < i then MU j l else fpCholMUShift G MU D i l) *
          fpCholRShift G MU D i l) / ((2 : Int) ^ FP_P) := by
  unfold fpCholPart; rw [Finset.sum_range_succ]; ring

theorem fpCholPart_end (G : Nat → Nat → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (i j : Nat) :
    fpCholPart G MU D i j j = fpCholRShift G MU D i j :=
  (fpCholRShift_eq G MU D i j).symm

/-- Memory range predicate for `fpCholRowCode` modifications (`R_row`, `MU_row`, and `OFF_DIVTMP[0..239]`). -/
def CholMod (sb a : Nat) : Prop :=
  (sb + OFF_R_ROW - 8 ≤ a ∧ a < sb + OFF_MU) ∨
  (sb + OFF_DIVTMP ≤ a ∧ a < sb + OFF_DIVTMP + 1920)

-- =====================================================================
-- Section 2: Relocatable `fpCholRowCode` (127 instrs)
-- =====================================================================

/-- Relocatable 127-instruction 384-bit Cholesky row engine (works for BOTH Step 0 `sh2 = 0` AND
Step 1 `sh2 = 2 * s_p`, AND rectangular `m × k` bases!).
Args: `x10 = sb`, `x11 = k` (`1 ≤ k ≤ 65`), `x12 = i` (`0 ≤ i < 65`), `x13 = mode ∈ {0, 1}`,
`x14 = sh2 ≤ 384`, `ra = pcAt ret`. Preserves ALL `IsCalleeSaved`! -/
def fpCholRowCode (myBase : Nat) (B : Step0LeafBases) (bGram : Nat) : List Instruction :=
  -- Prologue: w = sb + OFF_DIVTMP, save ra & x18..x27 (0..18)
  [ .base (.LUI  .x5  (0x0B0 : BitVec 20))           -- 0:  OFF_DIVTMP = 0x0B0000
  , .base (.ADD  .x5  .x10 .x5)                      -- 1:  w = sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (0 : BitVec 12))          -- 2:  w[0] = ra
  , .base (.SD   .x5  .x18 (8 : BitVec 12))          -- 3:  w[1] = x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))         -- 4:  w[2] = x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))         -- 5:  w[3] = x20
  , .base (.SD   .x5  .x21 (32 : BitVec 12))         -- 6:  w[4] = x21
  , .base (.SD   .x5  .x22 (40 : BitVec 12))         -- 7:  w[5] = x22
  , .base (.SD   .x5  .x23 (48 : BitVec 12))         -- 8:  w[6] = x23
  , .base (.SD   .x5  .x24 (56 : BitVec 12))         -- 9:  w[7] = x24
  , .base (.SD   .x5  .x25 (64 : BitVec 12))         -- 10: w[8] = x25
  , .base (.SD   .x5  .x26 (72 : BitVec 12))         -- 11: w[9] = x26
  , .base (.SD   .x5  .x27 (80 : BitVec 12))         -- 12: w[10] = x27
  , .base (.ADDI .x18 .x5  (0 : BitVec 12))          -- 13: x18 = w
  , .base (.ADDI .x19 .x10 (0 : BitVec 12))          -- 14: x19 = sb
  , .base (.ADDI .x20 .x11 (0 : BitVec 12))          -- 15: x20 = k
  , .base (.ADDI .x21 .x12 (0 : BitVec 12))          -- 16: x21 = i
  , .base (.ADD  .x22 .x12 .x13)                     -- 17: x22 = limit = i + mode
  , .base (.ADDI .x23 .x14 (0 : BitVec 12))          -- 18: x23 = sh2
  -- Precompute x27 = rowI = sb + OFF_PB0 + 32 * (i * k) (19..24)
  , .base (.MUL  .x5  .x21 .x20)                     -- 19: i * k
  , .base (.SLLI .x5  .x5  (5 : BitVec 6))           -- 20: 32 * (i * k)
  , .base (.LUI  .x6  (0x001 : BitVec 20))           -- 21: OFF_PB0 = 0x001000
  , .base (.ADD  .x6  .x19 .x6)                      -- 22: sb + OFF_PB0
  , .base (.ADD  .x27 .x6  .x5)                      -- 23: rowI
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))          -- 24: j = 0
  -- Outer loop j = 0 .. limit - 1 (25..114)
  , .base (.BGEU .x24 .x22 (relBranchOff 25 115))    -- 25: if j >= limit goto 115
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 26: 112
  , .base (.MUL  .x5  .x24 .x5)                      -- 27: 112 * j
  , .base (.LUI  .x6  (0x055 : BitVec 20))           -- 28: OFF_R_ROW = 0x055000
  , .base (.ADD  .x6  .x19 .x6)                      -- 29: sb + OFF_R_ROW
  , .base (.ADD  .x26 .x6  .x5)                      -- 30: rCur = rRowAddr sb j
  -- Call fpGramShift(rCur, rowI, rowJ, k, sh2, w + 128) (31..41)
  , .base (.MUL  .x5  .x24 .x20)                     -- 31: j * k
  , .base (.SLLI .x5  .x5  (5 : BitVec 6))           -- 32: 32 * (j * k)
  , .base (.LUI  .x6  (0x001 : BitVec 20))           -- 33: OFF_PB0
  , .base (.ADD  .x6  .x19 .x6)                      -- 34: sb + OFF_PB0
  , .base (.ADD  .x12 .x6  .x5)                      -- 35: rowJ
  , .base (.ADDI .x10 .x26 (0 : BitVec 12))          -- 36: rCur
  , .base (.ADDI .x11 .x27 (0 : BitVec 12))          -- 37: rowI
  , .base (.ADDI .x13 .x20 (0 : BitVec 12))          -- 38: k
  , .base (.ADDI .x14 .x23 (0 : BitVec 12))          -- 39: sh2
  , .base (.ADDI .x15 .x18 (128 : BitVec 12))        -- 40: gramWork = w + 128
  , .base (.JAL  .x1  (relJalOff (myBase + 41) bGram)) -- 41: fpGramShift
  -- Inner loop l = 0 .. j - 1 (42..82)
  , .base (.ADDI .x25 .x0  (0 : BitVec 12))          -- 42: l = 0
  , .base (.BGEU .x25 .x24 (relBranchOff 43 83))     -- 43: if l >= j goto 83
  , .base (.BGEU .x24 .x21 (relBranchOff 44 59))     -- 44: if j >= i goto 59
  -- Branch j < i: tmpA = biSext(MU[j, l], 7 → 14) (45..58)
  , .base (.ADDI .x5  .x24 (BitVec.ofInt 12 (-1)))   -- 45: j - 1
  , .base (.MUL  .x5  .x24 .x5)                      -- 46: j * (j - 1)
  , .base (.SRLI .x5  .x5  (1 : BitVec 6))           -- 47: j * (j - 1) / 2
  , .base (.ADD  .x5  .x5  .x25)                     -- 48: j * (j - 1) / 2 + l
  , .base (.ADDI .x6  .x0  (56 : BitVec 12))         -- 49: 56
  , .base (.MUL  .x5  .x5  .x6)                      -- 50: 56 * triIdx
  , .base (.LUI  .x6  (0x059 : BitVec 20))           -- 51: OFF_MU = 0x059000
  , .base (.ADD  .x6  .x19 .x6)                      -- 52: sb + OFF_MU
  , .base (.ADD  .x11 .x6  .x5)                      -- 53: muTriAddr sb j l
  , .base (.ADDI .x10 .x18 (512 : BitVec 12))        -- 54: tmpA = w + 512
  , .base (.ADDI .x12 .x0  (7 : BitVec 12))          -- 55: L1 = 7
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 56: L2 = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 57) B.bSext)) -- 57: biSext
  , .base (.JAL  .x0  (relJalOff 58 67))             -- 58: goto 67
  -- Branch j == i: tmpA = biCopy(MU_row[l], 14) (59..66)
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 59: 112
  , .base (.MUL  .x5  .x25 .x5)                      -- 60: 112 * l
  , .base (.LUI  .x6  (0x057 : BitVec 20))           -- 61: OFF_MU_ROW = 0x057000
  , .base (.ADD  .x6  .x19 .x6)                      -- 62: sb + OFF_MU_ROW
  , .base (.ADD  .x11 .x6  .x5)                      -- 63: muRowAddr sb l
  , .base (.ADDI .x10 .x18 (512 : BitVec 12))        -- 64: tmpA = w + 512
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 65: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 66) B.bCopy)) -- 66: biCopy
  -- prod[28] = biMulS(tmpA[14], R_row[l][14], 14) (67..75)
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 67: 112
  , .base (.MUL  .x5  .x25 .x5)                      -- 68: 112 * l
  , .base (.LUI  .x6  (0x055 : BitVec 20))           -- 69: OFF_R_ROW = 0x055000
  , .base (.ADD  .x6  .x19 .x6)                      -- 70: sb + OFF_R_ROW
  , .base (.ADD  .x12 .x6  .x5)                      -- 71: rRowAddr sb l
  , .base (.ADDI .x10 .x18 (640 : BitVec 12))        -- 72: prod = w + 640
  , .base (.ADDI .x11 .x18 (512 : BitVec 12))        -- 73: tmpA = w + 512
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 74: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 75) B.bMulS)) -- 75: biMulS
  -- rCur -= prod[6..19] (= w + 688) (76..82)
  , .base (.ADDI .x10 .x26 (0 : BitVec 12))          -- 76: rCur
  , .base (.ADDI .x11 .x26 (0 : BitVec 12))          -- 77: rCur
  , .base (.ADDI .x12 .x18 (688 : BitVec 12))        -- 78: prod + 48 = w + 688
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 79: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 80) B.bSub)) -- 80: biSub
  , .base (.ADDI .x25 .x25 (1 : BitVec 12))          -- 81: l++
  , .base (.JAL  .x0  (relJalOff 82 43))             -- 82: goto 43
  -- If j < i: compute MU_row[j] = (R_row[j] * 2^384) / D[j] (83..114)
  , .base (.BGEU .x24 .x21 (relBranchOff 83 113))    -- 83: if j >= i goto 113
  , .base (.ADDI .x10 .x18 (896 : BitVec 12))        -- 84: num20 = w + 896
  , .base (.ADDI .x11 .x26 (0 : BitVec 12))          -- 85: rCur
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 86: L = 14
  , .base (.ADDI .x13 .x0  (6 : BitVec 12))          -- 87: w = 6
  , .base (.JAL  .x1  (relJalOff (myBase + 88) B.bShlW)) -- 88: biShlWords
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 89: 112
  , .base (.MUL  .x5  .x24 .x5)                      -- 90: 112 * j
  , .base (.LUI  .x6  (0x053 : BitVec 20))           -- 91: OFF_D = 0x053000
  , .base (.ADD  .x6  .x19 .x6)                      -- 92: sb + OFF_D
  , .base (.ADD  .x11 .x6  .x5)                      -- 93: dEntryAddr sb j
  , .base (.ADDI .x10 .x18 (1088 : BitVec 12))       -- 94: den20 = w + 1088
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 95: L1 = 14
  , .base (.ADDI .x13 .x0  (20 : BitVec 12))         -- 96: L2 = 20
  , .base (.JAL  .x1  (relJalOff (myBase + 97) B.bSext)) -- 97: biSext
  , .base (.ADDI .x10 .x18 (1280 : BitVec 12))       -- 98:  q20 = w + 1280
  , .base (.ADDI .x11 .x18 (1472 : BitVec 12))       -- 99:  rem21 = w + 1472
  , .base (.ADDI .x12 .x18 (896 : BitVec 12))        -- 100: num20 = w + 896
  , .base (.ADDI .x13 .x18 (1088 : BitVec 12))       -- 101: den20 = w + 1088
  , .base (.ADDI .x14 .x0  (20 : BitVec 12))         -- 102: L = 20
  , .base (.ADDI .x15 .x18 (1664 : BitVec 12))       -- 103: divScr = w + 1664
  , .base (.JAL  .x1  (relJalOff (myBase + 104) B.bDivS)) -- 104: biDivFloorS
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 105: 112
  , .base (.MUL  .x5  .x24 .x5)                      -- 106: 112 * j
  , .base (.LUI  .x6  (0x057 : BitVec 20))           -- 107: OFF_MU_ROW = 0x057000
  , .base (.ADD  .x6  .x19 .x6)                      -- 108: sb + OFF_MU_ROW
  , .base (.ADD  .x10 .x6  .x5)                      -- 109: muRowAddr sb j
  , .base (.ADDI .x11 .x18 (1280 : BitVec 12))       -- 110: q20 = w + 1280
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 111: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 112) B.bCopy)) -- 112: biCopy
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))          -- 113: j++
  , .base (.JAL  .x0  (relJalOff 114 25))            -- 114: goto 25
  -- Epilogue: restore ra & x18..x27, ret (115..126)
  , .base (.LD   .x1  .x18 (0 : BitVec 12))          -- 115: ra
  , .base (.LD   .x27 .x18 (80 : BitVec 12))         -- 116: x27
  , .base (.LD   .x26 .x18 (72 : BitVec 12))         -- 117: x26
  , .base (.LD   .x25 .x18 (64 : BitVec 12))         -- 118: x25
  , .base (.LD   .x24 .x18 (56 : BitVec 12))         -- 119: x24
  , .base (.LD   .x23 .x18 (48 : BitVec 12))         -- 120: x23
  , .base (.LD   .x22 .x18 (40 : BitVec 12))         -- 121: x22
  , .base (.LD   .x21 .x18 (32 : BitVec 12))         -- 122: x21
  , .base (.LD   .x20 .x18 (24 : BitVec 12))         -- 123: x20
  , .base (.LD   .x19 .x18 (16 : BitVec 12))         -- 124: x19
  , .base (.LD   .x18 .x18 (8 : BitVec 12))          -- 125: x18
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 126: ret
  ]

theorem fpCholRowCode_length (myBase : Nat) (B : Step0LeafBases) (bGram : Nat) :
    (fpCholRowCode myBase B bGram).length = 127 := rfl

-- =====================================================================
-- Section 3: Modular Sub-Block Specifications (≤ 25 steps each!)
-- =====================================================================

theorem lui_val_001 : ((0x001 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_PB0 := by decide
theorem lui_val_053 : ((0x053 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide
theorem lui_val_055 : ((0x055 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_R_ROW := by decide
theorem lui_val_057 : ((0x057 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU_ROW := by decide
theorem lui_val_059 : ((0x059 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU := by decide
theorem lui_val_0B0 : ((0x0B0 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide

/-- Inner-loop factor load (`44..66`): populates `tmpA = sb + OFF_DIVTMP + 512` (14 limbs) with
`if j < i then getS s (muTriAddr sb j l) 7 else getS s (muRowAddr sb l) 14`. -/
theorem chol_load_mu_spec {regions : MemoryRegions} {image : Image}
    {myBase bGram sb i j l : Nat} {B : Step0LeafBases} {s : State}
    (hslice : SliceAt image myBase (fpCholRowCode myBase B bGram))
    (hB : B.SlicesOk image) (hmy : myBase + 127 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hi : i < 65) (hji : j ≤ i) (hlj : l < j)
    (hpc : s.pc = pcAt (myBase + 44))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 sb)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 j)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 l) :
    ∃ s' : State, GuardedRunsLe regions image s s' 200 200 ∧
      s'.pc = pcAt (myBase + 67) ∧
      MemOnlyIn s s' (sb + OFF_DIVTMP + 512) (sb + OFF_DIVTMP + 624) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) ∧
      getS s' (sb + OFF_DIVTMP + 512) 14 =
        if j < i then getS s (muTriAddr sb j l) 7 else getS s (muRowAddr sb l) 14 := by
  have htmpA : BufOk regions image (sb + OFF_DIVTMP + 512) 14 true := by
    have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 512) (words := 14)
      (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
    rwa [show sb + (OFF_DIVTMP + 512) = sb + OFF_DIVTMP + 512 by omega] at h
  by_cases hlt : j < i
  · have hbr : (s.getReg .x24).toNat < (s.getReg .x21).toNat := by
      rw [hx24, hx21, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlt
    obtain ⟨t1, r1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by rw [fpCholRowCode_length]; decide) hpc) hpc hbr
    obtain ⟨t2, r2, hpct2, hmt2, hx5_2, hrt2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by rw [fpCholRowCode_length]; decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, r3, hpct3, hmt3, hx5_3, hrt3⟩ :=
      step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by rw [fpCholRowCode_length]; decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, r4, hpct4, hmt4, hx5_4, hrt4⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by rw [fpCholRowCode_length]; decide) hpct3) hpct3 (by decide)
    obtain ⟨t5, r5, hpct5, hmt5, hx5_5, hrt5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by rw [fpCholRowCode_length]; decide) hpct4) hpct4 (by decide)
    obtain ⟨t6, r6, hpct6, hmt6, hx6_6, hrt6⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by rw [fpCholRowCode_length]; decide) hpct5) hpct5 (by decide)
    obtain ⟨t7, r7, hpct7, hmt7, hx5_7, hrt7⟩ :=
      step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by rw [fpCholRowCode_length]; decide) hpct6) hpct6 (by decide)
    obtain ⟨t8, r8, hpct8, hmt8, hx6_8, hrt8⟩ :=
      step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by rw [fpCholRowCode_length]; decide) hpct7) hpct7 (by decide)
    obtain ⟨t9, r9, hpct9, hmt9, hx6_9, hrt9⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by rw [fpCholRowCode_length]; decide) hpct8) hpct8 (by decide)
    obtain ⟨t10, r10, hpct10, hmt10, hx11_10, hrt10⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by rw [fpCholRowCode_length]; decide) hpct9) hpct9 (by decide)
    obtain ⟨t11, r11, hpct11, hmt11, hx10_11, hrt11⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by rw [fpCholRowCode_length]; decide) hpct10) hpct10 (by decide)
    obtain ⟨t12, r12, hpct12, hmt12, hx12_12, hrt12⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by rw [fpCholRowCode_length]; decide) hpct11) hpct11 (by decide)
    obtain ⟨t13, r13, hpct13, hmt13, hx13_13, hrt13⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 56) (by rw [fpCholRowCode_length]; decide) hpct12) hpct12 (by decide)
    obtain ⟨t14, r14, hpct14, hmt14, hx1_14, hrt14⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 57) (by rw [fpCholRowCode_length]; decide) hpct13) hpct13
        (chol_pcAt_jl_small (by omega) (by omega) hB.hbSext) (by decide)
    have htri_lt : j * (j - 1) / 2 + l < 2080 := by
      have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
    have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 (j - 1) := by
      rw [hx5_2, hrt1 .x24, hx24, bv64_sub_one (by omega) (by omega)]
    have h5_3 : t3.getReg .x5 = BitVec.ofNat 64 (j * (j - 1)) := by
      rw [hx5_3, hrt2 .x24 (by decide), hrt1 .x24, hx24, h5_2, ← BitVec.ofNat_mul]
    have h5_4 : t4.getReg .x5 = BitVec.ofNat 64 (j * (j - 1) / 2) := by
      rw [hx5_4, h5_3]
      apply BitVec.eq_of_toNat_eq
      have hm_lt : j * (j - 1) < 2 ^ 64 := by
        have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hm_lt, show (1 : BitVec 6).toNat = 1 from rfl,
          Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl, bv64_toNat_eq (by omega)]
    have h5_5 : t5.getReg .x5 = BitVec.ofNat 64 (j * (j - 1) / 2 + l) := by
      rw [hx5_5, h5_4, hrt4 .x25 (by decide), hrt3 .x25 (by decide), hrt2 .x25 (by decide), hrt1 .x25, hx25, bv64_add]
    have h5_7 : t7.getReg .x5 = BitVec.ofNat 64 (56 * (j * (j - 1) / 2 + l)) := by
      rw [hx5_7, hrt6 .x5 (by decide), h5_5, hx6_6,
          show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
    have h11_14 : t14.getReg .x11 = BitVec.ofNat 64 (muTriAddr sb j l) := by
      rw [hrt14 .x11 (by decide), hrt13 .x11 (by decide), hrt12 .x11 (by decide), hrt11 .x11 (by decide),
          hx11_10, hx6_9, hrt8 .x19 (by decide), hrt7 .x19 (by decide), hrt6 .x19 (by decide),
          hrt5 .x19 (by decide), hrt4 .x19 (by decide), hrt3 .x19 (by decide), hrt2 .x19 (by decide),
          hrt1 .x19, hx19, hx6_8, lui_val_059, bv64_add, hrt9 .x5 (by decide), hrt8 .x5 (by decide),
          h5_7, bv64_add]
    have h10_14 : t14.getReg .x10 = BitVec.ofNat 64 (sb + OFF_DIVTMP + 512) := by
      rw [hrt14 .x10 (by decide), hrt13 .x10 (by decide), hrt12 .x10 (by decide), hx10_11,
          hrt10 .x18 (by decide), hrt9 .x18 (by decide), hrt8 .x18 (by decide), hrt7 .x18 (by decide),
          hrt6 .x18 (by decide), hrt5 .x18 (by decide), hrt4 .x18 (by decide), hrt3 .x18 (by decide),
          hrt2 .x18 (by decide), hrt1 .x18, hx18,
          show signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 512 by decide, bv64_add]
    have h12_14 : t14.getReg .x12 = BitVec.ofNat 64 7 := by
      rw [hrt14 .x12 (by decide), hrt13 .x12 (by decide), hx12_12]; decide
    have h13_14 : t14.getReg .x13 = BitVec.ofNat 64 14 := by
      rw [hrt14 .x13 (by decide), hx13_13]; decide
    have hm14 : t14.mem = s.mem :=
      hmt14.trans (hmt13.trans (hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans
        (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))))))))
    have hcs14 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t14.getReg r = s.getReg r := fun r hr h1 =>
      (hrt14 r (cs_ne_temp hr h1).1).trans ((hrt13 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.1).trans
        ((hrt12 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans ((hrt11 r (cs_ne_temp hr h1).2.2.2.2.1).trans
          ((hrt10 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans ((hrt9 r (cs_ne_temp hr h1).2.2.1).trans
            ((hrt8 r (cs_ne_temp hr h1).2.2.1).trans ((hrt7 r (cs_ne_temp hr h1).2.1).trans
              ((hrt6 r (cs_ne_temp hr h1).2.2.1).trans ((hrt5 r (cs_ne_temp hr h1).2.1).trans
                ((hrt4 r (cs_ne_temp hr h1).2.1).trans ((hrt3 r (cs_ne_temp hr h1).2.1).trans
                  ((hrt2 r (cs_ne_temp hr h1).2.1).trans (hrt1 r)))))))))))))
    have hmu_buf := (mem.muTri_ok (by omega) hlj).toRead
    have hdisj_mt : sb + OFF_DIVTMP + 512 + 8 * 14 ≤ muTriAddr sb j l ∨
        muTriAddr sb j l + 8 * 7 ≤ sb + OFF_DIVTMP + 512 :=
      Or.inr (by unfold muTriAddr OFF_MU OFF_DIVTMP; omega)
    obtain ⟨u1, ru1, hpcu1, hmemu1, hregu1, hsext_u1⟩ :=
      biSext_spec (ret := myBase + 58) hB.hSext htmpA hmu_buf (by decide) (by decide) (by decide) (Or.inr hdisj_mt)
        (ret_lt_pow64_of_small (by omega)) hpct14 (by rw [hx1_14, show myBase + 57 + 1 = myBase + 58 by omega])
        h10_14 h11_14 h12_14 h13_14
    obtain ⟨sf, ru2, hpcf, hmf, hrf⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 58) (by rw [fpCholRowCode_length]; decide) hpcu1) hpcu1
        (chol_pcAt_jl myBase (by omega) (by decide) (by decide))
    have rpre := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
    refine ⟨sf, (((GuardedRunsLe.of_exact rpre).thenDo (GuardedRunsLe.of_exact ru1)).thenDo
        (GuardedRunsLe.of_exact ru2)).mono (by omega) (by omega),
      hpcf,
      fun a ha hd => by
        have : rdW sf a = rdW u1 a := by unfold rdW MachineState.getMem; rw [hmf]
        rw [this, hmemu1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hm14],
      fun r hr h1 => (hrf r).trans ((hregu1 r hr).trans (hcs14 r hr h1)),
      ?_⟩
    rw [if_pos hlt]
    have hsf1 : getS sf (sb + OFF_DIVTMP + 512) 14 = getS u1 (sb + OFF_DIVTMP + 512) 14 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
    have ht14_mu : getS t14 (muTriAddr sb j l) 7 = getS s (muTriAddr sb j l) 7 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm14]
    rw [hsf1, hsext_u1, ht14_mu]
  · have hge : (s.getReg .x21).toNat ≤ (s.getReg .x24).toNat := by
      rw [hx24, hx21, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨t1, r1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by rw [fpCholRowCode_length]; decide) hpc) hpc hge
        (chol_pcAt_br myBase (by omega) (by decide) (by decide))
    obtain ⟨t2, r2, hpct2, hmt2, hx5_2, hrt2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 59) (by rw [fpCholRowCode_length]; decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, r3, hpct3, hmt3, hx5_3, hrt3⟩ :=
      step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 60) (by rw [fpCholRowCode_length]; decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, r4, hpct4, hmt4, hx6_4, hrt4⟩ :=
      step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 61) (by rw [fpCholRowCode_length]; decide) hpct3) hpct3 (by decide)
    obtain ⟨t5, r5, hpct5, hmt5, hx6_5, hrt5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 62) (by rw [fpCholRowCode_length]; decide) hpct4) hpct4 (by decide)
    obtain ⟨t6, r6, hpct6, hmt6, hx11_6, hrt6⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 63) (by rw [fpCholRowCode_length]; decide) hpct5) hpct5 (by decide)
    obtain ⟨t7, r7, hpct7, hmt7, hx10_7, hrt7⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 64) (by rw [fpCholRowCode_length]; decide) hpct6) hpct6 (by decide)
    obtain ⟨t8, r8, hpct8, hmt8, hx12_8, hrt8⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 65) (by rw [fpCholRowCode_length]; decide) hpct7) hpct7 (by decide)
    obtain ⟨t9, r9, hpct9, hmt9, hx1_9, hrt9⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 66) (by rw [fpCholRowCode_length]; decide) hpct8) hpct8
        (chol_pcAt_jl_small (by omega) (by omega) hB.hbCopy) (by decide)
    have h5_3 : t3.getReg .x5 = BitVec.ofNat 64 (112 * l) := by
      rw [hx5_3, hrt2 .x25 (by decide), hrt1 .x25, hx25, hx5_2,
          show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
    have h11_9 : t9.getReg .x11 = BitVec.ofNat 64 (muRowAddr sb l) := by
      rw [hrt9 .x11 (by decide), hrt8 .x11 (by decide), hrt7 .x11 (by decide), hx11_6, hx6_5,
          hrt4 .x19 (by decide), hrt3 .x19 (by decide), hrt2 .x19 (by decide), hrt1 .x19, hx19,
          hx6_4, lui_val_057, bv64_add, hrt5 .x5 (by decide), hrt4 .x5 (by decide), h5_3, bv64_add]
    have h10_9 : t9.getReg .x10 = BitVec.ofNat 64 (sb + OFF_DIVTMP + 512) := by
      rw [hrt9 .x10 (by decide), hrt8 .x10 (by decide), hx10_7,
          hrt6 .x18 (by decide), hrt5 .x18 (by decide), hrt4 .x18 (by decide), hrt3 .x18 (by decide),
          hrt2 .x18 (by decide), hrt1 .x18, hx18,
          show signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 512 by decide, bv64_add]
    have h12_9 : t9.getReg .x12 = BitVec.ofNat 64 14 := by
      rw [hrt9 .x12 (by decide), hx12_8]; decide
    have hm9 : t9.mem = s.mem :=
      hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))))
    have hcs9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t9.getReg r = s.getReg r := fun r hr h1 =>
      (hrt9 r (cs_ne_temp hr h1).1).trans ((hrt8 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans
        ((hrt7 r (cs_ne_temp hr h1).2.2.2.2.1).trans ((hrt6 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans
          ((hrt5 r (cs_ne_temp hr h1).2.2.1).trans ((hrt4 r (cs_ne_temp hr h1).2.2.1).trans
            ((hrt3 r (cs_ne_temp hr h1).2.1).trans ((hrt2 r (cs_ne_temp hr h1).2.1).trans (hrt1 r))))))))
    have hmr_buf := (mem.muRow_ok (by omega : l < 65)).toRead
    have hdisj_mr : sb + OFF_DIVTMP + 512 + 8 * 14 ≤ muRowAddr sb l ∨
        muRowAddr sb l + 8 * 14 ≤ sb + OFF_DIVTMP + 512 :=
      Or.inr (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega)
    obtain ⟨sf, rcp, hpcf, hregf, hmemf, hcp⟩ :=
      biCopy_spec (ret := myBase + 67) hB.hCopy htmpA hmr_buf (Or.inr hdisj_mr) (by decide)
        (ret_lt_pow64_of_small (by omega)) hpct9 (by rw [hx1_9, show myBase + 66 + 1 = myBase + 67 by omega])
        h10_9 h11_9 h12_9
    have rpre := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
    refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rcp).mono (by omega) (by omega),
      hpcf,
      fun a ha hd => by rw [hmemf a ha (by omega)]; unfold rdW MachineState.getMem; rw [hm9],
      fun r hr h1 => (hregf r (cs_isNotTemp hr)).trans (hcs9 r hr h1),
      ?_⟩
    rw [if_neg hlt]
    unfold getS
    have hu : getU sf (sb + OFF_DIVTMP + 512) 14 = getU s (muRowAddr sb l) 14 := by
      unfold getU
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hcp t (Finset.mem_range.mp ht)]; unfold rdW MachineState.getMem; rw [hm9]
    rw [hu]

/-- Inner-loop multiply-and-subtract (`67..82`): computes
`R_row[j] -= (tmpA * R_row[l]) / 2^384`, increments `l`, and jumps back to `43`. -/
theorem chol_mul_sub_spec {regions : MemoryRegions} {image : Image}
    {myBase bGram sb j l : Nat} {B : Step0LeafBases} {s : State}
    (hslice : SliceAt image myBase (fpCholRowCode myBase B bGram))
    (hB : B.SlicesOk image) (hmy : myBase + 127 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hj : j < 65) (hlj : l < j)
    (hterm_fit : -(2 ^ 895 : Int) ≤ (getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14) / (2 : Int) ^ FP_P ∧
      (getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14) / (2 : Int) ^ FP_P < 2 ^ 895)
    (hsub_fit : -(2 ^ 895 : Int) ≤ getS s (rRowAddr sb j) 14 -
        (getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14) / (2 : Int) ^ FP_P ∧
      getS s (rRowAddr sb j) 14 -
        (getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14) / (2 : Int) ^ FP_P < 2 ^ 895)
    (hpc : s.pc = pcAt (myBase + 67))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 sb)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 l)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (rRowAddr sb j)) :
    ∃ s' : State, GuardedRunsLe regions image s s' 6000 6000 ∧
      s'.pc = pcAt (myBase + 43) ∧
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ rRowAddr sb j ∨ rRowAddr sb j + 112 ≤ a) →
        (a + 8 ≤ sb + OFF_DIVTMP + 640 ∨ sb + OFF_DIVTMP + 864 ≤ a) → rdW s' a = rdW s a) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (l + 1) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → s'.getReg r = s.getReg r) ∧
      getS s' (rRowAddr sb j) 14 = getS s (rRowAddr sb j) 14 -
        (getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14) / (2 : Int) ^ FP_P := by
  have htmpA_rd : BufOk regions image (sb + OFF_DIVTMP + 512) 14 false := by
    have h := (mem.sub_bufOk (byteOff := OFF_DIVTMP + 512) (words := 14)
      (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)).toRead
    rwa [show sb + (OFF_DIVTMP + 512) = sb + OFF_DIVTMP + 512 by omega] at h
  have hprod : BufOk regions image (sb + OFF_DIVTMP + 640) 28 true := by
    have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 640) (words := 28)
      (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
    rwa [show sb + (OFF_DIVTMP + 640) = sb + OFF_DIVTMP + 640 by omega] at h
  have hprod_hi : BufOk regions image (sb + OFF_DIVTMP + 688) 14 false := by
    have h := (hprod.sub (off := 6) (n := 14) (by decide)).toRead
    rwa [show sb + OFF_DIVTMP + 640 + 8 * 6 = sb + OFF_DIVTMP + 688 by omega] at h
  have hrCur := mem.rRow_ok hj
  have hrL := (mem.rRow_ok (by omega : l < 65)).toRead
  -- Call biMulS(prod, tmpA, R_row[l], 14) (67..75)
  obtain ⟨t1, r1, hpct1, hmt1, hx5_1, hrt1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 67) (by rw [fpCholRowCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpct2, hmt2, hx5_2, hrt2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 68) (by rw [fpCholRowCode_length]; decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, r3, hpct3, hmt3, hx6_3, hrt3⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 69) (by rw [fpCholRowCode_length]; decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, r4, hpct4, hmt4, hx6_4, hrt4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 70) (by rw [fpCholRowCode_length]; decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, r5, hpct5, hmt5, hx12_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 71) (by rw [fpCholRowCode_length]; decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, r6, hpct6, hmt6, hx10_6, hrt6⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 72) (by rw [fpCholRowCode_length]; decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, r7, hpct7, hmt7, hx11_7, hrt7⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 73) (by rw [fpCholRowCode_length]; decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, r8, hpct8, hmt8, hx13_8, hrt8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 74) (by rw [fpCholRowCode_length]; decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, r9, hpct9, hmt9, hx1_9, hrt9⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 75) (by rw [fpCholRowCode_length]; decide) hpct8) hpct8
      (chol_pcAt_jl_small (by omega) (by omega) hB.hbMulS) (by decide)
  have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 (112 * l) := by
    rw [hx5_2, hrt1 .x25 (by decide), hx25, hx5_1,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
  have h12_9 : t9.getReg .x12 = BitVec.ofNat 64 (rRowAddr sb l) := by
    rw [hrt9 .x12 (by decide), hrt8 .x12 (by decide), hrt7 .x12 (by decide), hrt6 .x12 (by decide),
        hx12_5, hx6_4, hrt3 .x19 (by decide), hrt2 .x19 (by decide), hrt1 .x19 (by decide), hx19,
        hx6_3, lui_val_055, bv64_add, hrt4 .x5 (by decide), hrt3 .x5 (by decide), h5_2, bv64_add]
  have h10_9 : t9.getReg .x10 = BitVec.ofNat 64 (sb + OFF_DIVTMP + 640) := by
    rw [hrt9 .x10 (by decide), hrt8 .x10 (by decide), hrt7 .x10 (by decide), hx10_6,
        hrt5 .x18 (by decide), hrt4 .x18 (by decide), hrt3 .x18 (by decide), hrt2 .x18 (by decide),
        hrt1 .x18 (by decide), hx18, show signExtend12 (640 : BitVec 12) = BitVec.ofNat 64 640 by decide, bv64_add]
  have h11_9 : t9.getReg .x11 = BitVec.ofNat 64 (sb + OFF_DIVTMP + 512) := by
    rw [hrt9 .x11 (by decide), hrt8 .x11 (by decide), hx11_7,
        hrt6 .x18 (by decide), hrt5 .x18 (by decide), hrt4 .x18 (by decide), hrt3 .x18 (by decide),
        hrt2 .x18 (by decide), hrt1 .x18 (by decide), hx18,
        show signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 512 by decide, bv64_add]
  have h13_9 : t9.getReg .x13 = BitVec.ofNat 64 14 := by
    rw [hrt9 .x13 (by decide), hx13_8]; decide
  have hm9 : t9.mem = s.mem :=
    hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))))
  have hcs9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t9.getReg r = s.getReg r := fun r hr h1 =>
    (hrt9 r (cs_ne_temp hr h1).1).trans ((hrt8 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.1).trans
      ((hrt7 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans ((hrt6 r (cs_ne_temp hr h1).2.2.2.2.1).trans
        ((hrt5 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans ((hrt4 r (cs_ne_temp hr h1).2.2.1).trans
          ((hrt3 r (cs_ne_temp hr h1).2.2.1).trans ((hrt2 r (cs_ne_temp hr h1).2.1).trans
            (hrt1 r (cs_ne_temp hr h1).2.1))))))))
  obtain ⟨m1, rmul, hpcm1, hregm1, hmemm1, hmul_eq⟩ :=
    biMulS_spec (ret := myBase + 76) hB.hMulS hprod htmpA_rd hrL (Or.inr (by omega))
      (Or.inr (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega))
      (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) hpct9
      (by rw [hx1_9, show myBase + 75 + 1 = myBase + 76 by omega]) h10_9 h11_9 h12_9 h13_9
  have hm1_prod : getS m1 (sb + OFF_DIVTMP + 640) 28 =
      getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14 := by
    have h1 : getS t9 (sb + OFF_DIVTMP + 512) 14 = getS s (sb + OFF_DIVTMP + 512) 14 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm9]
    have h2 : getS t9 (rRowAddr sb l) 14 = getS s (rRowAddr sb l) 14 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm9]
    rw [hmul_eq, h1, h2]
  have hm1_shift : getS m1 (sb + OFF_DIVTMP + 688) 14 =
      (getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14) / (2 : Int) ^ FP_P := by
    have hws := getS_word_shift m1 (sb + OFF_DIVTMP + 640) 28 6 (by decide)
    rw [show sb + OFF_DIVTMP + 640 + 8 * 6 = sb + OFF_DIVTMP + 688 by omega,
        show 28 - 6 = 22 by decide, show 64 * 6 = FP_P by decide, hm1_prod] at hws
    exact (getS_trunc_eq (L1 := 14) (L2 := 22) (by decide) (by decide) (fun _ _ => rfl)
      (by rw [hws]; exact hterm_fit.1) (by rw [hws]; exact hterm_fit.2)).trans hws
  -- Call biSub(rCur, rCur, prod + 48, 14) (76..80) + l++ + jump 43 (81..82)
  obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 76) (by rw [fpCholRowCode_length]; decide) hpcm1) hpcm1 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx11_u2, hru2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 77) (by rw [fpCholRowCode_length]; decide) hpcu1) hpcu1 (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx12_u3, hru3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 78) (by rw [fpCholRowCode_length]; decide) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx13_u4, hru4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 79) (by rw [fpCholRowCode_length]; decide) hpcu3) hpcu3 (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx1_u5, hru5⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 80) (by rw [fpCholRowCode_length]; decide) hpcu4) hpcu4
      (chol_pcAt_jl_small (by omega) (by omega) hB.hbSub) (by decide)
  have hcs_m1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = s.getReg r := fun r hr h1 =>
    (hregm1 r (cs_isMulPreserved hr)).trans (hcs9 r hr h1)
  have h10_u5 : u5.getReg .x10 = BitVec.ofNat 64 (rRowAddr sb j) :=
    (hru5 .x10 (by decide)).trans ((hru4 .x10 (by decide)).trans ((hru3 .x10 (by decide)).trans
      ((hru2 .x10 (by decide)).trans (hx10_u1.trans ((hcs_m1 .x26 (by decide) (by decide)).trans hx26)))))
  have h11_u5 : u5.getReg .x11 = BitVec.ofNat 64 (rRowAddr sb j) :=
    (hru5 .x11 (by decide)).trans ((hru4 .x11 (by decide)).trans ((hru3 .x11 (by decide)).trans
      (hx11_u2.trans ((hru1 .x26 (by decide)).trans ((hcs_m1 .x26 (by decide) (by decide)).trans hx26)))))
  have h12_u5 : u5.getReg .x12 = BitVec.ofNat 64 (sb + OFF_DIVTMP + 688) := by
    rw [hru5 .x12 (by decide), hru4 .x12 (by decide), hx12_u3, hru2 .x18 (by decide), hru1 .x18 (by decide),
        hcs_m1 .x18 (by decide) (by decide), hx18, show signExtend12 (688 : BitVec 12) = BitVec.ofNat 64 688 by decide, bv64_add]
  have h13_u5 : u5.getReg .x13 = BitVec.ofNat 64 14 := by
    rw [hru5 .x13 (by decide), hx13_u4]; decide
  have hm_u5 : u5.mem = m1.mem := hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))
  have hcs_u5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u5.getReg r = s.getReg r := fun r hr h1 =>
    (hru5 r (cs_ne_temp hr h1).1).trans ((hru4 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.1).trans
      ((hru3 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans ((hru2 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans
        ((hru1 r (cs_ne_temp hr h1).2.2.2.2.1).trans (hcs_m1 r hr h1)))))
  obtain ⟨v1, rsub, hpcv1, hcsv1, hmemv1, _, hsub_u⟩ :=
    biSub_spec (ret := myBase + 81) hB.hSub hrCur hrCur.toRead hprod_hi (Or.inl rfl)
      (Or.inr (Or.inl (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)))
      (by decide) (ret_lt_pow64_of_small (by omega)) hpcu5
      (by rw [hx1_u5, show myBase + 80 + 1 = myBase + 81 by omega]) h10_u5 h11_u5 h12_u5 h13_u5
  obtain ⟨v2, rv2, hpcv2, hmv2, hx25_v2, hrv2⟩ :=
    step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 81) (by rw [fpCholRowCode_length]; decide) hpcv1) hpcv1
      (by decide) ((hcsv1 .x25 (by decide)).trans ((hcs_u5 .x25 (by decide) (by decide)).trans hx25)) (by decide)
  obtain ⟨sf, rv3, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 82) (by rw [fpCholRowCode_length]; decide) hpcv2) hpcv2
      (chol_pcAt_jl myBase (by omega) (by decide) (by decide))
  have hrCur_u5 : getS u5 (rRowAddr sb j) 14 = getS s (rRowAddr sb j) 14 :=
    getS_congr fun t ht => by
      have : rdW u5 (rRowAddr sb j + 8 * t) = rdW m1 (rRowAddr sb j + 8 * t) := by
        unfold rdW MachineState.getMem; rw [hm_u5]
      rw [this, hmemm1 (rRowAddr sb j + 8 * t) (by have := hrCur.lt_pow64; omega)
        (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega)]
      unfold rdW MachineState.getMem; rw [hm9]
  have hprod_u5 : getS u5 (sb + OFF_DIVTMP + 688) 14 =
      (getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14) / (2 : Int) ^ FP_P := by
    rw [← hm1_shift]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_u5]
  have hrCur_sf : getS sf (rRowAddr sb j) 14 = getS s (rRowAddr sb j) 14 -
      (getS s (sb + OFF_DIVTMP + 512) 14 * getS s (rRowAddr sb l) 14) / (2 : Int) ^ FP_P := by
    have hsf1 : getS sf (rRowAddr sb j) 14 = getS v1 (rRowAddr sb j) 14 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hmv2]
    rw [hsf1]
    have hsub := getS_sub_of_biSub (hL := by decide) hsub_u
      (by rw [hrCur_u5, hprod_u5]; exact hsub_fit.1) (by rw [hrCur_u5, hprod_u5]; exact hsub_fit.2)
    rw [hsub, hrCur_u5, hprod_u5]
  have r1p := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have r2p := (((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5
  have rtot := ((((GuardedRunsLe.of_exact r1p).thenDo rmul).thenDo (GuardedRunsLe.of_exact r2p)).thenDo rsub).thenDo
    (GuardedRunsLe.of_exact (rv2.thenDo rv3))
  exact ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha hnr hnp => by
      have : rdW sf a = rdW v1 a := by unfold rdW MachineState.getMem; rw [hmf, hmv2]
      rw [this, hmemv1 a ha (by omega)]
      have : rdW u5 a = rdW m1 a := by unfold rdW MachineState.getMem; rw [hm_u5]
      rw [this, hmemm1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hm9],
    (hrf .x25).trans hx25_v2,
    fun r hr h1 h25 => (hrf r).trans ((hrv2 r h25).trans ((hcsv1 r hr).trans (hcs_u5 r hr h1))),
    hrCur_sf⟩

/-- Post-inner-loop `MU_row[j]` division (`83..114`): if `j < i`, computes
`MU_row[j] = (R_row[j] * 2^384) / D[j]`; increments `j` and loops back to `25`. -/
theorem chol_mu_div_spec {regions : MemoryRegions} {image : Image}
    {myBase bGram sb i j : Nat} {B : Step0LeafBases} {s : State}
    (hslice : SliceAt image myBase (fpCholRowCode myBase B bGram))
    (hB : B.SlicesOk image) (hmy : myBase + 127 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hi : i < 65) (hji : j ≤ i)
    (hD_pos : j < i → 0 < getS s (dEntryAddr sb j) 14)
    (hMU_fit : j < i →
      -(2 ^ 895 : Int) ≤ (getS s (rRowAddr sb j) 14 * (2 : Int) ^ FP_P) / getS s (dEntryAddr sb j) 14 ∧
      (getS s (rRowAddr sb j) 14 * (2 : Int) ^ FP_P) / getS s (dEntryAddr sb j) 14 < 2 ^ 895)
    (hpc : s.pc = pcAt (myBase + 83))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_DIVTMP))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 sb)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 j)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (rRowAddr sb j)) :
    ∃ s' : State, GuardedRunsLe regions image s s' 1000000 1000000 ∧
      s'.pc = pcAt (myBase + 25) ∧
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ muRowAddr sb j ∨ muRowAddr sb j + 112 ≤ a) →
        (a + 8 ≤ sb + OFF_DIVTMP + 896 ∨ sb + OFF_DIVTMP + 1920 ≤ a) → rdW s' a = rdW s a) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (j + 1) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → s'.getReg r = s.getReg r) ∧
      (j < i → getS s' (muRowAddr sb j) 14 =
        (getS s (rRowAddr sb j) 14 * (2 : Int) ^ FP_P) / getS s (dEntryAddr sb j) 14) := by
  by_cases hlt : j < i
  · have hbr : (s.getReg .x24).toNat < (s.getReg .x21).toNat := by
      rw [hx24, hx21, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlt
    have hnum20 : BufOk regions image (sb + OFF_DIVTMP + 896) 20 true := by
      have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 896) (words := 20)
        (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
      rwa [← Nat.add_assoc] at h
    have hden20 : BufOk regions image (sb + OFF_DIVTMP + 1088) 20 true := by
      have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 1088) (words := 20)
        (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
      rwa [← Nat.add_assoc] at h
    have hq20 : BufOk regions image (sb + OFF_DIVTMP + 1280) 20 true := by
      have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 1280) (words := 20)
        (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
      rwa [← Nat.add_assoc] at h
    have hq14 : BufOk regions image (sb + OFF_DIVTMP + 1280) 14 false :=
      (hq20.sub (off := 0) (n := 14) (by decide)).toRead
    have hrem21 : BufOk regions image (sb + OFF_DIVTMP + 1472) 21 true := by
      have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 1472) (words := 21)
        (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
      rwa [← Nat.add_assoc] at h
    have hscr25 : BufOk regions image (sb + OFF_DIVTMP + 1664) 25 true := by
      have h := mem.sub_bufOk (byteOff := OFF_DIVTMP + 1664) (words := 25)
        (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
      rwa [← Nat.add_assoc] at h
    -- Step A (83..88): biShlWords(num20, rCur, 14, 6)
    obtain ⟨a0, ra0, hpca0, hma0, hra0⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 83) (by rw [fpCholRowCode_length]; decide) hpc) hpc hbr
    obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 84) (by rw [fpCholRowCode_length]; decide) hpca0) hpca0 (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 85) (by rw [fpCholRowCode_length]; decide) hpca1) hpca1 (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 86) (by rw [fpCholRowCode_length]; decide) hpca2) hpca2 (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 87) (by rw [fpCholRowCode_length]; decide) hpca3) hpca3 (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx1_a5, hra5⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 88) (by rw [fpCholRowCode_length]; decide) hpca4) hpca4
        (chol_pcAt_jl_small (by omega) (by omega) hB.hbShlW) (by decide)
    have hma5 : a5.mem = s.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0))))
    have hcsa5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a5.getReg r = s.getReg r := fun r hr h1 =>
      (hra5 r (cs_ne_temp hr h1).1).trans ((hra4 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.1).trans
        ((hra3 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans ((hra2 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans
          ((hra1 r (cs_ne_temp hr h1).2.2.2.2.1).trans (hra0 r)))))
    obtain ⟨sA, rshl, hpcsA, hmemsA, hregsA, _, hnum_eq⟩ :=
      biShlWords_spec (L := 14) (W := 6) (ret := myBase + 89) hB.hShlW hnum20 (mem.rRow_ok (by omega : j < 65)).toRead
        (by decide) (by decide)
        (Or.inr (by unfold rRowAddr OFF_R_ROW OFF_DIVTMP; omega))
        (ret_lt_pow64_of_small (by omega)) hpca5
        (by rw [hx1_a5, show myBase + 88 + 1 = myBase + 89 by omega])
        (by rw [hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide),
                hx10_a1, hra0 .x18, hx18, show signExtend12 (896 : BitVec 12) = BitVec.ofNat 64 896 by decide, bv64_add])
        ((hra5 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans
          (hx11_a2.trans ((hra1 .x26 (by decide)).trans ((hra0 .x26).trans hx26))))))
        (by rw [hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3]; decide)
        (by rw [hra5 .x13 (by decide), hx13_a4]; decide)
    have hcsA : ∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = s.getReg r := fun r hr h1 =>
      (hregsA r hr).trans (hcsa5 r hr h1)
    -- Step B (89..97): biSext(den20, D[j], 14, 20)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 89) (by rw [fpCholRowCode_length]; decide) hpcsA) hpcsA (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ :=
      step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 90) (by rw [fpCholRowCode_length]; decide) hpcb1) hpcb1 (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx6_b3, hrb3⟩ :=
      step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 91) (by rw [fpCholRowCode_length]; decide) hpcb2) hpcb2 (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx6_b4, hrb4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 92) (by rw [fpCholRowCode_length]; decide) hpcb3) hpcb3 (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 93) (by rw [fpCholRowCode_length]; decide) hpcb4) hpcb4 (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx10_b6, hrb6⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 94) (by rw [fpCholRowCode_length]; decide) hpcb5) hpcb5 (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx12_b7, hrb7⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 95) (by rw [fpCholRowCode_length]; decide) hpcb6) hpcb6 (by decide)
    obtain ⟨b8, rb8, hpcb8, hmb8, hx13_b8, hrb8⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 96) (by rw [fpCholRowCode_length]; decide) hpcb7) hpcb7 (by decide)
    obtain ⟨b9, rb9, hpcb9, hmb9, hx1_b9, hrb9⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 97) (by rw [fpCholRowCode_length]; decide) hpcb8) hpcb8
        (chol_pcAt_jl_small (by omega) (by omega) hB.hbSext) (by decide)
    have hmb9 : b9.mem = sA.mem :=
      hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))))
    have hcsb9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b9.getReg r = s.getReg r := fun r hr h1 =>
      (hrb9 r (cs_ne_temp hr h1).1).trans ((hrb8 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.1).trans
        ((hrb7 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans ((hrb6 r (cs_ne_temp hr h1).2.2.2.2.1).trans
          ((hrb5 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans ((hrb4 r (cs_ne_temp hr h1).2.2.1).trans
            ((hrb3 r (cs_ne_temp hr h1).2.2.1).trans ((hrb2 r (cs_ne_temp hr h1).2.1).trans
              ((hrb1 r (cs_ne_temp hr h1).2.1).trans (hcsA r hr h1)))))))))
    have h5_b2 : b2.getReg .x5 = BitVec.ofNat 64 (112 * j) := by
      rw [hx5_b2, hrb1 .x24 (by decide), hcsA .x24 (by decide) (by decide), hx24, hx5_b1,
          show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
    obtain ⟨sB, rsext, hpcsB, hmemsB, hregsB, hden_eq⟩ :=
      biSext_spec (ret := myBase + 98) hB.hSext hden20 (mem.dEntry_ok (by omega : j < 65)).toRead (by decide) (by decide) (by decide)
        (Or.inr (Or.inr (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)))
        (ret_lt_pow64_of_small (by omega)) hpcb9 (by rw [hx1_b9, show myBase + 97 + 1 = myBase + 98 by omega])
        (by rw [hrb9 .x10 (by decide), hrb8 .x10 (by decide), hrb7 .x10 (by decide), hx10_b6,
                hrb5 .x18 (by decide), hrb4 .x18 (by decide), hrb3 .x18 (by decide), hrb2 .x18 (by decide),
                hrb1 .x18 (by decide), hcsA .x18 (by decide) (by decide), hx18,
                show signExtend12 (1088 : BitVec 12) = BitVec.ofNat 64 1088 by decide, bv64_add])
        (by rw [hrb9 .x11 (by decide), hrb8 .x11 (by decide), hrb7 .x11 (by decide), hrb6 .x11 (by decide),
                hx11_b5, hx6_b4, hrb3 .x19 (by decide), hrb2 .x19 (by decide), hrb1 .x19 (by decide),
                hcsA .x19 (by decide) (by decide), hx19, hx6_b3, lui_val_053, bv64_add,
                hrb4 .x5 (by decide), hrb3 .x5 (by decide), h5_b2, bv64_add])
        (by rw [hrb9 .x12 (by decide), hrb8 .x12 (by decide), hx12_b7]; decide)
        (by rw [hrb9 .x13 (by decide), hx13_b8]; decide)
    have hcsB : ∀ r, IsCalleeSaved r → r ≠ .x1 → sB.getReg r = s.getReg r := fun r hr h1 =>
      (hregsB r hr).trans (hcsb9 r hr h1)
    -- Step C (98..104): biDivFloorS(q20, rem21, num20, den20, 20, divScr)
    obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 98) (by rw [fpCholRowCode_length]; decide) hpcsB) hpcsB (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 99) (by rw [fpCholRowCode_length]; decide) hpcc1) hpcc1 (by decide)
    obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 100) (by rw [fpCholRowCode_length]; decide) hpcc2) hpcc2 (by decide)
    obtain ⟨c4, rc4, hpcc4, hmc4, hx13_c4, hrc4⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 101) (by rw [fpCholRowCode_length]; decide) hpcc3) hpcc3 (by decide)
    obtain ⟨c5, rc5, hpcc5, hmc5, hx14_c5, hrc5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 102) (by rw [fpCholRowCode_length]; decide) hpcc4) hpcc4 (by decide)
    obtain ⟨c6, rc6, hpcc6, hmc6, hx15_c6, hrc6⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 103) (by rw [fpCholRowCode_length]; decide) hpcc5) hpcc5 (by decide)
    obtain ⟨c7, rc7, hpcc7, hmc7, hx1_c7, hrc7⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 104) (by rw [fpCholRowCode_length]; decide) hpcc6) hpcc6
        (chol_pcAt_jl_small (by omega) (by omega) (by have := hB.hbDivS; omega)) (by decide)
    have hmc7 : c7.mem = sB.mem := hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))))
    have hcsc7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c7.getReg r = s.getReg r := fun r hr h1 =>
      (hrc7 r (cs_ne_temp hr h1).1).trans ((hrc6 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.2.2).trans
        ((hrc5 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.2.1).trans ((hrc4 r (cs_ne_temp hr h1).2.2.2.2.2.2.2.1).trans
          ((hrc3 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans ((hrc2 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans
            ((hrc1 r (cs_ne_temp hr h1).2.2.2.2.1).trans (hcsB r hr h1)))))))
    have hden_c7 : getS c7 (sb + OFF_DIVTMP + 1088) 20 = getS s (dEntryAddr sb j) 14 := by
      have h1 : getS c7 (sb + OFF_DIVTMP + 1088) 20 = getS sB (sb + OFF_DIVTMP + 1088) 20 :=
        getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc7]
      have h2 : getS b9 (dEntryAddr sb j) 14 = getS s (dEntryAddr sb j) 14 :=
        getS_congr fun t ht => by
          have : rdW b9 (dEntryAddr sb j + 8 * t) = rdW sA (dEntryAddr sb j + 8 * t) := by
            unfold rdW MachineState.getMem; rw [hmb9]
          rw [this, hmemsA (dEntryAddr sb j + 8 * t) (by have := (mem.dEntry_ok (by omega : j < 65)).lt_pow64; omega)
            (by unfold dEntryAddr OFF_D OFF_DIVTMP; omega)]
          unfold rdW MachineState.getMem; rw [hma5]
      rw [h1, hden_eq, h2]
    have hnum_c7 : getS c7 (sb + OFF_DIVTMP + 896) 20 = getS s (rRowAddr sb j) 14 * (2 : Int) ^ FP_P := by
      have h1 : getS c7 (sb + OFF_DIVTMP + 896) 20 = getS sA (sb + OFF_DIVTMP + 896) 20 :=
        getS_congr fun t ht => by
          have : rdW c7 (sb + OFF_DIVTMP + 896 + 8 * t) = rdW sB (sb + OFF_DIVTMP + 896 + 8 * t) := by
            unfold rdW MachineState.getMem; rw [hmc7]
          rw [this, hmemsB (sb + OFF_DIVTMP + 896 + 8 * t) (by have := hnum20.lt_pow64; omega) (by omega)]
          unfold rdW MachineState.getMem; rw [hmb9]
      have h2 : getS a5 (rRowAddr sb j) 14 = getS s (rRowAddr sb j) 14 :=
        getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma5]
      rw [h1, hnum_eq, h2]; rfl
    obtain ⟨sC, rdiv, hpcsC, hmemsC, hregC, hq_eq⟩ :=
      biDivFloorS_spec (ret := myBase + 105) hB.hDivS hB.hDivU hB.hNeg
        ⟨by have := hB.hbDivS; have := hB.hbDivU; omega, by have := hB.hbDivS; have := hB.hbDivU; omega⟩
        ⟨by have := hB.hbDivS; have := hB.hbNeg; omega, by have := hB.hbDivS; have := hB.hbNeg; omega⟩
        ⟨by have := hB.hbDivS; have := hB.hbDivU; omega, by have := hB.hbDivS; have := hB.hbDivU; omega⟩
        ⟨by have := hB.hbDivS; have := hB.hbNeg; omega, by have := hB.hbDivS; have := hB.hbNeg; omega⟩
        (by have := hB.hbDivS; omega)
        hq20 hrem21 hnum20.toRead hden20.toRead hscr25
        (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
        (by decide) (by decide) (by rw [hden_c7]; exact hD_pos hlt)
        (ret_lt_pow64_of_small (by omega)) hpcc7 (by rw [hx1_c7, show myBase + 104 + 1 = myBase + 105 by omega])
        (by rw [hrc7 .x10 (by decide), hrc6 .x10 (by decide), hrc5 .x10 (by decide), hrc4 .x10 (by decide),
                hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, hcsB .x18 (by decide) (by decide), hx18,
                show signExtend12 (1280 : BitVec 12) = BitVec.ofNat 64 1280 by decide, bv64_add])
        (by rw [hrc7 .x11 (by decide), hrc6 .x11 (by decide), hrc5 .x11 (by decide), hrc4 .x11 (by decide),
                hrc3 .x11 (by decide), hx11_c2, hrc1 .x18 (by decide), hcsB .x18 (by decide) (by decide), hx18,
                show signExtend12 (1472 : BitVec 12) = BitVec.ofNat 64 1472 by decide, bv64_add])
        (by rw [hrc7 .x12 (by decide), hrc6 .x12 (by decide), hrc5 .x12 (by decide), hrc4 .x12 (by decide),
                hx12_c3, hrc2 .x18 (by decide), hrc1 .x18 (by decide), hcsB .x18 (by decide) (by decide), hx18,
                show signExtend12 (896 : BitVec 12) = BitVec.ofNat 64 896 by decide, bv64_add])
        (by rw [hrc7 .x13 (by decide), hrc6 .x13 (by decide), hrc5 .x13 (by decide), hx13_c4,
                hrc3 .x18 (by decide), hrc2 .x18 (by decide), hrc1 .x18 (by decide), hcsB .x18 (by decide) (by decide), hx18,
                show signExtend12 (1088 : BitVec 12) = BitVec.ofNat 64 1088 by decide, bv64_add])
        (by rw [hrc7 .x14 (by decide), hrc6 .x14 (by decide), hx14_c5]; decide)
        (by rw [hrc7 .x15 (by decide), hx15_c6, hrc5 .x18 (by decide), hrc4 .x18 (by decide),
                hrc3 .x18 (by decide), hrc2 .x18 (by decide), hrc1 .x18 (by decide), hcsB .x18 (by decide) (by decide), hx18,
                show signExtend12 (1664 : BitVec 12) = BitVec.ofNat 64 1664 by decide, bv64_add])
    have hcsC : ∀ r, IsCalleeSaved r → r ≠ .x1 → sC.getReg r = s.getReg r := fun r hr h1 =>
      (hregC r hr).trans (hcsc7 r hr h1)
    -- Step D (105..114): biCopy(MU_row[j], q20, 14) + j++ + jump 25
    obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 105) (by rw [fpCholRowCode_length]; decide) hpcsC) hpcsC (by decide)
    obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ :=
      step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 106) (by rw [fpCholRowCode_length]; decide) hpcd1) hpcd1 (by decide)
    obtain ⟨d3, rd3, hpcd3, hmd3, hx6_d3, hrd3⟩ :=
      step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 107) (by rw [fpCholRowCode_length]; decide) hpcd2) hpcd2 (by decide)
    obtain ⟨d4, rd4, hpcd4, hmd4, hx6_d4, hrd4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 108) (by rw [fpCholRowCode_length]; decide) hpcd3) hpcd3 (by decide)
    obtain ⟨d5, rd5, hpcd5, hmd5, hx10_d5, hrd5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 109) (by rw [fpCholRowCode_length]; decide) hpcd4) hpcd4 (by decide)
    obtain ⟨d6, rd6, hpcd6, hmd6, hx11_d6, hrd6⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 110) (by rw [fpCholRowCode_length]; decide) hpcd5) hpcd5 (by decide)
    obtain ⟨d7, rd7, hpcd7, hmd7, hx12_d7, hrd7⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 111) (by rw [fpCholRowCode_length]; decide) hpcd6) hpcd6 (by decide)
    obtain ⟨d8, rd8, hpcd8, hmd8, hx1_d8, hrd8⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 112) (by rw [fpCholRowCode_length]; decide) hpcd7) hpcd7
        (chol_pcAt_jl_small (by omega) (by omega) hB.hbCopy) (by decide)
    have hmd8 : d8.mem = sC.mem :=
      hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))
    have hcsd8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d8.getReg r = s.getReg r := fun r hr h1 =>
      (hrd8 r (cs_ne_temp hr h1).1).trans ((hrd7 r (cs_ne_temp hr h1).2.2.2.2.2.2.1).trans
        ((hrd6 r (cs_ne_temp hr h1).2.2.2.2.2.1).trans ((hrd5 r (cs_ne_temp hr h1).2.2.2.2.1).trans
          ((hrd4 r (cs_ne_temp hr h1).2.2.1).trans ((hrd3 r (cs_ne_temp hr h1).2.2.1).trans
            ((hrd2 r (cs_ne_temp hr h1).2.1).trans ((hrd1 r (cs_ne_temp hr h1).2.1).trans (hcsC r hr h1))))))))
    have h5_d2 : d2.getReg .x5 = BitVec.ofNat 64 (112 * j) := by
      rw [hx5_d2, hrd1 .x24 (by decide), hcsC .x24 (by decide) (by decide), hx24, hx5_d1,
          show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
    obtain ⟨sD, rcp, hpcsD, hregD, hmemD, hcpD⟩ :=
      biCopy_spec (ret := myBase + 113) hB.hCopy (mem.muRow_ok (by omega : j < 65)) hq14
        (Or.inr (Or.inl (by unfold muRowAddr OFF_MU_ROW OFF_DIVTMP; omega)))
        (by decide) (ret_lt_pow64_of_small (by omega)) hpcd8
        (by rw [hx1_d8, show myBase + 112 + 1 = myBase + 113 by omega])
        (by rw [hrd8 .x10 (by decide), hrd7 .x10 (by decide), hrd6 .x10 (by decide), hx10_d5, hx6_d4,
                hrd3 .x19 (by decide), hrd2 .x19 (by decide), hrd1 .x19 (by decide), hcsC .x19 (by decide) (by decide),
                hx19, hx6_d3, lui_val_057, bv64_add, hrd4 .x5 (by decide), hrd3 .x5 (by decide), h5_d2, bv64_add])
        (by rw [hrd8 .x11 (by decide), hrd7 .x11 (by decide), hx11_d6, hrd5 .x18 (by decide), hrd4 .x18 (by decide),
                hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide), hcsC .x18 (by decide) (by decide), hx18,
                show signExtend12 (1280 : BitVec 12) = BitVec.ofNat 64 1280 by decide, bv64_add])
        (by rw [hrd8 .x12 (by decide), hx12_d7]; decide)
    obtain ⟨e1, re1, hpce1, hme1, hx24_e1, hre1⟩ :=
      step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 113) (by rw [fpCholRowCode_length]; decide) hpcsD) hpcsD
        (by decide) ((hregD .x24 (by decide)).trans ((hcsd8 .x24 (by decide) (by decide)).trans hx24)) (by decide)
    obtain ⟨sf, re2, hpcf, hmf, hrf⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 114) (by rw [fpCholRowCode_length]; decide) hpce1) hpce1
        (chol_pcAt_jl myBase (by omega) (by decide) (by decide))
    have hmu_sf : getS sf (muRowAddr sb j) 14 =
        (getS s (rRowAddr sb j) 14 * (2 : Int) ^ FP_P) / getS s (dEntryAddr sb j) 14 := by
      have hsf1 : getS sf (muRowAddr sb j) 14 = getS sD (muRowAddr sb j) 14 :=
        getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hme1]
      rw [hsf1]
      have htr := getS_trunc_eq (s := sC) (s' := sD) (dst := muRowAddr sb j) (src := sb + OFF_DIVTMP + 1280)
        (L1 := 14) (L2 := 20) (by decide) (by decide)
        (fun t ht => by rw [hcpD t ht]; unfold rdW MachineState.getMem; rw [hmd8])
        (by rw [hq_eq, hnum_c7, hden_c7]; exact (hMU_fit hlt).1)
        (by rw [hq_eq, hnum_c7, hden_c7]; exact (hMU_fit hlt).2)
      rw [htr, hq_eq, hnum_c7, hden_c7]
    have rA := (GuardedRunsLe.of_exact (((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5)).thenDo
      (GuardedRunsLe.of_exact rshl)
    have rB := (GuardedRunsLe.of_exact ((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9)).thenDo
      (GuardedRunsLe.of_exact rsext)
    have rC := (GuardedRunsLe.of_exact ((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7)).thenDo rdiv
    have rD := ((GuardedRunsLe.of_exact (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8)).thenDo rcp).thenDo
      (GuardedRunsLe.of_exact (re1.thenDo re2))
    exact ⟨sf, (((rA.thenDo rB).thenDo rC).thenDo rD).mono (by omega) (by omega), hpcf,
      fun a ha hnm hnd => by
        have : rdW sf a = rdW sD a := by unfold rdW MachineState.getMem; rw [hmf, hme1]
        rw [this, hmemD a ha (by omega)]
        have : rdW d8 a = rdW sC a := by unfold rdW MachineState.getMem; rw [hmd8]
        rw [this, hmemsC a ha (by omega) (by omega) (by omega)]
        have : rdW c7 a = rdW sB a := by unfold rdW MachineState.getMem; rw [hmc7]
        rw [this, hmemsB a ha (by omega)]
        have : rdW b9 a = rdW sA a := by unfold rdW MachineState.getMem; rw [hmb9]
        rw [this, hmemsA a ha (by omega)]; unfold rdW MachineState.getMem; rw [hma5],
      (hrf .x24).trans hx24_e1,
      fun r hr h1 h24 => (hrf r).trans ((hre1 r h24).trans ((hregD r (cs_isNotTemp hr)).trans (hcsd8 r hr h1))),
      fun _ => hmu_sf⟩
  · have hge : (s.getReg .x21).toNat ≤ (s.getReg .x24).toNat := by
      rw [hx24, hx21, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨e0, re0, hpce0, hme0, hre0⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 83) (by rw [fpCholRowCode_length]; decide) hpc) hpc hge
        (chol_pcAt_br myBase (by omega) (by decide) (by decide))
    obtain ⟨e1, re1, hpce1, hme1, hx24_e1, hre1⟩ :=
      step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 113) (by rw [fpCholRowCode_length]; decide) hpce0) hpce0
        (by decide) ((hre0 .x24).trans hx24) (by decide)
    obtain ⟨sf, re2, hpcf, hmf, hrf⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 114) (by rw [fpCholRowCode_length]; decide) hpce1) hpce1
        (chol_pcAt_jl myBase (by omega) (by decide) (by decide))
    exact ⟨sf, (GuardedRunsLe.of_exact ((re0.thenDo re1).thenDo re2)).mono (by omega) (by omega), hpcf,
      fun a _ _ _ => by unfold rdW MachineState.getMem; rw [hmf, hme1, hme0],
      (hrf .x24).trans hx24_e1,
      fun r _ _ h24 => (hrf r).trans ((hre1 r h24).trans (hre0 r)),
      fun h => absurd h hlt⟩


end Submission.Step0
