import Submission.Step0.GenFPGramShift
import Submission.Step0Base.FPEnumMath

/-!
# Relocatable RV64IM Fincke-Pohst Enumerator: Code & Sub-Blocks (`GenFPEnumSub`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
`(B : Step0LeafBases)` with ZERO hardcoded PCs and ZERO `sp` reliance, preserving ALL `IsCalleeSaved`.
Supports ANY block size `1 ≤ q ≤ 28` (in particular `2 ≤ q ≤ 28`) and ANY `a + q ≤ 65` with
`FP_P = 384`, `FP_L_MU = 7` (`56` B lower-tri), `FP_L_W = 14` (`112` B `D`).

Provides:
1. Complete relocatable `fpEnumCode (myBase : Nat) (B : Step0LeafBases)` (286 instrs) and label table.
2. Workspace layout (`work` = 8192 words = 64 KiB), `EnumMemOk`, `EnumRegs`, `FPEnumArithOk`,
   `BestInv`, `EnumStatic`, and disjointness/framing helpers.
3. Verified sub-block specs:
   - `run_fpEnum_prologue_init` (`0..78`)
   - `run_fpEnum_fresh_sj` (`78..116`)
   - `run_fpEnum_fresh_iv` (`116..180`)
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common HermiteSVP.Gen

-- =====================================================================
-- Section 1: Workspace Offsets, Label Indices & `fpEnumCode` (286 instrs)
-- =====================================================================

-- Offsets relative to `x8 = work` (all `< 2048`)
scoped notation "OFF_E_X"      => (128 : Nat)   -- `xArr[0..27]` (28 words, `[128, 384)`)
scoped notation "OFF_E_HI"     => (384 : Nat)   -- `hiArr[0..27]` (28 words, `[384, 640)`)
scoped notation "OFF_E_NZ"     => (640 : Nat)   -- `nzArr[0..27]` (28 words, `[640, 896)`)
scoped notation "OFF_E_REM0"   => (896 : Nat)   -- `rem0[0..13]` (14 limbs, `[896, 1024)`)
scoped notation "OFF_E_BREM"   => (1024 : Nat)  -- `bestRem[0..13]` (14 limbs, `[1024, 1152)`)
scoped notation "OFF_E_T0"     => (1152 : Nat)  -- `t0[0..13]` (14 limbs, `[1152, 1280)`)
scoped notation "OFF_E_T1"     => (1280 : Nat)  -- `t1[0..13]` (14 limbs, `[1280, 1408)`)
scoped notation "OFF_E_T2"     => (1408 : Nat)  -- `t2[0..13]` (14 limbs, `[1408, 1536)`)
scoped notation "OFF_E_TPROD"  => (1536 : Nat)  -- `tProd[0..27]` (28 limbs, `[1536, 1792)`)
scoped notation "OFF_E_TDIVQ"  => (1792 : Nat)  -- `tDivQ[0..27]` (28 limbs, `[1792, 2048)`)
-- Offsets relative to `x23 = work + 2048`
scoped notation "OFF_E_MID"    => (2048 : Nat)  -- `x23 = work + 2048`
scoped notation "OFF_E_TDIVR"  => (2048 : Nat)  -- `tDivR[0..28]` (`x23 + 0`, `[2048, 2304)`)
scoped notation "OFF_E_TDIVD"  => (2304 : Nat)  -- `tDivD[0..27]` (`x23 + 256`, `[2304, 2560)`)
scoped notation "OFF_E_ISQRES" => (2560 : Nat)  -- `tIsqRes[0..3]` (`x23 + 512`, `[2560, 2688)`)
scoped notation "OFF_E_ISQREM" => (2688 : Nat)  -- `tIsqRem[0..3]` (`x23 + 640`, `[2688, 2816)`)
scoped notation "OFF_E_TONE"   => (2816 : Nat)  -- `tOne[0..13]` (`x23 + 768`, `[2816, 2944)`)
scoped notation "OFF_E_TSMALL" => (2944 : Nat)  -- `tSmall[0..13]` (`x23 + 896`, `[2944, 3072)`)
scoped notation "OFF_E_REM"    => (3072 : Nat)  -- `remArr[0..28]` (`x23 + 1024`, 29*112 B, `[3072, 6656)`)
-- Offset relative to `x24 = work + 6656`
scoped notation "OFF_E_SJ"     => (6656 : Nat)  -- `sjArr[0..27]` (`x24 + 0`, 28*112 B, `[6656, 10240)`)
scoped notation "ENUM_WORK_USED" => (10240 : Nat) -- `≤ 8 * 8192 = 65536`

-- Instruction label offsets inside `fpEnumCode`
scoped notation "LBL_EN_INIT"     => (25 : Nat)
scoped notation "LBL_EN_FRESH"    => (78 : Nat)
scoped notation "LBL_EN_SJ_LP"    => (85 : Nat)
scoped notation "LBL_EN_SJ_NEXT"  => (114 : Nat)
scoped notation "LBL_EN_FRESH_IV" => (116 : Nat)
scoped notation "LBL_EN_TRY"      => (180 : Nat)
scoped notation "LBL_EN_LEAF"     => (242 : Nat)
scoped notation "LBL_EN_NEXT"     => (264 : Nat)
scoped notation "LBL_EN_UP"       => (270 : Nat)
scoped notation "LBL_EN_EPI"      => (272 : Nat)

abbrev enumMuAddr (muBase i j : Nat) : Nat := muBase + 56 * (i * (i - 1) / 2 + j)
abbrev enumDAddr  (dBase j : Nat) : Nat := dBase + 112 * j
abbrev enumXAddr  (work r : Nat) : Nat := work + OFF_E_X + 8 * r
abbrev enumHiAddr (work r : Nat) : Nat := work + OFF_E_HI + 8 * r
abbrev enumNzAddr (work r : Nat) : Nat := work + OFF_E_NZ + 8 * r
abbrev enumRemAddr (work r : Nat) : Nat := work + OFF_E_REM + 112 * r
abbrev enumSjAddr  (work r : Nat) : Nat := work + OFF_E_SJ + 112 * r

/-- Chunk A (`0..77`, 78 instrs): prologue & initialization. -/
def fpEnumCodeA (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- Prologue (0..24): save ra, x8, x9, x18..x27; pin args and workspace bases
  [ .base (.SD   .x15 .x1  (0 : BitVec 12))          -- 0:   work[0]  = ra
  , .base (.SD   .x15 .x8  (8 : BitVec 12))          -- 1:   work[1]  = x8
  , .base (.SD   .x15 .x9  (16 : BitVec 12))         -- 2:   work[2]  = x9
  , .base (.SD   .x15 .x18 (24 : BitVec 12))         -- 3:   work[3]  = x18
  , .base (.SD   .x15 .x19 (32 : BitVec 12))         -- 4:   work[4]  = x19
  , .base (.SD   .x15 .x20 (40 : BitVec 12))         -- 5:   work[5]  = x20
  , .base (.SD   .x15 .x21 (48 : BitVec 12))         -- 6:   work[6]  = x21
  , .base (.SD   .x15 .x22 (56 : BitVec 12))         -- 7:   work[7]  = x22
  , .base (.SD   .x15 .x23 (64 : BitVec 12))         -- 8:   work[8]  = x23
  , .base (.SD   .x15 .x24 (72 : BitVec 12))         -- 9:   work[9]  = x24
  , .base (.SD   .x15 .x25 (80 : BitVec 12))         -- 10:  work[10] = x25
  , .base (.SD   .x15 .x26 (88 : BitVec 12))         -- 11:  work[11] = x26
  , .base (.SD   .x15 .x27 (96 : BitVec 12))         -- 12:  work[12] = x27
  , .base (.ADDI .x8  .x15 (0 : BitVec 12))          -- 13:  x8  = work
  , .base (.ADDI .x9  .x10 (0 : BitVec 12))          -- 14:  x9  = muBase
  , .base (.ADDI .x18 .x11 (0 : BitVec 12))          -- 15:  x18 = dBase
  , .base (.ADDI .x19 .x12 (0 : BitVec 12))          -- 16:  x19 = a
  , .base (.ADDI .x20 .x13 (0 : BitVec 12))          -- 17:  x20 = q
  , .base (.ADDI .x21 .x14 (0 : BitVec 12))          -- 18:  x21 = bestXOut
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))          -- 19:  1
  , .base (.SLLI .x5  .x5  (11 : BitVec 6))          -- 20:  2048
  , .base (.ADD  .x23 .x8  .x5)                      -- 21:  x23 = work + 2048
  , .base (.ADDI .x5  .x0  (13 : BitVec 12))         -- 22:  13
  , .base (.SLLI .x5  .x5  (9 : BitVec 6))           -- 23:  6656
  , .base (.ADD  .x24 .x8  .x5)                      -- 24:  x24 = work + 6656
  -- LBL_EN_INIT = 25: bestXOut = e_0, tOne = 1, rem0 = (1001 * D[a]) / 1000 + 1, r = q - 1 (25..77)
  , .base (.ADDI .x10 .x21 (0 : BitVec 12))          -- 25:  bestXOut
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))          -- 26:  q
  , .base (.JAL  .x1  (relJalOff (myBase + 27) B.bZero)) -- 27: biZero(bestXOut, q)
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))          -- 28:  1
  , .base (.SD   .x21 .x5  (0 : BitVec 12))          -- 29:  bestXOut[0] = 1
  , .base (.ADDI .x10 .x23 (768 : BitVec 12))        -- 30:  tOne
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))         -- 31:  14
  , .base (.JAL  .x1  (relJalOff (myBase + 32) B.bZero)) -- 32: biZero(tOne, 14)
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))          -- 33:  1
  , .base (.SD   .x23 .x5  (768 : BitVec 12))        -- 34:  tOne[0] = 1
  , .base (.ADDI .x10 .x23 (896 : BitVec 12))        -- 35:  tSmall
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))         -- 36:  14
  , .base (.JAL  .x1  (relJalOff (myBase + 37) B.bZero)) -- 37: biZero(tSmall, 14)
  , .base (.ADDI .x5  .x0  (1001 : BitVec 12))       -- 38:  1001
  , .base (.SD   .x23 .x5  (896 : BitVec 12))        -- 39:  tSmall[0] = 1001
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 40:  112
  , .base (.MUL  .x5  .x19 .x5)                      -- 41:  112 * a
  , .base (.ADD  .x11 .x18 .x5)                      -- 42:  &D[a]
  , .base (.ADDI .x10 .x8  (1536 : BitVec 12))       -- 43:  tProd
  , .base (.ADDI .x12 .x23 (896 : BitVec 12))        -- 44:  tSmall
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 45:  14
  , .base (.JAL  .x1  (relJalOff (myBase + 46) B.bMulU)) -- 46: biMulU(tProd, &D[a], tSmall, 14)
  , .base (.ADDI .x10 .x23 (256 : BitVec 12))        -- 47:  tDivD
  , .base (.ADDI .x11 .x0  (15 : BitVec 12))         -- 48:  15
  , .base (.JAL  .x1  (relJalOff (myBase + 49) B.bZero)) -- 49: biZero(tDivD, 15)
  , .base (.ADDI .x5  .x0  (1000 : BitVec 12))       -- 50:  1000
  , .base (.SD   .x23 .x5  (256 : BitVec 12))        -- 51:  tDivD[0] = 1000
  , .base (.ADDI .x10 .x8  (1792 : BitVec 12))       -- 52:  tDivQ
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))          -- 53:  tDivR
  , .base (.ADDI .x12 .x8  (1536 : BitVec 12))       -- 54:  tProd
  , .base (.ADDI .x13 .x23 (256 : BitVec 12))        -- 55:  tDivD
  , .base (.ADDI .x14 .x0  (15 : BitVec 12))         -- 56:  15
  , .base (.JAL  .x1  (relJalOff (myBase + 57) B.bDivU)) -- 57: biDivU(tDivQ, tDivR, tProd, tDivD, 15)
  , .base (.ADDI .x10 .x8  (896 : BitVec 12))        -- 58:  rem0
  , .base (.ADDI .x11 .x8  (1792 : BitVec 12))       -- 59:  tDivQ
  , .base (.ADDI .x12 .x23 (768 : BitVec 12))        -- 60:  tOne
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 61:  14
  , .base (.JAL  .x1  (relJalOff (myBase + 62) B.bAdd))  -- 62: biAdd(rem0, tDivQ, tOne, 14)
  , .base (.ADDI .x10 .x8  (1024 : BitVec 12))       -- 63:  bestRem
  , .base (.ADDI .x11 .x8  (896 : BitVec 12))        -- 64:  rem0
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 65:  14
  , .base (.JAL  .x1  (relJalOff (myBase + 66) B.bCopy)) -- 66: biCopy(bestRem, rem0, 14)
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 67:  112
  , .base (.MUL  .x5  .x20 .x5)                      -- 68:  112 * q
  , .base (.ADDI .x6  .x23 (1024 : BitVec 12))       -- 69:  remArr
  , .base (.ADD  .x10 .x6  .x5)                      -- 70:  &remArr[q]
  , .base (.ADDI .x11 .x8  (896 : BitVec 12))        -- 71:  rem0
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 72:  14
  , .base (.JAL  .x1  (relJalOff (myBase + 73) B.bCopy)) -- 73: biCopy(&remArr[q], rem0, 14)
  , .base (.ADDI .x22 .x20 (BitVec.ofInt 12 (-1)))   -- 74:  r = q - 1
  , .base (.SLLI .x5  .x22 (3 : BitVec 6))           -- 75:  8 * (q - 1)
  , .base (.ADD  .x5  .x8  .x5)                      -- 76:  work + 8 * (q - 1)
  , .base (.SD   .x5  .x0  (640 : BitVec 12))        -- 77:  nzArr[q - 1] = 0
  ]

/-- Chunk B1 (`78..115`, 38 instrs): `en_fresh_sj` loop. -/
def fpEnumCodeB1 (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- LBL_EN_FRESH = 78: compute sjArr[r] = ∑_{t=r+1}^{q-1} xArr[t] * MU[a+t, a+r] (78..115)
  [ .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 78:  112
  , .base (.MUL  .x5  .x22 .x5)                      -- 79:  112 * r
  , .base (.ADD  .x27 .x24 .x5)                      -- 80:  x27 = &sjArr[r]
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))          -- 81:  &sjArr[r]
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))         -- 82:  14
  , .base (.JAL  .x1  (relJalOff (myBase + 83) B.bZero)) -- 83: biZero(&sjArr[r], 14)
  , .base (.ADDI .x25 .x22 (1 : BitVec 12))          -- 84:  t = r + 1
  -- LBL_EN_SJ_LP = 85
  , .base (.BGEU .x25 .x20 (relBranchOff 85 116))    -- 85:  if t >= q goto LBL_EN_FRESH_IV
  , .base (.SLLI .x5  .x25 (3 : BitVec 6))           -- 86:  8 * t
  , .base (.ADD  .x5  .x8  .x5)                      -- 87:  work + 8 * t
  , .base (.LD   .x5  .x5  (128 : BitVec 12))        -- 88:  xt = xArr[t]
  , .base (.BEQ  .x5  .x0  (relBranchOff 89 114))    -- 89:  if xt == 0 goto LBL_EN_SJ_NEXT
  , .base (.SD   .x23 .x5  (896 : BitVec 12))        -- 90:  tSmall[0] = xt
  , .base (.ADDI .x10 .x23 (896 : BitVec 12))        -- 91:  tSmall
  , .base (.ADDI .x11 .x23 (896 : BitVec 12))        -- 92:  tSmall
  , .base (.ADDI .x12 .x0  (1 : BitVec 12))          -- 93:  1
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))          -- 94:  7
  , .base (.JAL  .x1  (relJalOff (myBase + 95) B.bSext)) -- 95: biSext(tSmall, tSmall, 1, 7)
  , .base (.ADD  .x5  .x19 .x25)                     -- 96:  i = a + t
  , .base (.ADDI .x6  .x5  (BitVec.ofInt 12 (-1)))   -- 97:  i - 1
  , .base (.MUL  .x5  .x5  .x6)                      -- 98:  i * (i - 1)
  , .base (.SRLI .x5  .x5  (1 : BitVec 6))           -- 99:  i * (i - 1) / 2
  , .base (.ADD  .x6  .x19 .x22)                     -- 100: j = a + r
  , .base (.ADD  .x5  .x5  .x6)                      -- 101: triIdx(a+t, a+r)
  , .base (.ADDI .x6  .x0  (56 : BitVec 12))         -- 102: 56
  , .base (.MUL  .x5  .x5  .x6)                      -- 103: 56 * triIdx
  , .base (.ADD  .x12 .x9  .x5)                      -- 104: &MU[a+t, a+r]
  , .base (.ADDI .x10 .x8  (1536 : BitVec 12))       -- 105: tProd
  , .base (.ADDI .x11 .x23 (896 : BitVec 12))        -- 106: tSmall
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))          -- 107: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 108) B.bMulS)) -- 108: biMulS(tProd, tSmall, &MU, 7)
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))          -- 109: &sjArr[r]
  , .base (.ADDI .x11 .x27 (0 : BitVec 12))          -- 110: &sjArr[r]
  , .base (.ADDI .x12 .x8  (1536 : BitVec 12))       -- 111: tProd
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 112: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 113) B.bAdd))  -- 113: biAdd(&sjArr[r], &sjArr[r], tProd, 14)
  -- LBL_EN_SJ_NEXT = 114
  , .base (.ADDI .x25 .x25 (1 : BitVec 12))          -- 114: t++
  , .base (.JAL  .x0  (relJalOff 115 85))            -- 115: goto LBL_EN_SJ_LP
  ]

/-- Chunk B2 (`116..179`, 64 instrs): `en_fresh_iv` interval bounds. -/
def fpEnumCodeB2 (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- LBL_EN_FRESH_IV = 116: compute fpRad64, fpHi -> hiArr[r], fpLo -> xArr[r] (116..179)
  [ .base (.ADDI .x5  .x22 (1 : BitVec 12))          -- 116: r + 1
  , .base (.ADDI .x6  .x0  (112 : BitVec 12))        -- 117: 112
  , .base (.MUL  .x5  .x5  .x6)                      -- 118: 112 * (r + 1)
  , .base (.ADDI .x6  .x23 (1024 : BitVec 12))       -- 119: remArr
  , .base (.ADD  .x11 .x6  .x5)                      -- 120: &remArr[r + 1]
  , .base (.ADDI .x10 .x8  (1536 : BitVec 12))       -- 121: tProd
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 122: 14
  , .base (.ADDI .x13 .x0  (2 : BitVec 12))          -- 123: 2 (<< 128)
  , .base (.JAL  .x1  (relJalOff (myBase + 124) B.bShlW)) -- 124: biShlWords(tProd, &remArr[r+1], 14, 2)
  , .base (.ADD  .x5  .x19 .x22)                     -- 125: a + r
  , .base (.ADDI .x6  .x0  (112 : BitVec 12))        -- 126: 112
  , .base (.MUL  .x5  .x5  .x6)                      -- 127: 112 * (a + r)
  , .base (.ADD  .x11 .x18 .x5)                      -- 128: &D[a + r]
  , .base (.ADDI .x10 .x23 (256 : BitVec 12))        -- 129: tDivD
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 130: 14
  , .base (.ADDI .x13 .x0  (16 : BitVec 12))         -- 131: 16
  , .base (.JAL  .x1  (relJalOff (myBase + 132) B.bSext)) -- 132: biSext(tDivD, &D[a+r], 14, 16)
  , .base (.ADDI .x10 .x8  (1792 : BitVec 12))       -- 133: tDivQ
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))          -- 134: tDivR
  , .base (.ADDI .x12 .x8  (1536 : BitVec 12))       -- 135: tProd
  , .base (.ADDI .x13 .x23 (256 : BitVec 12))        -- 136: tDivD
  , .base (.ADDI .x14 .x0  (16 : BitVec 12))         -- 137: 16
  , .base (.JAL  .x1  (relJalOff (myBase + 138) B.bDivU)) -- 138: biDivU(tDivQ, tDivR, tProd, tDivD, 16)
  , .base (.ADDI .x10 .x23 (640 : BitVec 12))        -- 139: tIsqRem
  , .base (.ADDI .x11 .x8  (1792 : BitVec 12))       -- 140: tDivQ
  , .base (.ADDI .x12 .x23 (768 : BitVec 12))        -- 141: tOne
  , .base (.ADDI .x13 .x0  (4 : BitVec 12))          -- 142: 4
  , .base (.JAL  .x1  (relJalOff (myBase + 143) B.bAdd))  -- 143: biAdd(tIsqRem, tDivQ, tOne, 4)
  , .base (.ADDI .x10 .x23 (512 : BitVec 12))        -- 144: tIsqRes
  , .base (.ADDI .x11 .x23 (640 : BitVec 12))        -- 145: tIsqRem
  , .base (.ADDI .x12 .x0  (2 : BitVec 12))          -- 146: L = 2
  , .base (.JAL  .x1  (relJalOff (myBase + 147) B.bIsqrt)) -- 147: biIsqrt(tIsqRes, tIsqRem, 2)
  , .base (.ADDI .x10 .x8  (1280 : BitVec 12))       -- 148: t1
  , .base (.ADDI .x11 .x23 (512 : BitVec 12))        -- 149: tIsqRes
  , .base (.ADDI .x12 .x23 (768 : BitVec 12))        -- 150: tOne
  , .base (.ADDI .x13 .x0  (3 : BitVec 12))          -- 151: 3
  , .base (.JAL  .x1  (relJalOff (myBase + 152) B.bAdd))  -- 152: biAdd(t1, tIsqRes, tOne, 3) (= fpRad64)
  , .base (.ADDI .x10 .x8  (1152 : BitVec 12))       -- 153: t0
  , .base (.ADDI .x11 .x27 (40 : BitVec 12))         -- 154: &sjArr[r] + 40 (>> 320)
  , .base (.ADDI .x12 .x0  (3 : BitVec 12))          -- 155: 3
  , .base (.JAL  .x1  (relJalOff (myBase + 156) B.bNeg))  -- 156: biNeg(t0, &sjArr[r]+40, 3) (= -sj64)
  , .base (.ADDI .x10 .x8  (1408 : BitVec 12))       -- 157: t2
  , .base (.ADDI .x11 .x8  (1152 : BitVec 12))       -- 158: t0
  , .base (.ADDI .x12 .x8  (1280 : BitVec 12))       -- 159: t1
  , .base (.ADDI .x13 .x0  (3 : BitVec 12))          -- 160: 3
  , .base (.JAL  .x1  (relJalOff (myBase + 161) B.bAdd))  -- 161: biAdd(t2, t0, t1, 3)
  , .base (.LD   .x5  .x8  (1416 : BitVec 12))       -- 162: t2[1] = fpHi
  , .base (.SLLI .x6  .x22 (3 : BitVec 6))           -- 163: 8 * r
  , .base (.ADD  .x6  .x8  .x6)                      -- 164: work + 8 * r
  , .base (.SD   .x6  .x5  (384 : BitVec 12))        -- 165: hiArr[r] = fpHi
  , .base (.ADDI .x10 .x8  (1408 : BitVec 12))       -- 166: t2
  , .base (.ADDI .x11 .x8  (1152 : BitVec 12))       -- 167: t0
  , .base (.ADDI .x12 .x8  (1280 : BitVec 12))       -- 168: t1
  , .base (.ADDI .x13 .x0  (3 : BitVec 12))          -- 169: 3
  , .base (.JAL  .x1  (relJalOff (myBase + 170) B.bSub))  -- 170: biSub(t2, t0, t1, 3)
  , .base (.ADDI .x10 .x8  (1408 : BitVec 12))       -- 171: t2
  , .base (.ADDI .x11 .x8  (1408 : BitVec 12))       -- 172: t2
  , .base (.ADDI .x12 .x23 (768 : BitVec 12))        -- 173: tOne
  , .base (.ADDI .x13 .x0  (3 : BitVec 12))          -- 174: 3
  , .base (.JAL  .x1  (relJalOff (myBase + 175) B.bSub))  -- 175: biSub(t2, t2, tOne, 3)
  , .base (.LD   .x5  .x8  (1416 : BitVec 12))       -- 176: t2[1] = fpLo
  , .base (.SLLI .x6  .x22 (3 : BitVec 6))           -- 177: 8 * r
  , .base (.ADD  .x6  .x8  .x6)                      -- 178: work + 8 * r
  , .base (.SD   .x6  .x5  (128 : BitVec 12))        -- 179: xArr[r] = fpLo
  ]

/-- Chunk C (`180..241`, 62 instrs): `en_try` candidate evaluation & dispatch. -/
def fpEnumCodeC (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- LBL_EN_TRY = 180: test xr <= hi, compute fpTerm, dispatch (180..241)
  [ .base (.SLLI .x6  .x22 (3 : BitVec 6))           -- 180: 8 * r
  , .base (.ADD  .x6  .x8  .x6)                      -- 181: work + 8 * r
  , .base (.LD   .x26 .x6  (128 : BitVec 12))        -- 182: x26 = xr = xArr[r]
  , .base (.LD   .x5  .x6  (384 : BitVec 12))        -- 183: x5  = hi = hiArr[r]
  , .base (.BLT  .x5  .x26 (relBranchOff 184 270))   -- 184: if hi <s xr goto LBL_EN_UP
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 185: 112
  , .base (.MUL  .x5  .x22 .x5)                      -- 186: 112 * r
  , .base (.ADD  .x11 .x24 .x5)                      -- 187: &sjArr[r]
  , .base (.ADDI .x10 .x8  (1152 : BitVec 12))       -- 188: t0
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 189: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 190) B.bCopy)) -- 190: biCopy(t0, &sjArr[r], 14)
  , .base (.SD   .x23 .x26 (896 : BitVec 12))        -- 191: tSmall[0] = xr
  , .base (.ADDI .x10 .x23 (896 : BitVec 12))        -- 192: tSmall
  , .base (.ADDI .x11 .x23 (896 : BitVec 12))        -- 193: tSmall
  , .base (.ADDI .x12 .x0  (1 : BitVec 12))          -- 194: 1
  , .base (.ADDI .x13 .x0  (8 : BitVec 12))          -- 195: 8
  , .base (.JAL  .x1  (relJalOff (myBase + 196) B.bSext)) -- 196: biSext(tSmall, tSmall, 1, 8)
  , .base (.ADDI .x10 .x8  (1200 : BitVec 12))       -- 197: t0 + 48
  , .base (.ADDI .x11 .x8  (1200 : BitVec 12))       -- 198: t0 + 48
  , .base (.ADDI .x12 .x23 (896 : BitVec 12))        -- 199: tSmall
  , .base (.ADDI .x13 .x0  (8 : BitVec 12))          -- 200: 8
  , .base (.JAL  .x1  (relJalOff (myBase + 201) B.bAdd))  -- 201: biAdd(t0+48, t0+48, tSmall, 8) (= u)
  , .base (.ADDI .x10 .x8  (1536 : BitVec 12))       -- 202: tProd
  , .base (.ADDI .x11 .x8  (1152 : BitVec 12))       -- 203: t0
  , .base (.ADDI .x12 .x8  (1152 : BitVec 12))       -- 204: t0
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 205: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 206) B.bMulS)) -- 206: biMulS(tProd, t0, t0, 14)
  , .base (.ADDI .x10 .x8  (1280 : BitVec 12))       -- 207: t1
  , .base (.ADDI .x11 .x8  (1584 : BitVec 12))       -- 208: tProd + 48
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 209: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 210) B.bCopy)) -- 210: biCopy(t1, tProd+48, 14) (= u2)
  , .base (.ADD  .x5  .x19 .x22)                     -- 211: a + r
  , .base (.ADDI .x6  .x0  (112 : BitVec 12))        -- 212: 112
  , .base (.MUL  .x5  .x5  .x6)                      -- 213: 112 * (a + r)
  , .base (.ADD  .x12 .x18 .x5)                      -- 214: &D[a + r]
  , .base (.ADDI .x10 .x8  (1536 : BitVec 12))       -- 215: tProd
  , .base (.ADDI .x11 .x8  (1280 : BitVec 12))       -- 216: t1
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 217: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 218) B.bMulS)) -- 218: biMulS(tProd, t1, &D[a+r], 14)
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))        -- 219: 112
  , .base (.MUL  .x5  .x22 .x5)                      -- 220: 112 * r
  , .base (.ADDI .x6  .x23 (1024 : BitVec 12))       -- 221: remArr
  , .base (.ADD  .x27 .x6  .x5)                      -- 222: x27 = &remArr[r]
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))          -- 223: &remArr[r]
  , .base (.ADDI .x11 .x27 (112 : BitVec 12))        -- 224: &remArr[r+1]
  , .base (.ADDI .x12 .x8  (1584 : BitVec 12))       -- 225: tProd + 48 (= term)
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 226: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 227) B.bSub))  -- 227: biSub(&remArr[r], &remArr[r+1], term, 14)
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))          -- 228: &remArr[r]
  , .base (.ADDI .x11 .x23 (768 : BitVec 12))        -- 229: tOne
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 230: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 231) B.bCmpS)) -- 231: biCmpS(&remArr[r], tOne, 14)
  , .base (.BLT  .x10 .x0  (relBranchOff 232 264))   -- 232: if remArr[r] < 1 goto LBL_EN_NEXT
  , .base (.BEQ  .x22 .x0  (relBranchOff 233 242))   -- 233: if r == 0 goto LBL_EN_LEAF
  , .base (.SLLI .x5  .x22 (3 : BitVec 6))           -- 234: 8 * r
  , .base (.ADD  .x5  .x8  .x5)                      -- 235: work + 8 * r
  , .base (.LD   .x6  .x5  (640 : BitVec 12))        -- 236: nzArr[r]
  , .base (.SLTU .x7  .x0  .x26)                     -- 237: (xr != 0) ? 1 : 0
  , .base (.OR   .x6  .x6  .x7)                      -- 238: nz_new
  , .base (.SD   .x5  .x6  (632 : BitVec 12))        -- 239: nzArr[r - 1] = nz_new
  , .base (.ADDI .x22 .x22 (BitVec.ofInt 12 (-1)))   -- 240: r--
  , .base (.JAL  .x0  (relJalOff 241 78))            -- 241: goto LBL_EN_FRESH
  ]

/-- Chunk D (`242..285`, 44 instrs): `en_leaf`, `en_next`, `en_up`, epilogue. -/
def fpEnumCodeD (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- LBL_EN_LEAF = 242: check nonzero, update incumbent if candRho < bestRem (242..263)
  [ .base (.LD   .x6  .x8  (640 : BitVec 12))        -- 242: nzArr[0]
  , .base (.SLTU .x7  .x0  .x26)                     -- 243: (xr != 0) ? 1 : 0
  , .base (.OR   .x6  .x6  .x7)                      -- 244: nz_tot
  , .base (.BEQ  .x6  .x0  (relBranchOff 245 264))   -- 245: if all zero goto LBL_EN_NEXT
  , .base (.ADDI .x10 .x8  (1152 : BitVec 12))       -- 246: t0
  , .base (.ADDI .x11 .x8  (896 : BitVec 12))        -- 247: rem0
  , .base (.ADDI .x12 .x23 (1024 : BitVec 12))       -- 248: &remArr[0]
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))         -- 249: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 250) B.bSub))  -- 250: biSub(t0, rem0, &remArr[0], 14)
  , .base (.ADDI .x10 .x8  (1152 : BitVec 12))       -- 251: t0 (candRho)
  , .base (.ADDI .x11 .x8  (1024 : BitVec 12))       -- 252: bestRem
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 253: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 254) B.bCmpS)) -- 254: biCmpS(t0, bestRem, 14)
  , .base (.BGE  .x10 .x0  (relBranchOff 255 264))   -- 255: if candRho >= bestRem goto LBL_EN_NEXT
  , .base (.ADDI .x10 .x8  (1024 : BitVec 12))       -- 256: bestRem
  , .base (.ADDI .x11 .x8  (1152 : BitVec 12))       -- 257: t0
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 258: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 259) B.bCopy)) -- 259: biCopy(bestRem, t0, 14)
  , .base (.ADDI .x10 .x21 (0 : BitVec 12))          -- 260: bestXOut
  , .base (.ADDI .x11 .x8  (128 : BitVec 12))        -- 261: xArr
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))          -- 262: q
  , .base (.JAL  .x1  (relJalOff (myBase + 263) B.bCopy)) -- 263: biCopy(bestXOut, xArr, q)
  -- LBL_EN_NEXT = 264: xArr[r]++, goto LBL_EN_TRY (264..269)
  , .base (.SLLI .x5  .x22 (3 : BitVec 6))           -- 264: 8 * r
  , .base (.ADD  .x5  .x8  .x5)                      -- 265: work + 8 * r
  , .base (.LD   .x6  .x5  (128 : BitVec 12))        -- 266: xArr[r]
  , .base (.ADDI .x6  .x6  (1 : BitVec 12))          -- 267: xArr[r] + 1
  , .base (.SD   .x5  .x6  (128 : BitVec 12))        -- 268: xArr[r] = xArr[r] + 1
  , .base (.JAL  .x0  (relJalOff 269 180))           -- 269: goto LBL_EN_TRY
  -- LBL_EN_UP = 270: r++; if r < q goto LBL_EN_NEXT (270..271)
  , .base (.ADDI .x22 .x22 (1 : BitVec 12))          -- 270: r++
  , .base (.BLTU .x22 .x20 (relBranchOff 271 264))   -- 271: if r < q goto LBL_EN_NEXT
  -- LBL_EN_EPI = 272: restore callee-saved regs & ret (272..285)
  , .base (.LD   .x1  .x8  (0 : BitVec 12))          -- 272: ra
  , .base (.LD   .x27 .x8  (96 : BitVec 12))         -- 273: x27
  , .base (.LD   .x26 .x8  (88 : BitVec 12))         -- 274: x26
  , .base (.LD   .x25 .x8  (80 : BitVec 12))         -- 275: x25
  , .base (.LD   .x24 .x8  (72 : BitVec 12))         -- 276: x24
  , .base (.LD   .x23 .x8  (64 : BitVec 12))         -- 277: x23
  , .base (.LD   .x22 .x8  (56 : BitVec 12))         -- 278: x22
  , .base (.LD   .x21 .x8  (48 : BitVec 12))         -- 279: x21
  , .base (.LD   .x20 .x8  (40 : BitVec 12))         -- 280: x20
  , .base (.LD   .x19 .x8  (32 : BitVec 12))         -- 281: x19
  , .base (.LD   .x18 .x8  (24 : BitVec 12))         -- 282: x18
  , .base (.LD   .x9  .x8  (16 : BitVec 12))         -- 283: x9
  , .base (.LD   .x8  .x8  (8 : BitVec 12))          -- 284: x8 (LAST!)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 285: ret
  ]

/-- Relocatable RV64IM Fincke-Pohst enumerator (`286` instrs):
- `x10 = muBase` (7-limb lower-tri `MU`), `x11 = dBase` (14-limb `D`),
- `x12 = a` (`a + q ≤ 65`), `x13 = q` (`1 ≤ q ≤ 28`),
- `x14 = bestXOut` (`q` signed `int64` words), `x15 = work` (`8192` words), `ra = pcAt ret`.
Preserves ALL `IsCalleeSaved` registers! -/
def fpEnumCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  fpEnumCodeA myBase B ++ fpEnumCodeB1 myBase B ++ fpEnumCodeB2 myBase B ++
    fpEnumCodeC myBase B ++ fpEnumCodeD myBase B

theorem fpEnumCodeA_len (myBase : Nat) (B : Step0LeafBases) : (fpEnumCodeA myBase B).length = 78 := rfl
theorem fpEnumCodeB1_len (myBase : Nat) (B : Step0LeafBases) : (fpEnumCodeB1 myBase B).length = 38 := rfl
theorem fpEnumCodeB2_len (myBase : Nat) (B : Step0LeafBases) : (fpEnumCodeB2 myBase B).length = 64 := rfl
theorem fpEnumCodeC_len (myBase : Nat) (B : Step0LeafBases) : (fpEnumCodeC myBase B).length = 62 := rfl
theorem fpEnumCodeD_len (myBase : Nat) (B : Step0LeafBases) : (fpEnumCodeD myBase B).length = 44 := rfl

theorem fpEnumCode_len (myBase : Nat) (B : Step0LeafBases) :
    (fpEnumCode myBase B).length = 286 := by
  unfold fpEnumCode
  simp only [List.length_append, fpEnumCodeA_len, fpEnumCodeB1_len, fpEnumCodeB2_len, fpEnumCodeC_len, fpEnumCodeD_len]

private theorem sliceAt_app_l {image : Image} {base : Nat} {xs ys : List Instruction}
    (h : SliceAt image base (xs ++ ys)) : SliceAt image base xs :=
  ⟨by have := h.1; rw [List.length_append] at this; omega, fun k hk => by
    have h1 := h.2 k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk] at h1⟩

private theorem sliceAt_app_r {image : Image} {base : Nat} {xs ys : List Instruction}
    (h : SliceAt image base (xs ++ ys)) : SliceAt image (base + xs.length) ys :=
  ⟨by have := h.1; rw [List.length_append] at this; omega, fun k hk => by
    have h1 := h.2 (xs.length + k) (by rw [List.length_append]; omega)
    rw [Nat.add_assoc]
    simpa only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] using h1⟩

theorem fpEnumSliceA {image : Image} {myBase : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpEnumCode myBase B)) : SliceAt image myBase (fpEnumCodeA myBase B) :=
  sliceAt_app_l (sliceAt_app_l (sliceAt_app_l (sliceAt_app_l h)))

theorem fpEnumSliceB1 {image : Image} {myBase : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpEnumCode myBase B)) : SliceAt image (myBase + 78) (fpEnumCodeB1 myBase B) := by
  have h1 := sliceAt_app_r (sliceAt_app_l (sliceAt_app_l (sliceAt_app_l h)))
  rwa [fpEnumCodeA_len] at h1

theorem fpEnumSliceB2 {image : Image} {myBase : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpEnumCode myBase B)) : SliceAt image (myBase + 116) (fpEnumCodeB2 myBase B) := by
  have h1 := sliceAt_app_r (sliceAt_app_l (sliceAt_app_l h))
  rwa [List.length_append, fpEnumCodeA_len, fpEnumCodeB1_len] at h1

theorem fpEnumSliceC {image : Image} {myBase : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpEnumCode myBase B)) : SliceAt image (myBase + 180) (fpEnumCodeC myBase B) := by
  have h1 := sliceAt_app_r (sliceAt_app_l h)
  rwa [List.length_append, List.length_append, fpEnumCodeA_len, fpEnumCodeB1_len, fpEnumCodeB2_len] at h1

theorem fpEnumSliceD {image : Image} {myBase : Nat} {B : Step0LeafBases}
    (h : SliceAt image myBase (fpEnumCode myBase B)) : SliceAt image (myBase + 242) (fpEnumCodeD myBase B) := by
  have h1 := sliceAt_app_r h
  rwa [List.length_append, List.length_append, List.length_append,
       fpEnumCodeA_len, fpEnumCodeB1_len, fpEnumCodeB2_len, fpEnumCodeC_len] at h1

theorem fetchA {image : Image} {myBase k pcIdx : Nat} {B : Step0LeafBases} {s : State}
    (h : SliceAt image myBase (fpEnumCode myBase B)) (hk : k < 78)
    (hpc : s.pc = pcAt pcIdx) (heq : pcIdx = myBase + k := by omega) :
    fetch image s = some ((fpEnumCodeA myBase B)[k]'(by rw [fpEnumCodeA_len]; exact hk)) :=
  fetch_of_slice (fpEnumSliceA h) (by rw [fpEnumCodeA_len]; exact hk) (heq ▸ hpc)

theorem fetchB1 {image : Image} {myBase k pcIdx : Nat} {B : Step0LeafBases} {s : State}
    (h : SliceAt image myBase (fpEnumCode myBase B)) (hk : k < 38)
    (hpc : s.pc = pcAt pcIdx) (heq : pcIdx = myBase + 78 + k := by omega) :
    fetch image s = some ((fpEnumCodeB1 myBase B)[k]'(by rw [fpEnumCodeB1_len]; exact hk)) :=
  fetch_of_slice (fpEnumSliceB1 h) (by rw [fpEnumCodeB1_len]; exact hk) (heq ▸ hpc)

theorem fetchB2 {image : Image} {myBase k pcIdx : Nat} {B : Step0LeafBases} {s : State}
    (h : SliceAt image myBase (fpEnumCode myBase B)) (hk : k < 64)
    (hpc : s.pc = pcAt pcIdx) (heq : pcIdx = myBase + 116 + k := by omega) :
    fetch image s = some ((fpEnumCodeB2 myBase B)[k]'(by rw [fpEnumCodeB2_len]; exact hk)) :=
  fetch_of_slice (fpEnumSliceB2 h) (by rw [fpEnumCodeB2_len]; exact hk) (heq ▸ hpc)

theorem fetchC {image : Image} {myBase k pcIdx : Nat} {B : Step0LeafBases} {s : State}
    (h : SliceAt image myBase (fpEnumCode myBase B)) (hk : k < 62)
    (hpc : s.pc = pcAt pcIdx) (heq : pcIdx = myBase + 180 + k := by omega) :
    fetch image s = some ((fpEnumCodeC myBase B)[k]'(by rw [fpEnumCodeC_len]; exact hk)) :=
  fetch_of_slice (fpEnumSliceC h) (by rw [fpEnumCodeC_len]; exact hk) (heq ▸ hpc)

theorem fetchD {image : Image} {myBase k pcIdx : Nat} {B : Step0LeafBases} {s : State}
    (h : SliceAt image myBase (fpEnumCode myBase B)) (hk : k < 44)
    (hpc : s.pc = pcAt pcIdx) (heq : pcIdx = myBase + 242 + k := by omega) :
    fetch image s = some ((fpEnumCodeD myBase B)[k]'(by rw [fpEnumCodeD_len]; exact hk)) :=
  fetch_of_slice (fpEnumSliceD h) (by rw [fpEnumCodeD_len]; exact hk) (heq ▸ hpc)

-- =====================================================================
-- Section 2: Cycle Budgets, Layout/Arith Bundles & Frame Predicates
-- =====================================================================

def cyEnInit (q : Nat) : Nat := 556000 + 6 * q
def cyEnFreshSj (q : Nat) : Nat := 100 + 1800 * q
def cyEnFreshIv : Nat := 646000
def cyEnFresh (q : Nat) : Nat := cyEnFreshSj q + cyEnFreshIv
def cyEnTryFail : Nat := 11000
def cyEnTryPass : Nat := 11020
def cyEnLeaf (q : Nat) : Nat := 540 + 8 * q
def cyEnNext : Nat := 8
def cyEnUp : Nat := 2
def cyEnTryLeaf (q : Nat) : Nat := cyEnTryPass + cyEnLeaf q + cyEnNext
def cyEnTryInt : Nat := cyEnTryPass + cyEnNext
def cyEnTryFailCost : Nat := cyEnTryFail + cyEnNext
def cyEnTailUp : Nat := 6 + cyEnUp
def cyEnEpi : Nat := 14

/-- Memory-safety and disjointness bundle for `fpEnumCode` (works for BOTH primal and dual blocks!). -/
structure EnumMemOk (regions : MemoryRegions) (image : Image)
    (muBase dBase a q bestXOut work : Nat) : Prop where
  hq1 : 1 ≤ q
  hq28 : q ≤ 28
  haq65 : a + q ≤ 65
  hmu_ok : ∀ i < q, ∀ j < i, BufOk regions image (enumMuAddr muBase (a + i) (a + j)) 7 false
  hd_ok : ∀ j < q, BufOk regions image (enumDAddr dBase (a + j)) 14 false
  hbest_ok : BufOk regions image bestXOut q true
  hwork_ok : BufOk regions image work 8192 true
  hdisj_bw : bestXOut + 8 * q ≤ work ∨ work + 8 * 8192 ≤ bestXOut
  hdisj_wmu : ∀ i < q, ∀ j < i,
    work + 8 * 8192 ≤ enumMuAddr muBase (a + i) (a + j) ∨
    enumMuAddr muBase (a + i) (a + j) + 56 ≤ work
  hdisj_bmu : ∀ i < q, ∀ j < i,
    bestXOut + 8 * q ≤ enumMuAddr muBase (a + i) (a + j) ∨
    enumMuAddr muBase (a + i) (a + j) + 56 ≤ bestXOut
  hdisj_wd : ∀ j < q,
    work + 8 * 8192 ≤ enumDAddr dBase (a + j) ∨ enumDAddr dBase (a + j) + 112 ≤ work
  hdisj_bd : ∀ j < q,
    bestXOut + 8 * q ≤ enumDAddr dBase (a + j) ∨ enumDAddr dBase (a + j) + 112 ≤ bestXOut

/-- The 8 callee-saved registers pinned throughout the DFS (`x8, x9, x18..x21, x23, x24`). -/
abbrev IsEnumFixed (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x24

theorem isEnumFixed_isCalleeSaved {r : Reg} (h : IsEnumFixed r) : IsCalleeSaved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isCalleeSaved_isNotTemp_en {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isEnumFixed_ne_arg {r : Reg} (hf : IsEnumFixed r) :
    r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧
    r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isCalleeSaved_isDivPreserved_en {r : Reg} (h : IsCalleeSaved r) : IsDivPreserved r :=
  isCalleeSaved_isDivPreserved h

/-- Pinned register state inside the `fpEnumCode` DFS. -/
structure EnumRegs (muBase dBase a q bestXOut work : Nat) (s : State) : Prop where
  hx8  : s.getReg .x8  = BitVec.ofNat 64 work
  hx9  : s.getReg .x9  = BitVec.ofNat 64 muBase
  hx18 : s.getReg .x18 = BitVec.ofNat 64 dBase
  hx19 : s.getReg .x19 = BitVec.ofNat 64 a
  hx20 : s.getReg .x20 = BitVec.ofNat 64 q
  hx21 : s.getReg .x21 = BitVec.ofNat 64 bestXOut
  hx23 : s.getReg .x23 = BitVec.ofNat 64 (work + OFF_E_MID)
  hx24 : s.getReg .x24 = BitVec.ofNat 64 (work + OFF_E_SJ)

theorem EnumRegs.of_fixed {muBase dBase a q bestXOut work : Nat} {s s' : State}
    (h : ∀ r, IsEnumFixed r → s'.getReg r = s.getReg r)
    (hr : EnumRegs muBase dBase a q bestXOut work s) :
    EnumRegs muBase dBase a q bestXOut work s' :=
  ⟨(h .x8 (by decide)).trans hr.hx8, (h .x9 (by decide)).trans hr.hx9,
   (h .x18 (by decide)).trans hr.hx18, (h .x19 (by decide)).trans hr.hx19,
   (h .x20 (by decide)).trans hr.hx20, (h .x21 (by decide)).trans hr.hx21,
   (h .x23 (by decide)).trans hr.hx23, (h .x24 (by decide)).trans hr.hx24⟩

theorem EnumRegs.of_cs {muBase dBase a q bestXOut work : Nat} {s s' : State}
    (h : ∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r)
    (hr : EnumRegs muBase dBase a q bestXOut work s) :
    EnumRegs muBase dBase a q bestXOut work s' :=
  hr.of_fixed fun r hf => h r (isEnumFixed_isCalleeSaved hf)

/-- Per-candidate overflow bounds for `en_try`. -/
structure TryArithBounds (sj xr D_r rem : Int) : Prop where
  hu_bnd    : |sj + xr * (2 : Int) ^ 384| < (2 : Int) ^ 895
  hu2_bnd   : ((sj + xr * (2 : Int) ^ 384) * (sj + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384 < (2 : Int) ^ 895
  hterm_bnd : fpTerm 384 D_r sj xr < (2 : Int) ^ 895

/-- Compact exactness invariant for the current incumbent `(bestRem, bestX)`. -/
def BestInv (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat)
    (bestRem : Int) (bestX : Nat → Int) : Prop :=
  0 ≤ bestRem ∧ bestRem ≤ fpRem0 (D a) ∧
  (bestRem < fpRem0 (D a) →
    (∃ t < q, bestX t ≠ 0) ∧ fpRho 384 MU D a q bestX = bestRem)

/-- Read-only state preserved throughout the entire DFS (save frame, `tOne`, `rem0`, `D`, `MU`). -/
structure EnumStatic (muBase dBase a q work : Nat)
    (MU : Nat → Nat → Int) (D : Nat → Int) (s0 s : State) : Prop where
  hsave : ∀ i < 13, rdW s (work + 8 * i) = rdW s0 (work + 8 * i)
  htone : getU s (work + OFF_E_TONE) 14 = 1
  hrem0 : getS s (work + OFF_E_REM0) 14 = fpRem0 (D a)
  hD    : ∀ j < q, getS s (enumDAddr dBase (a + j)) 14 = D (a + j)
  hMU   : ∀ i < q, ∀ j < i, getS s (enumMuAddr muBase (a + i) (a + j)) 7 = MU (a + i) (a + j)

/-- Pure temporary scratch inside `work` (disjoint from save frame, `x/hi/nz`, `rem0`, `bestRem`, `tOne`, `remArr`, `sjArr`). -/
def EnumScratchMod (work addr : Nat) : Prop :=
  InRange addr (work + OFF_E_T0) (work + OFF_E_TONE) ∨
  InRange addr (work + OFF_E_TSMALL) (work + OFF_E_REM)

/-- Memory modified by DFS at level `r` (preserves save frame, `tOne`, `rem0`, `D`, `MU`, and parent levels `> r`). -/
def EnumDfsMod (bestXOut q work r addr : Nat) : Prop :=
  EnumScratchMod work addr ∨
  InRange addr (work + OFF_E_BREM) (work + OFF_E_T0) ∨
  InRange addr bestXOut (bestXOut + 8 * q) ∨
  InRange addr (work + OFF_E_X) (work + OFF_E_X + 8 * (r + 1)) ∨
  InRange addr (work + OFF_E_HI) (work + OFF_E_HI + 8 * (r + 1)) ∨
  InRange addr (work + OFF_E_NZ) (work + OFF_E_NZ + 8 * r) ∨
  InRange addr (work + OFF_E_REM) (work + OFF_E_REM + 112 * (r + 1)) ∨
  InRange addr (work + OFF_E_SJ) (work + OFF_E_SJ + 112 * (r + 1))

/-- Full footprint of `fpEnumCode` (`work` and `bestXOut`). -/
def EnumAllMod (bestXOut q work addr : Nat) : Prop :=
  InRange addr work (work + 8 * 8192) ∨ InRange addr bestXOut (bestXOut + 8 * q)

macro "eomega" : tactic =>
  `(tactic| (try dsimp only [EnumDfsMod, EnumScratchMod, EnumAllMod, InRange,
      enumDAddr, enumXAddr, enumHiAddr, enumNzAddr, enumRemAddr, enumSjAddr] at *; omega))

theorem enumScratch_to_dfsMod {bestXOut q work r addr : Nat} (h : EnumScratchMod work addr) :
    EnumDfsMod bestXOut q work r addr := Or.inl h

theorem enumDfsMod_mono {bestXOut q work r1 r2 addr : Nat} (hle : r1 ≤ r2)
    (h : EnumDfsMod bestXOut q work r1 addr) : EnumDfsMod bestXOut q work r2 addr := by
  unfold EnumDfsMod InRange at h ⊢
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩))))))

theorem enumDfsMod_to_all {bestXOut q work r addr : Nat} (hr : r < 28)
    (h : EnumDfsMod bestXOut q work r addr) : EnumAllMod bestXOut q work addr := by
  unfold EnumDfsMod EnumScratchMod InRange at h
  unfold EnumAllMod InRange
  rcases h with (h | h) | h | h | h | h | h | h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

theorem enumDfsMod_not_static {regions : MemoryRegions} {image : Image}
    {muBase dBase a q bestXOut work r : Nat}
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work) (hr : r < q) :
    (∀ i < 13, ¬EnumDfsMod bestXOut q work r (work + 8 * i)) ∧
    (∀ j < 14, ¬EnumDfsMod bestXOut q work r (work + OFF_E_TONE + 8 * j)) ∧
    (∀ j < 14, ¬EnumDfsMod bestXOut q work r (work + OFF_E_REM0 + 8 * j)) ∧
    (∀ j < q, ∀ l < 14, ¬EnumDfsMod bestXOut q work r (enumDAddr dBase (a + j) + 8 * l)) ∧
    (∀ i < q, ∀ j < i, ∀ l < 7, ¬EnumDfsMod bestXOut q work r (enumMuAddr muBase (a + i) (a + j) + 8 * l)) := by
  have hq28 := hmem.hq28
  refine ⟨fun i hi h => ?_, fun j hj h => ?_, fun j hj h => ?_, fun j hj l hl h => ?_, fun i hi j hij l hl h => ?_⟩
  · dsimp only [EnumDfsMod, EnumScratchMod, InRange] at h
    rcases hmem.hdisj_bw with hbw | hbw <;> rcases h with (h | h) | h | h | h | h | h | h | h <;> omega
  · dsimp only [EnumDfsMod, EnumScratchMod, InRange] at h
    rcases hmem.hdisj_bw with hbw | hbw <;> rcases h with (h | h) | h | h | h | h | h | h | h <;> omega
  · dsimp only [EnumDfsMod, EnumScratchMod, InRange] at h
    rcases hmem.hdisj_bw with hbw | hbw <;> rcases h with (h | h) | h | h | h | h | h | h | h <;> omega
  · have ha := enumDfsMod_to_all (by omega) h
    unfold EnumAllMod InRange at ha
    rcases hmem.hdisj_wd j hj with hwd | hwd <;> rcases hmem.hdisj_bd j hj with hbd | hbd <;>
      rcases ha with ha | ha <;> omega
  · have ha := enumDfsMod_to_all (by omega) h
    unfold EnumAllMod InRange at ha
    rcases hmem.hdisj_wmu i hi j hij with hw | hw <;> rcases hmem.hdisj_bmu i hi j hij with hb | hb <;>
      rcases ha with ha | ha <;> omega

theorem enumStatic_of_dfsMod {regions : MemoryRegions} {image : Image}
    {muBase dBase a q bestXOut work r : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {s0 s s' : State}
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work) (hr : r < q)
    (hst : EnumStatic muBase dBase a q work MU D s0 s)
    (hfr : MemExcept s s' (EnumDfsMod bestXOut q work r)) :
    EnumStatic muBase dBase a q work MU D s0 s' := by
  have hw_lt := hmem.hwork_ok.lt_pow64
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := enumDfsMod_not_static hmem hr
  refine ⟨fun i hi => (hfr _ (by omega) (hs1 i hi)).trans (hst.hsave i hi),
    by rw [hfr.getU_eq (by omega) hs2]; exact hst.htone,
    by rw [hfr.getS_eq (by omega) hs3]; exact hst.hrem0,
    fun j hj => by rw [hfr.getS_eq (hmem.hd_ok j hj).lt_pow64 (hs4 j hj)]; exact hst.hD j hj,
    fun i hi j hij => by rw [hfr.getS_eq (hmem.hmu_ok i hi j hij).lt_pow64 (hs5 i hi j hij)]; exact hst.hMU i hi j hij⟩

theorem enumDfsMod_preserves_parent {regions : MemoryRegions} {image : Image}
    {muBase dBase a q bestXOut work r : Nat} {s s' : State}
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work) (hr : r < q)
    (hfr : MemExcept s s' (EnumDfsMod bestXOut q work r)) :
    (∀ u, r < u → u < q → rdW s' (enumXAddr work u) = rdW s (enumXAddr work u)) ∧
    (∀ u, r < u → u < q → rdW s' (enumHiAddr work u) = rdW s (enumHiAddr work u)) ∧
    (∀ u, r ≤ u → u < q → rdW s' (enumNzAddr work u) = rdW s (enumNzAddr work u)) ∧
    (∀ u, r < u → u ≤ q → getS s' (enumRemAddr work u) 14 = getS s (enumRemAddr work u) 14) ∧
    (∀ u, r < u → u < q → getS s' (enumSjAddr work u) 14 = getS s (enumSjAddr work u) 14) := by
  have hw_lt := hmem.hwork_ok.lt_pow64
  have hq28 := hmem.hq28
  refine ⟨fun u h1 h2 => hfr _ (by dsimp only [enumXAddr]; omega) (fun h => by
      dsimp only [EnumDfsMod, EnumScratchMod, InRange, enumXAddr] at h
      rcases hmem.hdisj_bw with hbw | hbw <;> rcases h with (h | h) | h | h | h | h | h | h | h <;> omega),
    fun u h1 h2 => hfr _ (by dsimp only [enumHiAddr]; omega) (fun h => by
      dsimp only [EnumDfsMod, EnumScratchMod, InRange, enumHiAddr] at h
      rcases hmem.hdisj_bw with hbw | hbw <;> rcases h with (h | h) | h | h | h | h | h | h | h <;> omega),
    fun u h1 h2 => hfr _ (by dsimp only [enumNzAddr]; omega) (fun h => by
      dsimp only [EnumDfsMod, EnumScratchMod, InRange, enumNzAddr] at h
      rcases hmem.hdisj_bw with hbw | hbw <;> rcases h with (h | h) | h | h | h | h | h | h | h <;> omega),
    fun u h1 h2 => hfr.getS_eq (by dsimp only [enumRemAddr]; omega) (fun l hl h => by
      dsimp only [EnumDfsMod, EnumScratchMod, InRange, enumRemAddr] at h
      rcases hmem.hdisj_bw with hbw | hbw <;> rcases h with (h | h) | h | h | h | h | h | h | h <;> omega),
    fun u h1 h2 => hfr.getS_eq (by dsimp only [enumSjAddr]; omega) (fun l hl h => by
      dsimp only [EnumDfsMod, EnumScratchMod, InRange, enumSjAddr] at h
      rcases hmem.hdisj_bw with hbw | hbw <;> rcases h with (h | h) | h | h | h | h | h | h | h <;> omega)⟩

-- =====================================================================
-- Section 3: Pure Multi-Limb & BitVec Arithmetic Helpers
-- =====================================================================

theorem pcAt_br_en (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem pcAt_jl_en (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem work_buf {regions : MemoryRegions} {image : Image} {work off n : Nat}
    (hwork : BufOk regions image work 8192 true) (halign : off % 8 = 0) (hbound : off + 8 * n ≤ 8 * 8192) :
    BufOk regions image (work + off) n true := by
  have h := hwork.sub (off := off / 8) (n := n) (by omega)
  rwa [show work + 8 * (off / 8) = work + off by omega] at h

theorem getS_one_eq_toInt (s : State) (ptr : Nat) : getS s ptr 1 = (rdW s ptr).toInt := by
  unfold getS getU
  simp only [Finset.sum_range_one, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  rw [bv64_toInt_eq]

theorem bv64_ofInt_toInt_eq {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < (2 : Int) ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

theorem bv64_ofInt_add_one {x : Int} (_hlo : -(2 ^ 63 : Int) ≤ x) (_hhi : x + 1 < (2 : Int) ^ 63) :
    BitVec.ofInt 64 x + signExtend12 (1 : BitVec 12) = BitVec.ofInt 64 (x + 1) := by
  rw [sext12_one, show (1#64 : BitVec 64) = BitVec.ofInt 64 1 from rfl, ← BitVec.ofInt_add]

theorem sltu_zero_ofInt_ne {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < (2 : Int) ^ 63) :
    (if BitVec.ult (0#64 : BitVec 64) (BitVec.ofInt 64 x) then 1#64 else 0#64) =
      BitVec.ofNat 64 (if x ≠ 0 then 1 else 0) := by
  by_cases hx : x = 0
  · subst hx; decide
  · have hne : BitVec.ofInt 64 x ≠ 0#64 := fun h => by
      have ht := congrArg BitVec.toInt h
      rw [bv64_ofInt_toInt_eq hlo hhi, show (0#64).toInt = 0 from rfl] at ht; exact hx ht
    have hpos : 0 < (BitVec.ofInt 64 x).toNat :=
      Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
    have hult : BitVec.ult (0#64 : BitVec 64) (BitVec.ofInt 64 x) = true :=
      BitVec.ult_iff_toNat_lt.mpr (by simpa only [show (0#64).toNat = 0 from rfl] using hpos)
    simp only [hult, hx, ne_eq, not_false_eq_true, ↓reduceIte]

theorem bv64_or_bool01 (p q : Prop) [Decidable p] [Decidable q] :
    (BitVec.ofNat 64 (if p then 1 else 0) ||| BitVec.ofNat 64 (if q then 1 else 0)) =
      BitVec.ofNat 64 (if p ∨ q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, or_true, or_false, ↓reduceIte] <;> decide

theorem getU_eq_of_getS_nonneg {s : State} {ptr L : Nat} (hL : 0 < L) (hnn : 0 ≤ getS s ptr L) :
    (getU s ptr L : Int) = getS s ptr L := by
  have hs := getS_eq_getU_sub_sign s ptr L hL
  have hltZ : (getU s ptr L : Int) < (2 : Int) ^ (64 * L) := by exact_mod_cast getU_lt s ptr L
  by_cases ht : (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63
  · simp only [ht, ↓reduceIte, Int.sub_zero] at hs; exact hs.symm
  · simp only [ht, ↓reduceIte] at hs; omega

theorem getU_trunc_eq_of_lt {s : State} {ptr M L : Nat} (hML : M ≤ L) (hlt : getU s ptr L < 2 ^ (64 * M)) :
    getU s ptr M = getU s ptr L := by
  have hsp := getU_split_at s ptr L M hML
  have hhi : getU s (ptr + 8 * M) (L - M) = 0 := by
    by_contra hne
    have h1 : 2 ^ (64 * M) ≤ getU s (ptr + 8 * M) (L - M) * 2 ^ (64 * M) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hhi, Nat.zero_mul, Nat.add_zero] at hsp; exact hsp.symm

theorem getS_eq_getU_of_lt {s : State} {ptr L : Nat} (_hL : 0 < L) (hlt : getU s ptr L < 2 ^ (64 * L - 1)) :
    getS s ptr L = (getU s ptr L : Int) := by
  unfold getS; dsimp only; simp only [hlt, ↓reduceIte]

theorem getS_neg_of_biNeg {s s' : State} {dst src L : Nat} (hL : 0 < L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ -getS s src L)
    (hhi : -getS s src L < (2 ^ (64 * L - 1) : Int))
    (hmod : ((getU s' dst L : Int) + (getU s src L : Int)) % (2 ^ (64 * L) : Int) = 0) :
    getS s' dst L = -getS s src L := by
  refine getS_of_getU_mod hL hlo hhi ?_
  have hs := getS_eq_getU_sub_sign s src L hL
  have hms : ((getU s src L : Int) - getS s src L) % (2 ^ (64 * L) : Int) = 0 := by
    rw [hs]; split_ifs <;> simp only [sub_sub_cancel, Int.zero_emod, Int.emod_self]
  obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hmod
  obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hms
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hd : (getU s' dst L : Int) - -getS s src L = (2 ^ (64 * L) : Int) * (q1 - q2) := by linarith
  rw [hd, Int.mul_emod_right]

theorem rdW_of_getS_two {s : State} {ptr : Nat} {v : Int}
    (hv : getS s ptr 2 = v) (hlo : -(2 ^ 63 : Int) ≤ v) (hhi : v < (2 : Int) ^ 63) :
    rdW s ptr = BitVec.ofInt 64 v := by
  have h1 : getS s ptr 1 = v := by
    rw [← hv]
    exact getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (hv.symm ▸ hlo) (hv.symm ▸ hhi)
  rw [getS_one_eq_toInt] at h1
  apply BitVec.eq_of_toInt_eq
  rw [h1, bv64_ofInt_toInt_eq hlo hhi]

theorem one_lt_pow2 {n : Nat} (hn : 0 < n) : 1 < 2 ^ n := by
  simpa only [Nat.pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < 2) hn

theorem toNat_lt_pow2 {x : Int} {n : Nat} (hx : 0 ≤ x) (hlt : x < (2 : Int) ^ n) :
    x.toNat < 2 ^ n := by
  have h : ((x.toNat : Nat) : Int) < ((2 ^ n : Nat) : Int) := by
    rw [Int.toNat_of_nonneg hx, Nat.cast_pow, Nat.cast_ofNat]; exact hlt
  exact Int.ofNat_lt.mp h

theorem neg_pow2_le_of_nonneg {n : Nat} {x : Int} (h : 0 ≤ x) : -((2 : Int) ^ n) ≤ x :=
  le_trans (Int.neg_nonpos_of_nonneg (pow_nonneg (by decide) n)) h

theorem neg_pow2_le_sub {n : Nat} {a b : Int} (ha : 0 ≤ a) (hb : b < (2 : Int) ^ n) :
    -((2 : Int) ^ n) ≤ a - b := by
  have : -((2 : Int) ^ n) < -b := neg_lt_neg hb
  linarith

theorem sub_lt_pow2 {n : Nat} {a b : Int} (ha : a < (2 : Int) ^ n) (hb : 0 ≤ b) :
    a - b < (2 : Int) ^ n := by
  linarith

theorem pow2_125_add_lt_191 : (2 : Int) ^ 125 + (2 : Int) ^ 125 + 1 < (2 : Int) ^ 191 := by
  have h1 : (2 : Int) ^ 125 + (2 : Int) ^ 125 = (2 : Int) ^ 126 := by
    rw [← two_mul, ← pow_succ']
  have h2 : (1 : Int) < (2 : Int) ^ 126 := by
    simpa only [pow_zero] using pow_lt_pow_right₀ (by decide : (1 : Int) < 2) (by decide : 0 < 126)
  have h3 : (2 : Int) ^ 126 + (2 : Int) ^ 126 = (2 : Int) ^ 127 := by
    rw [← two_mul, ← pow_succ']
  have h4 : (2 : Int) ^ 127 < (2 : Int) ^ 191 := pow_lt_pow_right₀ (by decide) (by decide)
  rw [h1]; exact lt_trans (lt_of_lt_of_eq (add_lt_add_left h2 _) h3) h4

theorem int_bounds_of_125 {a b P125 P191 : Int}
    (ha : |a| < P125) (hb0 : 0 < b) (hb : b < P125) (hP : P125 + P125 + 1 < P191) :
    (-P191 ≤ a ∧ a < P191) ∧
    (-P191 ≤ -a ∧ -a < P191) ∧
    (-P191 ≤ -a + b ∧ -a + b < P191) ∧
    (-P191 ≤ -a - b ∧ -a - b < P191) ∧
    (-P191 ≤ -a - b - 1 ∧ -a - b - 1 < P191) := by
  have ⟨ha1, ha2⟩ := abs_lt.mp ha
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
         ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
         ⟨by linarith, by linarith⟩⟩

private theorem hi_word6_alg (u0 u1 lo hi0 hi1 src dS sS cout P384 P512 P896 qd qs : Int)
    (h2 : P512 * P384 = P896)
    (hsp0 : u0 = lo + hi0 * P384) (hsp1 : u1 = lo + hi1 * P384)
    (hsum : hi1 + cout * P512 = hi0 + src)
    (hqd : u0 - dS = P896 * qd) (hqs : src - sS = P512 * qs) :
    u1 - (dS + sS * P384) = P896 * (qd + qs - cout) := by
  have h1 : (hi1 + cout * P512) * P384 = (hi0 + src) * P384 := congrArg (· * P384) hsum
  have h3 : u1 - (dS + sS * P384) = (u0 - dS) + (src - sS) * P384 - cout * (P512 * P384) := by linarith
  rw [h3, hqd, hqs, mul_right_comm P512 qs P384, h2]; ring

theorem getU_zero_set0 {s s' : State} {dst M : Nat} {v : BitVec 64}
    (hM : 0 < M) (h0 : getU s dst M = 0)
    (hw : rdW s' (dst + 8 * 0) = v)
    (hother : ∀ j, j < M → j ≠ 0 → rdW s' (dst + 8 * j) = rdW s (dst + 8 * j)) :
    getU s' dst M = v.toNat := by
  have hupd := getU_update_limb (s := s) (s' := s') (dst := dst) (M := M) (k := 0) hM hother
  have hz0 : rdW s (dst + 8 * 0) = 0#64 := (getU_eq_zero_iff s dst M).mp h0 0 hM
  rw [h0, hz0, hw, show (0#64).toNat = 0 from rfl, show 2 ^ (64 * 0) = 1 from rfl] at hupd
  omega

theorem getS_add_hi_word6 {s s' : State} {dst src : Nat} {cout : Nat}
    (hlo_eq : ∀ j < 6, rdW s' (dst + 8 * j) = rdW s (dst + 8 * j))
    (hsum : getU s' (dst + 48) 8 + cout * 2 ^ (64 * 8) = getU s (dst + 48) 8 + getU s src 8)
    (hlo : -(2 ^ 895 : Int) ≤ getS s dst 14 + getS s src 8 * (2 : Int) ^ 384)
    (hhi : getS s dst 14 + getS s src 8 * (2 : Int) ^ 384 < (2 : Int) ^ 895) :
    getS s' dst 14 = getS s dst 14 + getS s src 8 * (2 : Int) ^ 384 := by
  have h895 : (2 : Int) ^ (64 * 14 - 1) = (2 : Int) ^ 895 := congrArg ((2 : Int) ^ ·) (by decide)
  have h896 : (2 : Int) ^ (64 * 14) = (2 : Int) ^ 896 := congrArg ((2 : Int) ^ ·) (by decide)
  have h512 : (2 : Int) ^ (64 * 8) = (2 : Int) ^ 512 := congrArg ((2 : Int) ^ ·) (by decide)
  have h384 : (2 : Int) ^ (64 * 6) = (2 : Int) ^ 384 := congrArg ((2 : Int) ^ ·) (by decide)
  refine getS_of_getU_mod (by decide) ?_ ?_ ?_
  · rw [h895]; exact hlo
  · rw [h895]; exact hhi
  rw [h896]
  have hsp0 := getU_split_at s dst 14 6 (by decide)
  have hsp1 := getU_split_at s' dst 14 6 (by decide)
  have hlow : getU s' dst 6 = getU s dst 6 := getU_congr hlo_eq
  have hd_mod : ((getU s dst 14 : Int) - getS s dst 14) % (2 ^ 896 : Int) = 0 := by
    rw [getS_eq_getU_sub_sign s dst 14 (by decide), h896]
    split_ifs <;> simp only [sub_sub_cancel, Int.zero_emod, Int.emod_self]
  have hs_mod : ((getU s src 8 : Int) - getS s src 8) % (2 ^ 512 : Int) = 0 := by
    rw [getS_eq_getU_sub_sign s src 8 (by decide), h512]
    split_ifs <;> simp only [sub_sub_cancel, Int.zero_emod, Int.emod_self]
  obtain ⟨qd, hqd⟩ := Int.dvd_of_emod_eq_zero hd_mod
  obtain ⟨qs, hqs⟩ := Int.dvd_of_emod_eq_zero hs_mod
  have hsp0Z : (getU s dst 14 : Int) = (getU s dst 6 : Int) + (getU s (dst + 48) 8 : Int) * (2 : Int) ^ 384 := by
    rw [← h384]; exact_mod_cast hsp0
  have hsp1Z : (getU s' dst 14 : Int) = (getU s dst 6 : Int) + (getU s' (dst + 48) 8 : Int) * (2 : Int) ^ 384 := by
    rw [← hlow, ← h384]; exact_mod_cast hsp1
  have hsumZ : (getU s' (dst + 48) 8 : Int) + (cout : Int) * (2 : Int) ^ 512 =
      (getU s (dst + 48) 8 : Int) + (getU s src 8 : Int) := by
    rw [← h512]; exact_mod_cast hsum
  have h2pow : (2 : Int) ^ 512 * (2 : Int) ^ 384 = (2 : Int) ^ 896 :=
    (pow_add (2 : Int) 512 384).symm.trans (congrArg ((2 : Int) ^ ·) (by decide))
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hdiff := hi_word6_alg (getU s dst 14) (getU s' dst 14) (getU s dst 6)
    (getU s (dst + 48) 8) (getU s' (dst + 48) 8) (getU s src 8) (getS s dst 14) (getS s src 8)
    (cout : Int) ((2 : Int) ^ 384) ((2 : Int) ^ 512) ((2 : Int) ^ 896) qd qs
    h2pow hsp0Z hsp1Z hsumZ hqd hqs
  rw [hdiff, Int.mul_emod_right]

-- =====================================================================
-- Section 4: Verified Prologue & Init (`run_fpEnum_prologue_init`, 0..78)
-- =====================================================================

/-- Prologue (`0..25`): saves `ra, x8, x9, x18..x27` at `work[0..12]` and sets `EnumRegs`. -/
theorem run_fpEnum_prologue {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hpc : s0.pc = pcAt myBase) (_hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 muBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 bestXOut)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 work) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 25 25 ∧
      s1.pc = pcAt (myBase + LBL_EN_INIT) ∧
      EnumRegs muBase dBase a q bestXOut work s1 ∧
      MemOnlyIn s0 s1 work (work + 104) ∧
      rdW s1 (work + 0)  = s0.getReg .x1  ∧ rdW s1 (work + 8)  = s0.getReg .x8  ∧
      rdW s1 (work + 16) = s0.getReg .x9  ∧ rdW s1 (work + 24) = s0.getReg .x18 ∧
      rdW s1 (work + 32) = s0.getReg .x19 ∧ rdW s1 (work + 40) = s0.getReg .x20 ∧
      rdW s1 (work + 48) = s0.getReg .x21 ∧ rdW s1 (work + 56) = s0.getReg .x22 ∧
      rdW s1 (work + 64) = s0.getReg .x23 ∧ rdW s1 (work + 72) = s0.getReg .x24 ∧
      rdW s1 (work + 80) = s0.getReg .x25 ∧ rdW s1 (work + 88) = s0.getReg .x26 ∧
      rdW s1 (work + 96) = s0.getReg .x27 := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  -- 0..12: save 13 callee-saved regs at work[0..12]
  obtain ⟨t1, r0, hpc1, hwr0, hfr0, hr0⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetchA hslice (k := 0) (by decide) hpc) hpc hw (by decide)
    (by rw [hx15, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨t2, r1, hpc2, hwr1, hfr1, hr1⟩ := step_sd_buf_ex (regions := regions) (i := 1)
    (fetchA hslice (k := 1) (by decide) hpc1) hpc1 hw (by decide)
    (by rw [hr0 .x15, hx15, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add])
  obtain ⟨t3, r2, hpc3, hwr2, hfr2, hr2⟩ := step_sd_buf_ex (regions := regions) (i := 2)
    (fetchA hslice (k := 2) (by decide) hpc2) hpc2 hw (by decide)
    (by rw [hr1 .x15, hr0 .x15, hx15, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add])
  obtain ⟨t4, r3, hpc4, hwr3, hfr3, hr3⟩ := step_sd_buf_ex (regions := regions) (i := 3)
    (fetchA hslice (k := 3) (by decide) hpc3) hpc3 hw (by decide)
    (by rw [hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add])
  obtain ⟨t5, r4, hpc5, hwr4, hfr4, hr4⟩ := step_sd_buf_ex (regions := regions) (i := 4)
    (fetchA hslice (k := 4) (by decide) hpc4) hpc4 hw (by decide)
    (by rw [hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add])
  obtain ⟨t6, r5, hpc6, hwr5, hfr5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := 5)
    (fetchA hslice (k := 5) (by decide) hpc5) hpc5 hw (by decide)
    (by rw [hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 40 by decide, bv64_add])
  obtain ⟨t7, r6, hpc7, hwr6, hfr6, hr6⟩ := step_sd_buf_ex (regions := regions) (i := 6)
    (fetchA hslice (k := 6) (by decide) hpc6) hpc6 hw (by decide)
    (by rw [hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add])
  obtain ⟨t8, r7, hpc8, hwr7, hfr7, hr7⟩ := step_sd_buf_ex (regions := regions) (i := 7)
    (fetchA hslice (k := 7) (by decide) hpc7) hpc7 hw (by decide)
    (by rw [hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_add])
  obtain ⟨t9, r8, hpc9, hwr8, hfr8, hr8⟩ := step_sd_buf_ex (regions := regions) (i := 8)
    (fetchA hslice (k := 8) (by decide) hpc8) hpc8 hw (by decide)
    (by rw [hr7 .x15, hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide, bv64_add])
  obtain ⟨t10, r9, hpc10, hwr9, hfr9, hr9⟩ := step_sd_buf_ex (regions := regions) (i := 9)
    (fetchA hslice (k := 9) (by decide) hpc9) hpc9 hw (by decide)
    (by rw [hr8 .x15, hr7 .x15, hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (72 : BitVec 12) = BitVec.ofNat 64 72 by decide, bv64_add])
  obtain ⟨t11, r10, hpc11, hwr10, hfr10, hr10⟩ := step_sd_buf_ex (regions := regions) (i := 10)
    (fetchA hslice (k := 10) (by decide) hpc10) hpc10 hw (by decide)
    (by rw [hr9 .x15, hr8 .x15, hr7 .x15, hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (80 : BitVec 12) = BitVec.ofNat 64 80 by decide, bv64_add])
  obtain ⟨t12, r11, hpc12, hwr11, hfr11, hr11⟩ := step_sd_buf_ex (regions := regions) (i := 11)
    (fetchA hslice (k := 11) (by decide) hpc11) hpc11 hw (by decide)
    (by rw [hr10 .x15, hr9 .x15, hr8 .x15, hr7 .x15, hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (88 : BitVec 12) = BitVec.ofNat 64 88 by decide, bv64_add])
  obtain ⟨t13, r12, hpc13, hwr12, hfr12, hr12⟩ := step_sd_buf_ex (regions := regions) (i := 12)
    (fetchA hslice (k := 12) (by decide) hpc12) hpc12 hw (by decide)
    (by rw [hr11 .x15, hr10 .x15, hr9 .x15, hr8 .x15, hr7 .x15, hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hr0 .x15, hx15, show signExtend12 (96 : BitVec 12) = BitVec.ofNat 64 96 by decide, bv64_add])
  have hreg13 : ∀ r, t13.getReg r = s0.getReg r := fun r =>
    (hr12 r).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans
      ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans ((hr1 r).trans (hr0 r))))))))))))
  -- 13..24: move args & compute x23 = work + 2048, x24 = work + 6656
  obtain ⟨t14, r13, hpc14, hm13, hx8_14, hr13⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 13) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨t15, r14, hpc15, hm14, hx9_15, hr14⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 14) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨t16, r15, hpc16, hm15, hx18_16, hr15⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 15) (by decide) hpc15) hpc15 (by decide)
  obtain ⟨t17, r16, hpc17, hm16, hx19_17, hr16⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 16) (by decide) hpc16) hpc16 (by decide)
  obtain ⟨t18, r17, hpc18, hm17, hx20_18, hr17⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 17) (by decide) hpc17) hpc17 (by decide)
  obtain ⟨t19, r18, hpc19, hm18, hx21_19, hr18⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 18) (by decide) hpc18) hpc18 (by decide)
  obtain ⟨t20, r19, hpc20, hm19, hx5_20, hr19⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 19) (by decide) hpc19) hpc19 (by decide)
  obtain ⟨t21, r20, hpc21, hm20, hx5_21, hr20⟩ := step_slli_ex (regions := regions)
    (fetchA hslice (k := 20) (by decide) hpc20) hpc20 (by decide)
  obtain ⟨t22, r21, hpc22, hm21, hx23_22, hr21⟩ := step_add_ex (regions := regions)
    (fetchA hslice (k := 21) (by decide) hpc21) hpc21 (by decide)
  obtain ⟨t23, r22, hpc23, hm22, hx5_23, hr22⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 22) (by decide) hpc22) hpc22 (by decide)
  obtain ⟨t24, r23, hpc24, hm23, hx5_24, hr23⟩ := step_slli_ex (regions := regions)
    (fetchA hslice (k := 23) (by decide) hpc23) hpc23 (by decide)
  obtain ⟨t25, r24, hpc25, hm24, hx24_25, hr24⟩ := step_add_ex (regions := regions)
    (fetchA hslice (k := 24) (by decide) hpc24) hpc24 (by decide)
  have hm25 : t25.mem = t13.mem :=
    hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans
      (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))))))
  have h8_25 : t25.getReg .x8 = BitVec.ofNat 64 work := by
    rw [hr24 .x8 (by decide), hr23 .x8 (by decide), hr22 .x8 (by decide), hr21 .x8 (by decide),
        hr20 .x8 (by decide), hr19 .x8 (by decide), hr18 .x8 (by decide), hr17 .x8 (by decide),
        hr16 .x8 (by decide), hr15 .x8 (by decide), hr14 .x8 (by decide), hx8_14, hreg13 .x15, hx15]
  have h23_22 : t22.getReg .x23 = BitVec.ofNat 64 (work + OFF_E_MID) := by
    rw [hx23_22, hr20 .x8 (by decide), hr19 .x8 (by decide), hr18 .x8 (by decide), hr17 .x8 (by decide),
        hr16 .x8 (by decide), hr15 .x8 (by decide), hr14 .x8 (by decide), hx8_14, hreg13 .x15, hx15,
        hx5_21, hx5_20, show signExtend12 (1 : BitVec 12) <<< (11 : BitVec 6).toNat = BitVec.ofNat 64 OFF_E_MID by decide,
        bv64_add]
  have h24_25 : t25.getReg .x24 = BitVec.ofNat 64 (work + OFF_E_SJ) := by
    rw [hx24_25, hr23 .x8 (by decide), hr22 .x8 (by decide), hr21 .x8 (by decide), hr20 .x8 (by decide),
        hr19 .x8 (by decide), hr18 .x8 (by decide), hr17 .x8 (by decide), hr16 .x8 (by decide),
        hr15 .x8 (by decide), hr14 .x8 (by decide), hx8_14, hreg13 .x15, hx15,
        hx5_24, hx5_23, show signExtend12 (13 : BitVec 12) <<< (9 : BitVec 6).toNat = BitVec.ofNat 64 OFF_E_SJ by decide,
        bv64_add]
  have hregs : EnumRegs muBase dBase a q bestXOut work t25 :=
    ⟨h8_25,
     by rw [hr24 .x9 (by decide), hr23 .x9 (by decide), hr22 .x9 (by decide), hr21 .x9 (by decide),
            hr20 .x9 (by decide), hr19 .x9 (by decide), hr18 .x9 (by decide), hr17 .x9 (by decide),
            hr16 .x9 (by decide), hr15 .x9 (by decide), hx9_15, hr13 .x10 (by decide), hreg13 .x10, hx10],
     by rw [hr24 .x18 (by decide), hr23 .x18 (by decide), hr22 .x18 (by decide), hr21 .x18 (by decide),
            hr20 .x18 (by decide), hr19 .x18 (by decide), hr18 .x18 (by decide), hr17 .x18 (by decide),
            hr16 .x18 (by decide), hx18_16, hr14 .x11 (by decide), hr13 .x11 (by decide), hreg13 .x11, hx11],
     by rw [hr24 .x19 (by decide), hr23 .x19 (by decide), hr22 .x19 (by decide), hr21 .x19 (by decide),
            hr20 .x19 (by decide), hr19 .x19 (by decide), hr18 .x19 (by decide), hr17 .x19 (by decide),
            hx19_17, hr15 .x12 (by decide), hr14 .x12 (by decide), hr13 .x12 (by decide), hreg13 .x12, hx12],
     by rw [hr24 .x20 (by decide), hr23 .x20 (by decide), hr22 .x20 (by decide), hr21 .x20 (by decide),
            hr20 .x20 (by decide), hr19 .x20 (by decide), hr18 .x20 (by decide), hx20_18,
            hr16 .x13 (by decide), hr15 .x13 (by decide), hr14 .x13 (by decide), hr13 .x13 (by decide), hreg13 .x13, hx13],
     by rw [hr24 .x21 (by decide), hr23 .x21 (by decide), hr22 .x21 (by decide), hr21 .x21 (by decide),
            hr20 .x21 (by decide), hr19 .x21 (by decide), hx21_19, hr17 .x14 (by decide), hr16 .x14 (by decide),
            hr15 .x14 (by decide), hr14 .x14 (by decide), hr13 .x14 (by decide), hreg13 .x14, hx14],
     by rw [hr24 .x23 (by decide), hr23 .x23 (by decide), hr22 .x23 (by decide), h23_22],
     h24_25⟩
  have rA := (((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo
    r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12
  have rB := ((((((((((r13.thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).thenDo
    r19).thenDo r20).thenDo r21).thenDo r22).thenDo r23).thenDo r24
  have hrd25 : ∀ addr, rdW t25 addr = rdW t13 addr := fun addr => by unfold rdW MachineState.getMem; rw [hm25]
  refine ⟨t25, (GuardedRunsLe.of_exact (rA.thenDo rB)).mono (by decide) (by decide), hpc25, hregs,
    fun addr ha hd => by
      rw [hrd25 addr, hfr12 addr ha (by omega), hfr11 addr ha (by omega), hfr10 addr ha (by omega),
          hfr9 addr ha (by omega), hfr8 addr ha (by omega), hfr7 addr ha (by omega),
          hfr6 addr ha (by omega), hfr5 addr ha (by omega), hfr4 addr ha (by omega),
          hfr3 addr ha (by omega), hfr2 addr ha (by omega), hfr1 addr ha (by omega), hfr0 addr ha (by omega)],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega),
           hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
           hfr3 _ (by omega) (by omega), hfr2 _ (by omega) (by omega), hfr1 _ (by omega) (by omega),
           show work + 0 = work + 8 * 0 by omega, hwr0],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega),
           hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
           hfr3 _ (by omega) (by omega), hfr2 _ (by omega) (by omega), show work + 8 = work + 8 * 1 by omega, hwr1, hr0 .x8],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega),
           hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
           hfr3 _ (by omega) (by omega), show work + 16 = work + 8 * 2 by omega, hwr2, hr1 .x9, hr0 .x9],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega),
           hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
           show work + 24 = work + 8 * 3 by omega, hwr3, hr2 .x18, hr1 .x18, hr0 .x18],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega),
           hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega),
           show work + 32 = work + 8 * 4 by omega, hwr4, hr3 .x19, hr2 .x19, hr1 .x19, hr0 .x19],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega),
           hfr6 _ (by omega) (by omega), show work + 40 = work + 8 * 5 by omega, hwr5, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20, hr0 .x20],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega),
           show work + 48 = work + 8 * 6 by omega, hwr6, hr5 .x21, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hr0 .x21],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega),
           show work + 56 = work + 8 * 7 by omega, hwr7, hr6 .x22, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hr0 .x22],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           hfr9 _ (by omega) (by omega), show work + 64 = work + 8 * 8 by omega, hwr8,
           hr7 .x23, hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23, hr0 .x23],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega), hfr10 _ (by omega) (by omega),
           show work + 72 = work + 8 * 9 by omega, hwr9,
           hr8 .x24, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24, hr0 .x24],
    by rw [hrd25, hfr12 _ (by omega) (by omega), hfr11 _ (by omega) (by omega),
           show work + 80 = work + 8 * 10 by omega, hwr10,
           hr9 .x25, hr8 .x25, hr7 .x25, hr6 .x25, hr5 .x25, hr4 .x25, hr3 .x25, hr2 .x25, hr1 .x25, hr0 .x25],
    by rw [hrd25, hfr12 _ (by omega) (by omega), show work + 88 = work + 8 * 11 by omega, hwr11,
           hr10 .x26, hr9 .x26, hr8 .x26, hr7 .x26, hr6 .x26, hr5 .x26, hr4 .x26, hr3 .x26, hr2 .x26, hr1 .x26, hr0 .x26],
    by rw [hrd25, show work + 96 = work + 8 * 12 by omega, hwr12,
           hr11 .x27, hr10 .x27, hr9 .x27, hr8 .x27, hr7 .x27, hr6 .x27, hr5 .x27, hr4 .x27, hr3 .x27, hr2 .x27, hr1 .x27, hr0 .x27]⟩

/-- Init part 1a (`25..35`): `bestXOut = e_0` and `tOne = 1`. -/
private theorem run_fpEnum_init_a1 {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work : Nat} {B : Step0LeafBases} {s1 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hpc : s1.pc = pcAt (myBase + LBL_EN_INIT))
    (hregs : EnumRegs muBase dBase a q bestXOut work s1) :
    ∃ u4 : State, GuardedRunsLe regions image s1 u4 (110 + 6 * q) (110 + 6 * q) ∧
      u4.pc = pcAt (myBase + 35) ∧
      EnumRegs muBase dBase a q bestXOut work u4 ∧
      MemExcept s1 u4 (fun addr => InRange addr bestXOut (bestXOut + 8 * q) ∨
        InRange addr (work + OFF_E_TONE) (work + OFF_E_TSMALL)) ∧
      (∀ t < q, rdW u4 (bestXOut + 8 * t) = BitVec.ofInt 64 (if t = 0 then 1 else 0)) ∧
      getU u4 (work + OFF_E_TONE) 14 = 1 := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hb_lt := hmem.hbest_ok.lt_pow64
  have hq1 := hmem.hq1; have hq28 := hmem.hq28
  have htOne_ok := work_buf hw (off := OFF_E_TONE) (n := 14) (by decide) (by decide)
  -- 25..29: biZero(bestXOut, q); bestXOut[0] = 1
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 25) (by decide) hpc) hpc (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions)
    (fetchA hslice (k := 26) (by decide) hpca1) hpca1 (by decide)
  obtain ⟨az0, rja0, hpc_a0, hm_a0, hx1_a0, hr_a0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 27) (by decide) hpca2) hpca2 (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  obtain ⟨u1, rzu1, hpcu1, hregu1, hmemu1, hzu1⟩ := biZero_spec hB.hZero hmem.hbest_ok (by omega)
    (ret_lt_pow64_of_small (by omega)) hpc_a0 hx1_a0
    ((hr_a0 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_a1.trans hregs.hx21)))
    ((hr_a0 .x11 (by decide)).trans (hx11_a2.trans ((hra1 .x20 (by decide)).trans hregs.hx20)))
  have hregs_u1 : EnumRegs muBase dBase a q bestXOut work u1 :=
    hregs.of_fixed fun r hf =>
      (hregu1 r (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf))).trans
        ((hr_a0 r (isEnumFixed_ne_arg hf).1).trans
          ((hra2 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
            (hra1 r (isEnumFixed_ne_arg hf).2.2.2.2.1)))
  obtain ⟨a3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 28) (by decide) hpcu1) hpcu1 (by decide)
  obtain ⟨u2, ra4, hpcu2, hwr_u2, hfr_u2, hru2⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetchA hslice (k := 29) (by decide) hpca3) hpca3 hmem.hbest_ok (by omega)
    (by rw [hra3 .x21 (by decide), hregs_u1.hx21, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  have hregs_u2 : EnumRegs muBase dBase a q bestXOut work u2 :=
    hregs_u1.of_fixed fun r hf => (hru2 r).trans (hra3 r (isEnumFixed_ne_arg hf).2.1)
  have hbx_u2 : ∀ t < q, rdW u2 (bestXOut + 8 * t) = BitVec.ofInt 64 (if t = 0 then 1 else 0) := fun t ht => by
    by_cases ht0 : t = 0
    · subst ht0; rw [Nat.mul_zero, Nat.add_zero, show bestXOut = bestXOut + 8 * 0 by omega, hwr_u2, hx5_a3, sext12_one]; decide
    · rw [hfr_u2 _ (by omega) (by omega), show rdW a3 (bestXOut + 8 * t) = rdW u1 (bestXOut + 8 * t) by unfold rdW MachineState.getMem; rw [hma3],
          (getU_eq_zero_iff u1 bestXOut q).mp hzu1 t ht]; simp only [ht0, ↓reduceIte]; rfl
  -- 30..34: biZero(tOne, 14); tOne[0] = 1
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 30) (by decide) hpcu2) hpcu2 (by decide) hregs_u2.hx23 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 31) (by decide) hpcb1) hpcb1 (by decide)
  obtain ⟨bz0, rjb0, hpc_b0, hm_b0, hx1_b0, hr_b0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 32) (by decide) hpcb2) hpcb2 (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  obtain ⟨u3, rzu3, hpcu3, hregu3, hmemu3, hzu3⟩ := biZero_spec hB.hZero htOne_ok (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_b0 hx1_b0
    ((hr_b0 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans
      (hx10_b1.trans (by rw [show work + OFF_E_MID + 768 = work + OFF_E_TONE by omega]))))
    ((hr_b0 .x11 (by decide)).trans (hx11_b2.trans (by decide)))
  have hregs_u3 : EnumRegs muBase dBase a q bestXOut work u3 :=
    hregs_u2.of_fixed fun r hf =>
      (hregu3 r (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf))).trans
        ((hr_b0 r (isEnumFixed_ne_arg hf).1).trans
          ((hrb2 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
            (hrb1 r (isEnumFixed_ne_arg hf).2.2.2.2.1)))
  obtain ⟨b3, rb3, hpcb3, hmb3, hx5_b3, hrb3⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 33) (by decide) hpcu3) hpcu3 (by decide)
  obtain ⟨u4, rb4, hpcu4, hwr_u4, hfr_u4, hru4⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetchA hslice (k := 34) (by decide) hpcb3) hpcb3 htOne_ok (by decide)
    (by rw [hrb3 .x23 (by decide), hregs_u3.hx23,
            show signExtend12 (768 : BitVec 12) = BitVec.ofNat 64 768 by decide, bv64_add,
            show work + OFF_E_MID + 768 = work + OFF_E_TONE + 8 * 0 by omega])
  have hregs_u4 : EnumRegs muBase dBase a q bestXOut work u4 :=
    hregs_u3.of_fixed fun r hf => (hru4 r).trans (hrb3 r (isEnumFixed_ne_arg hf).2.1)
  have htOne_u4 : getU u4 (work + OFF_E_TONE) 14 = 1 := by
    have h1 := getU_zero_set0 (s := u3) (s' := u4) (dst := work + OFF_E_TONE) (M := 14) (v := 1#64)
      (by decide) hzu3 (by rw [hwr_u4, hx5_b3, sext12_one])
      (fun j hj hne => by rw [hfr_u4 (work + OFF_E_TONE + 8 * j) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmb3])
    exact h1.trans rfl
  have rtot := ((((GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo rja0)).thenDo rzu1).thenDo
    (GuardedRunsLe.of_exact (ra3.thenDo ra4))).thenDo
    ((GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rjb0)).thenDo rzu3)).thenDo
    (GuardedRunsLe.of_exact (rb3.thenDo rb4))
  refine ⟨u4, rtot.mono (by omega) (by omega), hpcu4, hregs_u4,
    fun addr ha hnot => by
      dsimp only [InRange] at hnot
      rw [hfr_u4 addr ha (by omega),
          show rdW b3 addr = rdW u3 addr by unfold rdW MachineState.getMem; rw [hmb3],
          hmemu3 addr ha (by omega),
          show rdW bz0 addr = rdW u2 addr by unfold rdW MachineState.getMem; rw [hm_b0, hmb2, hmb1],
          hfr_u2 addr ha (by omega),
          show rdW a3 addr = rdW u1 addr by unfold rdW MachineState.getMem; rw [hma3],
          hmemu1 addr ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm_a0, hma2, hma1],
    fun t ht => by
      set addr := bestXOut + 8 * t
      have hlt : addr < 2 ^ 64 := by omega
      rw [hfr_u4 addr hlt (by rcases hmem.hdisj_bw with h | h <;> omega),
          show rdW b3 addr = rdW u3 addr by unfold rdW MachineState.getMem; rw [hmb3],
          hmemu3 addr hlt (by rcases hmem.hdisj_bw with h | h <;> omega),
          show rdW bz0 addr = rdW u2 addr by unfold rdW MachineState.getMem; rw [hm_b0, hmb2, hmb1],
          hbx_u2 t ht],
    htOne_u4⟩

/-- Init part 1b (`35..47`): `tSmall = 1001`, `tProd = 1001 * D[a]`. -/
private theorem run_fpEnum_init_a2 {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work : Nat} {B : Step0LeafBases} {D : Nat → Int} {u4 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hDa_pos : 0 < D a)
    (hpcu4 : u4.pc = pcAt (myBase + 35))
    (hregs_u4 : EnumRegs muBase dBase a q bestXOut work u4)
    (hDa_mem : getS u4 (enumDAddr dBase a) 14 = D a) :
    ∃ s2 : State, GuardedRunsLe regions image u4 s2 4640 4640 ∧
      s2.pc = pcAt (myBase + 47) ∧
      EnumRegs muBase dBase a q bestXOut work s2 ∧
      MemExcept u4 s2 (fun addr =>
        InRange addr (work + OFF_E_TPROD) (work + OFF_E_TDIVQ) ∨
        InRange addr (work + OFF_E_TSMALL) (work + OFF_E_REM)) ∧
      getU s2 (work + OFF_E_TPROD) 15 = (D a).toNat * 1001 := by
  have hw := hmem.hwork_ok
  have hw_lt := hw.lt_pow64
  have hq1 := hmem.hq1
  have hDa_ok : BufOk regions image (enumDAddr dBase a) 14 false := by
    have h := hmem.hd_ok 0 (by omega); rwa [Nat.add_zero] at h
  have hdisj_wd0 : work + 8 * 8192 ≤ enumDAddr dBase a ∨ enumDAddr dBase a + 112 ≤ work := by
    have h := hmem.hdisj_wd 0 (by omega); rwa [Nat.add_zero] at h
  have htSmall_ok := work_buf hw (off := OFF_E_TSMALL) (n := 14) (by decide) (by decide)
  have htProd_ok := work_buf hw (off := OFF_E_TPROD) (n := 28) (by decide) (by decide)
  -- 35..39: biZero(tSmall, 14); tSmall[0] = 1001
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 35) (by decide) hpcu4) hpcu4 (by decide) hregs_u4.hx23 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 36) (by decide) hpcc1) hpcc1 (by decide)
  obtain ⟨cz0, rjc0, hpc_c0, hm_c0, hx1_c0, hr_c0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 37) (by decide) hpcc2) hpcc2 (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  obtain ⟨u5, rzu5, hpcu5, hregu5, hmemu5, hzu5⟩ := biZero_spec hB.hZero htSmall_ok (by decide)
    (ret_lt_pow64_of_small (by omega)) hpc_c0 hx1_c0
    ((hr_c0 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans
      (hx10_c1.trans (by rw [show work + OFF_E_MID + 896 = work + OFF_E_TSMALL by omega]))))
    ((hr_c0 .x11 (by decide)).trans (hx11_c2.trans (by decide)))
  have hregs_u5 : EnumRegs muBase dBase a q bestXOut work u5 :=
    hregs_u4.of_fixed fun r hf =>
      (hregu5 r (isCalleeSaved_isNotTemp_en (isEnumFixed_isCalleeSaved hf))).trans
        ((hr_c0 r (isEnumFixed_ne_arg hf).1).trans
          ((hrc2 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
            (hrc1 r (isEnumFixed_ne_arg hf).2.2.2.2.1)))
  obtain ⟨c3, rc3, hpcc3, hmc3, hx5_c3, hrc3⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 38) (by decide) hpcu5) hpcu5 (by decide)
  obtain ⟨u6, rc4, hpcu6, hwr_u6, hfr_u6, hru6⟩ := step_sd_buf_ex (regions := regions) (i := 0)
    (fetchA hslice (k := 39) (by decide) hpcc3) hpcc3 htSmall_ok (by decide)
    (by rw [hrc3 .x23 (by decide), hregs_u5.hx23,
            show signExtend12 (896 : BitVec 12) = BitVec.ofNat 64 896 by decide, bv64_add,
            show work + OFF_E_MID + 896 = work + OFF_E_TSMALL + 8 * 0 by omega])
  have hregs_u6 : EnumRegs muBase dBase a q bestXOut work u6 :=
    hregs_u5.of_fixed fun r hf => (hru6 r).trans (hrc3 r (isEnumFixed_ne_arg hf).2.1)
  have htSmall_u6 : getU u6 (work + OFF_E_TSMALL) 14 = 1001 := by
    have h1 := getU_zero_set0 (s := u5) (s' := u6) (dst := work + OFF_E_TSMALL) (M := 14)
      (v := signExtend12 (1001 : BitVec 12))
      (by decide) hzu5 (by rw [hwr_u6, hx5_c3])
      (fun j hj hne => by rw [hfr_u6 (work + OFF_E_TSMALL + 8 * j) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmc3])
    exact h1.trans (by decide)
  -- 40..46: biMulU(tProd, &D[a], tSmall, 14)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 40) (by decide) hpcu6) hpcu6 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_mul_ex (regions := regions)
    (fetchA hslice (k := 41) (by decide) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx11_d3, hrd3⟩ := step_add_ex (regions := regions)
    (fetchA hslice (k := 42) (by decide) hpcd2) hpcd2 (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx10_d4, hrd4⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 43) (by decide) hpcd3) hpcd3 (by decide)
    ((hrd3 .x8 (by decide)).trans ((hrd2 .x8 (by decide)).trans ((hrd1 .x8 (by decide)).trans hregs_u6.hx8))) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx12_d5, hrd5⟩ := step_addi_nat_ex (regions := regions)
    (fetchA hslice (k := 44) (by decide) hpcd4) hpcd4 (by decide)
    ((hrd4 .x23 (by decide)).trans ((hrd3 .x23 (by decide)).trans ((hrd2 .x23 (by decide)).trans
      ((hrd1 .x23 (by decide)).trans hregs_u6.hx23)))) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx13_d6, hrd6⟩ := step_li12_ex (regions := regions)
    (fetchA hslice (k := 45) (by decide) hpcd5) hpcd5 (by decide)
  obtain ⟨dm0, rjd0, hpc_d0, hm_d0, hx1_d0, hr_d0⟩ := step_jal_ex (regions := regions)
    (fetchA hslice (k := 46) (by decide) hpcd6) hpcd6 (pcAt_jl_small (by omega) hB.hbMulU) (by decide)
  have h11_d3 : d3.getReg .x11 = BitVec.ofNat 64 (enumDAddr dBase a) := by
    rw [hx11_d3, hrd2 .x18 (by decide), hrd1 .x18 (by decide), hregs_u6.hx18,
        hx5_d2, hrd1 .x19 (by decide), hregs_u6.hx19, hx5_d1,
        show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide,
        ← BitVec.ofNat_mul, bv64_add, Nat.mul_comm a 112]
  obtain ⟨s2, rmul, hpc2, hreg2, hmem2, hmul_u⟩ := biMulU_spec hB.hMulU htProd_ok hDa_ok htSmall_ok.toRead
    (by rcases hdisj_wd0 with h | h <;> omega)
    (Or.inl (by omega))
    (by decide) (ret_lt_pow64_of_small (by omega)) hpc_d0 hx1_d0
    ((hr_d0 .x10 (by decide)).trans ((hrd6 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans
      (hx10_d4.trans (show _ = BitVec.ofNat 64 (work + OFF_E_TPROD) from rfl)))))
    ((hr_d0 .x11 (by decide)).trans ((hrd6 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans
      ((hrd4 .x11 (by decide)).trans h11_d3))))
    ((hr_d0 .x12 (by decide)).trans ((hrd6 .x12 (by decide)).trans
      (hx12_d5.trans (by rw [show work + OFF_E_MID + 896 = work + OFF_E_TSMALL by omega]))))
    ((hr_d0 .x13 (by decide)).trans (hx13_d6.trans (by decide)))
  have hmd0 : dm0.mem = u6.mem := hm_d0.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))
  have hregs2 : EnumRegs muBase dBase a q bestXOut work s2 :=
    hregs_u6.of_fixed fun r hf =>
      (hreg2 r (Or.inl (isEnumFixed_isCalleeSaved hf))).trans
        ((hr_d0 r (isEnumFixed_ne_arg hf).1).trans
          ((hrd6 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.2.1).trans
            ((hrd5 r (isEnumFixed_ne_arg hf).2.2.2.2.2.2.1).trans
              ((hrd4 r (isEnumFixed_ne_arg hf).2.2.2.2.1).trans
                ((hrd3 r (isEnumFixed_ne_arg hf).2.2.2.2.2.1).trans
                  ((hrd2 r (isEnumFixed_ne_arg hf).2.1).trans
                    (hrd1 r (isEnumFixed_ne_arg hf).2.1)))))))
  have hDa_dm0 : getU dm0 (enumDAddr dBase a) 14 = (D a).toNat := by
    have hgs : getS dm0 (enumDAddr dBase a) 14 = D a := by
      rw [← hDa_mem]
      refine getS_congr fun j hj => ?_
      set addr := enumDAddr dBase a + 8 * j
      have hlt : addr < 2 ^ 64 := by have := hDa_ok.lt_pow64; omega
      rw [show rdW dm0 addr = rdW u6 addr by unfold rdW MachineState.getMem; rw [hmd0],
          hfr_u6 addr hlt (by rcases hdisj_wd0 with h | h <;> omega),
          show rdW c3 addr = rdW u5 addr by unfold rdW MachineState.getMem; rw [hmc3],
          hmemu5 addr hlt (by rcases hdisj_wd0 with h | h <;> omega)]
      unfold rdW MachineState.getMem; rw [hm_c0, hmc2, hmc1]
    have hu := getU_eq_of_getS_nonneg (s := dm0) (ptr := enumDAddr dBase a) (L := 14) (by decide) (by rw [hgs]; omega)
    rw [hgs] at hu
    exact Int.ofNat.inj (hu.trans (Int.toNat_of_nonneg (Int.le_of_lt hDa_pos)).symm)
  have hprod28 : getU s2 (work + OFF_E_TPROD) 28 = (D a).toNat * 1001 := by
    rw [show (28 : Nat) = 2 * 14 by decide, hmul_u, hDa_dm0,
        show getU dm0 (work + OFF_E_TSMALL) 14 = getU u6 (work + OFF_E_TSMALL) 14 from
          getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd0], htSmall_u6]
  have hprod15 : getU s2 (work + OFF_E_TPROD) 15 = (D a).toNat * 1001 := by
    have hlt_Da : (D a).toNat < 2 ^ 895 := by
      have hb := (getS_bounds u4 (enumDAddr dBase a) 14 (by decide)).2
      rw [hDa_mem, show 64 * 14 - 1 = 895 by decide] at hb
      exact toNat_lt_pow2 (Int.le_of_lt hDa_pos) hb
    have hlt15 : getU s2 (work + OFF_E_TPROD) 28 < 2 ^ (64 * 15) := by
      rw [hprod28]
      have h1 : (D a).toNat * 1001 < 2 ^ 895 * 2 ^ 10 := Nat.mul_lt_mul'' hlt_Da (by decide)
      have h2 : 2 ^ 895 * 2 ^ 10 < 2 ^ (64 * 15) := by
        rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
      exact Nat.lt_trans h1 h2
    exact (getU_trunc_eq_of_lt (by decide) hlt15).trans hprod28
  have rtot := ((((GuardedRunsLe.of_exact ((rc1.thenDo rc2).thenDo rjc0)).thenDo rzu5).thenDo
    (GuardedRunsLe.of_exact (rc3.thenDo rc4))).thenDo
    (GuardedRunsLe.of_exact ((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rjd0))).thenDo rmul
  refine ⟨s2, rtot.mono (by omega) (by omega), hpc2, hregs2,
    fun addr ha hnot => by
      dsimp only [InRange] at hnot
      rw [hmem2 addr ha (by omega),
          show rdW dm0 addr = rdW u6 addr by unfold rdW MachineState.getMem; rw [hmd0],
          hfr_u6 addr ha (by omega),
          show rdW c3 addr = rdW u5 addr by unfold rdW MachineState.getMem; rw [hmc3],
          hmemu5 addr ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm_c0, hmc2, hmc1],
    hprod15⟩

/-- Init part 1 (`25..47`): `bestXOut = e_0`, `tOne = 1`, `tSmall = 1001`, `tProd = 1001 * D[a]`. -/
theorem run_fpEnum_init_a {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q bestXOut work : Nat} {B : Step0LeafBases} {D : Nat → Int} {s1 : State}
    (hslice : SliceAt image myBase (fpEnumCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 286 < 2 ^ 17)
    (hmem : EnumMemOk regions image muBase dBase a q bestXOut work)
    (hDa_pos : 0 < D a)
    (hpc : s1.pc = pcAt (myBase + LBL_EN_INIT))
    (hregs : EnumRegs muBase dBase a q bestXOut work s1)
    (hDa_mem : getS s1 (enumDAddr dBase a) 14 = D a) :
    ∃ s2 : State, GuardedRunsLe regions image s1 s2 (4750 + 6 * q) (4750 + 6 * q) ∧
      s2.pc = pcAt (myBase + 47) ∧
      EnumRegs muBase dBase a q bestXOut work s2 ∧
      MemExcept s1 s2 (fun addr => InRange addr bestXOut (bestXOut + 8 * q) ∨
        InRange addr (work + OFF_E_TPROD) (work + OFF_E_TDIVQ) ∨
        InRange addr (work + OFF_E_TONE) (work + OFF_E_REM)) ∧
      (∀ t < q, rdW s2 (bestXOut + 8 * t) = BitVec.ofInt 64 (if t = 0 then 1 else 0)) ∧
      getU s2 (work + OFF_E_TONE) 14 = 1 ∧
      getU s2 (work + OFF_E_TPROD) 15 = (D a).toNat * 1001 := by
  have hw_lt := hmem.hwork_ok.lt_pow64
  have hb_lt := hmem.hbest_ok.lt_pow64
  have hq1 := hmem.hq1
  have hDa_ok : BufOk regions image (enumDAddr dBase a) 14 false := by
    have h := hmem.hd_ok 0 (by omega); rwa [Nat.add_zero] at h
  have hdisj_wd0 : work + 8 * 8192 ≤ enumDAddr dBase a ∨ enumDAddr dBase a + 112 ≤ work := by
    have h := hmem.hdisj_wd 0 (by omega); rwa [Nat.add_zero] at h
  have hdisj_bd0 : bestXOut + 8 * q ≤ enumDAddr dBase a ∨ enumDAddr dBase a + 112 ≤ bestXOut := by
    have h := hmem.hdisj_bd 0 (by omega); rwa [Nat.add_zero] at h
  obtain ⟨u4, r1, hpcu4, hregs_u4, hmem1, hbx_u4, htOne_u4⟩ :=
    run_fpEnum_init_a1 hslice hB hmy hmem hpc hregs
  have hDa_u4 : getS u4 (enumDAddr dBase a) 14 = D a := by
    rw [← hDa_mem]; exact hmem1.getS_eq hDa_ok.lt_pow64 (fun l hl h => by
      dsimp only [InRange] at h; rcases hdisj_wd0 with hw | hw <;> rcases hdisj_bd0 with hb | hb <;> omega)
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hprod15⟩ :=
    run_fpEnum_init_a2 hslice hB hmy hmem hDa_pos hpcu4 hregs_u4 hDa_u4
  refine ⟨s2, (r1.thenDo r2).mono (by omega) (by omega), hpc2, hregs2,
    (hmem1.mono fun addr h => by
      dsimp only [InRange] at h ⊢; rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr ⟨h.1, by omega⟩)).trans
      (hmem2.mono fun addr h => by
        dsimp only [InRange] at h ⊢; rcases h with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨by omega, h.2⟩)),
    fun t ht => by
      rw [hmem2 (bestXOut + 8 * t) (by omega) (by dsimp only [InRange]; rcases hmem.hdisj_bw with h | h <;> omega), hbx_u4 t ht],
    by rw [← htOne_u4]; exact hmem2.getU_eq (by omega) (fun l hl h => by dsimp only [InRange] at h; omega),
    hprod15⟩


end Submission.Step0
