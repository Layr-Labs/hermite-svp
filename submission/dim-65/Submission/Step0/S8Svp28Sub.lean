import Submission.Step0.GenFPDualSetup
import Submission.Step0.GenFPEnum
import Submission.Step0.GenFPEuclid
import Submission.Step0.GenFPChol
import Submission.Step0.GenFPLLLSub

/-!
# Relocatable Raw Primal/Dual SVP & Cholesky Refresh Primitives (`S8Svp28Sub`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, preserving ALL `IsCalleeSaved`, using save frame
`[sb + OFF_S0_STK + 256, sb + OFF_S0_STK + 312)` (`ra, x18..x23`, disjoint from `fpLLLRangeCode`
`[0..72)` and `S8Svp28` `[384..456)`), `bestXOut = sb + 0x0C1000`, `work = sb + OFF_ENUM`,
`dualBuf = sb + OFF_DUAL`:
1. **`fpPrimalSvpRawCode`** (`41` instrs): runs `fpEnum(OFF_MU, OFF_D, a, q, bestXOut, OFF_ENUM)`
   then `fpEuclidPrimal(OFF_PB0, k, a, q, bestXOut, OFF_ENUM)`.
2. **`fpDualSvpRawCode`** (`53` instrs): runs `fpDualSetup(OFF_MU, OFF_D, a, q, OFF_DUAL)`,
   `fpEnum(OFF_DUAL, OFF_DUAL + 0x6000, 0, q, bestXOut, OFF_ENUM)`, then
   `fpEuclidDual(OFF_PB0, k, a, q, bestXOut, OFF_ENUM)`.
3. **`fpCholRefreshCode`** (`35` instrs): refreshes Cholesky rows `i = lo .. hi - 1` (`mode = 1, sh2 = 0`)
   via `fpCholRowCode` + `fpStoreRowCode` WITHOUT modifying `B` (used after `S8` Core-10 Suffix-Freezing
   LLL on `[a, a+10)` so `MU[i, j]` for frozen suffix rows `i ∈ [a+10, a+q)` matches `B` to 384 bits!).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Step0

open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice.FPDBKZ (SameRowBlock)
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Code-Base Bundle, Address Constants & Relocatable Code
-- =====================================================================

/-- Dedicated `bestX` output slot (`256` B at `sb + 0x0C1000`, inside Region A `OFF_S0_STK + 4096`). -/
def OFF_BESTX : Nat := 0x0C1000

/-- Code-base bundle for `S8Svp28Sub` primitives. -/
structure S8SubBases where
  B            : Step0LeafBases
  bGram        : Nat
  bCholRow     : Nat
  bStoreRow    : Nat
  bDualSetup   : Nat
  bEnum        : Nat
  bEuclidPrim  : Nat
  bEuclidDual  : Nat

structure S8SubBases.SlicesOk (S : S8SubBases) (image : Image) : Prop where
  hB           : S.B.SlicesOk image
  hGram        : SliceAt image S.bGram (fpGramShiftCode S.bGram S.B)
  hCholRow     : SliceAt image S.bCholRow (fpCholRowCode S.bCholRow S.B S.bGram)
  hStoreRow    : SliceAt image S.bStoreRow (fpStoreRowCode S.bStoreRow S.B)
  hDualSetup   : SliceAt image S.bDualSetup (fpDualSetupCode S.bDualSetup S.B)
  hEnum        : SliceAt image S.bEnum (fpEnumCode S.bEnum S.B)
  hEuclidPrim  : SliceAt image S.bEuclidPrim (fpEuclidPrimalCode S.bEuclidPrim S.B)
  hEuclidDual  : SliceAt image S.bEuclidDual (fpEuclidDualCode S.bEuclidDual S.B)
  hbGram       : S.bGram + 60 < 2 ^ 17
  hbCholRow    : S.bCholRow + 127 < 2 ^ 17
  hbStoreRow   : S.bStoreRow + 49 < 2 ^ 17
  hbDualSetup  : S.bDualSetup + 134 < 2 ^ 17
  hbEnum       : S.bEnum + 286 < 2 ^ 17
  hbEuclidPrim : S.bEuclidPrim + 140 < 2 ^ 17
  hbEuclidDual : S.bEuclidDual + 170 < 2 ^ 17

private theorem s8s_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem s8s_lui_001 : ((BitVec.ofNat 20 0x001).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_PB0 := by decide
private theorem s8s_lui_053 : ((BitVec.ofNat 20 0x053).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide
private theorem s8s_lui_059 : ((BitVec.ofNat 20 0x059).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU := by decide
private theorem s8s_lui_080 : ((BitVec.ofNat 20 0x080).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_ENUM := by decide
private theorem s8s_lui_090 : ((BitVec.ofNat 20 0x090).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DUAL := by decide
private theorem s8s_lui_096 : ((BitVec.ofNat 20 0x096).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 (OFF_DUAL + 0x6000) := by decide
private theorem s8s_lui_0C0 : ((BitVec.ofNat 20 0x0C0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_S0_STK := by decide
private theorem s8s_lui_0C1 : ((BitVec.ofNat 20 0x0C1).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_BESTX := by decide

/-- Relocatable raw Primal SVP block step (`41` instrs):
`fpEnum(sb+OFF_MU, sb+OFF_D, a, q, sb+OFF_BESTX, sb+OFF_ENUM)` then
`fpEuclidPrimal(sb+OFF_PB0, k, a, q, sb+OFF_BESTX, sb+OFF_ENUM)`.
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = q`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpPrimalSvpRawCode (myBase : Nat) (S : S8SubBases) : List Instruction :=
  -- Prologue [0..12] (13): save ra, x18..x22 at stk + 256..304
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))                     -- 0
  , .base (.ADD  .x5  .x10 .x5)                                    -- 1:  stk
  , .base (.SD   .x5  .x1  (256 : BitVec 12))                      -- 2
  , .base (.SD   .x5  .x18 (264 : BitVec 12))                      -- 3
  , .base (.SD   .x5  .x19 (272 : BitVec 12))                      -- 4
  , .base (.SD   .x5  .x20 (280 : BitVec 12))                      -- 5
  , .base (.SD   .x5  .x21 (288 : BitVec 12))                      -- 6
  , .base (.SD   .x5  .x22 (296 : BitVec 12))                      -- 7
  , .base (.ADDI .x18 .x5  (0   : BitVec 12))                      -- 8:  x18 = stk
  , .base (.ADDI .x19 .x10 (0   : BitVec 12))                      -- 9:  x19 = sb
  , .base (.ADDI .x20 .x11 (0   : BitVec 12))                      -- 10: x20 = k
  , .base (.ADDI .x21 .x12 (0   : BitVec 12))                      -- 11: x21 = a
  , .base (.ADDI .x22 .x13 (0   : BitVec 12))                      -- 12: x22 = q
  -- 1. fpEnum(sb+OFF_MU, sb+OFF_D, a, q, sb+OFF_BESTX, sb+OFF_ENUM) [13..23]
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x059))                     -- 13
  , .base (.ADD  .x10 .x19 .x10)                                   -- 14: OFF_MU
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x053))                     -- 15
  , .base (.ADD  .x11 .x19 .x11)                                   -- 16: OFF_D
  , .base (.ADDI .x12 .x21 (0   : BitVec 12))                      -- 17: a
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))                      -- 18: q
  , .base (.LUI  .x14 (BitVec.ofNat 20 0x0C1))                     -- 19
  , .base (.ADD  .x14 .x19 .x14)                                   -- 20: OFF_BESTX
  , .base (.LUI  .x15 (BitVec.ofNat 20 0x080))                     -- 21
  , .base (.ADD  .x15 .x19 .x15)                                   -- 22: OFF_ENUM
  , .base (.JAL  .x1  (relJalOff (myBase + 23) S.bEnum))           -- 23: call fpEnum
  -- 2. fpEuclidPrimal(sb+OFF_PB0, k, a, q, sb+OFF_BESTX, sb+OFF_ENUM) [24..33]
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x001))                     -- 24
  , .base (.ADD  .x10 .x19 .x10)                                   -- 25: OFF_PB0
  , .base (.ADDI .x11 .x20 (0   : BitVec 12))                      -- 26: k
  , .base (.ADDI .x12 .x21 (0   : BitVec 12))                      -- 27: a
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))                      -- 28: q
  , .base (.LUI  .x14 (BitVec.ofNat 20 0x0C1))                     -- 29
  , .base (.ADD  .x14 .x19 .x14)                                   -- 30: OFF_BESTX
  , .base (.LUI  .x15 (BitVec.ofNat 20 0x080))                     -- 31
  , .base (.ADD  .x15 .x19 .x15)                                   -- 32: OFF_ENUM
  , .base (.JAL  .x1  (relJalOff (myBase + 33) S.bEuclidPrim))     -- 33: call fpEuclidPrimal
  -- Epilogue [34..40] (7)
  , .base (.LD   .x1  .x18 (256 : BitVec 12))                      -- 34
  , .base (.LD   .x19 .x18 (272 : BitVec 12))                      -- 35
  , .base (.LD   .x20 .x18 (280 : BitVec 12))                      -- 36
  , .base (.LD   .x21 .x18 (288 : BitVec 12))                      -- 37
  , .base (.LD   .x22 .x18 (296 : BitVec 12))                      -- 38
  , .base (.LD   .x18 .x18 (264 : BitVec 12))                      -- 39 (last!)
  , .base (.JALR .x0  .x1  (0   : BitVec 12))                      -- 40: ret
  ]

theorem fpPrimalSvpRawCode_length (myBase : Nat) (S : S8SubBases) :
    (fpPrimalSvpRawCode myBase S).length = 41 := rfl

theorem fpPrimalSvpRawCode_encodable {myBase : Nat} {S : S8SubBases}
    (hmy : myBase + 41 < 2 ^ 17) (h1 : S.bEnum < 2 ^ 17) (h2 : S.bEuclidPrim < 2 ^ 17) :
    (fpPrimalSvpRawCode myBase S).all isEncodable = true := by
  clear hmy h1 h2
  simp only [fpPrimalSvpRawCode, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relJalOff_even]
  rfl

/-- Relocatable raw Dual SVP block step (`50` instrs):
`fpDualSetup(OFF_MU, OFF_D, a, q, OFF_DUAL)` →
`fpEnum(OFF_DUAL, OFF_DUAL + 0x6000, 0, q, OFF_BESTX, OFF_ENUM)` →
`fpEuclidDual(OFF_PB0, k, a, q, OFF_BESTX, OFF_ENUM)`.
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = q`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpDualSvpRawCode (myBase : Nat) (S : S8SubBases) : List Instruction :=
  -- Prologue [0..12] (13)
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))                     -- 0
  , .base (.ADD  .x5  .x10 .x5)                                    -- 1
  , .base (.SD   .x5  .x1  (256 : BitVec 12))                      -- 2
  , .base (.SD   .x5  .x18 (264 : BitVec 12))                      -- 3
  , .base (.SD   .x5  .x19 (272 : BitVec 12))                      -- 4
  , .base (.SD   .x5  .x20 (280 : BitVec 12))                      -- 5
  , .base (.SD   .x5  .x21 (288 : BitVec 12))                      -- 6
  , .base (.SD   .x5  .x22 (296 : BitVec 12))                      -- 7
  , .base (.ADDI .x18 .x5  (0   : BitVec 12))                      -- 8:  stk
  , .base (.ADDI .x19 .x10 (0   : BitVec 12))                      -- 9:  sb
  , .base (.ADDI .x20 .x11 (0   : BitVec 12))                      -- 10: k
  , .base (.ADDI .x21 .x12 (0   : BitVec 12))                      -- 11: a
  , .base (.ADDI .x22 .x13 (0   : BitVec 12))                      -- 12: q
  -- 1. fpDualSetup(OFF_MU, OFF_D, a, q, OFF_DUAL) [13..21]
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x059))                     -- 13
  , .base (.ADD  .x10 .x19 .x10)                                   -- 14: OFF_MU
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x053))                     -- 15
  , .base (.ADD  .x11 .x19 .x11)                                   -- 16: OFF_D
  , .base (.ADDI .x12 .x21 (0   : BitVec 12))                      -- 17: a
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))                      -- 18: q
  , .base (.LUI  .x14 (BitVec.ofNat 20 0x090))                     -- 19
  , .base (.ADD  .x14 .x19 .x14)                                   -- 20: OFF_DUAL
  , .base (.JAL  .x1  (relJalOff (myBase + 21) S.bDualSetup))      -- 21: call fpDualSetup
  -- 2. fpEnum(OFF_DUAL, OFF_DUAL + 0x6000, 0, q, OFF_BESTX, OFF_ENUM) [22..32]
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x090))                     -- 22
  , .base (.ADD  .x10 .x19 .x10)                                   -- 23: OFF_DUAL
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x096))                     -- 24
  , .base (.ADD  .x11 .x19 .x11)                                   -- 25: OFF_DUAL + 0x6000
  , .base (.ADDI .x12 .x0  (0   : BitVec 12))                      -- 26: a' = 0
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))                      -- 27: q
  , .base (.LUI  .x14 (BitVec.ofNat 20 0x0C1))                     -- 28
  , .base (.ADD  .x14 .x19 .x14)                                   -- 29: OFF_BESTX
  , .base (.LUI  .x15 (BitVec.ofNat 20 0x080))                     -- 30
  , .base (.ADD  .x15 .x19 .x15)                                   -- 31: OFF_ENUM
  , .base (.JAL  .x1  (relJalOff (myBase + 32) S.bEnum))           -- 32: call fpEnum
  -- 3. fpEuclidDual(OFF_PB0, k, a, q, OFF_BESTX, OFF_ENUM) [33..42]
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x001))                     -- 33
  , .base (.ADD  .x10 .x19 .x10)                                   -- 34: OFF_PB0
  , .base (.ADDI .x11 .x20 (0   : BitVec 12))                      -- 35: k
  , .base (.ADDI .x12 .x21 (0   : BitVec 12))                      -- 36: a
  , .base (.ADDI .x13 .x22 (0   : BitVec 12))                      -- 37: q
  , .base (.LUI  .x14 (BitVec.ofNat 20 0x0C1))                     -- 38
  , .base (.ADD  .x14 .x19 .x14)                                   -- 39: OFF_BESTX
  , .base (.LUI  .x15 (BitVec.ofNat 20 0x080))                     -- 40
  , .base (.ADD  .x15 .x19 .x15)                                   -- 41: OFF_ENUM
  , .base (.JAL  .x1  (relJalOff (myBase + 42) S.bEuclidDual))     -- 42: call fpEuclidDual
  -- Epilogue [43..49] (7)
  , .base (.LD   .x1  .x18 (256 : BitVec 12))                      -- 43
  , .base (.LD   .x19 .x18 (272 : BitVec 12))                      -- 44
  , .base (.LD   .x20 .x18 (280 : BitVec 12))                      -- 45
  , .base (.LD   .x21 .x18 (288 : BitVec 12))                      -- 46
  , .base (.LD   .x22 .x18 (296 : BitVec 12))                      -- 47
  , .base (.LD   .x18 .x18 (264 : BitVec 12))                      -- 48 (last!)
  , .base (.JALR .x0  .x1  (0   : BitVec 12))                      -- 49: ret
  ]

theorem fpDualSvpRawCode_length (myBase : Nat) (S : S8SubBases) :
    (fpDualSvpRawCode myBase S).length = 50 := rfl

theorem fpDualSvpRawCode_encodable {myBase : Nat} {S : S8SubBases}
    (hmy : myBase + 50 < 2 ^ 17)
    (h1 : S.bDualSetup < 2 ^ 17) (h2 : S.bEnum < 2 ^ 17) (h3 : S.bEuclidDual < 2 ^ 17) :
    (fpDualSvpRawCode myBase S).all isEncodable = true := by
  clear hmy h1 h2 h3
  simp only [fpDualSvpRawCode, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relJalOff_even]
  rfl

/-- Relocatable Cholesky-only refresh loop (`32` instrs): for `i = lo .. hi - 1`, calls
`fpCholRowCode(sb, k, i, 1, 0)` + `fpStoreRowCode(sb, i)` without modifying `B`.
Args: `x10 = sb`, `x11 = k`, `x12 = lo`, `x13 = hi`, `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpCholRefreshCode (myBase : Nat) (S : S8SubBases) : List Instruction :=
  -- Prologue [0..12] (13)
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))                     -- 0
  , .base (.ADD  .x5  .x10 .x5)                                    -- 1
  , .base (.SD   .x5  .x1  (256 : BitVec 12))                      -- 2
  , .base (.SD   .x5  .x18 (264 : BitVec 12))                      -- 3
  , .base (.SD   .x5  .x19 (272 : BitVec 12))                      -- 4
  , .base (.SD   .x5  .x20 (280 : BitVec 12))                      -- 5
  , .base (.SD   .x5  .x21 (288 : BitVec 12))                      -- 6
  , .base (.SD   .x5  .x22 (296 : BitVec 12))                      -- 7
  , .base (.ADDI .x18 .x5  (0   : BitVec 12))                      -- 8:  stk
  , .base (.ADDI .x19 .x10 (0   : BitVec 12))                      -- 9:  sb
  , .base (.ADDI .x20 .x11 (0   : BitVec 12))                      -- 10: k
  , .base (.ADDI .x21 .x12 (0   : BitVec 12))                      -- 11: i = lo
  , .base (.ADDI .x22 .x13 (0   : BitVec 12))                      -- 12: hi
  -- Loop [13..24] (12): while i < hi
  , .base (.BGEU .x21 .x22 (BitVec.ofNat 13 48))                   -- 13: if i >= hi -> epilogue (25)
  , .base (.ADDI .x10 .x19 (0   : BitVec 12))                      -- 14: sb
  , .base (.ADDI .x11 .x20 (0   : BitVec 12))                      -- 15: k
  , .base (.ADDI .x12 .x21 (0   : BitVec 12))                      -- 16: i
  , .base (.ADDI .x13 .x0  (1   : BitVec 12))                      -- 17: mode = 1
  , .base (.ADDI .x14 .x0  (0   : BitVec 12))                      -- 18: sh2 = 0
  , .base (.JAL  .x1  (relJalOff (myBase + 19) S.bCholRow))        -- 19: call fpCholRow
  , .base (.ADDI .x10 .x19 (0   : BitVec 12))                      -- 20: sb
  , .base (.ADDI .x11 .x21 (0   : BitVec 12))                      -- 21: i
  , .base (.JAL  .x1  (relJalOff (myBase + 22) S.bStoreRow))       -- 22: call fpStoreRow
  , .base (.ADDI .x21 .x21 (1   : BitVec 12))                      -- 23: i += 1
  , .base (.JAL  .x0  (relJalOff 24 13))                           -- 24: -> loop (13)
  -- Epilogue [25..31] (7)
  , .base (.LD   .x1  .x18 (256 : BitVec 12))                      -- 25
  , .base (.LD   .x19 .x18 (272 : BitVec 12))                      -- 26
  , .base (.LD   .x20 .x18 (280 : BitVec 12))                      -- 27
  , .base (.LD   .x21 .x18 (288 : BitVec 12))                      -- 28
  , .base (.LD   .x22 .x18 (296 : BitVec 12))                      -- 29
  , .base (.LD   .x18 .x18 (264 : BitVec 12))                      -- 30 (last!)
  , .base (.JALR .x0  .x1  (0   : BitVec 12))                      -- 31: ret
  ]

theorem fpCholRefreshCode_length (myBase : Nat) (S : S8SubBases) :
    (fpCholRefreshCode myBase S).length = 32 := rfl

theorem fpCholRefreshCode_encodable {myBase : Nat} {S : S8SubBases}
    (hmy : myBase + 32 < 2 ^ 17) (h1 : S.bCholRow < 2 ^ 17) (h2 : S.bStoreRow < 2 ^ 17) :
    (fpCholRefreshCode myBase S).all isEncodable = true := by
  clear hmy h1 h2
  simp only [fpCholRefreshCode, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relJalOff_even]
  rfl

/-- Complete writable region of `fpPrimalSvpRawCode` / `fpDualSvpRawCode`. -/
def SvpRawMod (sb k a q ad : Nat) : Prop :=
  InRange ad (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 304) ∨
  InRange ad (sb + OFF_BESTX) (sb + OFF_BESTX + 8 * q) ∨
  InRange ad (sb + OFF_ENUM) (sb + OFF_ENUM + 8 * 8192) ∨
  InRange ad (sb + OFF_DUAL) (sb + OFF_DUAL + 8 * 16384) ∨
  InRange ad (sb + OFF_PB0 + 32 * (a * k)) (sb + OFF_PB0 + 32 * ((a + q) * k))

-- =====================================================================
-- Section 2: Shared Prologue/Epilogue Helpers & Verified Specifications
-- =====================================================================

/-- Shared 13-instr prologue saving `ra, x18..x22` at `[sb+OFF_S0_STK+256, sb+OFF_S0_STK+304)`. -/
private def svpRawPrologue : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))
  , .base (.ADD  .x5  .x10 .x5)
  , .base (.SD   .x5  .x1  (256 : BitVec 12))
  , .base (.SD   .x5  .x18 (264 : BitVec 12))
  , .base (.SD   .x5  .x19 (272 : BitVec 12))
  , .base (.SD   .x5  .x20 (280 : BitVec 12))
  , .base (.SD   .x5  .x21 (288 : BitVec 12))
  , .base (.SD   .x5  .x22 (296 : BitVec 12))
  , .base (.ADDI .x18 .x5  (0   : BitVec 12))
  , .base (.ADDI .x19 .x10 (0   : BitVec 12))
  , .base (.ADDI .x20 .x11 (0   : BitVec 12))
  , .base (.ADDI .x21 .x12 (0   : BitVec 12))
  , .base (.ADDI .x22 .x13 (0   : BitVec 12))
  ]

/-- Shared 7-instr epilogue restoring `ra, x19..x22, x18` from `[sb+OFF_S0_STK+256, sb+OFF_S0_STK+304)`. -/
private def svpRawEpilogue : List Instruction :=
  [ .base (.LD   .x1  .x18 (256 : BitVec 12))
  , .base (.LD   .x19 .x18 (272 : BitVec 12))
  , .base (.LD   .x20 .x18 (280 : BitVec 12))
  , .base (.LD   .x21 .x18 (288 : BitVec 12))
  , .base (.LD   .x22 .x18 (296 : BitVec 12))
  , .base (.LD   .x18 .x18 (264 : BitVec 12))
  , .base (.JALR .x0  .x1  (0   : BitVec 12))
  ]

private theorem svpRawPrologue_spec {regions : MemoryRegions} {image : Image}
    {base sb v1 v2 v3 ret : Nat} {s0 : State}
    (hslice : SliceAt image base svpRawPrologue) (mem : Step0Mem regions image sb)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 v1)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 v2)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 v3) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 13 13 ∧
      s1.pc = pcAt (base + 13) ∧
      MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 304)) ∧
      s1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧
      s1.getReg .x19 = BitVec.ofNat 64 sb ∧ s1.getReg .x20 = BitVec.ofNat 64 v1 ∧
      s1.getReg .x21 = BitVec.ofNat 64 v2 ∧ s1.getReg .x22 = BitVec.ofNat 64 v3 ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
        s1.getReg r = s0.getReg r) ∧
      (∀ i < 6, rdW s1 (sb + OFF_S0_STK + 8 * (32 + i)) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | _ => s0.getReg .x22) := by
  have hstk : BufOk regions image (sb + OFF_S0_STK) 38 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  have ha : ∀ off : Nat, off < 2048 →
      BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + OFF_S0_STK + off) := fun off ho => by
    rw [sext12_ofNat ho, bv64_add]
  obtain ⟨p0, rp0, hp0, hm0, hx5_0, hr0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨p1, rp1, hp1, hm1, hx5_1, hr1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp0) hp0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by rw [hx5_1, hr0 .x10 (by decide), hx10, hx5_0, s8s_lui_0C0, bv64_add]
  obtain ⟨s1, r1, hps1, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 32) (fetch_of_slice hslice (k := 2) (by decide) hp1) hp1 hstk (by decide) (by rw [h5_p1]; exact ha 256 (by decide))
  obtain ⟨s2, r2, hps2, hws2, hfs2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 33) (fetch_of_slice hslice (k := 3) (by decide) hps1) hps1 hstk (by decide) (by rw [hrs1 .x5, h5_p1]; exact ha 264 (by decide))
  obtain ⟨s3, r3, hps3, hws3, hfs3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 34) (fetch_of_slice hslice (k := 4) (by decide) hps2) hps2 hstk (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_p1]; exact ha 272 (by decide))
  obtain ⟨s4, r4, hps4, hws4, hfs4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 35) (fetch_of_slice hslice (k := 5) (by decide) hps3) hps3 hstk (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha 280 (by decide))
  obtain ⟨s5, r5, hps5, hws5, hfs5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 36) (fetch_of_slice hslice (k := 6) (by decide) hps4) hps4 hstk (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha 288 (by decide))
  obtain ⟨s6, r6, hps6, hws6, hfs6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 37) (fetch_of_slice hslice (k := 7) (by decide) hps5) hps5 hstk (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha 296 (by decide))
  obtain ⟨q1, rq1, hpq1, hmq1, hx18_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hps6) hps6 (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx19_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpq1) hpq1 (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx20_3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpq2) hpq2 (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx21_4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpq3) hpq3 (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx22_5, hrq5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpq4) hpq4 (by decide)
  have hr_s6 : ∀ r, s6.getReg r = p1.getReg r := fun r => (hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans (hrs1 r)))))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hr1 r hr).trans (hr0 r hr)
  have hmq5_6 : q5.mem = s6.mem := hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))
  have hlt := hstk.lt_pow64
  refine ⟨q5, (((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5,
    hpq5,
    fun a ha' hn => by
      have h1 : rdW q5 a = rdW s6 a := by unfold rdW MachineState.getMem; rw [hmq5_6]
      have h2 : rdW p1 a = rdW s0 a := by unfold rdW MachineState.getMem; rw [hm1, hm0]
      rw [h1, hfs6 a ha' (by unfold InRange at hn; omega), hfs5 a ha' (by unfold InRange at hn; omega),
          hfs4 a ha' (by unfold InRange at hn; omega), hfs3 a ha' (by unfold InRange at hn; omega),
          hfs2 a ha' (by unfold InRange at hn; omega), hfs1 a ha' (by unfold InRange at hn; omega), h2],
    (hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans (hx18_1.trans ((hr_s6 .x5).trans h5_p1))))),
    (hrq5 .x19 (by decide)).trans ((hrq4 .x19 (by decide)).trans ((hrq3 .x19 (by decide)).trans (hx19_2.trans ((hrq1 .x10 (by decide)).trans ((hr_s6 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10)))))),
    (hrq5 .x20 (by decide)).trans ((hrq4 .x20 (by decide)).trans (hx20_3.trans ((hrq2 .x11 (by decide)).trans ((hrq1 .x11 (by decide)).trans ((hr_s6 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11)))))),
    (hrq5 .x21 (by decide)).trans (hx21_4.trans ((hrq3 .x12 (by decide)).trans ((hrq2 .x12 (by decide)).trans ((hrq1 .x12 (by decide)).trans ((hr_s6 .x12).trans ((hr_p1 .x12 (by decide)).trans hx12)))))),
    hx22_5.trans ((hrq4 .x13 (by decide)).trans ((hrq3 .x13 (by decide)).trans ((hrq2 .x13 (by decide)).trans ((hrq1 .x13 (by decide)).trans ((hr_s6 .x13).trans ((hr_p1 .x13 (by decide)).trans hx13)))))),
    fun r hr _ h18 h19 h20 h21 h22 =>
      (hrq5 r h22).trans ((hrq4 r h21).trans ((hrq3 r h20).trans ((hrq2 r h19).trans ((hrq1 r h18).trans ((hr_s6 r).trans (hr_p1 r (s8s_cs_ne hr).1)))))),
    fun i hi => by
      have : rdW q5 (sb + OFF_S0_STK + 8 * (32 + i)) = rdW s6 (sb + OFF_S0_STK + 8 * (32 + i)) := by unfold rdW MachineState.getMem; rw [hmq5_6]
      rw [this]; interval_cases i
      · rw [hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hfs2 _ (by omega) (by omega), hws1, hr_p1 .x1 (by decide), hra]; rfl
      · rw [hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega), hfs3 _ (by omega) (by omega), hws2, hrs1 .x18, hr_p1 .x18 (by decide)]; rfl
      · rw [hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega), hws3, hrs2 .x19, hrs1 .x19, hr_p1 .x19 (by decide)]; rfl
      · rw [hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hws4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr_p1 .x20 (by decide)]; rfl
      · rw [hfs6 _ (by omega) (by omega), hws5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr_p1 .x21 (by decide)]; rfl
      · rw [hws6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr_p1 .x22 (by decide)]; rfl⟩

private theorem svpRawEpilogue_spec {regions : MemoryRegions} {image : Image}
    {base sb ret : Nat} {s0 sE : State}
    (hslice : SliceAt image base svpRawEpilogue) (mem : Step0Mem regions image sb)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : sE.pc = pcAt base)
    (h18 : sE.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (hsave : ∀ i < 6, rdW sE (sb + OFF_S0_STK + 8 * (32 + i)) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | _ => s0.getReg .x22)
    (hcs_oth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
      sE.getReg r = s0.getReg r)
    (hra0 : s0.getReg .x1 = pcAt ret) :
    ∃ sf : State, GuardedRuns regions image sE sf 7 7 ∧
      sf.pc = pcAt ret ∧ sf.mem = sE.mem ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hstk : BufOk regions image (sb + OFF_S0_STK) 38 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  have ha : ∀ off : Nat, off < 2048 →
      BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + OFF_S0_STK + off) := fun off ho => by
    rw [sext12_ofNat ho, bv64_add]
  obtain ⟨e1, re1, hp1, hm1, hx1, hr1⟩ := step_ld_buf_ex (regions := regions) (i := 32) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc hstk.toRead (by decide) (by rw [h18]; exact ha 256 (by decide)) (by decide)
  obtain ⟨e2, re2, hp2, hm2, hx19, hr2⟩ := step_ld_buf_ex (regions := regions) (i := 34) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 hstk.toRead (by decide) (by rw [hr1 .x18 (by decide), h18]; exact ha 272 (by decide)) (by decide)
  obtain ⟨e3, re3, hp3, hm3, hx20, hr3⟩ := step_ld_buf_ex (regions := regions) (i := 35) (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 hstk.toRead (by decide) (by rw [hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 280 (by decide)) (by decide)
  obtain ⟨e4, re4, hp4, hm4, hx21, hr4⟩ := step_ld_buf_ex (regions := regions) (i := 36) (fetch_of_slice hslice (k := 3) (by decide) hp3) hp3 hstk.toRead (by decide) (by rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 288 (by decide)) (by decide)
  obtain ⟨e5, re5, hp5, hm5, hx22, hr5⟩ := step_ld_buf_ex (regions := regions) (i := 37) (fetch_of_slice hslice (k := 4) (by decide) hp4) hp4 hstk.toRead (by decide) (by rw [hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 296 (by decide)) (by decide)
  obtain ⟨e6, re6, hp6, hm6, hx18, hr6⟩ := step_ld_buf_ex (regions := regions) (i := 33) (fetch_of_slice hslice (k := 5) (by decide) hp5) hp5 hstk.toRead (by decide) (by rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 264 (by decide)) (by decide)
  have hx1_e6 : e6.getReg .x1 = pcAt ret := by
    rw [hr6 .x1 (by decide), hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1,
        show sb + OFF_S0_STK + 8 * 32 = sb + OFF_S0_STK + 8 * (32 + 0) by omega, hsave 0 (by decide)]; rfl
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp6) hp6 hx1_e6 hret
  refine ⟨sf, (((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo rret,
    hpcf, hmf.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hrf .x1, hx1_e6, hra0]
  · exact (hrf .x8).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans (hcs_oth .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
  · exact (hrf .x9).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans (hcs_oth .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
  · rw [hrf .x18, hx18]; have : ∀ a, rdW e5 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]
    rw [this, show sb + OFF_S0_STK + 8 * 33 = sb + OFF_S0_STK + 8 * (32 + 1) by omega, hsave 1 (by decide)]; rfl
  · rw [hrf .x19, hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide), hr3 .x19 (by decide), hx19]
    have : ∀ a, rdW e1 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm1]
    rw [this, show sb + OFF_S0_STK + 8 * 34 = sb + OFF_S0_STK + 8 * (32 + 2) by omega, hsave 2 (by decide)]; rfl
  · rw [hrf .x20, hr6 .x20 (by decide), hr5 .x20 (by decide), hr4 .x20 (by decide), hx20]
    have : ∀ a, rdW e2 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm2, hm1]
    rw [this, show sb + OFF_S0_STK + 8 * 35 = sb + OFF_S0_STK + 8 * (32 + 3) by omega, hsave 3 (by decide)]; rfl
  · rw [hrf .x21, hr6 .x21 (by decide), hr5 .x21 (by decide), hx21]
    have : ∀ a, rdW e3 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
    rw [this, show sb + OFF_S0_STK + 8 * 36 = sb + OFF_S0_STK + 8 * (32 + 4) by omega, hsave 4 (by decide)]; rfl
  · rw [hrf .x22, hr6 .x22 (by decide), hx22]
    have : ∀ a, rdW e4 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
    rw [this, show sb + OFF_S0_STK + 8 * 37 = sb + OFF_S0_STK + 8 * (32 + 5) by omega, hsave 5 (by decide)]; rfl
  · exact (hrf .x23).trans ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans ((hr3 .x23 (by decide)).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans (hcs_oth .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
  · exact (hrf .x24).trans ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans ((hr3 .x24 (by decide)).trans ((hr2 .x24 (by decide)).trans ((hr1 .x24 (by decide)).trans (hcs_oth .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
  · exact (hrf .x25).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25 (by decide)).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans (hcs_oth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
  · exact (hrf .x26).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans (hcs_oth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
  · exact (hrf .x27).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans (hcs_oth .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))

/-- Helper: `EnumMemOk` for primal block `[a, a+q)` using `OFF_MU`, `OFF_D`, `OFF_BESTX`, `OFF_ENUM`. -/
private theorem primal_enumMemOk {regions : MemoryRegions} {image : Image} {sb a q : Nat}
    (mem : Step0Mem regions image sb) (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (haq65 : a + q ≤ 65) :
    EnumMemOk regions image (sb + OFF_MU) (sb + OFF_D) a q (sb + OFF_BESTX) (sb + OFF_ENUM) := by
  have hsb := mem.hsb_lt
  refine ⟨hq1, hq28, haq65,
    fun i hi j hj => by
      have h := (mem.muTri_ok (i := a + i) (j := a + j) (by omega) (by omega)).toRead
      simpa only [muTriAddr, enumMuAddr] using h,
    fun j hj => by
      have h := (mem.dEntry_ok (j := a + j) (by omega)).toRead
      simpa only [dEntryAddr, enumDAddr] using h,
    mem.sub_bufOk (by unfold OFF_BESTX; omega) (by unfold OFF_BESTX REGION_AB_BYTES; omega),
    mem.sub_bufOk (by unfold OFF_ENUM; omega) (by unfold OFF_ENUM REGION_AB_BYTES; omega),
    by right; unfold OFF_BESTX OFF_ENUM; omega,
    fun i hi j hj => by
      right; unfold enumMuAddr OFF_MU OFF_ENUM
      have : (a + i) * (a + i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega,
    fun i hi j hj => by
      right; unfold enumMuAddr OFF_MU OFF_BESTX
      have : (a + i) * (a + i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega,
    fun j hj => by right; unfold enumDAddr OFF_D OFF_ENUM; omega,
    fun j hj => by right; unfold enumDAddr OFF_D OFF_BESTX; omega⟩

/-- Helper: `EnumMemOk` for dual block `[0, q)` in `OFF_DUAL` using `OFF_BESTX`, `OFF_ENUM`. -/
private theorem dual_enumMemOk {regions : MemoryRegions} {image : Image} {sb q : Nat}
    (mem : Step0Mem regions image sb) (hq1 : 1 ≤ q) (hq28 : q ≤ 28) :
    EnumMemOk regions image (sb + OFF_DUAL) (sb + OFF_DUAL + 0x6000) 0 q (sb + OFF_BESTX) (sb + OFF_ENUM) := by
  have hsb := mem.hsb_lt
  have hdual : BufOk regions image (sb + OFF_DUAL) 16384 true :=
    mem.sub_bufOk (by unfold OFF_DUAL; omega) (by unfold OFF_DUAL REGION_AB_BYTES; omega)
  refine ⟨hq1, hq28, by omega,
    fun i hi j hj => by
      have htri : i * (i - 1) / 2 + j < 378 := by
        have : i * (i - 1) ≤ 27 * 26 := Nat.mul_le_mul (by omega) (by omega); omega
      have h := hdual.toRead.sub (off := 7 * (i * (i - 1) / 2 + j)) (n := 7) (by omega)
      simpa only [enumMuAddr, Nat.zero_add, show 8 * (7 * (i * (i - 1) / 2 + j)) = 56 * (i * (i - 1) / 2 + j) by omega] using h,
    fun j hj => by
      have h := hdual.toRead.sub (off := 3072 + 14 * j) (n := 14) (by omega)
      simpa only [enumDAddr, Nat.zero_add, show sb + OFF_DUAL + 8 * (3072 + 14 * j) = sb + OFF_DUAL + 0x6000 + 112 * j by omega] using h,
    mem.sub_bufOk (by unfold OFF_BESTX; omega) (by unfold OFF_BESTX REGION_AB_BYTES; omega),
    mem.sub_bufOk (by unfold OFF_ENUM; omega) (by unfold OFF_ENUM REGION_AB_BYTES; omega),
    by right; unfold OFF_BESTX OFF_ENUM; omega,
    fun i hi j hj => by left; unfold enumMuAddr OFF_ENUM OFF_DUAL; omega,
    fun i hi j hj => by
      right; unfold enumMuAddr OFF_DUAL OFF_BESTX; rw [Nat.zero_add]
      have : i * (i - 1) ≤ 27 * 26 := Nat.mul_le_mul (by omega) (by omega); omega,
    fun j hj => by left; unfold enumDAddr OFF_ENUM OFF_DUAL; omega,
    fun j hj => by right; unfold enumDAddr OFF_DUAL OFF_BESTX; omega⟩

/-- **Verified Specification of `fpPrimalSvpRawCode` (`41` instrs):** -/
theorem fpPrimalSvpRaw_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a q Bu Phi0 ret : Nat} {S : S8SubBases}
    {Bmat : Nat → Nat → Int} {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat} {s0 : State}
    (hslice : SliceAt image myBase (fpPrimalSvpRawCode myBase S))
    (hS : S.SlicesOk image) (hmy : myBase + 41 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (harith : FPEnumArithOk MU D a q aBound)
    (hBu : 2 ^ Bu < 2 ^ 62) (hPhi_fit : (Phi0 : Int) < 2 ^ 255)
    (hxb : ∀ x : Nat → Int, (∃ t < q, x t ≠ 0) → fpRho 384 MU D a q x ≤ D a →
      (∀ t < q, (x t).natAbs < 2 ^ Bu) ∧ primalPhi k a q x Bmat ≤ Phi0)
    (hrmax : ∀ t < q, rowMax k Bmat (a + t) ≤ Phi0)
    (hD_mem : ∀ j < q, getS s0 (dEntryAddr sb (a + j)) 14 = D (a + j))
    (hMU_mem : ∀ i < q, ∀ j < i, getS s0 (muTriAddr sb (a + i) (a + j)) 7 = MU (a + i) (a + j))
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bEntryAddr sb k row c) 4 = Bmat row c)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q) :
    ∃ (sf : State) (bestX : Nat → Int) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions image s0 sf (cyEnBlock aBound q + cyEuclidPrimal k q Bu + 50)
        (cyEnBlock aBound q + cyEuclidPrimal k q Bu + 50) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SvpRawMod sb k a q) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∃ t < q, bestX t ≠ 0) ∧
      fpRho 384 MU D a q bestX ≤ D a ∧
      (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → fpRho 384 MU D a q bestX ≤ fpRho 384 MU D a q y) ∧
      SameRowBlock a q (toFinRow k Bmat) (toFinRow k B') ∧
      SameRowLat (toFinRow k Bmat) (toFinRow k B') ∧
      |(Matrix.of (toFinRow k B')).det| = |(Matrix.of (toFinRow k Bmat)).det| ∧
      1 ≤ g ∧ (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, bestX t * Bmat (a + t) c) ∧
      (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
      (∀ row < k, ∀ c < k, getS sf (bEntryAddr sb k row c) 4 = B' row c) := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 41, t < (fpPrimalSvpRawCode myBase S).length := fun t ht => by rw [fpPrimalSvpRawCode_length]; exact ht
  have hsl_pro : SliceAt image myBase svpRawPrologue :=
    hslice.of_subslice_eq (off := 0) (by rw [fpPrimalSvpRawCode_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 34) svpRawEpilogue :=
    hslice.of_subslice_eq (off := 34) (by rw [fpPrimalSvpRawCode_length]; decide) rfl
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    svpRawPrologue_spec hsl_pro mem hpc hra hx10 hx11 hx12 hx13
  -- Setup & call fpEnum [13..23]
  obtain ⟨e1, re1, hpe1, hme1, hx10_e1, hre1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hp1) hp1 (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx10_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpe1) hpe1 (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx11_e3, hre3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpe2) hpe2 (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx11_e4, hre4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpe3) hpe3 (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx12_e5, hre5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpe4) hpe4 (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx13_e6, hre6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpe5) hpe5 (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx14_e7, hre7⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpe6) hpe6 (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx14_e8, hre8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpe7) hpe7 (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx15_e9, hre9⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpe8) hpe8 (by decide)
  obtain ⟨e10, re10, hpe10, hme10, hx15_e10, hre10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpe9) hpe9 (by decide)
  obtain ⟨e11, re11, hpe11, hme11, hx1_e11, hre11⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpe10) hpe10
    (pcAt_jl_small (by omega) (by have := hS.hbEnum; omega)) (by decide)
  have hme11_1 : e11.mem = s1.mem := hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))
  have hcs_e11 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e11.getReg r = s1.getReg r := fun r hr h1 =>
    (hre11 r h1).trans ((hre10 r (s8s_cs_ne hr).2.2.2.2.2.2).trans ((hre9 r (s8s_cs_ne hr).2.2.2.2.2.2).trans
      ((hre8 r (s8s_cs_ne hr).2.2.2.2.2.1).trans ((hre7 r (s8s_cs_ne hr).2.2.2.2.2.1).trans
        ((hre6 r (s8s_cs_ne hr).2.2.2.2.1).trans ((hre5 r (s8s_cs_ne hr).2.2.2.1).trans
          ((hre4 r (s8s_cs_ne hr).2.2.1).trans ((hre3 r (s8s_cs_ne hr).2.2.1).trans
            ((hre2 r (s8s_cs_ne hr).2.1).trans (hre1 r (s8s_cs_ne hr).2.1))))))))))
  obtain ⟨sE, bestX, rE, hpE, hmE, hcsE, hbxE, hnzE, hrhoE, hminE⟩ := fpEnum_spec (ret := myBase + 24)
    hS.hEnum hS.hB hS.hbEnum (primal_enumMemOk mem (by omega) hq28 (by omega)) (ret_lt_pow64_of_small (by omega))
    harith hpe11 hx1_e11
    (by rw [hre11 .x10 (by decide), hre10 .x10 (by decide), hre9 .x10 (by decide), hre8 .x10 (by decide), hre7 .x10 (by decide), hre6 .x10 (by decide), hre5 .x10 (by decide), hre4 .x10 (by decide), hre3 .x10 (by decide), hx10_e2, hre1 .x19 (by decide), h19_1, hx10_e1, s8s_lui_059, bv64_add])
    (by rw [hre11 .x11 (by decide), hre10 .x11 (by decide), hre9 .x11 (by decide), hre8 .x11 (by decide), hre7 .x11 (by decide), hre6 .x11 (by decide), hre5 .x11 (by decide), hx11_e4, hre3 .x19 (by decide), hre2 .x19 (by decide), hre1 .x19 (by decide), h19_1, hx11_e3, s8s_lui_053, bv64_add])
    (by rw [hre11 .x12 (by decide), hre10 .x12 (by decide), hre9 .x12 (by decide), hre8 .x12 (by decide), hre7 .x12 (by decide), hre6 .x12 (by decide), hx12_e5, hre4 .x21 (by decide), hre3 .x21 (by decide), hre2 .x21 (by decide), hre1 .x21 (by decide), h21_1])
    (by rw [hre11 .x13 (by decide), hre10 .x13 (by decide), hre9 .x13 (by decide), hre8 .x13 (by decide), hre7 .x13 (by decide), hx13_e6, hre5 .x22 (by decide), hre4 .x22 (by decide), hre3 .x22 (by decide), hre2 .x22 (by decide), hre1 .x22 (by decide), h22_1])
    (by rw [hre11 .x14 (by decide), hre10 .x14 (by decide), hre9 .x14 (by decide), hx14_e8, hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hre4 .x19 (by decide), hre3 .x19 (by decide), hre2 .x19 (by decide), hre1 .x19 (by decide), h19_1, hx14_e7, s8s_lui_0C1, bv64_add])
    (by rw [hre11 .x15 (by decide), hx15_e10, hre9 .x19 (by decide), hre8 .x19 (by decide), hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hre4 .x19 (by decide), hre3 .x19 (by decide), hre2 .x19 (by decide), hre1 .x19 (by decide), h19_1, hx15_e9, s8s_lui_080, bv64_add])
    (fun j hj => (getS_congr fun w hw => by
      have : rdW e11 (enumDAddr (sb + OFF_D) (a + j) + 8 * w) = rdW s1 (enumDAddr (sb + OFF_D) (a + j) + 8 * w) := by unfold rdW MachineState.getMem; rw [hme11_1]
      rw [this]; exact hm1.rdW_eq (by unfold enumDAddr OFF_D; omega) (by unfold InRange enumDAddr OFF_D OFF_S0_STK; omega)).trans (hD_mem j hj))
    (fun i hi j hj => (getS_congr fun w hw => by
      have htri : (a + i) * (a + i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
      have : rdW e11 (enumMuAddr (sb + OFF_MU) (a + i) (a + j) + 8 * w) = rdW s1 (enumMuAddr (sb + OFF_MU) (a + i) (a + j) + 8 * w) := by unfold rdW MachineState.getMem; rw [hme11_1]
      rw [this]; exact hm1.rdW_eq (by unfold enumMuAddr OFF_MU; omega) (by unfold InRange enumMuAddr OFF_MU OFF_S0_STK; omega)).trans (hMU_mem i hi j hj))
  -- Setup & call fpEuclidPrimal [24..33]
  have hcs_sE : ∀ r, IsCalleeSaved r → r ≠ .x1 → sE.getReg r = s1.getReg r := fun r hr h1 => (hcsE r hr).trans (hcs_e11 r hr h1)
  obtain ⟨u1, ru1, hpu1, hmu1, hx10_u1, hru1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpE) hpE (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, hx10_u2, hru2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpu1) hpu1 (by decide)
  obtain ⟨u3, ru3, hpu3, hmu3, hx11_u3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpu2) hpu2 (by decide)
  obtain ⟨u4, ru4, hpu4, hmu4, hx12_u4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpu3) hpu3 (by decide)
  obtain ⟨u5, ru5, hpu5, hmu5, hx13_u5, hru5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpu4) hpu4 (by decide)
  obtain ⟨u6, ru6, hpu6, hmu6, hx14_u6, hru6⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpu5) hpu5 (by decide)
  obtain ⟨u7, ru7, hpu7, hmu7, hx14_u7, hru7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpu6) hpu6 (by decide)
  obtain ⟨u8, ru8, hpu8, hmu8, hx15_u8, hru8⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpu7) hpu7 (by decide)
  obtain ⟨u9, ru9, hpu9, hmu9, hx15_u9, hru9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpu8) hpu8 (by decide)
  obtain ⟨u10, ru10, hpu10, hmu10, hx1_u10, hru10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpu9) hpu9
    (pcAt_jl_small (by omega) (by have := hS.hbEuclidPrim; omega)) (by decide)
  have hmu10_E : u10.mem = sE.mem := hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))
  have hcs_u10 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u10.getReg r = s1.getReg r := fun r hr h1 =>
    (hru10 r h1).trans ((hru9 r (s8s_cs_ne hr).2.2.2.2.2.2).trans ((hru8 r (s8s_cs_ne hr).2.2.2.2.2.2).trans
      ((hru7 r (s8s_cs_ne hr).2.2.2.2.2.1).trans ((hru6 r (s8s_cs_ne hr).2.2.2.2.2.1).trans
        ((hru5 r (s8s_cs_ne hr).2.2.2.2.1).trans ((hru4 r (s8s_cs_ne hr).2.2.2.1).trans
          ((hru3 r (s8s_cs_ne hr).2.2.1).trans ((hru2 r (s8s_cs_ne hr).2.1).trans ((hru1 r (s8s_cs_ne hr).2.1).trans (hcs_sE r hr h1))))))))))
  have hmat_buf : BufOk regions image (sb + OFF_PB0) (4 * k * k) true := by
    have hkk : 4 * k * k ≤ 4 * 65 * 65 := by
      calc 4 * k * k = 4 * (k * k) := Nat.mul_assoc 4 k k
        _ ≤ 4 * (65 * 65) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hk65 hk65)
    exact mem.sub_bufOk (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
  have hx_buf : BufOk regions image (sb + OFF_BESTX) q false :=
    (mem.sub_bufOk (by unfold OFF_BESTX; omega) (by unfold OFF_BESTX REGION_AB_BYTES; omega)).toRead
  have hw_buf : BufOk regions image (sb + OFF_ENUM) 2048 true :=
    mem.sub_bufOk (by unfold OFF_ENUM; omega) (by unfold OFF_ENUM REGION_AB_BYTES; omega)
  obtain ⟨hxb_b, hphi_b⟩ := hxb bestX hnzE hrhoE
  obtain ⟨sU, g, B', rU, hpU, hcsU, hmU, hblkU, hlatU, hdetU, hg1, _, hcombU, _, hrmU, hBU⟩ :=
    fpEuclidPrimal_spec (ret := myBase + 34) hS.hEuclidPrim hS.hB hS.hbEuclidPrim hmat_buf hx_buf hw_buf
      (by left; unfold OFF_PB0 OFF_ENUM; have := Nat.mul_le_mul hk65 hk65; omega)
      (by left; unfold OFF_ENUM OFF_BESTX; omega)
      hk1 hk65 haq hq2 hq28 hBu hPhi_fit hnzE hxb_b hphi_b hrmax (ret_lt_pow64_of_small (by omega)) hpu10
      hx1_u10
      (by rw [hru10 .x10 (by decide), hru9 .x10 (by decide), hru8 .x10 (by decide), hru7 .x10 (by decide), hru6 .x10 (by decide), hru5 .x10 (by decide), hru4 .x10 (by decide), hru3 .x10 (by decide), hx10_u2, hru1 .x19 (by decide), hcs_sE .x19 (by decide) (by decide), h19_1, hx10_u1, s8s_lui_001, bv64_add])
      (by rw [hru10 .x11 (by decide), hru9 .x11 (by decide), hru8 .x11 (by decide), hru7 .x11 (by decide), hru6 .x11 (by decide), hru5 .x11 (by decide), hru4 .x11 (by decide), hx11_u3, hru2 .x20 (by decide), hru1 .x20 (by decide), hcs_sE .x20 (by decide) (by decide), h20_1])
      (by rw [hru10 .x12 (by decide), hru9 .x12 (by decide), hru8 .x12 (by decide), hru7 .x12 (by decide), hru6 .x12 (by decide), hru5 .x12 (by decide), hx12_u4, hru3 .x21 (by decide), hru2 .x21 (by decide), hru1 .x21 (by decide), hcs_sE .x21 (by decide) (by decide), h21_1])
      (by rw [hru10 .x13 (by decide), hru9 .x13 (by decide), hru8 .x13 (by decide), hru7 .x13 (by decide), hru6 .x13 (by decide), hx13_u5, hru4 .x22 (by decide), hru3 .x22 (by decide), hru2 .x22 (by decide), hru1 .x22 (by decide), hcs_sE .x22 (by decide) (by decide), h22_1])
      (by rw [hru10 .x14 (by decide), hru9 .x14 (by decide), hru8 .x14 (by decide), hx14_u7, hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), hru2 .x19 (by decide), hru1 .x19 (by decide), hcs_sE .x19 (by decide) (by decide), h19_1, hx14_u6, s8s_lui_0C1, bv64_add])
      (by rw [hru10 .x15 (by decide), hx15_u9, hru8 .x19 (by decide), hru7 .x19 (by decide), hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), hru2 .x19 (by decide), hru1 .x19 (by decide), hcs_sE .x19 (by decide) (by decide), h19_1, hx15_u8, s8s_lui_080, bv64_add])
      (fun t ht => by unfold rdW MachineState.getMem; rw [hmu10_E]; exact hbxE t ht)
      (fun row hrow c hc => (getS_congr fun w hw => by
        have hmul : row * k + c < 65 * 65 := by have := Nat.mul_le_mul (show row ≤ 64 by omega) hk65; omega
        have h1 : rdW u10 (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) = rdW sE (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmu10_E]
        rw [h1, hmE.rdW_eq (by unfold OFF_PB0; omega) (by unfold EnumAllMod InRange OFF_PB0 OFF_BESTX OFF_ENUM; omega)]
        have h2 : rdW e11 (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) = rdW s1 (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) := by unfold rdW MachineState.getMem; rw [hme11_1]
        rw [h2, hm1.rdW_eq (by unfold OFF_PB0; omega) (by unfold InRange OFF_PB0 OFF_S0_STK; omega)]).trans (hB_mem row hrow c hc))
  -- Epilogue [34..40]
  have hsave_sU : ∀ i < 6, rdW sU (sb + OFF_S0_STK + 8 * (32 + i)) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | _ => s0.getReg .x22 := fun i hi => by
    have haq_k : (a + q) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
    rw [hmU.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold EuclidMod InRange OFF_S0_STK OFF_PB0 OFF_ENUM; omega)]
    have h1 : rdW u10 (sb + OFF_S0_STK + 8 * (32 + i)) = rdW sE (sb + OFF_S0_STK + 8 * (32 + i)) := by unfold rdW MachineState.getMem; rw [hmu10_E]
    rw [h1, hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold EnumAllMod InRange OFF_S0_STK OFF_BESTX OFF_ENUM; omega)]
    have h2 : rdW e11 (sb + OFF_S0_STK + 8 * (32 + i)) = rdW s1 (sb + OFF_S0_STK + 8 * (32 + i)) := by unfold rdW MachineState.getMem; rw [hme11_1]
    rw [h2]; exact hsave1 i hi
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := svpRawEpilogue_spec hsl_epi mem hret hpU
    ((hcsU .x18 (by decide)).trans ((hcs_u10 .x18 (by decide) (by decide)).trans h18_1)) hsave_sU
    (fun r hr h1 h18 h19 h20 h21 h22 => (hcsU r hr).trans ((hcs_u10 r hr h1).trans (hcs1 r hr h1 h18 h19 h20 h21 h22))) hra
  have rEpre := (((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11
  have rUpre := ((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10
  have rtot := (((((GuardedRunsLe.of_exact (r1.thenDo rEpre)).thenDo rE).thenDo (GuardedRunsLe.of_exact rUpre)).thenDo rU).thenDo (GuardedRunsLe.of_exact repi))
  refine ⟨sf, bestX, g, B', rtot.mono (by omega) (by omega), hpcf,
    fun ad had hn => by
      have h1 : rdW sf ad = rdW sU ad := by unfold rdW MachineState.getMem; rw [hmf]
      have h2 : rdW u10 ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmu10_E]
      have h3 : rdW e11 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hme11_1]
      rw [h1, hmU.rdW_eq had (by unfold SvpRawMod InRange at hn; unfold EuclidMod InRange; omega), h2,
          hmE.rdW_eq had (by unfold SvpRawMod InRange at hn; unfold EnumAllMod InRange; omega), h3,
          hm1.rdW_eq had (by unfold SvpRawMod InRange at hn; unfold InRange; omega)],
    hcsf, hnzE, hrhoE, hminE, hblkU, hlatU, hdetU, hg1, hcombU, hrmU,
    fun row hrow c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).trans (hBU row hrow c hc)⟩

/-- **Verified Specification of `fpDualSvpRawCode` (`50` instrs):** -/
theorem fpDualSvpRaw_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a q Uinit Minit Bu ret : Nat} {S : S8SubBases}
    {Bmat : Nat → Nat → Int} {MU : Nat → Nat → Int} {D : Nat → Int} {aBound : Nat → Nat}
    {yOf : (Nat → Int) → Fin k → ℝ} {s0 : State}
    (hslice : SliceAt image myBase (fpDualSvpRawCode myBase S))
    (hS : S.SlicesOk image) (hmy : myBase + 50 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (hdual_arith : DualSetupArithOk q a MU D)
    (henum_arith : FPEnumArithOk (HermiteSVP.Gen.fpDualMU 384 q MU a) (HermiteSVP.Gen.fpDualD 384 q D a) 0 q aBound)
    (hU_lt : Uinit < 2 ^ 61) (hU_Bu : Uinit < 2 ^ Bu)
    (hfit : ((3 ^ Bu * Uinit * Minit : Nat) : Int) < 2 ^ 255)
    (hM_le : blockMax k a q Bmat ≤ Minit)
    (hbx_le : ∀ x : Nat → Int, (∃ t < q, x t ≠ 0) →
      fpRho 384 (HermiteSVP.Gen.fpDualMU 384 q MU a) (HermiteSVP.Gen.fpDualD 384 q D a) 0 q x ≤
        HermiteSVP.Gen.fpDualD 384 q D a 0 →
      (∀ t < q, (x t).natAbs ≤ Uinit) ∧ (∀ r < q, dualDot (yOf x) Bmat (a + r) = (x (q - 1 - r) : ℝ)))
    (hD_mem : ∀ j < q, getS s0 (dEntryAddr sb (a + j)) 14 = D (a + j))
    (hMU_mem : ∀ i < q, ∀ j < i, getS s0 (muTriAddr sb (a + i) (a + j)) 7 = MU (a + i) (a + j))
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bEntryAddr sb k row c) 4 = Bmat row c)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q) :
    ∃ (sf : State) (bestX : Nat → Int) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions image s0 sf (cyDualSetup q + cyEnBlock aBound q + cyEuclidDual k q Bu + 60)
        (cyDualSetup q + cyEnBlock aBound q + cyEuclidDual k q Bu + 60) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SvpRawMod sb k a q) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∃ t < q, bestX t ≠ 0) ∧
      fpRho 384 (HermiteSVP.Gen.fpDualMU 384 q MU a) (HermiteSVP.Gen.fpDualD 384 q D a) 0 q bestX ≤
        HermiteSVP.Gen.fpDualD 384 q D a 0 ∧
      (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
        fpRho 384 (HermiteSVP.Gen.fpDualMU 384 q MU a) (HermiteSVP.Gen.fpDualD 384 q D a) 0 q bestX ≤
          fpRho 384 (HermiteSVP.Gen.fpDualMU 384 q MU a) (HermiteSVP.Gen.fpDualD 384 q D a) 0 q z) ∧
      SameRowBlock a q (toFinRow k Bmat) (toFinRow k B') ∧
      SameRowLat (toFinRow k Bmat) (toFinRow k B') ∧
      |(Matrix.of (toFinRow k B')).det| = |(Matrix.of (toFinRow k Bmat)).det| ∧
      1 ≤ g ∧ (∀ r < q - 1, dualDot (yOf bestX) B' (a + r) = 0) ∧
      dualDot (yOf bestX) B' (a + (q - 1)) = (g : ℝ) ∧
      blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit ∧
      (∀ row < k, ∀ c < k, getS sf (bEntryAddr sb k row c) 4 = B' row c) := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 50, t < (fpDualSvpRawCode myBase S).length := fun t ht => by rw [fpDualSvpRawCode_length]; exact ht
  have hsl_pro : SliceAt image myBase svpRawPrologue :=
    hslice.of_subslice_eq (off := 0) (by rw [fpDualSvpRawCode_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 43) svpRawEpilogue :=
    hslice.of_subslice_eq (off := 43) (by rw [fpDualSvpRawCode_length]; decide) rfl
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    svpRawPrologue_spec hsl_pro mem hpc hra hx10 hx11 hx12 hx13
  -- 1. fpDualSetup [13..21]
  obtain ⟨d1, rd1, hpd1, hmd1, hx10_d1, hrd1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hp1) hp1 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx10_d2, hrd2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx11_d3, hrd3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx11_d4, hrd4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpd3) hpd3 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hx12_d5, hrd5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpd4) hpd4 (by decide)
  obtain ⟨d6, rd6, hpd6, hmd6, hx13_d6, hrd6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpd5) hpd5 (by decide)
  obtain ⟨d7, rd7, hpd7, hmd7, hx14_d7, hrd7⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpd6) hpd6 (by decide)
  obtain ⟨d8, rd8, hpd8, hmd8, hx14_d8, hrd8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpd7) hpd7 (by decide)
  obtain ⟨d9, rd9, hpd9, hmd9, hx1_d9, hrd9⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpd8) hpd8
    (pcAt_jl_small (by omega) (by have := hS.hbDualSetup; omega)) (by decide)
  have hmd9_1 : d9.mem = s1.mem := hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))))
  have hcs_d9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d9.getReg r = s1.getReg r := fun r hr h1 =>
    (hrd9 r h1).trans ((hrd8 r (s8s_cs_ne hr).2.2.2.2.2.1).trans ((hrd7 r (s8s_cs_ne hr).2.2.2.2.2.1).trans
      ((hrd6 r (s8s_cs_ne hr).2.2.2.2.1).trans ((hrd5 r (s8s_cs_ne hr).2.2.2.1).trans
        ((hrd4 r (s8s_cs_ne hr).2.2.1).trans ((hrd3 r (s8s_cs_ne hr).2.2.1).trans ((hrd2 r (s8s_cs_ne hr).2.1).trans (hrd1 r (s8s_cs_ne hr).2.1))))))))
  have hmu_buf : BufOk regions image (sb + OFF_MU) (7 * (k * (k - 1) / 2)) false := by
    have : k * (k - 1) ≤ 65 * 64 := Nat.mul_le_mul hk65 (by omega)
    exact (mem.sub_bufOk (by unfold OFF_MU; omega) (by unfold OFF_MU REGION_AB_BYTES; omega)).toRead
  have hd_buf : BufOk regions image (sb + OFF_D) (14 * k) false :=
    (mem.sub_bufOk (by unfold OFF_D; omega) (by unfold OFF_D REGION_AB_BYTES; omega)).toRead
  have hdual_buf : BufOk regions image (sb + OFF_DUAL) 16384 true :=
    mem.sub_bufOk (by unfold OFF_DUAL; omega) (by unfold OFF_DUAL REGION_AB_BYTES; omega)
  obtain ⟨sD, rD, hpD, hmD, hcsD, hdmuD, hddD⟩ := fpDualSetup_spec (ret := myBase + 22) (k := k)
    hS.hDualSetup hS.hB hS.hbDualSetup hmu_buf hd_buf hdual_buf
    (by right; unfold OFF_MU OFF_DUAL; have : k * (k - 1) ≤ 65 * 64 := Nat.mul_le_mul hk65 (by omega); omega)
    (by right; unfold OFF_D OFF_DUAL; omega) haq (by omega) hq2 hq28 hdual_arith
    (fun i hi j hj => (getS_congr fun w hw => by
      have htri : (a + i) * (a + i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
      have : rdW d9 (sb + OFF_MU + 56 * ((a + i) * (a + i - 1) / 2 + (a + j)) + 8 * w) =
          rdW s1 (sb + OFF_MU + 56 * ((a + i) * (a + i - 1) / 2 + (a + j)) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmd9_1]
      rw [this]; exact hm1.rdW_eq (by unfold OFF_MU; omega) (by unfold InRange OFF_MU OFF_S0_STK; omega)).trans (hMU_mem i hi j hj))
    (fun r hr => (getS_congr fun w hw => by
      have : rdW d9 (sb + OFF_D + 112 * (a + r) + 8 * w) = rdW s1 (sb + OFF_D + 112 * (a + r) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmd9_1]
      rw [this]; exact hm1.rdW_eq (by unfold OFF_D; omega) (by unfold InRange OFF_D OFF_S0_STK; omega)).trans (hD_mem r hr))
    (ret_lt_pow64_of_small (by omega)) hpd9 hx1_d9
    (by rw [hrd9 .x10 (by decide), hrd8 .x10 (by decide), hrd7 .x10 (by decide), hrd6 .x10 (by decide), hrd5 .x10 (by decide), hrd4 .x10 (by decide), hrd3 .x10 (by decide), hx10_d2, hrd1 .x19 (by decide), h19_1, hx10_d1, s8s_lui_059, bv64_add])
    (by rw [hrd9 .x11 (by decide), hrd8 .x11 (by decide), hrd7 .x11 (by decide), hrd6 .x11 (by decide), hrd5 .x11 (by decide), hx11_d4, hrd3 .x19 (by decide), hrd2 .x19 (by decide), hrd1 .x19 (by decide), h19_1, hx11_d3, s8s_lui_053, bv64_add])
    (by rw [hrd9 .x12 (by decide), hrd8 .x12 (by decide), hrd7 .x12 (by decide), hrd6 .x12 (by decide), hx12_d5, hrd4 .x21 (by decide), hrd3 .x21 (by decide), hrd2 .x21 (by decide), hrd1 .x21 (by decide), h21_1])
    (by rw [hrd9 .x13 (by decide), hrd8 .x13 (by decide), hrd7 .x13 (by decide), hx13_d6, hrd5 .x22 (by decide), hrd4 .x22 (by decide), hrd3 .x22 (by decide), hrd2 .x22 (by decide), hrd1 .x22 (by decide), h22_1])
    (by rw [hrd9 .x14 (by decide), hx14_d8, hrd7 .x19 (by decide), hrd6 .x19 (by decide), hrd5 .x19 (by decide), hrd4 .x19 (by decide), hrd3 .x19 (by decide), hrd2 .x19 (by decide), hrd1 .x19 (by decide), h19_1, hx14_d7, s8s_lui_090, bv64_add])
  -- 2. fpEnum on dual buffer [22..32]
  have hcs_sD : ∀ r, IsCalleeSaved r → r ≠ .x1 → sD.getReg r = s1.getReg r := fun r hr h1 => (hcsD r hr).trans (hcs_d9 r hr h1)
  obtain ⟨e1, re1, hpe1, hme1, hx10_e1, hre1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpD) hpD (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx10_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpe1) hpe1 (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx11_e3, hre3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpe2) hpe2 (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx11_e4, hre4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpe3) hpe3 (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx12_e5, hre5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpe4) hpe4 (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx13_e6, hre6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpe5) hpe5 (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx14_e7, hre7⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpe6) hpe6 (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx14_e8, hre8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpe7) hpe7 (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx15_e9, hre9⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpe8) hpe8 (by decide)
  obtain ⟨e10, re10, hpe10, hme10, hx15_e10, hre10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpe9) hpe9 (by decide)
  obtain ⟨e11, re11, hpe11, hme11, hx1_e11, hre11⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpe10) hpe10
    (pcAt_jl_small (by omega) (by have := hS.hbEnum; omega)) (by decide)
  have hme11_D : e11.mem = sD.mem := hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))
  have hcs_e11 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e11.getReg r = s1.getReg r := fun r hr h1 =>
    (hre11 r h1).trans ((hre10 r (s8s_cs_ne hr).2.2.2.2.2.2).trans ((hre9 r (s8s_cs_ne hr).2.2.2.2.2.2).trans
      ((hre8 r (s8s_cs_ne hr).2.2.2.2.2.1).trans ((hre7 r (s8s_cs_ne hr).2.2.2.2.2.1).trans
        ((hre6 r (s8s_cs_ne hr).2.2.2.2.1).trans ((hre5 r (s8s_cs_ne hr).2.2.2.1).trans
          ((hre4 r (s8s_cs_ne hr).2.2.1).trans ((hre3 r (s8s_cs_ne hr).2.2.1).trans
            ((hre2 r (s8s_cs_ne hr).2.1).trans ((hre1 r (s8s_cs_ne hr).2.1).trans (hcs_sD r hr h1)))))))))))
  obtain ⟨sE, bestX, rE, hpE, hmE, hcsE, hbxE, hnzE, hrhoE, hminE⟩ := fpEnum_spec (ret := myBase + 33)
    hS.hEnum hS.hB hS.hbEnum (dual_enumMemOk mem (by omega) hq28) (ret_lt_pow64_of_small (by omega))
    henum_arith hpe11 hx1_e11
    (by rw [hre11 .x10 (by decide), hre10 .x10 (by decide), hre9 .x10 (by decide), hre8 .x10 (by decide), hre7 .x10 (by decide), hre6 .x10 (by decide), hre5 .x10 (by decide), hre4 .x10 (by decide), hre3 .x10 (by decide), hx10_e2, hre1 .x19 (by decide), hcs_sD .x19 (by decide) (by decide), h19_1, hx10_e1, s8s_lui_090, bv64_add])
    (by rw [hre11 .x11 (by decide), hre10 .x11 (by decide), hre9 .x11 (by decide), hre8 .x11 (by decide), hre7 .x11 (by decide), hre6 .x11 (by decide), hre5 .x11 (by decide), hx11_e4, hre3 .x19 (by decide), hre2 .x19 (by decide), hre1 .x19 (by decide), hcs_sD .x19 (by decide) (by decide), h19_1, hx11_e3, s8s_lui_096, bv64_add, Nat.add_assoc])
    (by rw [hre11 .x12 (by decide), hre10 .x12 (by decide), hre9 .x12 (by decide), hre8 .x12 (by decide), hre7 .x12 (by decide), hre6 .x12 (by decide), hx12_e5]; decide)
    (by rw [hre11 .x13 (by decide), hre10 .x13 (by decide), hre9 .x13 (by decide), hre8 .x13 (by decide), hre7 .x13 (by decide), hx13_e6, hre5 .x22 (by decide), hre4 .x22 (by decide), hre3 .x22 (by decide), hre2 .x22 (by decide), hre1 .x22 (by decide), hcs_sD .x22 (by decide) (by decide), h22_1])
    (by rw [hre11 .x14 (by decide), hre10 .x14 (by decide), hre9 .x14 (by decide), hx14_e8, hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hre4 .x19 (by decide), hre3 .x19 (by decide), hre2 .x19 (by decide), hre1 .x19 (by decide), hcs_sD .x19 (by decide) (by decide), h19_1, hx14_e7, s8s_lui_0C1, bv64_add])
    (by rw [hre11 .x15 (by decide), hx15_e10, hre9 .x19 (by decide), hre8 .x19 (by decide), hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hre4 .x19 (by decide), hre3 .x19 (by decide), hre2 .x19 (by decide), hre1 .x19 (by decide), hcs_sD .x19 (by decide) (by decide), h19_1, hx15_e9, s8s_lui_080, bv64_add])
    (fun j hj => by
      have h1 : getS e11 (enumDAddr (sb + OFF_DUAL + 0x6000) (0 + j)) 14 = getS sD (enumDAddr (sb + OFF_DUAL + 0x6000) (0 + j)) 14 :=
        getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme11_D]
      rw [h1]; simpa only [enumDAddr, Nat.zero_add] using hddD j hj)
    (fun i hi j hj => by
      have h1 : getS e11 (enumMuAddr (sb + OFF_DUAL) (0 + i) (0 + j)) 7 = getS sD (enumMuAddr (sb + OFF_DUAL) (0 + i) (0 + j)) 7 :=
        getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme11_D]
      rw [h1]; simpa only [enumMuAddr, Nat.zero_add] using hdmuD i j hi hj)
  -- 3. fpEuclidDual [33..42]
  have hcs_sE : ∀ r, IsCalleeSaved r → r ≠ .x1 → sE.getReg r = s1.getReg r := fun r hr h1 => (hcsE r hr).trans (hcs_e11 r hr h1)
  obtain ⟨u1, ru1, hpu1, hmu1, hx10_u1, hru1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpE) hpE (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, hx10_u2, hru2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpu1) hpu1 (by decide)
  obtain ⟨u3, ru3, hpu3, hmu3, hx11_u3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpu2) hpu2 (by decide)
  obtain ⟨u4, ru4, hpu4, hmu4, hx12_u4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpu3) hpu3 (by decide)
  obtain ⟨u5, ru5, hpu5, hmu5, hx13_u5, hru5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpu4) hpu4 (by decide)
  obtain ⟨u6, ru6, hpu6, hmu6, hx14_u6, hru6⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpu5) hpu5 (by decide)
  obtain ⟨u7, ru7, hpu7, hmu7, hx14_u7, hru7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpu6) hpu6 (by decide)
  obtain ⟨u8, ru8, hpu8, hmu8, hx15_u8, hru8⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpu7) hpu7 (by decide)
  obtain ⟨u9, ru9, hpu9, hmu9, hx15_u9, hru9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpu8) hpu8 (by decide)
  obtain ⟨u10, ru10, hpu10, hmu10, hx1_u10, hru10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpu9) hpu9
    (pcAt_jl_small (by omega) (by have := hS.hbEuclidDual; omega)) (by decide)
  have hmu10_E : u10.mem = sE.mem := hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))
  have hcs_u10 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u10.getReg r = s1.getReg r := fun r hr h1 =>
    (hru10 r h1).trans ((hru9 r (s8s_cs_ne hr).2.2.2.2.2.2).trans ((hru8 r (s8s_cs_ne hr).2.2.2.2.2.2).trans
      ((hru7 r (s8s_cs_ne hr).2.2.2.2.2.1).trans ((hru6 r (s8s_cs_ne hr).2.2.2.2.2.1).trans
        ((hru5 r (s8s_cs_ne hr).2.2.2.2.1).trans ((hru4 r (s8s_cs_ne hr).2.2.2.1).trans
          ((hru3 r (s8s_cs_ne hr).2.2.1).trans ((hru2 r (s8s_cs_ne hr).2.1).trans ((hru1 r (s8s_cs_ne hr).2.1).trans (hcs_sE r hr h1))))))))))
  have hmat_buf : BufOk regions image (sb + OFF_PB0) (4 * k * k) true := by
    have hkk : 4 * k * k ≤ 4 * 65 * 65 := by
      calc 4 * k * k = 4 * (k * k) := Nat.mul_assoc 4 k k
        _ ≤ 4 * (65 * 65) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hk65 hk65)
    exact mem.sub_bufOk (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
  have hx_buf : BufOk regions image (sb + OFF_BESTX) q false :=
    (mem.sub_bufOk (by unfold OFF_BESTX; omega) (by unfold OFF_BESTX REGION_AB_BYTES; omega)).toRead
  have hw_buf : BufOk regions image (sb + OFF_ENUM) 2048 true :=
    mem.sub_bufOk (by unfold OFF_ENUM; omega) (by unfold OFF_ENUM REGION_AB_BYTES; omega)
  obtain ⟨hbx_u, hdot_u⟩ := hbx_le bestX hnzE hrhoE
  obtain ⟨sU, g, B', rU, hpU, hcsU, hmU, hblkU, hlatU, hdetU, hg1, hdot0U, hdotLU, hbmU, hBU⟩ :=
    fpEuclidDual_spec (ret := myBase + 43) (y := yOf bestX) hS.hEuclidDual hS.hB hS.hbEuclidDual
      hmat_buf hx_buf hw_buf
      (by left; unfold OFF_PB0 OFF_ENUM; have := Nat.mul_le_mul hk65 hk65; omega)
      (by left; unfold OFF_ENUM OFF_BESTX; omega)
      hk1 hk65 haq hq2 hq28 hU_lt hU_Bu hfit hnzE hbx_u hM_le hdot_u (ret_lt_pow64_of_small (by omega)) hpu10
      hx1_u10
      (by rw [hru10 .x10 (by decide), hru9 .x10 (by decide), hru8 .x10 (by decide), hru7 .x10 (by decide), hru6 .x10 (by decide), hru5 .x10 (by decide), hru4 .x10 (by decide), hru3 .x10 (by decide), hx10_u2, hru1 .x19 (by decide), hcs_sE .x19 (by decide) (by decide), h19_1, hx10_u1, s8s_lui_001, bv64_add])
      (by rw [hru10 .x11 (by decide), hru9 .x11 (by decide), hru8 .x11 (by decide), hru7 .x11 (by decide), hru6 .x11 (by decide), hru5 .x11 (by decide), hru4 .x11 (by decide), hx11_u3, hru2 .x20 (by decide), hru1 .x20 (by decide), hcs_sE .x20 (by decide) (by decide), h20_1])
      (by rw [hru10 .x12 (by decide), hru9 .x12 (by decide), hru8 .x12 (by decide), hru7 .x12 (by decide), hru6 .x12 (by decide), hru5 .x12 (by decide), hx12_u4, hru3 .x21 (by decide), hru2 .x21 (by decide), hru1 .x21 (by decide), hcs_sE .x21 (by decide) (by decide), h21_1])
      (by rw [hru10 .x13 (by decide), hru9 .x13 (by decide), hru8 .x13 (by decide), hru7 .x13 (by decide), hru6 .x13 (by decide), hx13_u5, hru4 .x22 (by decide), hru3 .x22 (by decide), hru2 .x22 (by decide), hru1 .x22 (by decide), hcs_sE .x22 (by decide) (by decide), h22_1])
      (by rw [hru10 .x14 (by decide), hru9 .x14 (by decide), hru8 .x14 (by decide), hx14_u7, hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), hru2 .x19 (by decide), hru1 .x19 (by decide), hcs_sE .x19 (by decide) (by decide), h19_1, hx14_u6, s8s_lui_0C1, bv64_add])
      (by rw [hru10 .x15 (by decide), hx15_u9, hru8 .x19 (by decide), hru7 .x19 (by decide), hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), hru2 .x19 (by decide), hru1 .x19 (by decide), hcs_sE .x19 (by decide) (by decide), h19_1, hx15_u8, s8s_lui_080, bv64_add])
      (fun t ht => by unfold rdW MachineState.getMem; rw [hmu10_E]; exact hbxE t ht)
      (fun row hrow c hc => (getS_congr fun w hw => by
        have hmul : row * k + c < 65 * 65 := by have := Nat.mul_le_mul (show row ≤ 64 by omega) hk65; omega
        have h1 : rdW u10 (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) = rdW sE (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmu10_E]
        rw [h1, hmE.rdW_eq (by unfold OFF_PB0; omega) (by unfold EnumAllMod InRange OFF_PB0 OFF_BESTX OFF_ENUM; omega)]
        have h2 : rdW e11 (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) = rdW sD (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) := by unfold rdW MachineState.getMem; rw [hme11_D]
        rw [h2, hmD _ (by unfold OFF_PB0; omega) (by unfold OFF_PB0 OFF_DUAL; omega)]
        have h3 : rdW d9 (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) = rdW s1 (sb + OFF_PB0 + 32 * (row * k + c) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmd9_1]
        rw [h3, hm1.rdW_eq (by unfold OFF_PB0; omega) (by unfold InRange OFF_PB0 OFF_S0_STK; omega)]).trans (hB_mem row hrow c hc))
  -- Epilogue [43..49]
  have hsave_sU : ∀ i < 6, rdW sU (sb + OFF_S0_STK + 8 * (32 + i)) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | _ => s0.getReg .x22 := fun i hi => by
    have haq_k : (a + q) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
    rw [hmU.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold EuclidMod InRange OFF_S0_STK OFF_PB0 OFF_ENUM; omega)]
    have h1 : rdW u10 (sb + OFF_S0_STK + 8 * (32 + i)) = rdW sE (sb + OFF_S0_STK + 8 * (32 + i)) := by unfold rdW MachineState.getMem; rw [hmu10_E]
    rw [h1, hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold EnumAllMod InRange OFF_S0_STK OFF_BESTX OFF_ENUM; omega)]
    have h2 : rdW e11 (sb + OFF_S0_STK + 8 * (32 + i)) = rdW sD (sb + OFF_S0_STK + 8 * (32 + i)) := by unfold rdW MachineState.getMem; rw [hme11_D]
    rw [h2, hmD _ (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK OFF_DUAL; omega)]
    have h3 : rdW d9 (sb + OFF_S0_STK + 8 * (32 + i)) = rdW s1 (sb + OFF_S0_STK + 8 * (32 + i)) := by unfold rdW MachineState.getMem; rw [hmd9_1]
    rw [h3]; exact hsave1 i hi
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := svpRawEpilogue_spec hsl_epi mem hret hpU
    ((hcsU .x18 (by decide)).trans ((hcs_u10 .x18 (by decide) (by decide)).trans h18_1)) hsave_sU
    (fun r hr h1 h18 h19 h20 h21 h22 => (hcsU r hr).trans ((hcs_u10 r hr h1).trans (hcs1 r hr h1 h18 h19 h20 h21 h22))) hra
  have rDpre := (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9
  have rEpre := (((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11
  have rUpre := ((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10
  have rtot := (((((((GuardedRunsLe.of_exact (r1.thenDo rDpre)).thenDo rD).thenDo (GuardedRunsLe.of_exact rEpre)).thenDo rE).thenDo
    (GuardedRunsLe.of_exact rUpre)).thenDo rU).thenDo (GuardedRunsLe.of_exact repi))
  refine ⟨sf, bestX, g, B', rtot.mono (by omega) (by omega), hpcf,
    fun ad had hn => by
      have h1 : rdW sf ad = rdW sU ad := by unfold rdW MachineState.getMem; rw [hmf]
      have h2 : rdW u10 ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmu10_E]
      have h3 : rdW e11 ad = rdW sD ad := by unfold rdW MachineState.getMem; rw [hme11_D]
      have h4 : rdW d9 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmd9_1]
      rw [h1, hmU.rdW_eq had (by unfold SvpRawMod InRange at hn; unfold EuclidMod InRange; omega), h2,
          hmE.rdW_eq had (by unfold SvpRawMod InRange at hn; unfold EnumAllMod InRange; omega), h3,
          hmD ad had (by unfold SvpRawMod InRange at hn; omega), h4,
          hm1.rdW_eq had (by unfold SvpRawMod InRange at hn; unfold InRange; omega)],
    hcsf, hnzE, hrhoE, hminE, hblkU, hlatU, hdetU, hg1, hdot0U, hdotLU, hbmU,
    fun row hrow c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).trans (hBU row hrow c hc)⟩

/-- Writable region of `fpCholRefreshCode`: save frame + `CholMod` + `MU[lo..hi)` + `D[lo..hi)`. -/
def CholRefreshMod (sb lo hi a : Nat) : Prop :=
  InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 304) ∨
  CholMod sb a ∨
  (∃ i, lo ≤ i ∧ i < hi ∧ StoreRowMod sb i a)

/-- Abstract row-by-row fit contract for `fpCholRefreshCode` (discharged by `FPCholeskyInv`!). -/
structure CholRefreshContract (sb k lo hi : Nat) where
  Inv : Nat → State → Prop
  inv_mem : ∀ i s1 s2, s1.mem = s2.mem → Inv i s1 → Inv i s2
  step_fit : ∀ i s, lo ≤ i → i < hi → Inv i s →
    ∃ (G MU : Nat → Nat → Int) (D : Nat → Int),
      (∀ j < i + 1, G i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384) ∧
      (∀ a < i, ∀ b < a, getS s (muTriAddr sb a b) 7 = MU a b) ∧
      (∀ j < i, getS s (dEntryAddr sb j) 14 = D j) ∧
      (∀ j < i, 0 < D j) ∧
      (∀ j < i + 1, -(2 ^ 895 : Int) ≤ G i j ∧ G i j < 2 ^ 895) ∧
      (∀ j < i + 1, ∀ l < j,
        let fac := if j < i then MU j l else fpCholMUShift G MU D i l;
        let trm := (fac * fpCholRShift G MU D i l) / (2 : Int) ^ FP_P;
        -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895) ∧
      (∀ j < i + 1, ∀ l ≤ j, -(2 ^ 895 : Int) ≤ fpCholPart G MU D i j l ∧ fpCholPart G MU D i j l < 2 ^ 895) ∧
      (∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G MU D i j ∧ fpCholMUShift G MU D i j < 2 ^ 447) ∧
      (∀ s' : State,
        MemExcept s s' (fun a => CholMod sb a ∨ StoreRowMod sb i a) →
        (∀ j < i, getS s' (muTriAddr sb i j) 7 = fpCholMUShift G MU D i j) →
        getS s' (dEntryAddr sb i) 14 = fpCholRShift G MU D i i →
        Inv (i + 1) s')

/-- **Verified Specification of `fpCholRefreshCode` (`32` instrs):** -/
theorem fpCholRefresh_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k lo hi ret : Nat} {S : S8SubBases} {s0 : State}
    (hslice : SliceAt image myBase (fpCholRefreshCode myBase S))
    (hS : S.SlicesOk image) (hmy : myBase + 32 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi65 : hi ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (C : CholRefreshContract sb k lo hi)
    (hInv0 : ∀ s1, MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 304)) → C.Inv lo s1)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf ((hi - lo) * 261000000 + 50) ((hi - lo) * 261000000 + 50) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (CholRefreshMod sb lo hi) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      C.Inv hi sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 32, t < (fpCholRefreshCode myBase S).length := fun t ht => by rw [fpCholRefreshCode_length]; exact ht
  have hsl_pro : SliceAt image myBase svpRawPrologue :=
    hslice.of_subslice_eq (off := 0) (by rw [fpCholRefreshCode_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 25) svpRawEpilogue :=
    hslice.of_subslice_eq (off := 25) (by rw [fpCholRefreshCode_length]; decide) rfl
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    svpRawPrologue_spec hsl_pro mem hpc hra hx10 hx11 hx12 hx13
  have hloop : ∀ d ≤ hi - lo, ∃ st : State, GuardedRunsLe regions image s1 st (d * 261000000) (d * 261000000) ∧
      st.pc = pcAt (myBase + 13) ∧
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧ st.getReg .x19 = BitVec.ofNat 64 sb ∧
      st.getReg .x20 = BitVec.ofNat 64 k ∧ st.getReg .x21 = BitVec.ofNat 64 (lo + d) ∧
      st.getReg .x22 = BitVec.ofNat 64 hi ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → st.getReg r = s0.getReg r) ∧
      MemExcept s1 st (fun a => CholMod sb a ∨ ∃ i, lo ≤ i ∧ i < lo + d ∧ StoreRowMod sb i a) ∧
      C.Inv (lo + d) st := by
    intro d
    induction d with
    | zero =>
      intro _; refine ⟨s1, GuardedRunsLe.zero _ _ _, hp1, h18_1, h19_1, h20_1,
        by rw [Nat.add_zero]; exact h21_1, h22_1, hcs1, MemExcept.refl _ _, by rw [Nat.add_zero]; exact hInv0 s1 hm1⟩
    | succ d ih =>
      intro hd
      obtain ⟨st, rt, hpt, h18t, h19t, h20t, h21t, h22t, hcst, hmt, hInvt⟩ := ih (by omega)
      set i := lo + d
      have hilt : (st.getReg .x21).toNat < (st.getReg .x22).toNat := by
        rw [h21t, h22t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpt) hpt hilt
      obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpa0) hpa0 (by decide)
      obtain ⟨a2, ra2, hpa2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpa1) hpa1 (by decide)
      obtain ⟨a3, ra3, hpa3, hma3, hx12_a3, hra3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpa2) hpa2 (by decide)
      obtain ⟨a4, ra4, hpa4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpa3) hpa3 (by decide)
      obtain ⟨a5, ra5, hpa5, hma5, hx14_a5, hra5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpa4) hpa4 (by decide)
      obtain ⟨a6, ra6, hpa6, hma6, hx1_a6, hra6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpa5) hpa5
        (pcAt_jl_small (by omega) (by have := hS.hbCholRow; omega)) (by decide)
      have hma6_t : a6.mem = st.mem := hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0)))))
      have hcs_a6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a6.getReg r = st.getReg r := fun r hr h1 =>
        (hra6 r h1).trans ((hra5 r (s8s_cs_ne hr).2.2.2.2.2.1).trans ((hra4 r (s8s_cs_ne hr).2.2.2.2.1).trans
          ((hra3 r (s8s_cs_ne hr).2.2.2.1).trans ((hra2 r (s8s_cs_ne hr).2.2.1).trans ((hra1 r (s8s_cs_ne hr).2.1).trans (hra0 r))))))
      obtain ⟨G, MU, D, hG_eq, hMU_eq, hD_eq, hD_pos, hG_fit, hTerm_fit, hPart_fit, hMU_fit, hpost⟩ :=
        C.step_fit i st (by omega) (by omega) hInvt
      obtain ⟨sC, rC, hpC, hmC, hcsC, hRC, hMUC⟩ := fpCholRow_spec (ret := myBase + 20) (i := i) (mode := 1) (sh2 := 0)
        hS.hCholRow hS.hGram hS.hB hS.hbCholRow hS.hbGram mem hk1 hk65 (by omega) (by decide) (by omega) (by decide)
        (ret_lt_pow64_of_small (by omega)) G MU D
        (fun j hj => by
          have : rowGram4 a6 (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k = rowGram4 st (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k := by
            unfold rowGram4; refine Finset.sum_congr rfl fun c _ => by
              rw [getS_congr (s := a6) (s' := st) fun _ _ => by unfold rdW MachineState.getMem; rw [hma6_t],
                  getS_congr (s := a6) (s' := st) fun _ _ => by unfold rdW MachineState.getMem; rw [hma6_t]]
          rw [this]; exact hG_eq j hj)
        (fun a ha b hb => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma6_t]).trans (hMU_eq a ha b hb))
        (fun j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma6_t]).trans (hD_eq j hj))
        hD_pos hG_fit hTerm_fit hPart_fit
        (fun j hj => by have := hMU_fit j hj; have : (2 : Int) ^ 447 < (2 : Int) ^ 895 := pow_lt_pow_right₀ (by decide) (by decide); constructor <;> omega)
        hpa6 hx1_a6
        (by rw [hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, hra0 .x19, h19t])
        (by rw [hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x20 (by decide), hra0 .x20, h20t])
        (by rw [hra6 .x12 (by decide), hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3, hra2 .x21 (by decide), hra1 .x21 (by decide), hra0 .x21, h21t])
        (by rw [hra6 .x13 (by decide), hra5 .x13 (by decide), hx13_a4]; decide)
        (by rw [hra6 .x14 (by decide), hx14_a5]; decide)
      -- Call fpStoreRow(sb, i) [20..22]
      have hcs_sC : ∀ r, IsCalleeSaved r → r ≠ .x1 → sC.getReg r = st.getReg r := fun r hr h1 => (hcsC r hr).trans (hcs_a6 r hr h1)
      obtain ⟨b1, rb1, hpb1, hmb1, hx10_b1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpC) hpC (by decide)
      obtain ⟨b2, rb2, hpb2, hmb2, hx11_b2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpb1) hpb1 (by decide)
      obtain ⟨b3, rb3, hpb3, hmb3, hx1_b3, hrb3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpb2) hpb2
        (pcAt_jl_small (by omega) (by have := hS.hbStoreRow; omega)) (by decide)
      have hmb3_C : b3.mem = sC.mem := hmb3.trans (hmb2.trans hmb1)
      have hcs_b3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b3.getReg r = st.getReg r := fun r hr h1 =>
        (hrb3 r h1).trans ((hrb2 r (s8s_cs_ne hr).2.2.1).trans ((hrb1 r (s8s_cs_ne hr).2.1).trans (hcs_sC r hr h1)))
      obtain ⟨sS, rS, hpS, hmS, hcsS, hMUS, hDS⟩ := fpStoreRow_spec (ret := myBase + 23) (i := i)
        hS.hStoreRow hS.hB hS.hbStoreRow mem (by omega) (ret_lt_pow64_of_small (by omega))
        (fun j hj => by
          have : getS b3 (muRowAddr sb j) 14 = fpCholMUShift G MU D i j :=
            (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb3_C]).trans (hMUC j hj)
          rw [this]; exact hMU_fit j hj)
        hpb3 hx1_b3
        (by rw [hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, hcs_sC .x19 (by decide) (by decide), h19t])
        (by rw [hrb3 .x11 (by decide), hx11_b2, hrb1 .x21 (by decide), hcs_sC .x21 (by decide) (by decide), h21t])
      obtain ⟨c1, rc1, hpc1, hmc1, hx21_c1, hrc1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpS) hpS (by decide)
        ((hcsS .x21 (by decide)).trans ((hcs_b3 .x21 (by decide) (by decide)).trans h21t)) (by decide)
      obtain ⟨c2, rc2, hpc2, hmc2, hrc2⟩ := step_j_ex (regions := regions)
        (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpc1) hpc1
        (by rw [show myBase + 23 + 1 = myBase + 24 by omega]; exact pcAt_add_signExtend21_rel (by decide) (by decide))
      have hmc2_S : c2.mem = sS.mem := hmc2.trans hmc1
      have hmem_c2_st : MemExcept st c2 (fun a => CholMod sb a ∨ StoreRowMod sb i a) := fun a ha hn => by
        have h1 : rdW c2 a = rdW sS a := by unfold rdW MachineState.getMem; rw [hmc2_S]
        have h2 : rdW b3 a = rdW sC a := by unfold rdW MachineState.getMem; rw [hmb3_C]
        have h3 : rdW a6 a = rdW st a := by unfold rdW MachineState.getMem; rw [hma6_t]
        rw [h1, hmS.rdW_eq ha (by tauto), h2, hmC.rdW_eq ha (by tauto), h3]
      have hInv_c2 : C.Inv (lo + (d + 1)) c2 := by
        rw [show lo + (d + 1) = i + 1 by omega]
        refine hpost c2 hmem_c2_st
          (fun j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc2_S]).trans
            ((hMUS j hj).trans ((getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb3_C]).trans (hMUC j hj))))
          ((getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc2_S]).trans
            (hDS.trans ((getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb3_C]).trans (hRC i (by omega)))))
      have hcs_c2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → c2.getReg r = st.getReg r := fun r hr h1 h21 =>
        (hrc2 r).trans ((hrc1 r h21).trans ((hcsS r hr).trans (hcs_b3 r hr h1)))
      have rA := ((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6)
      have rB := ((rb1.thenDo rb2).thenDo rb3)
      have rC' := (rc1.thenDo rc2)
      have rstep := ((((GuardedRunsLe.of_exact rA).thenDo rC).thenDo (GuardedRunsLe.of_exact rB)).thenDo rS).thenDo (GuardedRunsLe.of_exact rC')
      have hcy_step : 7 + (4000000 * (i + 1) + 100) + 3 + (80 * i + 180) + 2 ≤ 261000000 := by omega
      refine ⟨c2, (rt.thenDo rstep).mono (by omega) (by omega), hpc2,
        (hcs_c2 .x18 (by decide) (by decide) (by decide)).trans h18t,
        (hcs_c2 .x19 (by decide) (by decide) (by decide)).trans h19t,
        (hcs_c2 .x20 (by decide) (by decide) (by decide)).trans h20t,
        by rw [hrc2 .x21, hx21_c1, show i + 1 = lo + (d + 1) by omega],
        (hcs_c2 .x22 (by decide) (by decide) (by decide)).trans h22t,
        fun r hr h1 h18 h19 h20 h21 h22 => (hcs_c2 r hr h1 h21).trans (hcst r hr h1 h18 h19 h20 h21 h22),
        fun a ha hn => by
          rw [hmem_c2_st.rdW_eq ha (by intro h; apply hn; rcases h with h | h; exact Or.inl h; exact Or.inr ⟨i, by omega, by omega, h⟩),
              hmt.rdW_eq ha (by intro h; apply hn; rcases h with h | ⟨j, hj1, hj2, hst⟩; exact Or.inl h; exact Or.inr ⟨j, hj1, by omega, hst⟩)],
        hInv_c2⟩
  obtain ⟨sE, rloop, hpE, h18E, _, _, h21E, h22E, hcsE, hmE, hInvE⟩ := hloop (hi - lo) le_rfl
  obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_taken_ex (regions := regions)
    (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpE) hpE
    (by rw [h21E, h22E, show lo + (hi - lo) = hi by omega])
    (by rw [show (BitVec.ofNat 13 48) = relBranchOff 13 25 by decide]; exact pcAt_add_signExtend13_rel (by decide) (by decide))
  have hsave_b0 : ∀ i < 6, rdW b0 (sb + OFF_S0_STK + 8 * (32 + i)) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | _ => s0.getReg .x22 := fun i hi' => by
    have : rdW b0 (sb + OFF_S0_STK + 8 * (32 + i)) = rdW sE (sb + OFF_S0_STK + 8 * (32 + i)) := by unfold rdW MachineState.getMem; rw [hmb0]
    rw [this, hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by
      rintro (hc | ⟨j, hj1, hj2, hs⟩)
      · unfold CholMod OFF_S0_STK OFF_R_ROW OFF_MU OFF_DIVTMP at hc; omega
      · unfold StoreRowMod muTriAddr dEntryAddr OFF_S0_STK OFF_DIVTMP OFF_MU OFF_D at hs
        rcases hs with h | ⟨t, ht, h1, h2⟩ | h
        · omega
        · have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
        · omega)]
    exact hsave1 i hi'
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := svpRawEpilogue_spec hsl_epi mem hret hpb0
    ((hrb0 .x18).trans h18E) hsave_b0
    (fun r hr h1 h18 h19 h20 h21 h22 => (hrb0 r).trans (hcsE r hr h1 h18 h19 h20 h21 h22)) hra
  have hmf_E : sf.mem = sE.mem := hmf.trans hmb0
  have rtot := (((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact rb0)).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha hn => by
      have : rdW sf a = rdW sE a := by unfold rdW MachineState.getMem; rw [hmf_E]
      rw [this, hmE.rdW_eq ha (by
            rintro (hc | ⟨j, hj1, hj2, hs⟩)
            · exact hn (Or.inr (Or.inl hc))
            · exact hn (Or.inr (Or.inr ⟨j, hj1, by omega, hs⟩))),
          hm1.rdW_eq ha (fun h => hn (Or.inl h))],
    hcsf, C.inv_mem hi sE sf hmf_E.symm (by rwa [show lo + (hi - lo) = hi by omega] at hInvE)⟩

end Submission.Step0
