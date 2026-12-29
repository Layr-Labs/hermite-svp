import Submission.Step0.S8Svp28UVec16

/-!
# `S8` 2-Level Core-10 Suffix/Prefix-Freezing `SVP(q)` Engines (`S8Svp28`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, preserving ALL `IsCalleeSaved`, using save frame `[sb + OFF_S0_STK + 448, +56)`
(disjoint from all inner routines `[0..440)`):
1. **`fpS8Primal28Code`** (`92` instrs): exact Primal `SVP(q)` on `[a, a + q)` (`2 ≤ q ≤ 28`):
   - `2 ≤ q ≤ 16`: `fpLLLRange(a, a+q)` → `fpPrimalSvpRaw(a, q)` (`SVP(16) ≤ 2^{54.25}`).
   - `17 ≤ q ≤ 28`: `S8` 2-Level Core-10 Suffix-Freezing:
     - `m = q` down to `17`: `fpUVec16Dual(a, m)` (freezes `a + m - 1`),
     - `m = 16` down to `11`: `fpLLLRange(a, a+m)` + `fpDualSvpRaw(a, m)` (freezes `a + m - 1`),
     - Core-10 `[a, a+10)`: `fpLLLRange + fpPrimalSvpRaw(a, 10) + fpLLLRange`,
     - 1-pass `SizeReduce`: `fpSizeRedRng(a+10, a+q)`,
     - Final exact SVP: `fpPrimalSvpRaw(a, q)` (`SVP(28) ≤ 2^{76.88}`).
2. **`fpS8Dual28Code`** (`97` instrs): exact Dual `SVP(q)` on `[a, a + q)` (`2 ≤ q ≤ 28`):
   - `2 ≤ q ≤ 16`: `fpLLLRange(a, a+q)` → `fpDualSvpRaw(a, q)`.
   - `17 ≤ q ≤ 28`: `S8` 2-Level Core-10 Prefix-Freezing mirror:
     - `t = 0 .. q - 17`: `fpUVec16Primal(a+t, q-t)` + `fpSizeRedRng(a+t, a+t+1)`,
     - `t = q - 16 .. q - 11`: `fpLLLRange(a+t, a+q)` + `fpPrimalSvpRaw(a+t, q-t)` + `fpSizeRedRng(a+t, a+t+1)`,
     - Core-10 tail `[a+q-10, a+q)`: `fpLLLRange + fpDualSvpRaw(a+q-10, 10) + fpLLLRange`,
     - Final exact Dual SVP: `fpDualSvpRaw(a, q)` (`SVP(28) ≤ 2^{76.88}`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: `S8TopBases` & Relocatable `fpS8Primal28Code` / `fpS8Dual28Code`
-- =====================================================================

/-- Unified code-base bundle for `S8` top-level `SVP(q)` (`2 ≤ q ≤ 28`). -/
structure S8TopBases where
  M         : S8MidBases
  bUVec16D  : Nat
  bUVec16P  : Nat

structure S8TopBases.SlicesOk (U : S8TopBases) (image : Image) : Prop where
  hM        : U.M.SlicesOk image
  hUVec16D  : SliceAt image U.bUVec16D (fpUVec16DualCode U.bUVec16D U.M)
  hUVec16P  : SliceAt image U.bUVec16P (fpUVec16PrimalCode U.bUVec16P U.M)
  hbUVec16D : U.bUVec16D + 69 < 2 ^ 17
  hbUVec16P : U.bUVec16P + 62 < 2 ^ 17

/-- Relocatable `S8` Core-10 Suffix-Freezing Primal `SVP(q)` (`92` instrs, save frame `[448..504)`).
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = q` (`2 ≤ q ≤ 28`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpS8Primal28Code (myBase : Nat) (U : S8TopBases) : List Instruction :=
  s8Pro6 448 ++
  [ .base (.ADDI .x5  .x0  (17 : BitVec 12))                       -- 14: 17
  , .base (.BGEU .x22 .x5  (relBranchOff 15 29))                   -- 15: if q >= 17 goto 29
  -- Fast path q <= 16 [16..28]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 16
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 17
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 18
  , .base (.ADD  .x13 .x21 .x22)                                   -- 19: a + q
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 20
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 21
  , .base (.JAL  .x1  (relJalOff (myBase + 22) U.M.bLLL))          -- 22
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 23
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 24
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 25
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))                        -- 26: q
  , .base (.JAL  .x1  (relJalOff (myBase + 27) U.M.bPrimRaw))      -- 27
  , .base (.JAL  .x0  (relJalOff 28 84))                           -- 28: goto epilogue
  -- Core-10 Suffix-Freezing path 17 <= q <= 28 [29..83]
  , .base (.ADDI .x23 .x22 (0 : BitVec 12))                        -- 29: m_cur = q
  -- Loop 1 (30..38): while m_cur >= 17, fpUVec16Dual(a, m_cur), m_cur -= 1
  , .base (.ADDI .x5  .x0  (17 : BitVec 12))                       -- 30
  , .base (.BLTU .x23 .x5  (relBranchOff 31 39))                   -- 31: if m_cur < 17 goto 39
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 32
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 33
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 34
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 35
  , .base (.JAL  .x1  (relJalOff (myBase + 36) U.bUVec16D))        -- 36
  , .base (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1)))                 -- 37: m_cur -= 1
  , .base (.JAL  .x0  (relJalOff 38 30))                           -- 38: goto 30
  -- Loop 2 (39..54): while m_cur >= 11, fpLLLRange(a, a+m_cur) + fpDualSvpRaw(a, m_cur), m_cur -= 1
  , .base (.ADDI .x5  .x0  (11 : BitVec 12))                       -- 39
  , .base (.BLTU .x23 .x5  (relBranchOff 40 55))                   -- 40: if m_cur < 11 goto 55
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 41
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 42
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 43
  , .base (.ADD  .x13 .x21 .x23)                                   -- 44: a + m_cur
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 45
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 46
  , .base (.JAL  .x1  (relJalOff (myBase + 47) U.M.bLLL))          -- 47
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 48
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 49
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 50
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 51
  , .base (.JAL  .x1  (relJalOff (myBase + 52) U.M.bDualRaw))      -- 52
  , .base (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1)))                 -- 53: m_cur -= 1
  , .base (.JAL  .x0  (relJalOff 54 39))                           -- 54: goto 39
  -- Core-10 [a, a+10): LLL + Primal(10) + LLL [55..73]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 55
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 56
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 57
  , .base (.ADDI .x13 .x21 (10 : BitVec 12))                       -- 58: a + 10
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 59
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 60
  , .base (.JAL  .x1  (relJalOff (myBase + 61) U.M.bLLL))          -- 61
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 62
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 63
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 64
  , .base (.ADDI .x13 .x0  (10 : BitVec 12))                       -- 65: 10
  , .base (.JAL  .x1  (relJalOff (myBase + 66) U.M.bPrimRaw))      -- 66
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 67
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 68
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 69
  , .base (.ADDI .x13 .x21 (10 : BitVec 12))                       -- 70: a + 10
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 71
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 72
  , .base (.JAL  .x1  (relJalOff (myBase + 73) U.M.bLLL))          -- 73
  -- 1-pass SizeReduce(a+10, a+q) [74..78] + Final Primal(a, q) [79..83]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 74
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 75
  , .base (.ADDI .x12 .x21 (10 : BitVec 12))                       -- 76: a + 10
  , .base (.ADD  .x13 .x21 .x22)                                   -- 77: a + q
  , .base (.JAL  .x1  (relJalOff (myBase + 78) U.M.bSizeRedRng))   -- 78
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 79
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 80
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 81
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))                        -- 82: q
  , .base (.JAL  .x1  (relJalOff (myBase + 83) U.M.bPrimRaw))      -- 83
  ] ++ s8Epi6 448

theorem fpS8Primal28Code_length (myBase : Nat) (U : S8TopBases) :
    (fpS8Primal28Code myBase U).length = 92 := rfl

/-- Relocatable `S8` Core-10 Prefix-Freezing Dual `SVP(q)` (`97` instrs, save frame `[448..504)`).
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = q` (`2 ≤ q ≤ 28`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpS8Dual28Code (myBase : Nat) (U : S8TopBases) : List Instruction :=
  s8Pro6 448 ++
  [ .base (.ADDI .x5  .x0  (17 : BitVec 12))                       -- 14: 17
  , .base (.BGEU .x22 .x5  (relBranchOff 15 29))                   -- 15: if q >= 17 goto 29
  -- Fast path q <= 16 [16..28]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 16
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 17
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 18
  , .base (.ADD  .x13 .x21 .x22)                                   -- 19: a + q
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 20
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 21
  , .base (.JAL  .x1  (relJalOff (myBase + 22) U.M.bLLL))          -- 22
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 23
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 24
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 25
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))                        -- 26: q
  , .base (.JAL  .x1  (relJalOff (myBase + 27) U.M.bDualRaw))      -- 27
  , .base (.JAL  .x0  (relJalOff 28 89))                           -- 28: goto epilogue
  -- Core-10 Prefix-Freezing path 17 <= q <= 28 [29..88]
  , .base (.ADDI .x23 .x0  (0 : BitVec 12))                        -- 29: t = 0
  -- Loop 1 (30..43): while t < q - 16, fpUVec16Primal(a+t, q-t) + fpSizeRedRng(a+t, a+t+1)
  , .base (.ADDI .x5  .x22 (BitVec.ofInt 12 (-16)))                -- 30: q - 16
  , .base (.BGEU .x23 .x5  (relBranchOff 31 44))                   -- 31: if t >= q - 16 goto 44
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 32
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 33
  , .base (.ADD  .x12 .x21 .x23)                                   -- 34: a + t
  , .base (.SUB  .x13 .x22 .x23)                                   -- 35: q - t
  , .base (.JAL  .x1  (relJalOff (myBase + 36) U.bUVec16P))        -- 36
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 37
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 38
  , .base (.ADD  .x12 .x21 .x23)                                   -- 39: a + t
  , .base (.ADDI .x13 .x12 (1 : BitVec 12))                        -- 40: a + t + 1
  , .base (.JAL  .x1  (relJalOff (myBase + 41) U.M.bSizeRedRng))   -- 41
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))                        -- 42: t += 1
  , .base (.JAL  .x0  (relJalOff 43 30))                           -- 43: goto 30
  -- Loop 2 (44..64): while t < q - 10, fpLLLRange(a+t, a+q) + fpPrimalSvpRaw(a+t, q-t) + fpSizeRedRng(a+t, a+t+1)
  , .base (.ADDI .x5  .x22 (BitVec.ofInt 12 (-10)))                -- 44: q - 10
  , .base (.BGEU .x23 .x5  (relBranchOff 45 65))                   -- 45: if t >= q - 10 goto 65
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 46
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 47
  , .base (.ADD  .x12 .x21 .x23)                                   -- 48: a + t
  , .base (.ADD  .x13 .x21 .x22)                                   -- 49: a + q
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 50
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 51
  , .base (.JAL  .x1  (relJalOff (myBase + 52) U.M.bLLL))          -- 52
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 53
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 54
  , .base (.ADD  .x12 .x21 .x23)                                   -- 55: a + t
  , .base (.SUB  .x13 .x22 .x23)                                   -- 56: q - t
  , .base (.JAL  .x1  (relJalOff (myBase + 57) U.M.bPrimRaw))      -- 57
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 58
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 59
  , .base (.ADD  .x12 .x21 .x23)                                   -- 60: a + t
  , .base (.ADDI .x13 .x12 (1 : BitVec 12))                        -- 61: a + t + 1
  , .base (.JAL  .x1  (relJalOff (myBase + 62) U.M.bSizeRedRng))   -- 62
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))                        -- 63: t += 1
  , .base (.JAL  .x0  (relJalOff 64 44))                           -- 64: goto 44
  -- Core-10 tail [a+q-10, a+q) (note x23 = q - 10!): LLL + Dual(10) + LLL [65..83] + Final Dual(a, q) [84..88]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 65
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 66
  , .base (.ADD  .x12 .x21 .x23)                                   -- 67: a + q - 10
  , .base (.ADD  .x13 .x21 .x22)                                   -- 68: a + q
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 69
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 70
  , .base (.JAL  .x1  (relJalOff (myBase + 71) U.M.bLLL))          -- 71
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 72
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 73
  , .base (.ADD  .x12 .x21 .x23)                                   -- 74: a + q - 10
  , .base (.ADDI .x13 .x0  (10 : BitVec 12))                       -- 75: 10
  , .base (.JAL  .x1  (relJalOff (myBase + 76) U.M.bDualRaw))      -- 76
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 77
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 78
  , .base (.ADD  .x12 .x21 .x23)                                   -- 79: a + q - 10
  , .base (.ADD  .x13 .x21 .x22)                                   -- 80: a + q
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 81
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 82
  , .base (.JAL  .x1  (relJalOff (myBase + 83) U.M.bLLL))          -- 83
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 84
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 85
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 86: a
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))                        -- 87: q
  , .base (.JAL  .x1  (relJalOff (myBase + 88) U.M.bDualRaw))      -- 88
  ] ++ s8Epi6 448

theorem fpS8Dual28Code_length (myBase : Nat) (U : S8TopBases) :
    (fpS8Dual28Code myBase U).length = 97 := rfl

-- =====================================================================
-- Section 2: Additional Call-Dispatch Helpers & Arithmetic Lemmas
-- =====================================================================

private theorem bv64_sub_const {n c : Nat} (hc : c ≤ n) (hc12 : c ≤ 2048) (hn64 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (BitVec.ofInt 12 (-(c : Int))) = BitVec.ofNat 64 (n - c) := by
  have hse : signExtend12 (BitVec.ofInt 12 (-(c : Int))) = BitVec.ofNat 64 (2 ^ 64 - c) := by
    by_cases hc0 : c = 0
    · subst hc0; decide
    · unfold signExtend12; apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, show min 64 12 = 12 by decide,
          BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd (dvd_refl _),
          BitVec.toInt_eq_toNat_cond, bv64_toNat_eq (by omega), ite_eq_right (by omega)]
      unfold Int.bmod
      change (if (-(c : Int)) % ((2 ^ 12 : Nat) : Int) < (((2 ^ 12 : Nat) : Int) + 1) / 2
              then (-(c : Int)) % ((2 ^ 12 : Nat) : Int)
              else (-(c : Int)) % ((2 ^ 12 : Nat) : Int) - ((2 ^ 12 : Nat) : Int)) = _
      split_ifs <;> omega
  rw [hse, bv64_add]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : n + (2 ^ 64 - c) = (n - c) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right]

private theorem bv64_sub_nat {n t : Nat} (ht : t ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 t = BitVec.ofNat 64 (n - t) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq hn, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  have : 2 ^ 64 - t + n = (n - t) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem s8_exec_lll_add23 {regions : MemoryRegions} {image : Image}
    {base bLLL sb offStk cy : Nat} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x23)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ])
    (hba : base + 7 < 2 ^ 17) (hbLLL : bLLL < 2 ^ 17)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb bLLL offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 ∧ s.getReg .x13 = s0.getReg .x21 + s0.getReg .x23 ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 7) (cy + 7) ∧
      sf.pc = pcAt (base + 7) ∧ MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧ Q sf := by
  have hfl : ∀ t < 7, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x23)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 6) bLLL)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx14, hr5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4 (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx15, hr6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hp5) hp5 (by decide)
  obtain ⟨s7, r7, hp7, hm7, hx1, hr7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hp6) hp6
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm7_0 : s7.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hcs7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s7.getReg r = s0.getReg r := fun r hr h1 =>
    (hr7 r h1).trans ((hr6 r (s8m_cs_ne hr).2.2.2.2.2.2).trans ((hr5 r (s8m_cs_ne hr).2.2.2.2.2.1).trans
      ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
        ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s7 (base + 7) (ret_lt_pow64_of_small (by omega)) hp7 hx1
    ⟨by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' .x21 (by decide), hr1 .x21 (by decide)],
     by rw [hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide), hx13, hr3' .x21 (by decide), hr2' .x21 (by decide), hr1 .x21 (by decide), hr3' .x23 (by decide), hr2' .x23 (by decide), hr1 .x23 (by decide)],
     by rw [hr7 .x14 (by decide), hr6 .x14 (by decide), hx14]; decide,
     by rw [hr7 .x15 (by decide), hx15]; decide⟩
    (hP_mem s0 s7 hm7_0.symm hP)
  have rpre := (((((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5).thenDo r6).thenDo r7
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm7_0],
    fun r hr h1 => (hcsf r hr).trans (hcs7 r hr h1), hQf⟩

private theorem s8_exec_call4_10_add {regions : MemoryRegions} {image : Image}
    {base target sb offStk cy : Nat} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (10 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ])
    (hba : base + 5 < 2 ^ 17) (htgt : target < 2 ^ 17)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb target offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 + signExtend12 (10 : BitVec 12) ∧ s.getReg .x13 = s0.getReg .x21 + s0.getReg .x22))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 5) (cy + 5) ∧
      sf.pc = pcAt (base + 5) ∧ MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧ Q sf := by
  have hfl : ∀ t < 5, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (10 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx1, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm5_0 : s5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s0.getReg r := fun r hr h1 =>
    (hr5 r h1).trans ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
      ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s5 (base + 5) (ret_lt_pow64_of_small (by omega)) hp5 hx1
    ⟨by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' .x21 (by decide), hr1 .x21 (by decide)],
     by rw [hr5 .x13 (by decide), hx13, hr3' .x21 (by decide), hr2' .x21 (by decide), hr1 .x21 (by decide), hr3' .x22 (by decide), hr2' .x22 (by decide), hr1 .x22 (by decide)]⟩
    (hP_mem s0 s5 hm5_0.symm hP)
  have rpre := (((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm5_0],
    fun r hr h1 => (hcsf r hr).trans (hcs5 r hr h1), hQf⟩

private theorem s8_exec_call4_add_sub {regions : MemoryRegions} {image : Image}
    {base target sb offStk cy : Nat} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.SUB .x13 .x22 .x23)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ])
    (hba : base + 5 < 2 ^ 17) (htgt : target < 2 ^ 17)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb target offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 + s0.getReg .x23 ∧ s.getReg .x13 = s0.getReg .x22 - s0.getReg .x23))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 5) (cy + 5) ∧
      sf.pc = pcAt (base + 5) ∧ MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧ Q sf := by
  have hfl : ∀ t < 5, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.SUB .x13 .x22 .x23)
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx1, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm5_0 : s5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s0.getReg r := fun r hr h1 =>
    (hr5 r h1).trans ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
      ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s5 (base + 5) (ret_lt_pow64_of_small (by omega)) hp5 hx1
    ⟨by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hx12, hr2' .x21 (by decide), hr1 .x21 (by decide), hr2' .x23 (by decide), hr1 .x23 (by decide)],
     by rw [hr5 .x13 (by decide), hx13, hr3' .x22 (by decide), hr2' .x22 (by decide), hr1 .x22 (by decide), hr3' .x23 (by decide), hr2' .x23 (by decide), hr1 .x23 (by decide)]⟩
    (hP_mem s0 s5 hm5_0.symm hP)
  have rpre := (((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm5_0],
    fun r hr h1 => (hcsf r hr).trans (hcs5 r hr h1), hQf⟩

private theorem s8_exec_call4_add_inc {regions : MemoryRegions} {image : Image}
    {base target sb offStk cy : Nat} {P Q : State → Prop} {s0 : State}
    (hsl : SliceAt image base
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.ADDI .x13 .x12 (1 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ])
    (hba : base + 5 < 2 ^ 17) (htgt : target < 2 ^ 17)
    (hP_mem : ∀ s1 s2, s1.mem = s2.mem → P s1 → P s2)
    (hcall : CallStep regions image sb target offStk cy P Q
      (fun s => s.getReg .x10 = s0.getReg .x19 ∧ s.getReg .x11 = s0.getReg .x20 ∧
        s.getReg .x12 = s0.getReg .x21 + s0.getReg .x23 ∧
        s.getReg .x13 = (s0.getReg .x21 + s0.getReg .x23) + signExtend12 (1 : BitVec 12)))
    (hpc : s0.pc = pcAt base) (hP : P s0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cy + 5) (cy + 5) ∧
      sf.pc = pcAt (base + 5) ∧ MemExcept s0 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧ Q sf := by
  have hfl : ∀ t < 5, t < ([ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.ADDI .x13 .x12 (1 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (base + 4) target)) ] : List Instruction).length := fun _ h => h
  obtain ⟨s1, r1, hp1, hm1, hx10, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨s2, r2', hp2, hm2, hx11, hr2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp1) hp1 (by decide)
  obtain ⟨s3, r3', hp3, hm3, hx12, hr3'⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13, hr4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hp3) hp3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx1, hr5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hp4) hp4
    (pcAt_jl_small (by omega) (by omega)) (by decide)
  have hm5_0 : s5.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s0.getReg r := fun r hr h1 =>
    (hr5 r h1).trans ((hr4 r (s8m_cs_ne hr).2.2.2.2.1).trans ((hr3' r (s8m_cs_ne hr).2.2.2.1).trans
      ((hr2' r (s8m_cs_ne hr).2.2.1).trans (hr1 r (s8m_cs_ne hr).2.1))))
  have h12_s3 : s3.getReg .x12 = s0.getReg .x21 + s0.getReg .x23 := by
    rw [hx12, hr2' .x21 (by decide), hr1 .x21 (by decide), hr2' .x23 (by decide), hr1 .x23 (by decide)]
  obtain ⟨sf, rf, hpf, hmf, hcsf, hQf⟩ := hcall.run s5 (base + 5) (ret_lt_pow64_of_small (by omega)) hp5 hx1
    ⟨by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3' .x10 (by decide), hr2' .x10 (by decide), hx10],
     by rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3' .x11 (by decide), hx11, hr1 .x20 (by decide)],
     by rw [hr5 .x12 (by decide), hr4 .x12 (by decide), h12_s3],
     by rw [hr5 .x13 (by decide), hx13, h12_s3]⟩
    (hP_mem s0 s5 hm5_0.symm hP)
  have rpre := (((r1.thenDo r2').thenDo r3').thenDo r4).thenDo r5
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rf).mono (by omega) (by omega), hpf,
    fun a ha hn => by rw [hmf.rdW_eq ha hn]; unfold rdW MachineState.getMem; rw [hm5_0],
    fun r hr h1 => (hcsf r hr).trans (hcs5 r hr h1), hQf⟩

-- =====================================================================
-- Section 3: Verified Specifications of `fpS8Primal28Code` & `fpS8Dual28Code`
-- =====================================================================

/-- Parametric contract for `fpS8Primal28Code` covering BOTH `2 ≤ q ≤ 16` and `17 ≤ q ≤ 28`. -/
structure S8PrimalContract (regions : MemoryRegions) (image : Image) (U : S8TopBases)
    (sb k a q cyTot : Nat) (P0 Qfinal : State → Prop) : Prop where
  hP0_mem : ∀ s1 s2, s1.mem = s2.mem → P0 s1 → P0 s2
  hQ_mem  : ∀ s1 s2, s1.mem = s2.mem → Qfinal s1 → Qfinal s2
  -- Fast path: 2 ≤ q ≤ 16
  fast : q ≤ 16 → ∃ (Q1 : State → Prop) (c1 c2 : Nat), c1 + c2 + 50 ≤ cyTot ∧
    CallStep regions image sb U.M.bLLL 448 c1 P0 Q1
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + q) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
    CallStep regions image sb U.M.bPrimRaw 448 c2 Q1 Qfinal
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 q)
  -- Core-10 Suffix-Freezing path: 17 ≤ q ≤ 28
  core : 17 ≤ q → ∃ (Inv : Nat → State → Prop) (Q1 Q2 Q3 Q4 : State → Prop)
      (cyL1 cyL2 cC1 cC2 cC3 cSR cFin : Nat),
      (q - 16) * cyL1 + 6 * cyL2 + cC1 + cC2 + cC3 + cSR + cFin + 100 ≤ cyTot ∧
      (∀ m s1 s2, s1.mem = s2.mem → Inv m s1 → Inv m s2) ∧
      (∀ s, P0 s → Inv q s) ∧
      (∀ m, 17 ≤ m → m ≤ q → ∃ c1, c1 + 12 ≤ cyL1 ∧
        CallStep regions image sb U.bUVec16D 448 c1 (Inv m) (Inv (m - 1))
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 m)) ∧
      (∀ m, 11 ≤ m → m ≤ 16 → ∃ (Qm : State → Prop) (c1 c2 : Nat), c1 + c2 + 20 ≤ cyL2 ∧
        CallStep regions image sb U.M.bLLL 448 c1 (Inv m) Qm
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + m) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
        CallStep regions image sb U.M.bDualRaw 448 c2 Qm (Inv (m - 1))
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 m)) ∧
      CallStep regions image sb U.M.bLLL 448 cC1 (Inv 10) Q1
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + 10) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
      CallStep regions image sb U.M.bPrimRaw 448 cC2 Q1 Q2
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 10) ∧
      CallStep regions image sb U.M.bLLL 448 cC3 Q2 Q3
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + 10) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
      CallStep regions image sb U.M.bSizeRedRng 448 cSR Q3 Q4
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 (a + 10) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + q)) ∧
      CallStep regions image sb U.M.bPrimRaw 448 cFin Q4 Qfinal
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 q)

/-- **Verified Specification of `fpS8Primal28Code` (`92` instrs):** -/
theorem fpS8Primal28_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a q cyTot ret : Nat} {U : S8TopBases} {s0 : State} {P0 Qfinal : State → Prop}
    (hslice : SliceAt image myBase (fpS8Primal28Code myBase U))
    (hU : U.SlicesOk image) (hmy : myBase + 92 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (haq65 : a + q ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (C : S8PrimalContract regions image U sb k a q cyTot P0 Qfinal)
    (hP0 : ∀ s1, MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + 448) (sb + OFF_S0_STK + 504)) → P0 s1)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf cyTot cyTot ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 504) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Qfinal sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 92, t < (fpS8Primal28Code myBase U).length := fun t ht => by rw [fpS8Primal28Code_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 448) := hslice.of_subslice_eq (off := 0) (by rw [fpS8Primal28Code_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 84) (s8Epi6 448) := hslice.of_subslice_eq (off := 84) (by rw [fpS8Primal28Code_length]; decide) rfl
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12 hx13
  obtain ⟨p0, rp0, hpp0, hmp0, h5_p0, hrp0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hp1) hp1 (by decide)
  have h5_17 : p0.getReg .x5 = BitVec.ofNat 64 17 := by rw [h5_p0]; decide
  have hcs_p0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p0.getReg r = s1.getReg r := fun r hr _ => hrp0 r (s8m_cs_ne hr).1
  -- Both branches converge at pcAt (myBase + 84) with `Qfinal` and `MemExcept s1 sE (S8WorkMod sb 448)`!
  have hbody : ∃ sE : State, GuardedRunsLe regions image p0 sE (cyTot - 25) (cyTot - 25) ∧
      sE.pc = pcAt (myBase + 84) ∧
      MemExcept p0 sE (S8WorkMod sb 448) ∧
      sE.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        sE.getReg r = s0.getReg r) ∧
      Qfinal sE := by
    by_cases hq16 : q ≤ 16
    · obtain ⟨Q1, c1, c2, hcy_fast, hc1, hc2⟩ := C.fast hq16
      have hsl_f1 : SliceAt image (myBase + 16)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
          , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 16 + 6) U.M.bLLL)) ] :=
        hslice.of_subslice_eq (off := 16) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 16 + 6 = myBase + 22 by omega]; rfl)
      have hsl_f2 : SliceAt image (myBase + 23)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x22 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 23 + 4) U.M.bPrimRaw)) ] :=
        hslice.of_subslice_eq (off := 23) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 23 + 4 = myBase + 27 by omega]; rfl)
      obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpp0) hpp0
        (by rw [hrp0 .x22 (by decide), h22_1, h5_17, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; omega)
      have hcs_b0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b0.getReg r = s1.getReg r := fun r hr h1 => (hrb0 r).trans (hcs_p0 r hr h1)
      obtain ⟨t1, rt1, hpt1, hmt1, hcst1, hQ1⟩ := s8_exec_lll_add hsl_f1 (by omega) (by have := hU.hM.hbLLL; omega) C.hP0_mem
        ⟨hc1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
          hc1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_b0 .x19 (by decide) (by decide)).trans h19_1),
            h11.trans ((hcs_b0 .x20 (by decide) (by decide)).trans h20_1),
            h12.trans ((hcs_b0 .x21 (by decide) (by decide)).trans h21_1),
            by rw [h13, hcs_b0 .x21 (by decide) (by decide), h21_1, hcs_b0 .x22 (by decide) (by decide), h22_1, bv64_add], h14, h15⟩ hP⟩
        hpb0 (C.hP0_mem s1 b0 (hmb0.trans hmp0).symm (hP0 s1 hm1))
      have hcs_t1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t1.getReg r = s1.getReg r := fun r hr h1 => (hcst1 r hr h1).trans (hcs_b0 r hr h1)
      obtain ⟨t2, rt2, hpt2, hmt2, hcst2, hQ2⟩ := s8_exec_call4_addi hsl_f2 (by omega) (by have := hU.hM.hbPrimRaw; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc1.q_mem
        ⟨hc2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hc2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_t1 .x19 (by decide) (by decide)).trans h19_1),
            h11.trans ((hcs_t1 .x20 (by decide) (by decide)).trans h20_1),
            h12.trans ((hcs_t1 .x21 (by decide) (by decide)).trans h21_1),
            by rw [h13, hcs_t1 .x22 (by decide) (by decide), h22_1, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
        hpt1 hQ1
      obtain ⟨j1, rj1, hpj1, hmj1, hrj1⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpt2) hpt2
        (s8m_pcAt_jl myBase (fromIdx := 28) (toIdx := 84) (by decide) (by decide))
      have rfast := (((GuardedRunsLe.of_exact rb0).thenDo rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact rj1)
      refine ⟨j1, rfast.mono (by omega) (by omega), hpj1,
        fun ad had hn => by
          have : rdW j1 ad = rdW t2 ad := by unfold rdW MachineState.getMem; rw [hmj1]
          rw [this, hmt2.rdW_eq had hn, hmt1.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmb0],
        (hrj1 .x18).trans ((hcst2 .x18 (by decide) (by decide)).trans ((hcs_t1 .x18 (by decide) (by decide)).trans h18_1)),
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrj1 r).trans ((hcst2 r hr h1).trans ((hcs_t1 r hr h1).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23))),
        C.hQ_mem t2 j1 hmj1.symm hQ2⟩
    · have hq17 : 17 ≤ q := by omega
      obtain ⟨Inv, Q1, Q2, Q3, Q4, cyL1, cyL2, cC1, cC2, cC3, cSR, cFin, hcy_core, hInv_mem, hP0_Inv,
        hL1_step, hL2_step, hC1, hC2, hC3, hSR, hFin⟩ := C.core hq17
      obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpp0) hpp0
        (by rw [hrp0 .x22 (by decide), h22_1, h5_17, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
        (s8m_pcAt_br myBase (fromIdx := 15) (toIdx := 29) (by decide) (by decide))
      obtain ⟨b1, rb1, hpb1, hmb1, h23_b1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpb0) hpb0 (by decide)
      have hmb1_p0 : b1.mem = p0.mem := hmb1.trans hmb0
      have hcs_b1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → b1.getReg r = s1.getReg r := fun r hr h1 h23 =>
        (hrb1 r h23).trans ((hrb0 r).trans (hcs_p0 r hr h1))
      have h23_q : b1.getReg .x23 = BitVec.ofNat 64 q := by rw [h23_b1, hrb0 .x22, hrp0 .x22 (by decide), h22_1]
      -- Loop 1: d = 0 .. q - 16, m_cur = q - d (30..38)
      have hsl_l1 : SliceAt image (myBase + 32)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 32 + 4) U.bUVec16D)) ] :=
        hslice.of_subslice_eq (off := 32) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 32 + 4 = myBase + 36 by omega]; rfl)
      have hloop1 : ∀ d ≤ q - 16, ∃ st : State, GuardedRunsLe regions image b1 st (d * cyL1) (d * cyL1) ∧
          st.pc = pcAt (myBase + 30) ∧ st.getReg .x23 = BitVec.ofNat 64 (q - d) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → st.getReg r = s1.getReg r) ∧
          MemExcept b1 st (S8WorkMod sb 448) ∧ Inv (q - d) st := by
        intro d
        induction d with
        | zero =>
          intro _; refine ⟨b1, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hpb1, by rw [Nat.sub_zero]; exact h23_q, hcs_b1,
            MemExcept.refl _ _, by rw [Nat.sub_zero]; exact hP0_Inv b1 (C.hP0_mem s1 b1 (hmb1_p0.trans hmp0).symm (hP0 s1 hm1))⟩
        | succ d ih =>
          intro hd
          obtain ⟨st, rt, hpt, h23t, hcst, hmt, hInvt⟩ := ih (by omega)
          obtain ⟨c1, hc1_le, hcall1⟩ := hL1_step (q - d) (by omega) (by omega)
          obtain ⟨a0, ra0, hpa0, hma0, h5_a0, hra0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpt) hpt (by decide)
          obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpa0) hpa0
            (by rw [h5_a0, hra0 .x23 (by decide), h23t, bv64_toNat_eq (by omega), show (signExtend12 (17 : BitVec 12)).toNat = 17 by decide]; omega)
          have hcs_a1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a1.getReg r = st.getReg r := fun r hr _ => (hra1 r).trans (hra0 r (s8m_cs_ne hr).1)
          obtain ⟨sA, rA, hpA, hmA, hcsA, hQA⟩ := s8_exec_call4_addi hsl_l1 (by omega) (by have := hU.hbUVec16D; omega)
            ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (hInv_mem (q - d))
            ⟨hcall1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
              hcall1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_a1 .x19 (by decide) (by decide)).trans ((hcst .x19 (by decide) (by decide) (by decide)).trans h19_1)),
                h11.trans ((hcs_a1 .x20 (by decide) (by decide)).trans ((hcst .x20 (by decide) (by decide) (by decide)).trans h20_1)),
                h12.trans ((hcs_a1 .x21 (by decide) (by decide)).trans ((hcst .x21 (by decide) (by decide) (by decide)).trans h21_1)),
                by rw [h13, hcs_a1 .x23 (by decide) (by decide), h23t, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
            hpa1 (hInv_mem (q - d) st a1 (hma1.trans hma0).symm hInvt)
          obtain ⟨d1, rd1, hpd1, hmd1, h23_d1, hrd1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpA) hpA (by decide)
          obtain ⟨d2, rd2, hpd2, hmd2, hrd2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpd1) hpd1
            (s8m_pcAt_jl myBase (fromIdx := 38) (toIdx := 30) (by decide) (by decide))
          have h23_d2 : d2.getReg .x23 = BitVec.ofNat 64 (q - (d + 1)) := by
            rw [hrd2 .x23, h23_d1, hcsA .x23 (by decide) (by decide), hcs_a1 .x23 (by decide) (by decide), h23t]
            simpa only [show q - d - 1 = q - (d + 1) by omega] using bv64_sub_one (a := q - d) (by omega) (by omega)
          have rstep := ((GuardedRunsLe.of_exact (ra0.thenDo ra1)).thenDo rA).thenDo (GuardedRunsLe.of_exact (rd1.thenDo rd2))
          have hcy_s : d * cyL1 + (2 + (c1 + 5) + 2) ≤ (d + 1) * cyL1 := by rw [Nat.add_mul, Nat.one_mul]; clear * - hc1_le; omega
          refine ⟨d2, (rt.thenDo rstep).mono hcy_s hcy_s, hpd2, h23_d2,
            fun r hr h1 h23 => (hrd2 r).trans ((hrd1 r h23).trans ((hcsA r hr h1).trans ((hcs_a1 r hr h1).trans (hcst r hr h1 h23)))),
            fun ad had hn => by
              have : rdW d2 ad = rdW sA ad := by unfold rdW MachineState.getMem; rw [hmd2, hmd1]
              rw [this, hmA.rdW_eq had hn]; have : rdW a1 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hma1, hma0]
              rw [this, hmt.rdW_eq had hn],
            by rw [show q - (d + 1) = q - d - 1 by omega]; exact hInv_mem (q - d - 1) sA d2 (hmd2.trans hmd1).symm hQA⟩
      obtain ⟨sL1, rL1, hpL1, h23L1, hcsL1, hmL1, hInvL1⟩ := hloop1 (q - 16) le_rfl
      rw [show q - (q - 16) = 16 by omega] at h23L1 hInvL1
      obtain ⟨e1, re1, hpe1, hme1, h5_e1, hre1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpL1) hpL1 (by decide)
      obtain ⟨e2, re2, hpe2, hme2, hre2⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpe1) hpe1
        (by rw [h5_e1, hre1 .x23 (by decide), h23L1, bv64_toNat_eq (by decide), show (signExtend12 (17 : BitVec 12)).toNat = 17 by decide]; decide)
        (s8m_pcAt_br myBase (fromIdx := 31) (toIdx := 39) (by decide) (by decide))
      have hme2_L1 : e2.mem = sL1.mem := hme2.trans hme1
      -- Loop 2: d = 0 .. 6, m_cur = 16 - d (39..54)
      have hsl_l2a : SliceAt image (myBase + 41)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x23)
          , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 41 + 6) U.M.bLLL)) ] :=
        hslice.of_subslice_eq (off := 41) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 41 + 6 = myBase + 47 by omega]; rfl)
      have hsl_l2b : SliceAt image (myBase + 48)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 48 + 4) U.M.bDualRaw)) ] :=
        hslice.of_subslice_eq (off := 48) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 48 + 4 = myBase + 52 by omega]; rfl)
      have hloop2 : ∀ d ≤ 6, ∃ st : State, GuardedRunsLe regions image e2 st (d * cyL2) (d * cyL2) ∧
          st.pc = pcAt (myBase + 39) ∧ st.getReg .x23 = BitVec.ofNat 64 (16 - d) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → st.getReg r = s1.getReg r) ∧
          MemExcept e2 st (S8WorkMod sb 448) ∧ Inv (16 - d) st := by
        intro d
        induction d with
        | zero =>
          intro _; refine ⟨e2, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hpe2, (hre2 .x23).trans ((hre1 .x23 (by decide)).trans h23L1),
            fun r hr h1 h23 => (hre2 r).trans ((hre1 r (s8m_cs_ne hr).1).trans (hcsL1 r hr h1 h23)),
            MemExcept.refl _ _, hInv_mem 16 sL1 e2 hme2_L1.symm hInvL1⟩
        | succ d ih =>
          intro hd
          obtain ⟨st, rt, hpt, h23t, hcst, hmt, hInvt⟩ := ih (by omega)
          obtain ⟨Qm, c1, c2, hc_le, hcall1, hcall2⟩ := hL2_step (16 - d) (by omega) (by omega)
          obtain ⟨a0, ra0, hpa0, hma0, h5_a0, hra0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpt) hpt (by decide)
          obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpa0) hpa0
            (by rw [h5_a0, hra0 .x23 (by decide), h23t, bv64_toNat_eq (by omega), show (signExtend12 (11 : BitVec 12)).toNat = 11 by decide]; omega)
          have hcs_a1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a1.getReg r = st.getReg r := fun r hr _ => (hra1 r).trans (hra0 r (s8m_cs_ne hr).1)
          obtain ⟨sA, rA, hpA, hmA, hcsA, hQA⟩ := s8_exec_lll_add23 hsl_l2a (by omega) (by have := hU.hM.hbLLL; omega) (hInv_mem (16 - d))
            ⟨hcall1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
              hcall1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_a1 .x19 (by decide) (by decide)).trans ((hcst .x19 (by decide) (by decide) (by decide)).trans h19_1)),
                h11.trans ((hcs_a1 .x20 (by decide) (by decide)).trans ((hcst .x20 (by decide) (by decide) (by decide)).trans h20_1)),
                h12.trans ((hcs_a1 .x21 (by decide) (by decide)).trans ((hcst .x21 (by decide) (by decide) (by decide)).trans h21_1)),
                by rw [h13, hcs_a1 .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcs_a1 .x23 (by decide) (by decide), h23t, bv64_add], h14, h15⟩ hP⟩
            hpa1 (hInv_mem (16 - d) st a1 (hma1.trans hma0).symm hInvt)
          have hcsA' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = st.getReg r := fun r hr h1 => (hcsA r hr h1).trans (hcs_a1 r hr h1)
          obtain ⟨sB, rB, hpB, hmB, hcsB, hQB⟩ := s8_exec_call4_addi hsl_l2b (by omega) (by have := hU.hM.hbDualRaw; omega)
            ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hcall1.q_mem
            ⟨hcall2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
              hcall2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsA' .x19 (by decide) (by decide)).trans ((hcst .x19 (by decide) (by decide) (by decide)).trans h19_1)),
                h11.trans ((hcsA' .x20 (by decide) (by decide)).trans ((hcst .x20 (by decide) (by decide) (by decide)).trans h20_1)),
                h12.trans ((hcsA' .x21 (by decide) (by decide)).trans ((hcst .x21 (by decide) (by decide) (by decide)).trans h21_1)),
                by rw [h13, hcsA' .x23 (by decide) (by decide), h23t, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
            hpA hQA
          obtain ⟨d1, rd1, hpd1, hmd1, h23_d1, hrd1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpB) hpB (by decide)
          obtain ⟨d2, rd2, hpd2, hmd2, hrd2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hpd1) hpd1
            (s8m_pcAt_jl myBase (fromIdx := 54) (toIdx := 39) (by decide) (by decide))
          have h23_d2 : d2.getReg .x23 = BitVec.ofNat 64 (16 - (d + 1)) := by
            rw [hrd2 .x23, h23_d1, hcsB .x23 (by decide) (by decide), hcsA' .x23 (by decide) (by decide), h23t]
            simpa only [show 16 - d - 1 = 16 - (d + 1) by omega] using bv64_sub_one (a := 16 - d) (by omega) (by omega)
          have rstep := (((GuardedRunsLe.of_exact (ra0.thenDo ra1)).thenDo rA).thenDo rB).thenDo (GuardedRunsLe.of_exact (rd1.thenDo rd2))
          have hcy_s : d * cyL2 + (2 + (c1 + 7) + (c2 + 5) + 2) ≤ (d + 1) * cyL2 := by rw [Nat.add_mul, Nat.one_mul]; clear * - hc_le; omega
          refine ⟨d2, (rt.thenDo rstep).mono hcy_s hcy_s, hpd2, h23_d2,
            fun r hr h1 h23 => (hrd2 r).trans ((hrd1 r h23).trans ((hcsB r hr h1).trans ((hcsA' r hr h1).trans (hcst r hr h1 h23)))),
            fun ad had hn => by
              have : rdW d2 ad = rdW sB ad := by unfold rdW MachineState.getMem; rw [hmd2, hmd1]
              rw [this, hmB.rdW_eq had hn, hmA.rdW_eq had hn]; have : rdW a1 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hma1, hma0]
              rw [this, hmt.rdW_eq had hn],
            by rw [show 16 - (d + 1) = 16 - d - 1 by omega]; exact hInv_mem (16 - d - 1) sB d2 (hmd2.trans hmd1).symm hQB⟩
      obtain ⟨sL2, rL2, hpL2, h23L2, hcsL2, hmL2, hInvL2⟩ := hloop2 6 le_rfl
      obtain ⟨f1, rf1, hpf1, hmf1, h5_f1, hrf1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpL2) hpL2 (by decide)
      obtain ⟨f2, rf2, hpf2, hmf2, hrf2⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpf1) hpf1
        (by rw [h5_f1, hrf1 .x23 (by decide), h23L2, bv64_toNat_eq (by decide), show (signExtend12 (11 : BitVec 12)).toNat = 11 by decide]; decide)
        (s8m_pcAt_br myBase (fromIdx := 40) (toIdx := 55) (by decide) (by decide))
      have hcs_f2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → f2.getReg r = s1.getReg r := fun r hr h1 h23 =>
        (hrf2 r).trans ((hrf1 r (s8m_cs_ne hr).1).trans (hcsL2 r hr h1 h23))
      -- Core-10 [55..83]: 5 straight-line calls
      have hsl_c1 : SliceAt image (myBase + 55)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x21 (10 : BitVec 12))
          , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 55 + 6) U.M.bLLL)) ] :=
        hslice.of_subslice_eq (off := 55) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 55 + 6 = myBase + 61 by omega]; rfl)
      have hsl_c2 : SliceAt image (myBase + 62)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x0 (10 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 62 + 4) U.M.bPrimRaw)) ] :=
        hslice.of_subslice_eq (off := 62) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 62 + 4 = myBase + 66 by omega]; rfl)
      have hsl_c3 : SliceAt image (myBase + 67)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x21 (10 : BitVec 12))
          , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 67 + 6) U.M.bLLL)) ] :=
        hslice.of_subslice_eq (off := 67) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 67 + 6 = myBase + 73 by omega]; rfl)
      have hsl_sr : SliceAt image (myBase + 74)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (10 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
          , .base (.JAL .x1 (relJalOff (myBase + 74 + 4) U.M.bSizeRedRng)) ] :=
        hslice.of_subslice_eq (off := 74) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 74 + 4 = myBase + 78 by omega]; rfl)
      have hsl_fn : SliceAt image (myBase + 79)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x22 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 79 + 4) U.M.bPrimRaw)) ] :=
        hslice.of_subslice_eq (off := 79) (by rw [fpS8Primal28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 79 + 4 = myBase + 83 by omega]; rfl)
      obtain ⟨k1, rk1, hpk1, hmk1, hcsk1, hQk1⟩ := s8_exec_lll_addi hsl_c1 (by omega) (by have := hU.hM.hbLLL; omega)
        ⟨by decide, by decide, by decide⟩ (hInv_mem 10)
        ⟨hC1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
          hC1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_f2 .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcs_f2 .x20 (by decide) (by decide) (by decide)).trans h20_1),
            h12.trans ((hcs_f2 .x21 (by decide) (by decide) (by decide)).trans h21_1),
            by rw [h13, hcs_f2 .x21 (by decide) (by decide) (by decide), h21_1, show signExtend12 (10 : BitVec 12) = BitVec.ofNat 64 10 by decide, bv64_add], h14, h15⟩ hP⟩
        hpf2 (hInv_mem 10 sL2 f2 (hmf2.trans hmf1).symm hInvL2)
      have hcsk1' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → k1.getReg r = s1.getReg r := fun r hr h1 h23 => (hcsk1 r hr h1).trans (hcs_f2 r hr h1 h23)
      obtain ⟨k2, rk2, hpk2, hmk2, hcsk2, hQk2⟩ := s8_exec_call4_addi hsl_c2 (by omega) (by have := hU.hM.hbPrimRaw; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hC1.q_mem
        ⟨hC2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hC2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsk1' .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcsk1' .x20 (by decide) (by decide) (by decide)).trans h20_1),
            h12.trans ((hcsk1' .x21 (by decide) (by decide) (by decide)).trans h21_1),
            by rw [h13, getReg_x0, BitVec.zero_add]; decide⟩ hP⟩
        hpk1 hQk1
      have hcsk2' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → k2.getReg r = s1.getReg r := fun r hr h1 h23 => (hcsk2 r hr h1).trans (hcsk1' r hr h1 h23)
      obtain ⟨k3, rk3, hpk3, hmk3, hcsk3, hQk3⟩ := s8_exec_lll_addi hsl_c3 (by omega) (by have := hU.hM.hbLLL; omega)
        ⟨by decide, by decide, by decide⟩ hC2.q_mem
        ⟨hC3.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
          hC3.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsk2' .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcsk2' .x20 (by decide) (by decide) (by decide)).trans h20_1),
            h12.trans ((hcsk2' .x21 (by decide) (by decide) (by decide)).trans h21_1),
            by rw [h13, hcsk2' .x21 (by decide) (by decide) (by decide), h21_1, show signExtend12 (10 : BitVec 12) = BitVec.ofNat 64 10 by decide, bv64_add], h14, h15⟩ hP⟩
        hpk2 hQk2
      have hcsk3' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → k3.getReg r = s1.getReg r := fun r hr h1 h23 => (hcsk3 r hr h1).trans (hcsk2' r hr h1 h23)
      obtain ⟨k4, rk4, hpk4, hmk4, hcsk4, hQk4⟩ := s8_exec_call4_10_add hsl_sr (by omega) (by have := hU.hM.hbSizeRedR; omega) hC3.q_mem
        ⟨hSR.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hSR.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsk3' .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcsk3' .x20 (by decide) (by decide) (by decide)).trans h20_1),
            by rw [h12, hcsk3' .x21 (by decide) (by decide) (by decide), h21_1, show signExtend12 (10 : BitVec 12) = BitVec.ofNat 64 10 by decide, bv64_add],
            by rw [h13, hcsk3' .x21 (by decide) (by decide) (by decide), h21_1, hcsk3' .x22 (by decide) (by decide) (by decide), h22_1, bv64_add]⟩ hP⟩
        hpk3 hQk3
      have hcsk4' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → k4.getReg r = s1.getReg r := fun r hr h1 h23 => (hcsk4 r hr h1).trans (hcsk3' r hr h1 h23)
      obtain ⟨k5, rk5, hpk5, hmk5, hcsk5, hQk5⟩ := s8_exec_call4_addi hsl_fn (by omega) (by have := hU.hM.hbPrimRaw; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hSR.q_mem
        ⟨hFin.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hFin.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsk4' .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcsk4' .x20 (by decide) (by decide) (by decide)).trans h20_1),
            h12.trans ((hcsk4' .x21 (by decide) (by decide) (by decide)).trans h21_1),
            by rw [h13, hcsk4' .x22 (by decide) (by decide) (by decide), h22_1, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
        hpk4 hQk4
      have rcore := (((((((((GuardedRunsLe.of_exact (rb0.thenDo rb1)).thenDo rL1).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).thenDo
        rL2).thenDo (GuardedRunsLe.of_exact (rf1.thenDo rf2))).thenDo rk1).thenDo rk2).thenDo rk3).thenDo rk4).thenDo rk5
      refine ⟨k5, rcore.mono (by omega) (by omega), hpk5,
        fun ad had hn => by
          rw [hmk5.rdW_eq had hn, hmk4.rdW_eq had hn, hmk3.rdW_eq had hn, hmk2.rdW_eq had hn, hmk1.rdW_eq had hn]
          have h1 : rdW f2 ad = rdW sL2 ad := by unfold rdW MachineState.getMem; rw [hmf2, hmf1]
          rw [h1, hmL2.rdW_eq had hn]
          have h2 : rdW e2 ad = rdW sL1 ad := by unfold rdW MachineState.getMem; rw [hme2_L1]
          rw [h2, hmL1.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmb1_p0],
        (hcsk5 .x18 (by decide) (by decide)).trans ((hcsk4' .x18 (by decide) (by decide) (by decide)).trans h18_1),
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcsk5 r hr h1).trans ((hcsk4' r hr h1 h23).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23)),
        hQk5⟩
  obtain ⟨sE, rbody, hpE, hmE, h18E, hcsE, hQE⟩ := hbody
  have hsaveE : ∀ i < 7, rdW sE (sb + OFF_S0_STK + 448 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi' => by
    rw [hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
    have : rdW p0 (sb + OFF_S0_STK + 448 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 448 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmp0]
    rw [this]; exact hsave1 i hi'
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := s8Epi6_spec hsl_epi mem (by decide) (by decide) hret hpE h18E hsaveE hcsE hra
  have hcy_ge : 25 ≤ cyTot := by
    by_cases hq16 : q ≤ 16
    · obtain ⟨_, _, _, h, _, _⟩ := C.fast hq16; omega
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := C.core (by omega); omega
  have rtot := ((GuardedRunsLe.of_exact (r1.thenDo rp0)).thenDo rbody).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hmE.rdW_eq had (by unfold S8WorkMod InRange at hn ⊢; omega)]
      have : rdW p0 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmp0]
      rw [this, hm1.rdW_eq had (by unfold S8WorkMod at hn; unfold InRange at hn ⊢; omega)],
    hcsf, C.hQ_mem sE sf hmf.symm hQE⟩

/-- Parametric contract for `fpS8Dual28Code` covering BOTH `2 ≤ q ≤ 16` and `17 ≤ q ≤ 28`. -/
structure S8DualContract (regions : MemoryRegions) (image : Image) (U : S8TopBases)
    (sb k a q cyTot : Nat) (P0 Qfinal : State → Prop) : Prop where
  hP0_mem : ∀ s1 s2, s1.mem = s2.mem → P0 s1 → P0 s2
  hQ_mem  : ∀ s1 s2, s1.mem = s2.mem → Qfinal s1 → Qfinal s2
  fast : q ≤ 16 → ∃ (Q1 : State → Prop) (c1 c2 : Nat), c1 + c2 + 50 ≤ cyTot ∧
    CallStep regions image sb U.M.bLLL 448 c1 P0 Q1
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + q) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
    CallStep regions image sb U.M.bDualRaw 448 c2 Q1 Qfinal
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 q)
  core : 17 ≤ q → ∃ (Inv : Nat → State → Prop) (Q1 Q2 Q3 : State → Prop)
      (cyL1 cyL2 cC1 cC2 cC3 cFin : Nat),
      (q - 16) * cyL1 + 6 * cyL2 + cC1 + cC2 + cC3 + cFin + 100 ≤ cyTot ∧
      (∀ t s1 s2, s1.mem = s2.mem → Inv t s1 → Inv t s2) ∧
      (∀ s, P0 s → Inv 0 s) ∧
      (∀ t < q - 16, ∃ (Qt : State → Prop) (c1 c2 : Nat), c1 + c2 + 16 ≤ cyL1 ∧
        CallStep regions image sb U.bUVec16P 448 c1 (Inv t) Qt
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + t) ∧ s.getReg .x13 = BitVec.ofNat 64 (q - t)) ∧
        CallStep regions image sb U.M.bSizeRedRng 448 c2 Qt (Inv (t + 1))
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + t) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + t + 1))) ∧
      (∀ t, q - 16 ≤ t → t < q - 10 → ∃ (Qt1 Qt2 : State → Prop) (c1 c2 c3 : Nat), c1 + c2 + c3 + 25 ≤ cyL2 ∧
        CallStep regions image sb U.M.bLLL 448 c1 (Inv t) Qt1
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + t) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + q) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
        CallStep regions image sb U.M.bPrimRaw 448 c2 Qt1 Qt2
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + t) ∧ s.getReg .x13 = BitVec.ofNat 64 (q - t)) ∧
        CallStep regions image sb U.M.bSizeRedRng 448 c3 Qt2 (Inv (t + 1))
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + t) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + t + 1))) ∧
      CallStep regions image sb U.M.bLLL 448 cC1 (Inv (q - 10)) Q1
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 (a + (q - 10)) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + q) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
      CallStep regions image sb U.M.bDualRaw 448 cC2 Q1 Q2
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 (a + (q - 10)) ∧ s.getReg .x13 = BitVec.ofNat 64 10) ∧
      CallStep regions image sb U.M.bLLL 448 cC3 Q2 Q3
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 (a + (q - 10)) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + q) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
      CallStep regions image sb U.M.bDualRaw 448 cFin Q3 Qfinal
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 q)

/-- **Verified Specification of `fpS8Dual28Code` (`97` instrs):** -/
theorem fpS8Dual28_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a q cyTot ret : Nat} {U : S8TopBases} {s0 : State} {P0 Qfinal : State → Prop}
    (hslice : SliceAt image myBase (fpS8Dual28Code myBase U))
    (hU : U.SlicesOk image) (hmy : myBase + 97 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (haq65 : a + q ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (C : S8DualContract regions image U sb k a q cyTot P0 Qfinal)
    (hP0 : ∀ s1, MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + 448) (sb + OFF_S0_STK + 504)) → P0 s1)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf cyTot cyTot ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 504) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Qfinal sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 97, t < (fpS8Dual28Code myBase U).length := fun t ht => by rw [fpS8Dual28Code_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 448) := hslice.of_subslice_eq (off := 0) (by rw [fpS8Dual28Code_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 89) (s8Epi6 448) := hslice.of_subslice_eq (off := 89) (by rw [fpS8Dual28Code_length]; decide) rfl
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12 hx13
  obtain ⟨p0, rp0, hpp0, hmp0, h5_p0, hrp0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hp1) hp1 (by decide)
  have h5_17 : p0.getReg .x5 = BitVec.ofNat 64 17 := by rw [h5_p0]; decide
  have hcs_p0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p0.getReg r = s1.getReg r := fun r hr _ => hrp0 r (s8m_cs_ne hr).1
  have hbody : ∃ sE : State, GuardedRunsLe regions image p0 sE (cyTot - 25) (cyTot - 25) ∧
      sE.pc = pcAt (myBase + 89) ∧
      MemExcept p0 sE (S8WorkMod sb 448) ∧
      sE.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        sE.getReg r = s0.getReg r) ∧
      Qfinal sE := by
    by_cases hq16 : q ≤ 16
    · obtain ⟨Q1, c1, c2, hcy_fast, hc1, hc2⟩ := C.fast hq16
      have hsl_f1 : SliceAt image (myBase + 16)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
          , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 16 + 6) U.M.bLLL)) ] :=
        hslice.of_subslice_eq (off := 16) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 16 + 6 = myBase + 22 by omega]; rfl)
      have hsl_f2 : SliceAt image (myBase + 23)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x22 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 23 + 4) U.M.bDualRaw)) ] :=
        hslice.of_subslice_eq (off := 23) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 23 + 4 = myBase + 27 by omega]; rfl)
      obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpp0) hpp0
        (by rw [hrp0 .x22 (by decide), h22_1, h5_17, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; omega)
      have hcs_b0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b0.getReg r = s1.getReg r := fun r hr h1 => (hrb0 r).trans (hcs_p0 r hr h1)
      obtain ⟨t1, rt1, hpt1, hmt1, hcst1, hQ1⟩ := s8_exec_lll_add hsl_f1 (by omega) (by have := hU.hM.hbLLL; omega) C.hP0_mem
        ⟨hc1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
          hc1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_b0 .x19 (by decide) (by decide)).trans h19_1),
            h11.trans ((hcs_b0 .x20 (by decide) (by decide)).trans h20_1),
            h12.trans ((hcs_b0 .x21 (by decide) (by decide)).trans h21_1),
            by rw [h13, hcs_b0 .x21 (by decide) (by decide), h21_1, hcs_b0 .x22 (by decide) (by decide), h22_1, bv64_add], h14, h15⟩ hP⟩
        hpb0 (C.hP0_mem s1 b0 (hmb0.trans hmp0).symm (hP0 s1 hm1))
      have hcs_t1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t1.getReg r = s1.getReg r := fun r hr h1 => (hcst1 r hr h1).trans (hcs_b0 r hr h1)
      obtain ⟨t2, rt2, hpt2, hmt2, hcst2, hQ2⟩ := s8_exec_call4_addi hsl_f2 (by omega) (by have := hU.hM.hbDualRaw; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc1.q_mem
        ⟨hc2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hc2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_t1 .x19 (by decide) (by decide)).trans h19_1),
            h11.trans ((hcs_t1 .x20 (by decide) (by decide)).trans h20_1),
            h12.trans ((hcs_t1 .x21 (by decide) (by decide)).trans h21_1),
            by rw [h13, hcs_t1 .x22 (by decide) (by decide), h22_1, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
        hpt1 hQ1
      obtain ⟨j1, rj1, hpj1, hmj1, hrj1⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpt2) hpt2
        (s8m_pcAt_jl myBase (fromIdx := 28) (toIdx := 89) (by decide) (by decide))
      have rfast := (((GuardedRunsLe.of_exact rb0).thenDo rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact rj1)
      refine ⟨j1, rfast.mono (by omega) (by omega), hpj1,
        fun ad had hn => by
          have : rdW j1 ad = rdW t2 ad := by unfold rdW MachineState.getMem; rw [hmj1]
          rw [this, hmt2.rdW_eq had hn, hmt1.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmb0],
        (hrj1 .x18).trans ((hcst2 .x18 (by decide) (by decide)).trans ((hcs_t1 .x18 (by decide) (by decide)).trans h18_1)),
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrj1 r).trans ((hcst2 r hr h1).trans ((hcs_t1 r hr h1).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23))),
        C.hQ_mem t2 j1 hmj1.symm hQ2⟩
    · have hq17 : 17 ≤ q := by omega
      obtain ⟨Inv, Q1, Q2, Q3, cyL1, cyL2, cC1, cC2, cC3, cFin, hcy_core, hInv_mem, hP0_Inv,
        hL1_step, hL2_step, hC1, hC2, hC3, hFin⟩ := C.core hq17
      obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpp0) hpp0
        (by rw [hrp0 .x22 (by decide), h22_1, h5_17, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
        (s8m_pcAt_br myBase (fromIdx := 15) (toIdx := 29) (by decide) (by decide))
      obtain ⟨b1, rb1, hpb1, hmb1, h23_b1, hrb1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpb0) hpb0 (by decide)
      have hmb1_p0 : b1.mem = p0.mem := hmb1.trans hmb0
      have hcs_b1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → b1.getReg r = s1.getReg r := fun r hr h1 h23 =>
        (hrb1 r h23).trans ((hrb0 r).trans (hcs_p0 r hr h1))
      have h23_0 : b1.getReg .x23 = BitVec.ofNat 64 0 := by rw [h23_b1]; decide
      -- Loop 1: t = 0 .. q - 16 (30..43)
      have hsl_l1a : SliceAt image (myBase + 32)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADD .x12 .x21 .x23), .base (.SUB .x13 .x22 .x23)
          , .base (.JAL .x1 (relJalOff (myBase + 32 + 4) U.bUVec16P)) ] :=
        hslice.of_subslice_eq (off := 32) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 32 + 4 = myBase + 36 by omega]; rfl)
      have hsl_l1b : SliceAt image (myBase + 37)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADD .x12 .x21 .x23), .base (.ADDI .x13 .x12 (1 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 37 + 4) U.M.bSizeRedRng)) ] :=
        hslice.of_subslice_eq (off := 37) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 37 + 4 = myBase + 41 by omega]; rfl)
      have hloop1 : ∀ t ≤ q - 16, ∃ st : State, GuardedRunsLe regions image b1 st (t * cyL1) (t * cyL1) ∧
          st.pc = pcAt (myBase + 30) ∧ st.getReg .x23 = BitVec.ofNat 64 t ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → st.getReg r = s1.getReg r) ∧
          MemExcept b1 st (S8WorkMod sb 448) ∧ Inv t st := by
        intro t
        induction t with
        | zero =>
          intro _; refine ⟨b1, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hpb1, h23_0, hcs_b1, MemExcept.refl _ _,
            hP0_Inv b1 (C.hP0_mem s1 b1 (hmb1_p0.trans hmp0).symm (hP0 s1 hm1))⟩
        | succ t ih =>
          intro ht
          obtain ⟨st, rt, hpt, h23t, hcst, hmt, hInvt⟩ := ih (by omega)
          obtain ⟨Qt, c1, c2, hc_le, hcall1, hcall2⟩ := hL1_step t (by omega)
          obtain ⟨a0, ra0, hpa0, hma0, h5_a0, hra0⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpt) hpt (by decide)
          have h5_q16 : a0.getReg .x5 = BitVec.ofNat 64 (q - 16) := by
            rw [h5_a0, hcst .x22 (by decide) (by decide) (by decide), h22_1]; exact bv64_sub_const (c := 16) (by omega) (by decide) (by omega)
          obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpa0) hpa0
            (by rw [h5_q16, hra0 .x23 (by decide), h23t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          have hcs_a1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a1.getReg r = st.getReg r := fun r hr _ => (hra1 r).trans (hra0 r (s8m_cs_ne hr).1)
          obtain ⟨sA, rA, hpA, hmA, hcsA, hQA⟩ := s8_exec_call4_add_sub hsl_l1a (by omega) (by have := hU.hbUVec16P; omega) (hInv_mem t)
            ⟨hcall1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
              hcall1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_a1 .x19 (by decide) (by decide)).trans ((hcst .x19 (by decide) (by decide) (by decide)).trans h19_1)),
                h11.trans ((hcs_a1 .x20 (by decide) (by decide)).trans ((hcst .x20 (by decide) (by decide) (by decide)).trans h20_1)),
                by rw [h12, hcs_a1 .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcs_a1 .x23 (by decide) (by decide), h23t, bv64_add],
                by rw [h13, hcs_a1 .x22 (by decide) (by decide), hcst .x22 (by decide) (by decide) (by decide), h22_1, hcs_a1 .x23 (by decide) (by decide), h23t]; exact bv64_sub_nat (by omega) (by omega)⟩ hP⟩
            hpa1 (hInv_mem t st a1 (hma1.trans hma0).symm hInvt)
          have hcsA' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = st.getReg r := fun r hr h1 => (hcsA r hr h1).trans (hcs_a1 r hr h1)
          obtain ⟨sB, rB, hpB, hmB, hcsB, hQB⟩ := s8_exec_call4_add_inc hsl_l1b (by omega) (by have := hU.hM.hbSizeRedR; omega) hcall1.q_mem
            ⟨hcall2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
              hcall2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsA' .x19 (by decide) (by decide)).trans ((hcst .x19 (by decide) (by decide) (by decide)).trans h19_1)),
                h11.trans ((hcsA' .x20 (by decide) (by decide)).trans ((hcst .x20 (by decide) (by decide) (by decide)).trans h20_1)),
                by rw [h12, hcsA' .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcsA' .x23 (by decide) (by decide), h23t, bv64_add],
                by rw [h13, hcsA' .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcsA' .x23 (by decide) (by decide), h23t, bv64_add, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]⟩ hP⟩
            hpA hQA
          obtain ⟨d1, rd1, hpd1, hmd1, h23_d1, hrd1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
            (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpB) hpB (by decide)
            ((hcsB .x23 (by decide) (by decide)).trans ((hcsA' .x23 (by decide) (by decide)).trans h23t)) (by decide)
          obtain ⟨d2, rd2, hpd2, hmd2, hrd2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpd1) hpd1
            (s8m_pcAt_jl myBase (fromIdx := 43) (toIdx := 30) (by decide) (by decide))
          have rstep := (((GuardedRunsLe.of_exact (ra0.thenDo ra1)).thenDo rA).thenDo rB).thenDo (GuardedRunsLe.of_exact (rd1.thenDo rd2))
          have hcy_s : t * cyL1 + (2 + (c1 + 5) + (c2 + 5) + 2) ≤ (t + 1) * cyL1 := by rw [Nat.add_mul, Nat.one_mul]; clear * - hc_le; omega
          refine ⟨d2, (rt.thenDo rstep).mono hcy_s hcy_s, hpd2, (hrd2 .x23).trans h23_d1,
            fun r hr h1 h23 => (hrd2 r).trans ((hrd1 r h23).trans ((hcsB r hr h1).trans ((hcsA' r hr h1).trans (hcst r hr h1 h23)))),
            fun ad had hn => by
              have : rdW d2 ad = rdW sB ad := by unfold rdW MachineState.getMem; rw [hmd2, hmd1]
              rw [this, hmB.rdW_eq had hn, hmA.rdW_eq had hn]; have : rdW a1 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hma1, hma0]
              rw [this, hmt.rdW_eq had hn],
            hInv_mem (t + 1) sB d2 (hmd2.trans hmd1).symm hQB⟩
      obtain ⟨sL1, rL1, hpL1, h23L1, hcsL1, hmL1, hInvL1⟩ := hloop1 (q - 16) le_rfl
      obtain ⟨e1, re1, hpe1, hme1, h5_e1, hre1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpL1) hpL1 (by decide)
      have h5_eq16 : e1.getReg .x5 = BitVec.ofNat 64 (q - 16) := by
        rw [h5_e1, hcsL1 .x22 (by decide) (by decide) (by decide), h22_1]; exact bv64_sub_const (c := 16) (by omega) (by decide) (by omega)
      obtain ⟨e2, re2, hpe2, hme2, hre2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpe1) hpe1
        (by rw [h5_eq16, hre1 .x23 (by decide), h23L1]) (s8m_pcAt_br myBase (fromIdx := 31) (toIdx := 44) (by decide) (by decide))
      have hme2_L1 : e2.mem = sL1.mem := hme2.trans hme1
      -- Loop 2: d = 0 .. 6, t = (q - 16) + d (44..64)
      have hsl_l2a : SliceAt image (myBase + 46)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADD .x12 .x21 .x23), .base (.ADD .x13 .x21 .x22)
          , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 46 + 6) U.M.bLLL)) ] :=
        hslice.of_subslice_eq (off := 46) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 46 + 6 = myBase + 52 by omega]; rfl)
      have hsl_l2b : SliceAt image (myBase + 53)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADD .x12 .x21 .x23), .base (.SUB .x13 .x22 .x23)
          , .base (.JAL .x1 (relJalOff (myBase + 53 + 4) U.M.bPrimRaw)) ] :=
        hslice.of_subslice_eq (off := 53) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 53 + 4 = myBase + 57 by omega]; rfl)
      have hsl_l2c : SliceAt image (myBase + 58)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADD .x12 .x21 .x23), .base (.ADDI .x13 .x12 (1 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 58 + 4) U.M.bSizeRedRng)) ] :=
        hslice.of_subslice_eq (off := 58) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 58 + 4 = myBase + 62 by omega]; rfl)
      have hloop2 : ∀ d ≤ 6, ∃ st : State, GuardedRunsLe regions image e2 st (d * cyL2) (d * cyL2) ∧
          st.pc = pcAt (myBase + 44) ∧ st.getReg .x23 = BitVec.ofNat 64 (q - 16 + d) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → st.getReg r = s1.getReg r) ∧
          MemExcept e2 st (S8WorkMod sb 448) ∧ Inv (q - 16 + d) st := by
        intro d
        induction d with
        | zero =>
          intro _; refine ⟨e2, by rw [Nat.zero_mul]; exact GuardedRunsLe.zero _ _ _, hpe2,
            by rw [Nat.add_zero]; exact (hre2 .x23).trans ((hre1 .x23 (by decide)).trans h23L1),
            fun r hr h1 h23 => (hre2 r).trans ((hre1 r (s8m_cs_ne hr).1).trans (hcsL1 r hr h1 h23)),
            MemExcept.refl _ _, by rw [Nat.add_zero]; exact hInv_mem (q - 16) sL1 e2 hme2_L1.symm hInvL1⟩
        | succ d ih =>
          intro hd
          obtain ⟨st, rt, hpt, h23t, hcst, hmt, hInvt⟩ := ih (by omega)
          set t := q - 16 + d
          obtain ⟨Qt1, Qt2, c1, c2, c3, hc_le, hcall1, hcall2, hcall3⟩ := hL2_step t (by omega) (by omega)
          obtain ⟨a0, ra0, hpa0, hma0, h5_a0, hra0⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpt) hpt (by decide)
          have h5_q10 : a0.getReg .x5 = BitVec.ofNat 64 (q - 10) := by
            rw [h5_a0, hcst .x22 (by decide) (by decide) (by decide), h22_1]; exact bv64_sub_const (c := 10) (by omega) (by decide) (by omega)
          obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpa0) hpa0
            (by rw [h5_q10, hra0 .x23 (by decide), h23t, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          have hcs_a1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a1.getReg r = st.getReg r := fun r hr _ => (hra1 r).trans (hra0 r (s8m_cs_ne hr).1)
          obtain ⟨sA, rA, hpA, hmA, hcsA, hQA⟩ := s8_exec_lll_add2 hsl_l2a (by omega) (by have := hU.hM.hbLLL; omega) (hInv_mem t)
            ⟨hcall1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
              hcall1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_a1 .x19 (by decide) (by decide)).trans ((hcst .x19 (by decide) (by decide) (by decide)).trans h19_1)),
                h11.trans ((hcs_a1 .x20 (by decide) (by decide)).trans ((hcst .x20 (by decide) (by decide) (by decide)).trans h20_1)),
                by rw [h12, hcs_a1 .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcs_a1 .x23 (by decide) (by decide), h23t, bv64_add],
                by rw [h13, hcs_a1 .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcs_a1 .x22 (by decide) (by decide), hcst .x22 (by decide) (by decide) (by decide), h22_1, bv64_add], h14, h15⟩ hP⟩
            hpa1 (hInv_mem t st a1 (hma1.trans hma0).symm hInvt)
          have hcsA' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sA.getReg r = st.getReg r := fun r hr h1 => (hcsA r hr h1).trans (hcs_a1 r hr h1)
          obtain ⟨sB, rB, hpB, hmB, hcsB, hQB⟩ := s8_exec_call4_add_sub hsl_l2b (by omega) (by have := hU.hM.hbPrimRaw; omega) hcall1.q_mem
            ⟨hcall2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
              hcall2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsA' .x19 (by decide) (by decide)).trans ((hcst .x19 (by decide) (by decide) (by decide)).trans h19_1)),
                h11.trans ((hcsA' .x20 (by decide) (by decide)).trans ((hcst .x20 (by decide) (by decide) (by decide)).trans h20_1)),
                by rw [h12, hcsA' .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcsA' .x23 (by decide) (by decide), h23t, bv64_add],
                by rw [h13, hcsA' .x22 (by decide) (by decide), hcst .x22 (by decide) (by decide) (by decide), h22_1, hcsA' .x23 (by decide) (by decide), h23t]; exact bv64_sub_nat (by omega) (by omega)⟩ hP⟩
            hpA hQA
          have hcsB' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sB.getReg r = st.getReg r := fun r hr h1 => (hcsB r hr h1).trans (hcsA' r hr h1)
          obtain ⟨sC, rC, hpC, hmC, hcsC, hQC⟩ := s8_exec_call4_add_inc hsl_l2c (by omega) (by have := hU.hM.hbSizeRedR; omega) hcall2.q_mem
            ⟨hcall3.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
              hcall3.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsB' .x19 (by decide) (by decide)).trans ((hcst .x19 (by decide) (by decide) (by decide)).trans h19_1)),
                h11.trans ((hcsB' .x20 (by decide) (by decide)).trans ((hcst .x20 (by decide) (by decide) (by decide)).trans h20_1)),
                by rw [h12, hcsB' .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcsB' .x23 (by decide) (by decide), h23t, bv64_add],
                by rw [h13, hcsB' .x21 (by decide) (by decide), hcst .x21 (by decide) (by decide) (by decide), h21_1, hcsB' .x23 (by decide) (by decide), h23t, bv64_add, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, bv64_add]⟩ hP⟩
            hpB hQB
          obtain ⟨d1, rd1, hpd1, hmd1, h23_d1, hrd1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
            (fetch_of_slice hslice (k := 63) (hfl 63 (by decide)) hpC) hpC (by decide)
            ((hcsC .x23 (by decide) (by decide)).trans ((hcsB' .x23 (by decide) (by decide)).trans h23t)) (by decide)
          obtain ⟨d2, rd2, hpd2, hmd2, hrd2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 64) (hfl 64 (by decide)) hpd1) hpd1
            (s8m_pcAt_jl myBase (fromIdx := 64) (toIdx := 44) (by decide) (by decide))
          have rstep := ((((GuardedRunsLe.of_exact (ra0.thenDo ra1)).thenDo rA).thenDo rB).thenDo rC).thenDo (GuardedRunsLe.of_exact (rd1.thenDo rd2))
          have hcy_s : d * cyL2 + (2 + (c1 + 7) + (c2 + 5) + (c3 + 5) + 2) ≤ (d + 1) * cyL2 := by rw [Nat.add_mul, Nat.one_mul]; clear * - hc_le; omega
          refine ⟨d2, (rt.thenDo rstep).mono hcy_s hcy_s, hpd2, by rw [hrd2 .x23, h23_d1]; congr 1,
            fun r hr h1 h23 => (hrd2 r).trans ((hrd1 r h23).trans ((hcsC r hr h1).trans ((hcsB' r hr h1).trans (hcst r hr h1 h23)))),
            fun ad had hn => by
              have : rdW d2 ad = rdW sC ad := by unfold rdW MachineState.getMem; rw [hmd2, hmd1]
              rw [this, hmC.rdW_eq had hn, hmB.rdW_eq had hn, hmA.rdW_eq had hn]; have : rdW a1 ad = rdW st ad := by unfold rdW MachineState.getMem; rw [hma1, hma0]
              rw [this, hmt.rdW_eq had hn],
            by rw [show q - 16 + (d + 1) = t + 1 by omega]; exact hInv_mem (t + 1) sC d2 (hmd2.trans hmd1).symm hQC⟩
      obtain ⟨sL2, rL2, hpL2, h23L2, hcsL2, hmL2, hInvL2⟩ := hloop2 6 le_rfl
      rw [show q - 16 + 6 = q - 10 by omega] at h23L2 hInvL2
      obtain ⟨f1, rf1, hpf1, hmf1, h5_f1, hrf1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpL2) hpL2 (by decide)
      have h5_eq10 : f1.getReg .x5 = BitVec.ofNat 64 (q - 10) := by
        rw [h5_f1, hcsL2 .x22 (by decide) (by decide) (by decide), h22_1]; exact bv64_sub_const (c := 10) (by omega) (by decide) (by omega)
      obtain ⟨f2, rf2, hpf2, hmf2, hrf2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpf1) hpf1
        (by rw [h5_eq10, hrf1 .x23 (by decide), h23L2]) (s8m_pcAt_br myBase (fromIdx := 45) (toIdx := 65) (by decide) (by decide))
      have h23_f2 : f2.getReg .x23 = BitVec.ofNat 64 (q - 10) := (hrf2 .x23).trans ((hrf1 .x23 (by decide)).trans h23L2)
      have hcs_f2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → f2.getReg r = s1.getReg r := fun r hr h1 h23 =>
        (hrf2 r).trans ((hrf1 r (s8m_cs_ne hr).1).trans (hcsL2 r hr h1 h23))
      -- Core-10 tail [65..88]: 4 straight-line calls
      have hsl_c1 : SliceAt image (myBase + 65)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADD .x12 .x21 .x23), .base (.ADD .x13 .x21 .x22)
          , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 65 + 6) U.M.bLLL)) ] :=
        hslice.of_subslice_eq (off := 65) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 65 + 6 = myBase + 71 by omega]; rfl)
      have hsl_c2 : SliceAt image (myBase + 72)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADD .x12 .x21 .x23), .base (.ADDI .x13 .x0 (10 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 72 + 4) U.M.bDualRaw)) ] :=
        hslice.of_subslice_eq (off := 72) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 72 + 4 = myBase + 76 by omega]; rfl)
      have hsl_c3 : SliceAt image (myBase + 77)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADD .x12 .x21 .x23), .base (.ADD .x13 .x21 .x22)
          , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 77 + 6) U.M.bLLL)) ] :=
        hslice.of_subslice_eq (off := 77) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 77 + 6 = myBase + 83 by omega]; rfl)
      have hsl_fn : SliceAt image (myBase + 84)
          [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
          , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x22 (0 : BitVec 12))
          , .base (.JAL .x1 (relJalOff (myBase + 84 + 4) U.M.bDualRaw)) ] :=
        hslice.of_subslice_eq (off := 84) (by rw [fpS8Dual28Code_length]; simp only [List.length_cons, List.length_nil]; decide)
          (by rw [show myBase + 84 + 4 = myBase + 88 by omega]; rfl)
      obtain ⟨k1, rk1, hpk1, hmk1, hcsk1, hQk1⟩ := s8_exec_lll_add2 hsl_c1 (by omega) (by have := hU.hM.hbLLL; omega) (hInv_mem (q - 10))
        ⟨hC1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
          hC1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs_f2 .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcs_f2 .x20 (by decide) (by decide) (by decide)).trans h20_1),
            by rw [h12, hcs_f2 .x21 (by decide) (by decide) (by decide), h21_1, h23_f2, bv64_add],
            by rw [h13, hcs_f2 .x21 (by decide) (by decide) (by decide), h21_1, hcs_f2 .x22 (by decide) (by decide) (by decide), h22_1, bv64_add], h14, h15⟩ hP⟩
        hpf2 (hInv_mem (q - 10) sL2 f2 (hmf2.trans hmf1).symm hInvL2)
      have hcsk1' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → k1.getReg r = s1.getReg r := fun r hr h1 h23 => (hcsk1 r hr h1).trans (hcs_f2 r hr h1 h23)
      have h23_k1 : k1.getReg .x23 = BitVec.ofNat 64 (q - 10) := (hcsk1 .x23 (by decide) (by decide)).trans h23_f2
      obtain ⟨k2, rk2, hpk2, hmk2, hcsk2, hQk2⟩ := s8_exec_call4_add_li hsl_c2 (by omega) (by have := hU.hM.hbDualRaw; omega) hC1.q_mem
        ⟨hC2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hC2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsk1' .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcsk1' .x20 (by decide) (by decide) (by decide)).trans h20_1),
            by rw [h12, hcsk1' .x21 (by decide) (by decide) (by decide), h21_1, h23_k1, bv64_add],
            by rw [h13]; decide⟩ hP⟩
        hpk1 hQk1
      have hcsk2' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → k2.getReg r = s1.getReg r := fun r hr h1 h23 => (hcsk2 r hr h1).trans (hcsk1' r hr h1 h23)
      have h23_k2 : k2.getReg .x23 = BitVec.ofNat 64 (q - 10) := (hcsk2 .x23 (by decide) (by decide)).trans h23_k1
      obtain ⟨k3, rk3, hpk3, hmk3, hcsk3, hQk3⟩ := s8_exec_lll_add2 hsl_c3 (by omega) (by have := hU.hM.hbLLL; omega) hC2.q_mem
        ⟨hC3.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
          hC3.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsk2' .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcsk2' .x20 (by decide) (by decide) (by decide)).trans h20_1),
            by rw [h12, hcsk2' .x21 (by decide) (by decide) (by decide), h21_1, h23_k2, bv64_add],
            by rw [h13, hcsk2' .x21 (by decide) (by decide) (by decide), h21_1, hcsk2' .x22 (by decide) (by decide) (by decide), h22_1, bv64_add], h14, h15⟩ hP⟩
        hpk2 hQk2
      have hcsk3' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → k3.getReg r = s1.getReg r := fun r hr h1 h23 => (hcsk3 r hr h1).trans (hcsk2' r hr h1 h23)
      obtain ⟨k4, rk4, hpk4, hmk4, hcsk4, hQk4⟩ := s8_exec_call4_addi hsl_fn (by omega) (by have := hU.hM.hbDualRaw; omega)
        ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hC3.q_mem
        ⟨hFin.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
          hFin.run s rt' hrt hpc' hra' ⟨h10.trans ((hcsk3' .x19 (by decide) (by decide) (by decide)).trans h19_1),
            h11.trans ((hcsk3' .x20 (by decide) (by decide) (by decide)).trans h20_1),
            h12.trans ((hcsk3' .x21 (by decide) (by decide) (by decide)).trans h21_1),
            by rw [h13, hcsk3' .x22 (by decide) (by decide) (by decide), h22_1, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
        hpk3 hQk3
      have rcore := ((((((((GuardedRunsLe.of_exact (rb0.thenDo rb1)).thenDo rL1).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).thenDo
        rL2).thenDo (GuardedRunsLe.of_exact (rf1.thenDo rf2))).thenDo rk1).thenDo rk2).thenDo rk3).thenDo rk4
      refine ⟨k4, rcore.mono (by omega) (by omega), hpk4,
        fun ad had hn => by
          rw [hmk4.rdW_eq had hn, hmk3.rdW_eq had hn, hmk2.rdW_eq had hn, hmk1.rdW_eq had hn]
          have h1 : rdW f2 ad = rdW sL2 ad := by unfold rdW MachineState.getMem; rw [hmf2, hmf1]
          rw [h1, hmL2.rdW_eq had hn]
          have h2 : rdW e2 ad = rdW sL1 ad := by unfold rdW MachineState.getMem; rw [hme2_L1]
          rw [h2, hmL1.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmb1_p0],
        (hcsk4 .x18 (by decide) (by decide)).trans ((hcsk3' .x18 (by decide) (by decide) (by decide)).trans h18_1),
        fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcsk4 r hr h1).trans ((hcsk3' r hr h1 h23).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23)),
        hQk4⟩
  obtain ⟨sE, rbody, hpE, hmE, h18E, hcsE, hQE⟩ := hbody
  have hsaveE : ∀ i < 7, rdW sE (sb + OFF_S0_STK + 448 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi' => by
    rw [hmE.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
    have : rdW p0 (sb + OFF_S0_STK + 448 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 448 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmp0]
    rw [this]; exact hsave1 i hi'
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := s8Epi6_spec hsl_epi mem (by decide) (by decide) hret hpE h18E hsaveE hcsE hra
  have hcy_ge : 25 ≤ cyTot := by
    by_cases hq16 : q ≤ 16
    · obtain ⟨_, _, _, h, _, _⟩ := C.fast hq16; omega
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := C.core (by omega); omega
  have rtot := ((GuardedRunsLe.of_exact (r1.thenDo rp0)).thenDo rbody).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW sE ad := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hmE.rdW_eq had (by unfold S8WorkMod InRange at hn ⊢; omega)]
      have : rdW p0 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmp0]
      rw [this, hm1.rdW_eq had (by unfold S8WorkMod at hn; unfold InRange at hn ⊢; omega)],
    hcsf, C.hQ_mem sE sf hmf.symm hQE⟩

end Submission.Step0
