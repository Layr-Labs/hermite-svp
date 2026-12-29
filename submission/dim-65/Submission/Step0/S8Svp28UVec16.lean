import Submission.Step0.S8Svp28Mid

/-!
# `S8` Inner `UVec-DBKZ(16, T_pre = 2)` Dual-Mirror & Primal-First Engines (`S8Svp28UVec16`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, preserving ALL `IsCalleeSaved`, using save frame `[sb + OFF_S0_STK + 384, +56)`:
1. **`fpUVec16DualCode`** (`62` instrs): `T_pre = 2` dual-mirror `UVec-DBKZ(16)` on `[a, a + n)` (`17 ≤ n ≤ 28`).
2. **`fpUVec16PrimalCode`** (`62` instrs): `T_pre = 2` primal-first `UVec-DBKZ(16)` on `[a, a + n)` (`17 ≤ n ≤ 28`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

/-- Relocatable `T_pre = 2` dual-mirror `UVec-DBKZ(16)` on `[a, a + n)` (`64` instrs, save frame `[384..440)`):
initial `fpLLLRange(a, a+n)`, 2 tours of `(fpSweepDual16 + fpSweepPrimal16)`, final `fpLLLRange + fpDualSvpRaw` on `[a+n-16, a+n)`.
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = n` (`17 ≤ n ≤ 28`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpUVec16DualCode (myBase : Nat) (M : S8MidBases) : List Instruction :=
  s8Pro6 384 ++
  [ .base (.ADDI .x23 .x22 (BitVec.ofInt 12 (-16)))                -- 14: cnt = n - 16
  -- Initial fpLLLRange(sb, k, a, a+n, 0, 0) [15..22]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 15
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 16
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 17
  , .base (.ADD  .x13 .x21 .x22)                                   -- 18: a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 19
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 20
  , .base (.JAL  .x1  (relJalOff (myBase + 21) M.bLLL))            -- 21
  -- Tour 0: Dual sweep [22..26] + Primal sweep [27..31]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 22
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 23
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 24
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 25
  , .base (.JAL  .x1  (relJalOff (myBase + 26) M.bSweepD16))       -- 26
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 27
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 28
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 29
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 30
  , .base (.JAL  .x1  (relJalOff (myBase + 31) M.bSweepP16))       -- 31
  -- Tour 1: Dual sweep [32..36] + Primal sweep [37..41]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 32
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 33
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 34
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 35
  , .base (.JAL  .x1  (relJalOff (myBase + 36) M.bSweepD16))       -- 36
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 37
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 38
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 39
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 40
  , .base (.JAL  .x1  (relJalOff (myBase + 41) M.bSweepP16))       -- 41
  -- Final Dual(a + cnt, 16): fpLLLRange(a, a+n) [42..48] + fpDualSvpRaw [49..53] + fpLLLRange(a, a+n) [54..60]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 42
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 43
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 44: a
  , .base (.ADD  .x13 .x21 .x22)                                   -- 45: a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 46
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 47
  , .base (.JAL  .x1  (relJalOff (myBase + 48) M.bLLL))            -- 48
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 49
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 50
  , .base (.ADD  .x12 .x21 .x23)                                   -- 51: a + cnt
  , .base (.ADDI .x13 .x0  (16 : BitVec 12))                       -- 52: 16
  , .base (.JAL  .x1  (relJalOff (myBase + 53) M.bDualRaw))        -- 53
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 54
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 55
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 56: a
  , .base (.ADD  .x13 .x21 .x22)                                   -- 57: a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 58
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 59
  , .base (.JAL  .x1  (relJalOff (myBase + 60) M.bLLL))            -- 60
  ] ++ s8Epi6 384

theorem fpUVec16DualCode_length (myBase : Nat) (M : S8MidBases) :
    (fpUVec16DualCode myBase M).length = 69 := rfl

/-- Relocatable `T_pre = 2` primal-first `UVec-DBKZ(16)` on `[a, a + n)` (`62` instrs, save frame `[384..440)`):
initial `fpLLLRange(a, a+n)`, 2 tours of `(fpSweepPrimal16 + fpSweepDual16)`, final `fpLLLRange + fpPrimalSvpRaw` on `[a, a+16)`.
Args: `x10 = sb`, `x11 = k`, `x12 = a`, `x13 = n` (`17 ≤ n ≤ 28`), `x1 = pcAt ret`. Preserves ALL `IsCalleeSaved`. -/
def fpUVec16PrimalCode (myBase : Nat) (M : S8MidBases) : List Instruction :=
  s8Pro6 384 ++
  [ .base (.ADDI .x23 .x22 (BitVec.ofInt 12 (-16)))                -- 14: cnt = n - 16
  -- Initial fpLLLRange(sb, k, a, a+n, 0, 0) [15..21]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 15
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 16
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 17
  , .base (.ADD  .x13 .x21 .x22)                                   -- 18: a + n
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 19
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 20
  , .base (.JAL  .x1  (relJalOff (myBase + 21) M.bLLL))            -- 21
  -- Tour 0: Primal sweep [22..26] + Dual sweep [27..31]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 22
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 23
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 24
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 25
  , .base (.JAL  .x1  (relJalOff (myBase + 26) M.bSweepP16))       -- 26
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 27
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 28
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 29
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 30
  , .base (.JAL  .x1  (relJalOff (myBase + 31) M.bSweepD16))       -- 31
  -- Tour 1: Primal sweep [32..36] + Dual sweep [37..41]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 32
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 33
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 34
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 35
  , .base (.JAL  .x1  (relJalOff (myBase + 36) M.bSweepP16))       -- 36
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 37
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 38
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 39
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 40
  , .base (.JAL  .x1  (relJalOff (myBase + 41) M.bSweepD16))       -- 41
  -- Final Primal(a, 16): fpLLLRange [42..48] + fpPrimalSvpRaw [49..53]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 42
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 43
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 44: a
  , .base (.ADDI .x13 .x21 (16 : BitVec 12))                       -- 45: a + 16
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 46
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 47
  , .base (.JAL  .x1  (relJalOff (myBase + 48) M.bLLL))            -- 48
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 49
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 50
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                        -- 51: a
  , .base (.ADDI .x13 .x0  (16 : BitVec 12))                       -- 52: 16
  , .base (.JAL  .x1  (relJalOff (myBase + 53) M.bPrimRaw))        -- 53
  ] ++ s8Epi6 384

theorem fpUVec16PrimalCode_length (myBase : Nat) (M : S8MidBases) :
    (fpUVec16PrimalCode myBase M).length = 62 := rfl


private theorem bv64_sub_16 {n : Nat} (hn16 : 16 ≤ n) (hn64 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (BitVec.ofInt 12 (-16)) = BitVec.ofNat 64 (n - 16) := by
  have hse : signExtend12 (BitVec.ofInt 12 (-16)) = BitVec.ofNat 64 (2 ^ 64 - 16) := by decide
  rw [hse, bv64_add]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : (n + (2 ^ 64 - 16)) = (n - 16) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right]

/-- **Verified Specification of `fpUVec16DualCode` (`69` instrs):** -/
theorem fpUVec16Dual_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a n c0 c1 c2 c3 c4 c5 c6 c7 ret : Nat} {M : S8MidBases} {s0 : State}
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : State → Prop}
    (hslice : SliceAt image myBase (fpUVec16DualCode myBase M))
    (hM : M.SlicesOk image) (hmy : myBase + 69 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hn17 : 17 ≤ n) (han65 : a + n ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hP0_mem : ∀ s1 s2, s1.mem = s2.mem → P0 s1 → P0 s2)
    (hP0 : ∀ s1, MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + 384) (sb + OFF_S0_STK + 440)) → P0 s1)
    (hc0 : CallStep regions image sb M.bLLL 384 c0 P0 P1
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hc1 : CallStep regions image sb M.bSweepD16 384 c1 P1 P2
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)))
    (hc2 : CallStep regions image sb M.bSweepP16 384 c2 P2 P3
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)))
    (hc3 : CallStep regions image sb M.bSweepD16 384 c3 P3 P4
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)))
    (hc4 : CallStep regions image sb M.bSweepP16 384 c4 P4 P5
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)))
    (hc5 : CallStep regions image sb M.bLLL 384 c5 P5 P6
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hc6 : CallStep regions image sb M.bDualRaw 384 c6 P6 P7
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 (a + (n - 16)) ∧ s.getReg .x13 = BitVec.ofNat 64 16))
    (hc7 : CallStep regions image sb M.bLLL 384 c7 P7 P8
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 n) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 77) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 77) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 440) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      P8 sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 69, t < (fpUVec16DualCode myBase M).length := fun t ht => by rw [fpUVec16DualCode_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 384) := hslice.of_subslice_eq (off := 0) (by rw [fpUVec16DualCode_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 61) (s8Epi6 384) := hslice.of_subslice_eq (off := 61) (by rw [fpUVec16DualCode_length]; decide) rfl
  have hsl0 : SliceAt image (myBase + 15)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 15 + 6) M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 15) (by rw [fpUVec16DualCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 15 + 6 = myBase + 21 by omega]; rfl)
  have hsl1 : SliceAt image (myBase + 22)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 22 + 4) M.bSweepD16)) ] :=
    hslice.of_subslice_eq (off := 22) (by rw [fpUVec16DualCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 22 + 4 = myBase + 26 by omega]; rfl)
  have hsl2 : SliceAt image (myBase + 27)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 27 + 4) M.bSweepP16)) ] :=
    hslice.of_subslice_eq (off := 27) (by rw [fpUVec16DualCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 27 + 4 = myBase + 31 by omega]; rfl)
  have hsl3 : SliceAt image (myBase + 32)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 32 + 4) M.bSweepD16)) ] :=
    hslice.of_subslice_eq (off := 32) (by rw [fpUVec16DualCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 32 + 4 = myBase + 36 by omega]; rfl)
  have hsl4 : SliceAt image (myBase + 37)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 37 + 4) M.bSweepP16)) ] :=
    hslice.of_subslice_eq (off := 37) (by rw [fpUVec16DualCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 37 + 4 = myBase + 41 by omega]; rfl)
  have hsl5 : SliceAt image (myBase + 42)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 42 + 6) M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 42) (by rw [fpUVec16DualCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 42 + 6 = myBase + 48 by omega]; rfl)
  have hsl6 : SliceAt image (myBase + 49)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADD .x12 .x21 .x23), .base (.ADDI .x13 .x0 (16 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 49 + 4) M.bDualRaw)) ] :=
    hslice.of_subslice_eq (off := 49) (by rw [fpUVec16DualCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 49 + 4 = myBase + 53 by omega]; rfl)
  have hsl7 : SliceAt image (myBase + 54)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 54 + 6) M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 54) (by rw [fpUVec16DualCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 54 + 6 = myBase + 60 by omega]; rfl)
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12 hx13
  obtain ⟨u1, ru1, hpu1, hmu1, h23_u1, hru1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hp1) hp1 (by decide)
  have h18_u : u1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) := (hru1 .x18 (by decide)).trans h18_1
  have h19_u : u1.getReg .x19 = BitVec.ofNat 64 sb := (hru1 .x19 (by decide)).trans h19_1
  have h20_u : u1.getReg .x20 = BitVec.ofNat 64 k := (hru1 .x20 (by decide)).trans h20_1
  have h21_u : u1.getReg .x21 = BitVec.ofNat 64 a := (hru1 .x21 (by decide)).trans h21_1
  have h22_u : u1.getReg .x22 = BitVec.ofNat 64 n := (hru1 .x22 (by decide)).trans h22_1
  have h23_u : u1.getReg .x23 = BitVec.ofNat 64 (n - 16) := by rw [h23_u1, h22_1]; exact bv64_sub_16 (by omega) (by omega)
  obtain ⟨t1, rt1, hpt1, hmt1, hcst1, hQ1⟩ := s8_exec_lll_add hsl0 (by omega) (by have := hM.hbLLL; omega) hP0_mem
    ⟨hc0.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
      hc0.run s rt' hrt hpc' hra' ⟨h10.trans h19_u, h11.trans h20_u, h12.trans h21_u, by rw [h13, h21_u, h22_u, bv64_add], h14, h15⟩ hP⟩
    hpu1 (hP0_mem s1 u1 hmu1.symm (hP0 s1 hm1))
  obtain ⟨t2, rt2, hpt2, hmt2, hcst2, hQ2⟩ := s8_exec_call4_addi hsl1 (by omega) (by have := hM.hbSweepD16; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc0.q_mem
    ⟨hc1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcst1 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcst1 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcst1 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcst1 .x23 (by decide) (by decide), h23_u, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
    hpt1 hQ1
  have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t2.getReg r = u1.getReg r := fun r hr h1 => (hcst2 r hr h1).trans (hcst1 r hr h1)
  obtain ⟨t3, rt3, hpt3, hmt3, hcst3, hQ3⟩ := s8_exec_call4_addi hsl2 (by omega) (by have := hM.hbSweepP16; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc1.q_mem
    ⟨hc2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs2 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs2 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs2 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs2 .x23 (by decide) (by decide), h23_u, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
    hpt2 hQ2
  have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t3.getReg r = u1.getReg r := fun r hr h1 => (hcst3 r hr h1).trans (hcs2 r hr h1)
  obtain ⟨t4, rt4, hpt4, hmt4, hcst4, hQ4⟩ := s8_exec_call4_addi hsl3 (by omega) (by have := hM.hbSweepD16; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc2.q_mem
    ⟨hc3.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc3.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs3 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs3 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs3 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs3 .x23 (by decide) (by decide), h23_u, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
    hpt3 hQ3
  have hcs4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = u1.getReg r := fun r hr h1 => (hcst4 r hr h1).trans (hcs3 r hr h1)
  obtain ⟨t5, rt5, hpt5, hmt5, hcst5, hQ5⟩ := s8_exec_call4_addi hsl4 (by omega) (by have := hM.hbSweepP16; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc3.q_mem
    ⟨hc4.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc4.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs4 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs4 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs4 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs4 .x23 (by decide) (by decide), h23_u, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
    hpt4 hQ4
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t5.getReg r = u1.getReg r := fun r hr h1 => (hcst5 r hr h1).trans (hcs4 r hr h1)
  obtain ⟨t6, rt6, hpt6, hmt6, hcst6, hQ6⟩ := s8_exec_lll_add hsl5 (by omega) (by have := hM.hbLLL; omega) hc4.q_mem
    ⟨hc5.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
      hc5.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs5 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs5 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs5 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs5 .x21 (by decide) (by decide), h21_u, hcs5 .x22 (by decide) (by decide), h22_u, bv64_add], h14, h15⟩ hP⟩
    hpt5 hQ5
  have hcs6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t6.getReg r = u1.getReg r := fun r hr h1 => (hcst6 r hr h1).trans (hcs5 r hr h1)
  obtain ⟨t7, rt7, hpt7, hmt7, hcst7, hQ7⟩ := s8_exec_call4_add_li hsl6 (by omega) (by have := hM.hbDualRaw; omega) hc5.q_mem
    ⟨hc6.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc6.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs6 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs6 .x20 (by decide) (by decide)).trans h20_u),
        by rw [h12, hcs6 .x21 (by decide) (by decide), h21_u, hcs6 .x23 (by decide) (by decide), h23_u, bv64_add],
        by rw [h13]; decide⟩ hP⟩
    hpt6 hQ6
  have hcs7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t7.getReg r = u1.getReg r := fun r hr h1 => (hcst7 r hr h1).trans (hcs6 r hr h1)
  obtain ⟨t8, rt8, hpt8, hmt8, hcst8, hQ8⟩ := s8_exec_lll_add hsl7 (by omega) (by have := hM.hbLLL; omega) hc6.q_mem
    ⟨hc7.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
      hc7.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs7 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs7 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs7 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs7 .x21 (by decide) (by decide), h21_u, hcs7 .x22 (by decide) (by decide), h22_u, bv64_add], h14, h15⟩ hP⟩
    hpt7 hQ7
  have hcs8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t8.getReg r = u1.getReg r := fun r hr h1 => (hcst8 r hr h1).trans (hcs7 r hr h1)
  have hmem8 : MemExcept u1 t8 (S8WorkMod sb 384) := fun ad had hn => by
    rw [hmt8.rdW_eq had hn, hmt7.rdW_eq had hn, hmt6.rdW_eq had hn, hmt5.rdW_eq had hn, hmt4.rdW_eq had hn,
        hmt3.rdW_eq had hn, hmt2.rdW_eq had hn, hmt1.rdW_eq had hn]
  have hsave8 : ∀ i < 7, rdW t8 (sb + OFF_S0_STK + 384 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi' => by
    rw [hmem8.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
    have : rdW u1 (sb + OFF_S0_STK + 384 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 384 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmu1]
    rw [this]; exact hsave1 i hi'
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := s8Epi6_spec hsl_epi mem (by decide) (by decide) hret hpt8
    ((hcs8 .x18 (by decide) (by decide)).trans h18_u) hsave8
    (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs8 r hr h1).trans ((hru1 r h23).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23))) hra
  have rtot := (((((((((GuardedRunsLe.of_exact (r1.thenDo ru1)).thenDo rt1).thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW t8 ad := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hmem8.rdW_eq had (by unfold S8WorkMod InRange at hn ⊢; omega)]
      have : rdW u1 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmu1]
      rw [this, hm1.rdW_eq had (by unfold S8WorkMod at hn; unfold InRange at hn ⊢; omega)],
    hcsf, hc7.q_mem t8 sf hmf.symm hQ8⟩

/-- **Verified Specification of `fpUVec16PrimalCode` (`62` instrs):** -/
theorem fpUVec16Primal_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a n c0 c1 c2 c3 c4 c5 c6 ret : Nat} {M : S8MidBases} {s0 : State}
    {P0 P1 P2 P3 P4 P5 P6 P7 : State → Prop}
    (hslice : SliceAt image myBase (fpUVec16PrimalCode myBase M))
    (hM : M.SlicesOk image) (hmy : myBase + 62 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hn17 : 17 ≤ n) (han65 : a + n ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hP0_mem : ∀ s1 s2, s1.mem = s2.mem → P0 s1 → P0 s2)
    (hP0 : ∀ s1, MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + 384) (sb + OFF_S0_STK + 440)) → P0 s1)
    (hc0 : CallStep regions image sb M.bLLL 384 c0 P0 P1
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hc1 : CallStep regions image sb M.bSweepP16 384 c1 P1 P2
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)))
    (hc2 : CallStep regions image sb M.bSweepD16 384 c2 P2 P3
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)))
    (hc3 : CallStep regions image sb M.bSweepP16 384 c3 P3 P4
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)))
    (hc4 : CallStep regions image sb M.bSweepD16 384 c4 P4 P5
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)))
    (hc5 : CallStep regions image sb M.bLLL 384 c5 P5 P6
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + 16) ∧ s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64))
    (hc6 : CallStep regions image sb M.bPrimRaw 384 c6 P6 P7
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 16))
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 n) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 70) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + 70) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 440) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      P7 sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 62, t < (fpUVec16PrimalCode myBase M).length := fun t ht => by rw [fpUVec16PrimalCode_length]; exact ht
  have hsl_pro : SliceAt image myBase (s8Pro6 384) := hslice.of_subslice_eq (off := 0) (by rw [fpUVec16PrimalCode_length]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 54) (s8Epi6 384) := hslice.of_subslice_eq (off := 54) (by rw [fpUVec16PrimalCode_length]; decide) rfl
  have hsl0 : SliceAt image (myBase + 15)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADD .x13 .x21 .x22)
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 15 + 6) M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 15) (by rw [fpUVec16PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 15 + 6 = myBase + 21 by omega]; rfl)
  have hsl1 : SliceAt image (myBase + 22)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 22 + 4) M.bSweepP16)) ] :=
    hslice.of_subslice_eq (off := 22) (by rw [fpUVec16PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 22 + 4 = myBase + 26 by omega]; rfl)
  have hsl2 : SliceAt image (myBase + 27)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 27 + 4) M.bSweepD16)) ] :=
    hslice.of_subslice_eq (off := 27) (by rw [fpUVec16PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 27 + 4 = myBase + 31 by omega]; rfl)
  have hsl3 : SliceAt image (myBase + 32)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 32 + 4) M.bSweepP16)) ] :=
    hslice.of_subslice_eq (off := 32) (by rw [fpUVec16PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 32 + 4 = myBase + 36 by omega]; rfl)
  have hsl4 : SliceAt image (myBase + 37)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x23 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 37 + 4) M.bSweepD16)) ] :=
    hslice.of_subslice_eq (off := 37) (by rw [fpUVec16PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 37 + 4 = myBase + 41 by omega]; rfl)
  have hsl5 : SliceAt image (myBase + 42)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x21 (16 : BitVec 12))
      , .base (.ADDI .x14 .x0 (0 : BitVec 12)), .base (.ADDI .x15 .x0 (0 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 42 + 6) M.bLLL)) ] :=
    hslice.of_subslice_eq (off := 42) (by rw [fpUVec16PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 42 + 6 = myBase + 48 by omega]; rfl)
  have hsl6 : SliceAt image (myBase + 49)
      [ .base (.ADDI .x10 .x19 (0 : BitVec 12)), .base (.ADDI .x11 .x20 (0 : BitVec 12))
      , .base (.ADDI .x12 .x21 (0 : BitVec 12)), .base (.ADDI .x13 .x0 (16 : BitVec 12))
      , .base (.JAL .x1 (relJalOff (myBase + 49 + 4) M.bPrimRaw)) ] :=
    hslice.of_subslice_eq (off := 49) (by rw [fpUVec16PrimalCode_length]; simp only [List.length_cons, List.length_nil]; decide)
      (by rw [show myBase + 49 + 4 = myBase + 53 by omega]; rfl)
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, hcs1, hsave1⟩ :=
    s8Pro6_spec hsl_pro mem (by decide) (by decide) hpc hra hx10 hx11 hx12 hx13
  obtain ⟨u1, ru1, hpu1, hmu1, h23_u1, hru1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hp1) hp1 (by decide)
  have h18_u : u1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) := (hru1 .x18 (by decide)).trans h18_1
  have h19_u : u1.getReg .x19 = BitVec.ofNat 64 sb := (hru1 .x19 (by decide)).trans h19_1
  have h20_u : u1.getReg .x20 = BitVec.ofNat 64 k := (hru1 .x20 (by decide)).trans h20_1
  have h21_u : u1.getReg .x21 = BitVec.ofNat 64 a := (hru1 .x21 (by decide)).trans h21_1
  have h22_u : u1.getReg .x22 = BitVec.ofNat 64 n := (hru1 .x22 (by decide)).trans h22_1
  have h23_u : u1.getReg .x23 = BitVec.ofNat 64 (n - 16) := by rw [h23_u1, h22_1]; exact bv64_sub_16 (by omega) (by omega)
  obtain ⟨t1, rt1, hpt1, hmt1, hcst1, hQ1⟩ := s8_exec_lll_add hsl0 (by omega) (by have := hM.hbLLL; omega) hP0_mem
    ⟨hc0.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
      hc0.run s rt' hrt hpc' hra' ⟨h10.trans h19_u, h11.trans h20_u, h12.trans h21_u, by rw [h13, h21_u, h22_u, bv64_add], h14, h15⟩ hP⟩
    hpu1 (hP0_mem s1 u1 hmu1.symm (hP0 s1 hm1))
  obtain ⟨t2, rt2, hpt2, hmt2, hcst2, hQ2⟩ := s8_exec_call4_addi hsl1 (by omega) (by have := hM.hbSweepP16; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc0.q_mem
    ⟨hc1.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc1.run s rt' hrt hpc' hra' ⟨h10.trans ((hcst1 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcst1 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcst1 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcst1 .x23 (by decide) (by decide), h23_u, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
    hpt1 hQ1
  have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t2.getReg r = u1.getReg r := fun r hr h1 => (hcst2 r hr h1).trans (hcst1 r hr h1)
  obtain ⟨t3, rt3, hpt3, hmt3, hcst3, hQ3⟩ := s8_exec_call4_addi hsl2 (by omega) (by have := hM.hbSweepD16; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc1.q_mem
    ⟨hc2.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc2.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs2 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs2 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs2 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs2 .x23 (by decide) (by decide), h23_u, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
    hpt2 hQ2
  have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t3.getReg r = u1.getReg r := fun r hr h1 => (hcst3 r hr h1).trans (hcs2 r hr h1)
  obtain ⟨t4, rt4, hpt4, hmt4, hcst4, hQ4⟩ := s8_exec_call4_addi hsl3 (by omega) (by have := hM.hbSweepP16; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc2.q_mem
    ⟨hc3.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc3.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs3 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs3 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs3 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs3 .x23 (by decide) (by decide), h23_u, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
    hpt3 hQ3
  have hcs4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = u1.getReg r := fun r hr h1 => (hcst4 r hr h1).trans (hcs3 r hr h1)
  obtain ⟨t5, rt5, hpt5, hmt5, hcst5, hQ5⟩ := s8_exec_call4_addi hsl4 (by omega) (by have := hM.hbSweepD16; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc3.q_mem
    ⟨hc4.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc4.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs4 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs4 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs4 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs4 .x23 (by decide) (by decide), h23_u, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]⟩ hP⟩
    hpt4 hQ4
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t5.getReg r = u1.getReg r := fun r hr h1 => (hcst5 r hr h1).trans (hcs4 r hr h1)
  obtain ⟨t6, rt6, hpt6, hmt6, hcst6, hQ6⟩ := s8_exec_lll_addi hsl5 (by omega) (by have := hM.hbLLL; omega)
    ⟨by decide, by decide, by decide⟩ hc4.q_mem
    ⟨hc5.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13, h14, h15⟩ hP =>
      hc5.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs5 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs5 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs5 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, hcs5 .x21 (by decide) (by decide), h21_u, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add], h14, h15⟩ hP⟩
    hpt5 hQ5
  have hcs6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t6.getReg r = u1.getReg r := fun r hr h1 => (hcst6 r hr h1).trans (hcs5 r hr h1)
  obtain ⟨t7, rt7, hpt7, hmt7, hcst7, hQ7⟩ := s8_exec_call4_addi hsl6 (by omega) (by have := hM.hbPrimRaw; omega)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ hc5.q_mem
    ⟨hc6.q_mem, fun s rt' hrt hpc' hra' ⟨h10, h11, h12, h13⟩ hP =>
      hc6.run s rt' hrt hpc' hra' ⟨h10.trans ((hcs6 .x19 (by decide) (by decide)).trans h19_u),
        h11.trans ((hcs6 .x20 (by decide) (by decide)).trans h20_u),
        h12.trans ((hcs6 .x21 (by decide) (by decide)).trans h21_u),
        by rw [h13, getReg_x0, BitVec.zero_add]; decide⟩ hP⟩
    hpt6 hQ6
  have hcs7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t7.getReg r = u1.getReg r := fun r hr h1 => (hcst7 r hr h1).trans (hcs6 r hr h1)
  have hmem7 : MemExcept u1 t7 (S8WorkMod sb 384) := fun ad had hn => by
    rw [hmt7.rdW_eq had hn, hmt6.rdW_eq had hn, hmt5.rdW_eq had hn, hmt4.rdW_eq had hn,
        hmt3.rdW_eq had hn, hmt2.rdW_eq had hn, hmt1.rdW_eq had hn]
  have hsave7 : ∀ i < 7, rdW t7 (sb + OFF_S0_STK + 384 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23 := fun i hi' => by
    rw [hmem7.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
    have : rdW u1 (sb + OFF_S0_STK + 384 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 384 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmu1]
    rw [this]; exact hsave1 i hi'
  obtain ⟨sf, repi, hpcf, hmf, hcsf⟩ := s8Epi6_spec hsl_epi mem (by decide) (by decide) hret hpt7
    ((hcs7 .x18 (by decide) (by decide)).trans h18_u) hsave7
    (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs7 r hr h1).trans ((hru1 r h23).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23))) hra
  have rtot := ((((((((GuardedRunsLe.of_exact (r1.thenDo ru1)).thenDo rt1).thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW t7 ad := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hmem7.rdW_eq had (by unfold S8WorkMod InRange at hn ⊢; omega)]
      have : rdW u1 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hmu1]
      rw [this, hm1.rdW_eq had (by unfold S8WorkMod at hn; unfold InRange at hn ⊢; omega)],
    hcsf, hc6.q_mem t7 sf hmf.symm hQ7⟩

end Submission.Step0
