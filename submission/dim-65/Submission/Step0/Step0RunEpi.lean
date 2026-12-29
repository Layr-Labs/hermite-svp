import Submission.Step0.Step0RunSub
import Submission.Step0.Step0UVec28

/-!
# Locked Top-Level Step 0 Driver (`Step0Run`)
Relocatable `Step0Run(a0=inPtr, a1=outPtr, a2=k, a3=sb)` ABI (`#117`, `#118`, `#160`),
preserving ALL `IsCalleeSaved`, save frame `[sb + OFF_S0_STK + 584, +656)`.
Small `k ≤ 39` early-exit `a0 = 1`; `40 ≤ k ≤ 65` Front-to-Back Suffix-Freezing + `B9` prefix-drop
+ handoff (`a0 = 0, a1 = m, a2 = det_lo, a3 = det_hi`). Zero `sorry`, `native_decide`, bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Code-Base Bundle, Save Frame & Relocatable Code (123 instrs)
-- =====================================================================

/-- Complete code-base bundle for `step0RunCode`. -/
structure Step0RunBases where
  T           : S8UVec28Bases
  bUVec28     : Nat
  bCholRef    : Nat
  bLoadInput  : Nat
  bWriteOut   : Nat
  bCopyBOrig  : Nat
  bLog2       : Nat
  bExp2       : Nat
  bCertTSq    : Nat
  bPrefDrop   : Nat
  bDetSqFp32  : Nat

structure Step0RunBases.SlicesOk (R : Step0RunBases) (image : Image) : Prop where
  hT          : R.T.SlicesOk image
  hUVec28     : SliceAt image R.bUVec28 (fpUVec28PrimalCode R.bUVec28 R.T)
  hCholRef    : SliceAt image R.bCholRef (fpCholRefreshCode R.bCholRef R.T.U.M.S)
  hLoadInput  : SliceAt image R.bLoadInput fpLoadInputCode
  hWriteOut   : SliceAt image R.bWriteOut fpWriteOutVecCode
  hCopyBOrig  : SliceAt image R.bCopyBOrig fpCopyBOrigCode
  hLog2       : SliceAt image R.bLog2 biLog2FpCode
  hExp2       : SliceAt image R.bExp2 (biExp2Frac32Code R.bExp2 R.T.U.M.L.B)
  hCertTSq    : SliceAt image R.bCertTSq (biCertTSqCode R.bCertTSq R.T.U.M.L.B R.bLog2 R.bExp2)
  hPrefDrop   : SliceAt image R.bPrefDrop (fpPrefixDropCode R.bPrefDrop R.bLog2)
  hDetSqFp32  : SliceAt image R.bDetSqFp32 (fpDetSqFp32Code R.bDetSqFp32 R.bLog2 R.bExp2)
  hbUVec28    : R.bUVec28 + 86 < 2 ^ 17
  hbCholRef   : R.bCholRef + 32 < 2 ^ 17
  hbLoadInput : R.bLoadInput + 23 < 2 ^ 17
  hbWriteOut  : R.bWriteOut + 12 < 2 ^ 17
  hbCopyBOrig : R.bCopyBOrig + 15 < 2 ^ 17
  hbLog2      : R.bLog2 < 2 ^ 17
  hbExp2      : R.bExp2 + 44 < 2 ^ 17
  hbCertTSq   : R.bCertTSq + 96 < 2 ^ 17
  hbPrefDrop  : R.bPrefDrop + 46 < 2 ^ 17
  hbDetSqFp32 : R.bDetSqFp32 + 59 < 2 ^ 17

/-- Prologue for `step0RunCode` (`17` instrs, save frame `[sb + OFF_S0_STK + 584, +656)`).
ABI entry: `x10 = inPtr`, `x11 = outPtr`, `x12 = k`, `x13 = sb`, `x1 = pcAt ret`.
Sets: `x18 = sb + OFF_S0_STK`, `x19 = sb`, `x20 = k`, `x21 = inPtr`, `x22 = outPtr`, `x23 = k`. -/
def step0RunPro : List Instruction :=
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))
  , .base (.ADD  .x5  .x13 .x5)
  , .base (.SD   .x5  .x1  (584 : BitVec 12))
  , .base (.SD   .x5  .x18 (592 : BitVec 12))
  , .base (.SD   .x5  .x19 (600 : BitVec 12))
  , .base (.SD   .x5  .x20 (608 : BitVec 12))
  , .base (.SD   .x5  .x21 (616 : BitVec 12))
  , .base (.SD   .x5  .x22 (624 : BitVec 12))
  , .base (.SD   .x5  .x23 (632 : BitVec 12))
  , .base (.SD   .x5  .x24 (640 : BitVec 12))
  , .base (.SD   .x5  .x25 (648 : BitVec 12))
  , .base (.ADDI .x18 .x5  (0 : BitVec 12))
  , .base (.ADDI .x19 .x13 (0 : BitVec 12))
  , .base (.ADDI .x20 .x12 (0 : BitVec 12))
  , .base (.ADDI .x21 .x10 (0 : BitVec 12))
  , .base (.ADDI .x22 .x11 (0 : BitVec 12))
  , .base (.ADDI .x23 .x12 (0 : BitVec 12))
  ]

/-- **Relocatable Locked `Step0Run` Driver (`130` instrs, save frame `[584..656)`).** -/
def step0RunCode (myBase : Nat) (R : Step0RunBases) : List Instruction :=
  step0RunPro ++
  -- Load input basis: fpLoadInput(inPtr, k, sb) [17..20]
  [ .base (.ADDI .x10 .x21 (0 : BitVec 12))                        -- 17
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 18
  , .base (.ADDI .x12 .x19 (0 : BitVec 12))                        -- 19
  , .base (.JAL  .x1  (relJalOff (myBase + 20) R.bLoadInput))      -- 20
  -- L_outer [21]: dispatch on m = x23
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))                        -- 21
  , .base (.BEQ  .x23 .x5  (relBranchOff 22 115))                  -- 22: m == 1 -> L_win
  , .base (.ADDI .x5  .x0  (29 : BitVec 12))                       -- 23
  , .base (.BGEU .x23 .x5  (relBranchOff 24 31))                   -- 24: m >= 29 -> L_chk39
  -- 2 <= m <= 28: fpS8Primal28(sb, k, 0, m) -> L_win [25..30]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 25
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 26
  , .base (.ADDI .x12 .x0  (0 : BitVec 12))                        -- 27
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 28
  , .base (.JAL  .x1  (relJalOff (myBase + 29) R.T.bS8Prim28))     -- 29
  , .base (.JAL  .x0  (relJalOff 30 115))                          -- 30 -> L_win
  -- L_chk39 [31]:
  , .base (.ADDI .x5  .x0  (40 : BitVec 12))                       -- 31
  , .base (.BGEU .x23 .x5  (relBranchOff 32 40))                   -- 32: m >= 40 -> L_big
  -- 29 <= m <= 39: fpUVec28Primal(sb, k, 0, m, 2) -> L_win [33..39]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 33
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 34
  , .base (.ADDI .x12 .x0  (0 : BitVec 12))                        -- 35
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 36
  , .base (.ADDI .x14 .x0  (2 : BitVec 12))                        -- 37
  , .base (.JAL  .x1  (relJalOff (myBase + 38) R.bUVec28))         -- 38
  , .base (.JAL  .x0  (relJalOff 39 115))                          -- 39 -> L_win
  -- L_big [40]: 40 <= m <= 65 Front-to-Back Suffix-Freezing j = 0 .. m - 1
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))                        -- 40: j = 0
  -- L_jloop [41]:
  , .base (.BGEU .x24 .x23 (relBranchOff 41 97))                   -- 41: j >= m -> L_handoff
  , .base (.SUB  .x25 .x23 .x24)                                   -- 42: rem = m - j
  , .base (.ADDI .x5  .x0  (29 : BitVec 12))                       -- 43
  , .base (.BLTU .x25 .x5  (relBranchOff 44 52))                   -- 44: rem < 29 -> L_j_small
  -- rem >= 29: fpUVec28Primal(sb, k, j, rem, 4) [45..51]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 45
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 46
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                        -- 47
  , .base (.ADDI .x13 .x25 (0 : BitVec 12))                        -- 48
  , .base (.ADDI .x14 .x0  (4 : BitVec 12))                        -- 49
  , .base (.JAL  .x1  (relJalOff (myBase + 50) R.bUVec28))         -- 50
  , .base (.JAL  .x0  (relJalOff 51 59))                           -- 51 -> L_j_lll
  -- L_j_small [52]:
  , .base (.ADDI .x5  .x0  (2 : BitVec 12))                        -- 52
  , .base (.BLTU .x25 .x5  (relBranchOff 53 59))                   -- 53: rem < 2 -> L_j_lll
  -- 2 <= rem <= 28: fpS8Primal28(sb, k, j, rem) [54..58]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 54
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 55
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                        -- 56
  , .base (.ADDI .x13 .x25 (0 : BitVec 12))                        -- 57
  , .base (.JAL  .x1  (relJalOff (myBase + 58) R.T.bS8Prim28))     -- 58
  -- L_j_lll [59]: fpLLLRange(sb, k, 0, m, 0, 0) [59..65]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 59
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 60
  , .base (.ADDI .x12 .x0  (0 : BitVec 12))                        -- 61
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 62
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))                        -- 63
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))                        -- 64
  , .base (.JAL  .x1  (relJalOff (myBase + 65) R.T.U.M.bLLL))      -- 65
  -- L_j_chol [66]: fpCholRefresh(sb, k, 0, m) [66..70]
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 66
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                        -- 67
  , .base (.ADDI .x12 .x0  (0 : BitVec 12))                        -- 68
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                        -- 69
  , .base (.JAL  .x1  (relJalOff (myBase + 70) R.bCholRef))        -- 70
  -- At j == 0: biCertTSq(sb, m) + uint128 check ‖b_0‖^2 <= T_sq [71..85]
  , .base (.BNE  .x24 .x0  (relBranchOff 71 86))                   -- 71: j != 0 -> L_chk_drop
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 72
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                        -- 73
  , .base (.JAL  .x1  (relJalOff (myBase + 74) R.bCertTSq))        -- 74
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x053))                     -- 75: OFF_D
  , .base (.ADD  .x5  .x19 .x5)                                    -- 76: dEntryAddr sb 0
  , .base (.LD   .x6  .x5  (48 : BitVec 12))                       -- 77: b_lo = D[0][6]
  , .base (.LD   .x7  .x5  (56 : BitVec 12))                       -- 78: b_hi = D[0][7]
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                     -- 79
  , .base (.ADD  .x5  .x19 .x5)                                    -- 80
  , .base (.LD   .x28 .x5  (BitVec.ofInt 12 (-1984)))              -- 81: t_lo = T_sq[0]
  , .base (.LD   .x29 .x5  (BitVec.ofInt 12 (-1976)))              -- 82: t_hi = T_sq[1]
  , .base (.BLTU .x7  .x29 (relBranchOff 83 115))                  -- 83: b_hi < t_hi -> L_win
  , .base (.BNE  .x7  .x29 (relBranchOff 84 86))                   -- 84: b_hi != t_hi -> L_chk_drop
  , .base (.BGEU .x28 .x6  (relBranchOff 85 115))                  -- 85: b_lo <= t_lo -> L_win
  -- L_chk_drop [86]: if j + 1 < m check fpPrefixDrop(sb, m, j)
  , .base (.ADDI .x5  .x24 (1 : BitVec 12))                        -- 86: j + 1
  , .base (.BGEU .x5  .x23 (relBranchOff 87 95))                   -- 87: j + 1 >= m -> L_j_next
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 88
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                        -- 89
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                        -- 90
  , .base (.JAL  .x1  (relJalOff (myBase + 91) R.bPrefDrop))       -- 91
  , .base (.BEQ  .x10 .x0  (relBranchOff 92 95))                   -- 92: no drop -> L_j_next
  , .base (.ADDI .x23 .x24 (1 : BitVec 12))                        -- 93: m := j + 1
  , .base (.JAL  .x0  (relJalOff 94 21))                           -- 94: restart L_outer!
  -- L_j_next [95]:
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))                        -- 95: j += 1
  , .base (.JAL  .x0  (relJalOff 96 41))                           -- 96 -> L_jloop
  -- L_handoff [97]: 40 <= m <= 65, no prefix drop -> copy B', write m, T_sq, det_sq_fp32
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 97
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                        -- 98
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))                        -- 99
  , .base (.JAL  .x1  (relJalOff (myBase + 100) R.bCopyBOrig))     -- 100
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                     -- 101
  , .base (.ADD  .x5  .x19 .x5)                                    -- 102
  , .base (.SD   .x5  .x23 (BitVec.ofInt 12 (-1928)))              -- 103: sb[OFF_M_ACTIVE] = m
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 104
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                        -- 105
  , .base (.JAL  .x1  (relJalOff (myBase + 106) R.bCertTSq))       -- 106
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 107
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                        -- 108
  , .base (.JAL  .x1  (relJalOff (myBase + 109) R.bDetSqFp32))     -- 109
  , .base (.ADDI .x12 .x10 (0 : BitVec 12))                        -- 110: a2 = det_lo
  , .base (.ADDI .x13 .x11 (0 : BitVec 12))                        -- 111: a3 = det_hi
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                        -- 112: a1 = m
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                        -- 113: a0 = 0
  , .base (.JAL  .x0  (relJalOff 114 120))                         -- 114 -> L_epi
  -- L_win [115]: write b_0 -> outPtr, return a0 = 1
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))                        -- 115
  , .base (.ADDI .x11 .x22 (0 : BitVec 12))                        -- 116
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))                        -- 117
  , .base (.JAL  .x1  (relJalOff (myBase + 118) R.bWriteOut))      -- 118
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))                        -- 119: a0 = 1
  ] ++ s8Epi8 584

theorem step0RunCode_length (myBase : Nat) (R : Step0RunBases) :
    (step0RunCode myBase R).length = 130 := rfl

-- =====================================================================
-- Section 2: Address Helpers & `step0RunPro_spec`
-- =====================================================================

theorem s0r_lui_053 : ((BitVec.ofNat 20 0x053).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide
theorem s0r_lui_465 : ((BitVec.ofNat 20 0x465).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 0x465000 := by decide

theorem s0r_addr_sub (sb off : Nat) (h1 : off ≤ 2048) (h2 : off ≤ 0x465000) :
    BitVec.ofNat 64 (sb + 0x465000) + signExtend12 (BitVec.ofInt 12 (-(off : Int))) =
      BitVec.ofNat 64 (sb + (0x465000 - off)) := by
  have hse : signExtend12 (BitVec.ofInt 12 (-(off : Int))) = BitVec.ofNat 64 (2 ^ 64 - off) := by
    by_cases h0 : off = 0
    · subst h0; decide
    · unfold signExtend12; apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, show min 64 12 = 12 by decide,
          BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd (dvd_refl _),
          BitVec.toInt_eq_toNat_cond, bv64_toNat_eq (by omega), ite_eq_right (by omega)]
      unfold Int.bmod
      change (if (-(off : Int)) % ((2 ^ 12 : Nat) : Int) < (((2 ^ 12 : Nat) : Int) + 1) / 2
              then (-(off : Int)) % ((2 ^ 12 : Nat) : Int)
              else (-(off : Int)) % ((2 ^ 12 : Nat) : Int) - ((2 ^ 12 : Nat) : Int)) = _
      split_ifs <;> omega
  rw [hse, bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  have : sb + 0x465000 + (2 ^ 64 - off) = (sb + (0x465000 - off)) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right]

theorem s0r_certifiedTSq_congr {m P : Nat} {D1 D2 : Nat → Nat} (h : ∀ i < m, D1 i = D2 i) :
    certifiedTSq m P D1 = certifiedTSq m P D2 := by
  unfold certifiedTSq
  have hs : ∑ i ∈ Finset.range m, log2Fp32 (D1 i) = ∑ i ∈ Finset.range m, log2Fp32 (D2 i) :=
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
  dsimp only; rw [hs]

theorem s0r_detSqFp32_congr {m : Nat} {D1 D2 : Nat → Nat} (h : ∀ i < m, D1 i = D2 i) :
    detSqFp32 m D1 = detSqFp32 m D2 := by
  unfold detSqFp32
  have hs : ∑ i ∈ Finset.range m, log2Fp32 (D1 i) = ∑ i ∈ Finset.range m, log2Fp32 (D2 i) :=
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
  dsimp only; rw [hs]

theorem s0r_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem step0RunPro_spec {regions : MemoryRegions} {image : Image}
    {base sb inPtr outPtr k ret : Nat} {s0 : State}
    (hsl : SliceAt image base step0RunPro) (mem : Step0Mem regions image sb)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 inPtr) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 outPtr)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 sb) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 17 17 ∧
      s1.pc = pcAt (base + 17) ∧
      MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + 584) (sb + OFF_S0_STK + 656)) ∧
      s1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) ∧
      s1.getReg .x19 = BitVec.ofNat 64 sb ∧ s1.getReg .x20 = BitVec.ofNat 64 k ∧
      s1.getReg .x21 = BitVec.ofNat 64 inPtr ∧ s1.getReg .x22 = BitVec.ofNat 64 outPtr ∧
      s1.getReg .x23 = BitVec.ofNat 64 k ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → s1.getReg r = s0.getReg r) ∧
      (∀ i < 9, rdW s1 (sb + OFF_S0_STK + 584 + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                     | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25) := by
  have hsb := mem.hsb_lt
  have hstk : BufOk regions image (sb + OFF_S0_STK + 584) 9 true := by
    have h := mem.sub_bufOk (byteOff := OFF_S0_STK + 584) (words := 9)
      (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
    rwa [← Nat.add_assoc] at h
  have hfl : ∀ t < 17, t < step0RunPro.length := fun t ht => ht
  obtain ⟨p0, r0, hp0, hm0, h5_0, hr0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hsl (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, r1, hp1, hm1, h5_1, hr1⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 1) (hfl 1 (by decide)) hp0) hp0 (by decide)
  have h5_stk : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by
    rw [h5_1, hr0 .x13 (by decide), hx13, h5_0, s8m_lui_0C0, bv64_add]
  have ha_i : ∀ i < 9, BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 (584 + 8 * i)) =
      BitVec.ofNat 64 (sb + OFF_S0_STK + 584 + 8 * i) := fun i hi => by
    rw [s8m_sext12 (by omega), bv64_add]; congr 1; omega
  obtain ⟨s1, rs1, hps1, hw1, hf1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hsl (k := 2) (hfl 2 (by decide)) hp1) hp1 hstk (by decide) (by rw [h5_stk]; exact ha_i 0 (by decide))
  obtain ⟨s2, rs2, hps2, hw2, hf2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hsl (k := 3) (hfl 3 (by decide)) hps1) hps1 hstk (by decide) (by rw [hrs1 .x5, h5_stk]; exact ha_i 1 (by decide))
  obtain ⟨s3, rs3, hps3, hw3, hf3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hsl (k := 4) (hfl 4 (by decide)) hps2) hps2 hstk (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 2 (by decide))
  obtain ⟨s4, rs4, hps4, hw4, hf4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hsl (k := 5) (hfl 5 (by decide)) hps3) hps3 hstk (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 3 (by decide))
  obtain ⟨s5, rs5, hps5, hw5, hf5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hsl (k := 6) (hfl 6 (by decide)) hps4) hps4 hstk (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 4 (by decide))
  obtain ⟨s6, rs6, hps6, hw6, hf6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hsl (k := 7) (hfl 7 (by decide)) hps5) hps5 hstk (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 5 (by decide))
  obtain ⟨s7, rs7, hps7, hw7, hf7, hrs7⟩ := step_sd_buf_ex (regions := regions) (i := 6) (fetch_of_slice hsl (k := 8) (hfl 8 (by decide)) hps6) hps6 hstk (by decide) (by rw [hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 6 (by decide))
  obtain ⟨s8, rs8, hps8, hw8, hf8, hrs8⟩ := step_sd_buf_ex (regions := regions) (i := 7) (fetch_of_slice hsl (k := 9) (hfl 9 (by decide)) hps7) hps7 hstk (by decide) (by rw [hrs7 .x5, hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 7 (by decide))
  obtain ⟨s9, rs9, hps9, hw9, hf9, hrs9⟩ := step_sd_buf_ex (regions := regions) (i := 8) (fetch_of_slice hsl (k := 10) (hfl 10 (by decide)) hps8) hps8 hstk (by decide) (by rw [hrs8 .x5, hrs7 .x5, hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk]; exact ha_i 8 (by decide))
  obtain ⟨u1, ru1, hpu1, hmu1, h18_1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 11) (hfl 11 (by decide)) hps9) hps9 (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, h19_2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 12) (hfl 12 (by decide)) hpu1) hpu1 (by decide)
  obtain ⟨u3, ru3, hpu3, hmu3, h20_3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 13) (hfl 13 (by decide)) hpu2) hpu2 (by decide)
  obtain ⟨u4, ru4, hpu4, hmu4, h21_4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (hfl 14 (by decide)) hpu3) hpu3 (by decide)
  obtain ⟨u5, ru5, hpu5, hmu5, h22_5, hru5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 15) (hfl 15 (by decide)) hpu4) hpu4 (by decide)
  obtain ⟨u6, ru6, hpu6, hmu6, h23_6, hru6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 16) (hfl 16 (by decide)) hpu5) hpu5 (by decide)
  have hmu_9 : u6.mem = s9.mem := hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))
  have hhr_s9 : ∀ r, r ≠ .x5 → s9.getReg r = s0.getReg r := fun r hr =>
    (hrs9 r).trans ((hrs8 r).trans ((hrs7 r).trans ((hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans ((hrs1 r).trans ((hr1 r hr).trans (hr0 r hr))))))))))
  have rtot := (((((((((((((((r0.thenDo r1).thenDo rs1).thenDo rs2).thenDo rs3).thenDo rs4).thenDo rs5).thenDo rs6).thenDo rs7).thenDo rs8).thenDo rs9).thenDo ru1).thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6
  refine ⟨u6, rtot, hpu6,
    fun a ha hn => by
      have : rdW u6 a = rdW s9 a := by unfold rdW MachineState.getMem; rw [hmu_9]
      rw [this, hf9 a ha (by unfold InRange at hn; omega), hf8 a ha (by unfold InRange at hn; omega),
          hf7 a ha (by unfold InRange at hn; omega), hf6 a ha (by unfold InRange at hn; omega),
          hf5 a ha (by unfold InRange at hn; omega), hf4 a ha (by unfold InRange at hn; omega),
          hf3 a ha (by unfold InRange at hn; omega), hf2 a ha (by unfold InRange at hn; omega),
          hf1 a ha (by unfold InRange at hn; omega)]
      unfold rdW MachineState.getMem; rw [hm1, hm0],
    by rw [hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide), h18_1, hrs9 .x5, hrs8 .x5, hrs7 .x5, hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_stk],
    by rw [hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), h19_2, hru1 .x13 (by decide), hhr_s9 .x13 (by decide), hx13],
    by rw [hru6 .x20 (by decide), hru5 .x20 (by decide), hru4 .x20 (by decide), h20_3, hru2 .x12 (by decide), hru1 .x12 (by decide), hhr_s9 .x12 (by decide), hx12],
    by rw [hru6 .x21 (by decide), hru5 .x21 (by decide), h21_4, hru3 .x10 (by decide), hru2 .x10 (by decide), hru1 .x10 (by decide), hhr_s9 .x10 (by decide), hx10],
    by rw [hru6 .x22 (by decide), h22_5, hru4 .x11 (by decide), hru3 .x11 (by decide), hru2 .x11 (by decide), hru1 .x11 (by decide), hhr_s9 .x11 (by decide), hx11],
    by rw [h23_6, hru5 .x12 (by decide), hru4 .x12 (by decide), hru3 .x12 (by decide), hru2 .x12 (by decide), hru1 .x12 (by decide), hhr_s9 .x12 (by decide), hx12],
    fun r hcs h1 h18 h19 h20 h21 h22 h23 h24 h25 =>
      (hru6 r h23).trans ((hru5 r h22).trans ((hru4 r h21).trans ((hru3 r h20).trans ((hru2 r h19).trans ((hru1 r h18).trans (hhr_s9 r (s0r_cs_ne hcs).1)))))),
    fun i hi => by
      have : rdW u6 (sb + OFF_S0_STK + 584 + 8 * i) = rdW s9 (sb + OFF_S0_STK + 584 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmu_9]
      rw [this]
      match i, hi with
      | 0, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hf3 _ (by unfold OFF_S0_STK; omega) (by omega), hf2 _ (by unfold OFF_S0_STK; omega) (by omega), hw1, hr1 .x1 (by decide), hr0 .x1 (by decide), hra]; rfl
      | 1, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hf3 _ (by unfold OFF_S0_STK; omega) (by omega), hw2, hrs1 .x18, hr1 .x18 (by decide), hr0 .x18 (by decide)]; rfl
      | 2, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hw3, hrs2 .x19, hrs1 .x19, hr1 .x19 (by decide), hr0 .x19 (by decide)]; rfl
      | 3, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hw4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr1 .x20 (by decide), hr0 .x20 (by decide)]; rfl
      | 4, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hw5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr1 .x21 (by decide), hr0 .x21 (by decide)]; rfl
      | 5, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hw6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr1 .x22 (by decide), hr0 .x22 (by decide)]; rfl
      | 6, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hw7, hrs6 .x23, hrs5 .x23, hrs4 .x23, hrs3 .x23, hrs2 .x23, hrs1 .x23, hr1 .x23 (by decide), hr0 .x23 (by decide)]; rfl
      | 7, _ => rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hw8, hrs7 .x24, hrs6 .x24, hrs5 .x24, hrs4 .x24, hrs3 .x24, hrs2 .x24, hrs1 .x24, hr1 .x24 (by decide), hr0 .x24 (by decide)]; rfl
      | 8, _ => rw [hw9, hrs8 .x25, hrs7 .x25, hrs6 .x25, hrs5 .x25, hrs4 .x25, hrs3 .x25, hrs2 .x25, hrs1 .x25, hr1 .x25 (by decide), hr0 .x25 (by decide)]; rfl⟩

-- =====================================================================
-- Section 3: Compositional `Step0RunCalls` Contract & `step0Run_spec`
-- =====================================================================

/-- Memory region modified by `step0RunCode`: Region A/B (`[sb, sb + REGION_AB_BYTES)`) and `outPtr`. -/
def Step0RunMod (sb outPtr k a : Nat) : Prop :=
  InRange a sb (sb + REGION_AB_BYTES) ∨ InRange a outPtr (outPtr + 8 * k)

/-- All `Step0Run` internal memory writes stay strictly below `OFF_S0_STK + 584`, OR in `OFF_T_SQ`,
`OFF_M_ACTIVE`, `OFF_FP_HDR`, `OFF_DIVTMP`, `OFF_B_ORIG` — NEVER touching `[OFF_S0_STK + 584 .. +656)`! -/
def Step0InnerMod (sb a : Nat) : Prop :=
  S8WorkMod sb 584 a ∨ InRange a sb (sb + 16) ∨
  InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * 65 * 65) ∨
  InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨
  InRange a (sb + OFF_M_ACTIVE) (sb + OFF_M_ACTIVE + 8)

theorem step0InnerMod_disj_stk {sb i : Nat} (hi : i < 9) :
    ¬Step0InnerMod sb (sb + OFF_S0_STK + 584 + 8 * i) := by
  unfold Step0InnerMod S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX OFF_B_ORIG OFF_T_SQ OFF_M_ACTIVE
  omega

theorem step0InnerMod_in_ab {sb a : Nat} (h : Step0InnerMod sb a) :
    InRange a sb (sb + REGION_AB_BYTES) := by
  unfold Step0InnerMod S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX OFF_B_ORIG OFF_T_SQ OFF_M_ACTIVE at h
  unfold InRange REGION_AB_BYTES
  omega

/-- Compositional call contract for `step0RunCode` (`1 ≤ k ≤ 65`):
tracks an invariant `OuterInv m s` on entry to `L_outer`, plus per-iteration `JInv m j s` for
`40 ≤ m ≤ 65`, certifying EITHER `WinPred s` (early HSVP solution in `b_0`) OR `HandoffPred m s`
(reduced `40 ≤ m ≤ 65` active basis passing no-prefix-drop with positive `D[0..m-1]`). -/
structure Step0RunCalls (regions : MemoryRegions) (image : Image) (R : Step0RunBases)
    (sb k : Nat) (OuterInv : Nat → State → Prop) (WinPred : State → Prop)
    (HandoffPred : Nat → State → Prop) (cyStep : Nat → Nat) : Type where
  JInv      : Nat → Nat → State → Prop
  JMid      : Nat → Nat → State → Prop
  JLLL      : Nat → Nat → State → Prop
  hO_mem    : ∀ m s1 s2, s1.mem = s2.mem → OuterInv m s1 → OuterInv m s2
  hO_stk    : ∀ m s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_S0_STK + 584) (sb + OFF_S0_STK + 656)) → OuterInv m s1 → OuterInv m s2
  hJ_mem    : ∀ m j s1 s2, s1.mem = s2.mem → JInv m j s1 → JInv m j s2
  hM_mem    : ∀ m j s1 s2, s1.mem = s2.mem → JMid m j s1 → JMid m j s2
  hL_mem    : ∀ m j s1 s2, s1.mem = s2.mem → JLLL m j s1 → JLLL m j s2
  hW_mem    : ∀ s1 s2, s1.mem = s2.mem → WinPred s1 → WinPred s2
  hH_mem    : ∀ m s1 s2, s1.mem = s2.mem → HandoffPred m s1 → HandoffPred m s2
  -- Small cases (m = 1, 2..28, 29..39)
  win_m1    : ∀ s, OuterInv 1 s → WinPred s
  small28   : ∀ m, 2 ≤ m → m ≤ 28 → CallStep regions image sb R.T.bS8Prim28 584 (cyStep m) (OuterInv m) WinPred
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = 0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 m)
  small39   : ∀ m, 29 ≤ m → m ≤ 39 → CallStep regions image sb R.bUVec28 584 (cyStep m) (OuterInv m) WinPred
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = 0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 m ∧ s.getReg .x14 = 2#64)
  -- Big case (40 ≤ m ≤ 65): Front-to-Back Suffix-Freezing j = 0 .. m - 1
  j_start   : ∀ m, 40 ≤ m → m ≤ k → ∀ s, OuterInv m s → JInv m 0 s
  j_uvec28  : ∀ m j, 40 ≤ m → m ≤ k → j < m → 29 ≤ m - j →
    CallStep regions image sb R.bUVec28 584 (cyStep (m - j)) (JInv m j) (JMid m j)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 j ∧ s.getReg .x13 = BitVec.ofNat 64 (m - j) ∧ s.getReg .x14 = 4#64)
  j_s8p28   : ∀ m j, 40 ≤ m → m ≤ k → j < m → 2 ≤ m - j → m - j < 29 →
    CallStep regions image sb R.T.bS8Prim28 584 (cyStep (m - j)) (JInv m j) (JMid m j)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 j ∧ s.getReg .x13 = BitVec.ofNat 64 (m - j))
  j_rem1    : ∀ m j, 40 ≤ m → m ≤ k → j < m → m - j < 2 → ∀ s, JInv m j s → JMid m j s
  j_postLLL : ∀ m j, 40 ≤ m → m ≤ k → j < m →
    CallStep regions image sb R.T.U.M.bLLL 584 (10 ^ 18) (JMid m j) (JLLL m j)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = 0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 m ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64)
  j_chol    : ∀ m j, 40 ≤ m → m ≤ k → j < m →
    CallStep regions image sb R.bCholRef 584 (10 ^ 18) (JLLL m j)
      (fun s => (∀ i < m, 0 < getU s (dEntryAddr sb i) 14) ∧
        (j = 0 →
          certifiedTSq m 384 (fun i => getU s (dEntryAddr sb i) 14) < 2 ^ 128 ∧
          (getU s (dEntryAddr sb 0 + 48) 2 ≤ certifiedTSq m 384 (fun i => getU s (dEntryAddr sb i) 14) → WinPred s) ∧
          (∀ s', MemExcept s s' (CertTSqMod sb) →
            (j + 1 < m →
              let S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU s (dEntryAddr sb i) 14)
              let S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU s (dEntryAddr sb i) 14)
              (m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full → OuterInv (j + 1) s') ∧
              (¬(m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full) → JInv m (j + 1) s')) ∧
            (j + 1 = m → JInv m (j + 1) s'))) ∧
        (j ≠ 0 →
          (j + 1 < m →
            let S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU s (dEntryAddr sb i) 14)
            let S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU s (dEntryAddr sb i) 14)
            (m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full → OuterInv (j + 1) s) ∧
            (¬(m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full) → JInv m (j + 1) s)) ∧
          (j + 1 = m → JInv m (j + 1) s)))
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = 0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 m)
  j_handoff : ∀ m, 40 ≤ m → m ≤ k → ∀ s, JInv m m s →
    HandoffPred m s ∧
    (∀ i < m, 0 < getU s (dEntryAddr sb i) 14) ∧
    certifiedTSq m 384 (fun i => getU s (dEntryAddr sb i) 14) < 2 ^ 128 ∧
    384 * 2 ^ 32 ≤ (∑ i ∈ Finset.range m, log2Fp32 (getU s (dEntryAddr sb i) 14)) / m + 9 ∧
    ((∑ i ∈ Finset.range m, log2Fp32 (getU s (dEntryAddr sb i) 14)) / m + 9 - 384 * 2 ^ 32) / 2 ^ 32 < 95
  hW_cert   : ∀ s1 s2, MemExcept s1 s2 (CertTSqMod sb) → WinPred s1 → WinPred s2
  hO_pref   : ∀ m s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 576)) → OuterInv m s1 → OuterInv m s2
  hJ_pref   : ∀ m j s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 576)) → JInv m j s1 → JInv m j s2
  hH_post   : ∀ m s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * 65 * 65) ∨
    InRange a (sb + OFF_M_ACTIVE) (sb + OFF_M_ACTIVE + 8) ∨ CertTSqMod sb a ∨
    InRange a sb (sb + 16) ∨ InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 568)) →
    HandoffPred m s1 → HandoffPred m s2
  hW_out    : ∀ outPtr s1 s2, MemOnlyIn s1 s2 outPtr (outPtr + 8 * k) → WinPred s1 → WinPred s2

/-- Postcondition returned by `step0Run_spec`. -/
def Step0RunPost (sb outPtr k : Nat) (WinPred : State → Prop) (HandoffPred : Nat → State → Prop) (sf : State) : Prop :=
  (sf.getReg .x10 = 1#64 ∧ WinPred sf ∧
    ∀ c < k, rdW sf (outPtr + 8 * c) = rdW sf (bEntryAddr sb k 0 c)) ∨
  (∃ m, 40 ≤ m ∧ m ≤ k ∧
    sf.getReg .x10 = 0#64 ∧ sf.getReg .x11 = BitVec.ofNat 64 m ∧
    rdW sf (sb + OFF_M_ACTIVE) = BitVec.ofNat 64 m ∧
    HandoffPred m sf ∧
    getU sf (sb + OFF_T_SQ) 2 = certifiedTSq m 384 (fun i => getU sf (dEntryAddr sb i) 14) ∧
    getU sf sb 2 = detSqFp32 m (fun i => getU sf (dEntryAddr sb i) 14) ∧
    sf.getReg .x12 = BitVec.ofNat 64 (getU sf sb 2 % 2 ^ 64) ∧
    sf.getReg .x13 = BitVec.ofNat 64 (getU sf sb 2 / 2 ^ 64) ∧
    ∀ r < m, ∀ c < k, getS sf (bOrigAddr sb k r c) 4 = getS sf (bEntryAddr sb k r c) 4)

theorem s0r_uint128_le_iff {b_lo b_hi t_lo t_hi : Nat}
    (hbl : b_lo < 2 ^ 64) (htl : t_lo < 2 ^ 64) :
    b_lo + b_hi * 2 ^ 64 ≤ t_lo + t_hi * 2 ^ 64 ↔ b_hi < t_hi ∨ (b_hi = t_hi ∧ b_lo ≤ t_lo) := by
  constructor
  · intro h
    by_cases hlt : b_hi < t_hi
    · exact Or.inl hlt
    · by_cases heq : b_hi = t_hi
      · exact Or.inr ⟨heq, by omega⟩
      · have : t_hi + 1 ≤ b_hi := by omega
        have : (t_hi + 1) * 2 ^ 64 ≤ b_hi * 2 ^ 64 := Nat.mul_le_mul_right _ this
        omega
  · rintro (hlt | ⟨rfl, hle⟩)
    · have : (b_hi + 1) * 2 ^ 64 ≤ t_hi * 2 ^ 64 := Nat.mul_le_mul_right _ hlt
      omega
    · omega

/-- Helper 1 (`L_win` [108..122]): writes `b_0` to `outPtr`, sets `x10 = 1`, runs `s8Epi8 584`. -/
theorem step0Run_win_epi {regions : MemoryRegions} {image : Image}
    {myBase sb outPtr k ret : Nat} {R : Step0RunBases} {WinPred : State → Prop} {HandoffPred : Nat → State → Prop} {s0 sW : State}
    (hslice : SliceAt image myBase (step0RunCode myBase R))
    (hR : R.SlicesOk image) (hmy : myBase + 130 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hout : BufOk regions image outPtr k true)
    (hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hW_mem : ∀ s1 s2, s1.mem = s2.mem → WinPred s1 → WinPred s2)
    (hW_out : ∀ s1 s2, MemOnlyIn s1 s2 outPtr (outPtr + 8 * k) → WinPred s1 → WinPred s2)
    (hpc : sW.pc = pcAt (myBase + 115)) (hra : s0.getReg .x1 = pcAt ret)
    (h18 : sW.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (h19 : sW.getReg .x19 = BitVec.ofNat 64 sb)
    (h20 : sW.getReg .x20 = BitVec.ofNat 64 k)
    (h22 : sW.getReg .x22 = BitVec.ofNat 64 outPtr)
    (hsave : ∀ i < 9, rdW sW (sb + OFF_S0_STK + 584 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25)
    (hcs_oth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sW.getReg r = s0.getReg r)
    (hWin : WinPred sW) :
    ∃ sf : State, GuardedRunsLe regions image sW sf 600 600 ∧
      sf.pc = pcAt ret ∧
      MemExcept sW sf (fun a => InRange a outPtr (outPtr + 8 * k)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Step0RunPost sb outPtr k WinPred HandoffPred sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 130, t < (step0RunCode myBase R).length := fun t ht => by rw [step0RunCode_length]; exact ht
  have hsl_epi : SliceAt image (myBase + 120) (s8Epi8 584) := hslice.of_subslice_eq (off := 120) (by rw [step0RunCode_length]; decide) rfl
  obtain ⟨w1, rw1, hpw1, hmw1, hx10_1, hrw1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 115) (hfl 115 (by decide)) hpc) hpc (by decide)
  obtain ⟨w2, rw2, hpw2, hmw2, hx11_2, hrw2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 116) (hfl 116 (by decide)) hpw1) hpw1 (by decide)
  obtain ⟨w3, rw3, hpw3, hmw3, hx12_3, hrw3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 117) (hfl 117 (by decide)) hpw2) hpw2 (by decide)
  obtain ⟨w4, rw4, hpw4, hmw4, hx1_4, hrw4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 118) (hfl 118 (by decide)) hpw3) hpw3
    (pcAt_jl_small (by omega) (by have := hR.hbWriteOut; omega)) (by decide)
  have hmw4_W : w4.mem = sW.mem := hmw4.trans (hmw3.trans (hmw2.trans hmw1))
  have hcs_w4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → w4.getReg r = sW.getReg r := fun r hr h1 =>
    (hrw4 r h1).trans ((hrw3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans ((hrw2 r (s0r_cs_ne hr).2.2.2.2.1).trans (hrw1 r (s0r_cs_ne hr).2.2.2.1)))
  have hdisj_pb0 : outPtr + 8 * k ≤ sb + OFF_PB0 ∨ sb + OFF_PB0 + 32 * k ≤ outPtr := by
    rcases hdisj_out with h | h; left; unfold OFF_PB0; omega; right; unfold OFF_PB0 REGION_AB_BYTES at *; omega
  obtain ⟨sO, rO, hpO, hmO, hcsO, houtO⟩ := fpWriteOutVec_spec (ret := myBase + 119) hR.hWriteOut mem hout hdisj_pb0 hk1 hk65
    (ret_lt_pow64_of_small (by omega)) hpw4 hx1_4
    (by rw [hrw4 .x10 (by decide), hrw3 .x10 (by decide), hrw2 .x10 (by decide), hx10_1, h19])
    (by rw [hrw4 .x11 (by decide), hrw3 .x11 (by decide), hx11_2, hrw1 .x22 (by decide), h22])
    (by rw [hrw4 .x12 (by decide), hx12_3, hrw2 .x20 (by decide), hrw1 .x20 (by decide), h20])
  obtain ⟨sA, rA, hpA, hmA, hx10_A, hrA⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 119) (hfl 119 (by decide)) hpO) hpO (by decide)
  have hsave_A : ∀ i < 9, rdW sA (sb + OFF_S0_STK + 584 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25 := fun i hi => by
    have : rdW sA (sb + OFF_S0_STK + 584 + 8 * i) = rdW sO (sb + OFF_S0_STK + 584 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmA]
    rw [this, hmO _ (by unfold OFF_S0_STK; omega) (by rcases hdisj_out with h | h <;> unfold OFF_S0_STK REGION_AB_BYTES at * <;> omega)]
    have : rdW w4 (sb + OFF_S0_STK + 584 + 8 * i) = rdW sW (sb + OFF_S0_STK + 584 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmw4_W]
    rw [this]; exact hsave i hi
  obtain ⟨sf, repi, hpcf, hmf, hcsf, h10_sf, _, _, _⟩ := s8Epi8_spec hsl_epi mem (by decide) (by decide) hret hpA
    ((hrA .x18 (by decide)).trans ((hcsO .x18 (by decide)).trans ((hcs_w4 .x18 (by decide) (by decide)).trans h18)))
    hsave_A
    (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 =>
      (hrA r (s0r_cs_ne hr).2.2.2.1).trans ((hcsO r hr).trans ((hcs_w4 r hr h1).trans (hcs_oth r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))) hra
  have hmf_O : sf.mem = sO.mem := hmf.trans hmA
  have hWin_sf : WinPred sf := hW_mem sO sf hmf_O.symm (hW_out w4 sO hmO (hW_mem sW w4 hmw4_W.symm hWin))
  refine ⟨sf, ((((GuardedRunsLe.of_exact (((rw1.thenDo rw2).thenDo rw3).thenDo rw4)).thenDo rO).thenDo
      (GuardedRunsLe.of_exact rA)).thenDo (GuardedRunsLe.of_exact repi)).mono (by omega) (by omega),
    hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW sO ad := by unfold rdW MachineState.getMem; rw [hmf_O]
      rw [this, hmO ad had (by unfold InRange at hn; omega)]; unfold rdW MachineState.getMem; rw [hmw4_W],
    hcsf,
    Or.inl ⟨h10_sf.trans (by rw [hx10_A]; decide), hWin_sf, fun c hc => by
      have h1 : rdW sf (outPtr + 8 * c) = rdW sO (outPtr + 8 * c) := by unfold rdW MachineState.getMem; rw [hmf_O]
      have h2 : rdW sf (bEntryAddr sb k 0 c) = rdW sO (bEntryAddr sb k 0 c) := by unfold rdW MachineState.getMem; rw [hmf_O]
      rw [h1, h2, houtO c hc, hmO _ (by unfold bEntryAddr OFF_PB0; omega) (by unfold bEntryAddr; omega)]⟩⟩

/-- Helper 2 (`L_handoff` [90..107 -> 113..122]): copies `B'`, writes `m`, `T_sq`, `det_sq_fp32`, returns `a0=0, a1=m, a2=det_lo, a3=det_hi`. -/
theorem step0Run_handoff_epi {regions : MemoryRegions} {image : Image}
    {myBase sb outPtr k m ret : Nat} {R : Step0RunBases} {WinPred : State → Prop} {HandoffPred : Nat → State → Prop} {s0 sH : State}
    (hslice : SliceAt image myBase (step0RunCode myBase R))
    (hR : R.SlicesOk image) (hmy : myBase + 130 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hm40 : 40 ≤ m) (hmk : m ≤ k) (hk65 : k ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hH_mem : ∀ s1 s2, s1.mem = s2.mem → HandoffPred m s1 → HandoffPred m s2)
    (hH_post : ∀ s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * 65 * 65) ∨
      InRange a (sb + OFF_M_ACTIVE) (sb + OFF_M_ACTIVE + 8) ∨ CertTSqMod sb a ∨
      InRange a sb (sb + 16) ∨ InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 568)) →
      HandoffPred m s1 → HandoffPred m s2)
    (hD_pos : ∀ i < m, 0 < getU sH (dEntryAddr sb i) 14)
    (hT_lt : certifiedTSq m 384 (fun i => getU sH (dEntryAddr sb i) 14) < 2 ^ 128)
    (havg_lo : 384 * 2 ^ 32 ≤ (∑ i ∈ Finset.range m, log2Fp32 (getU sH (dEntryAddr sb i) 14)) / m + 9)
    (havg_hi : ((∑ i ∈ Finset.range m, log2Fp32 (getU sH (dEntryAddr sb i) 14)) / m + 9 - 384 * 2 ^ 32) / 2 ^ 32 < 95)
    (hpc : sH.pc = pcAt (myBase + 97)) (hra : s0.getReg .x1 = pcAt ret)
    (h18 : sH.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (h19 : sH.getReg .x19 = BitVec.ofNat 64 sb)
    (h20 : sH.getReg .x20 = BitVec.ofNat 64 k)
    (h23 : sH.getReg .x23 = BitVec.ofNat 64 m)
    (hsave : ∀ i < 9, rdW sH (sb + OFF_S0_STK + 584 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25)
    (hcs_oth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sH.getReg r = s0.getReg r)
    (hHand : HandoffPred m sH) :
    ∃ sf : State, GuardedRunsLe regions image sH sf 1100000 1100000 ∧
      sf.pc = pcAt ret ∧
      MemExcept sH sf (Step0InnerMod sb) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Step0RunPost sb outPtr k WinPred HandoffPred sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 130, t < (step0RunCode myBase R).length := fun t ht => by rw [step0RunCode_length]; exact ht
  have hsl_epi : SliceAt image (myBase + 120) (s8Epi8 584) := hslice.of_subslice_eq (off := 120) (by rw [step0RunCode_length]; decide) rfl
  have hm_act_buf : BufOk regions image (sb + OFF_M_ACTIVE) 1 true :=
    mem.sub_bufOk (byteOff := OFF_M_ACTIVE) (words := 1) (by unfold OFF_M_ACTIVE; omega) (by unfold OFF_M_ACTIVE REGION_AB_BYTES; omega)
  -- 1. fpCopyBOrig(sb, m, k) [97..100]
  obtain ⟨a1, ra1, hpa1, hma1, hx10_1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 97) (hfl 97 (by decide)) hpc) hpc (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 98) (hfl 98 (by decide)) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx12_3, hra3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 99) (hfl 99 (by decide)) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx1_4, hra4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 100) (hfl 100 (by decide)) hpa3) hpa3
    (pcAt_jl_small (by omega) (by have := hR.hbCopyBOrig; omega)) (by decide)
  have hma4_H : a4.mem = sH.mem := hma4.trans (hma3.trans (hma2.trans hma1))
  have hcs_a4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a4.getReg r = sH.getReg r := fun r hr h1 =>
    (hra4 r h1).trans ((hra3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans ((hra2 r (s0r_cs_ne hr).2.2.2.2.1).trans (hra1 r (s0r_cs_ne hr).2.2.2.1)))
  obtain ⟨sC, rC, hpC, hmC, hcsC, hBC⟩ := fpCopyBOrig_spec (m := m) (ret := myBase + 101) hR.hCopyBOrig mem (by omega) hk65
    (ret_lt_pow64_of_small (by omega)) hpa4 hx1_4
    (by rw [hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, h19])
    (by rw [hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_2, hra1 .x23 (by decide), h23])
    (by rw [hra4 .x12 (by decide), hx12_3, hra2 .x20 (by decide), hra1 .x20 (by decide), h20])
  have hcsC' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sC.getReg r = sH.getReg r := fun r hr h1 => (hcsC r hr).trans (hcs_a4 r hr h1)
  -- 2. Store m at OFF_M_ACTIVE [101..103] + biCertTSq(sb, m) [104..106]
  obtain ⟨b1, rb1, hpb1, hmb1, h5_b1, hrb1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 101) (hfl 101 (by decide)) hpC) hpC (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, h5_b2, hrb2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 102) (hfl 102 (by decide)) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hwb3, hfb3, hrb3⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 103) (hfl 103 (by decide)) hpb2) hpb2 hm_act_buf (by decide)
    (by rw [h5_b2, hrb1 .x19 (by decide), hcsC' .x19 (by decide) (by decide), h19, h5_b1, s0r_lui_465, bv64_add]
        exact (s0r_addr_sub sb 1928 (by decide) (by decide)).trans (by unfold OFF_M_ACTIVE; rfl))
  obtain ⟨b4, rb4, hpb4, hmb4, hx10_b4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 104) (hfl 104 (by decide)) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx11_b5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 105) (hfl 105 (by decide)) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 106) (hfl 106 (by decide)) hpb5) hpb5
    (pcAt_jl_small (by omega) (by have := hR.hbCertTSq; omega)) (by decide)
  have hmb6_3 : b6.mem = b3.mem := hmb6.trans (hmb5.trans hmb4)
  have hcs_b6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b6.getReg r = sH.getReg r := fun r hr h1 =>
    (hrb6 r h1).trans ((hrb5 r (s0r_cs_ne hr).2.2.2.2.1).trans ((hrb4 r (s0r_cs_ne hr).2.2.2.1).trans
      ((hrb3 r).trans ((hrb2 r (s0r_cs_ne hr).1).trans ((hrb1 r (s0r_cs_ne hr).1).trans (hcsC' r hr h1))))))
  have hD_b6 : ∀ i < m, getU b6 (dEntryAddr sb i) 14 = getU sH (dEntryAddr sb i) 14 := fun i hi => getU_congr fun w hw => by
    have : rdW b6 (dEntryAddr sb i + 8 * w) = rdW b3 (dEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmb6_3]
    rw [this, hfb3 _ (by unfold dEntryAddr OFF_D; omega) (by unfold dEntryAddr OFF_D OFF_M_ACTIVE; omega)]
    have : rdW b2 (dEntryAddr sb i + 8 * w) = rdW sC (dEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmb2, hmb1]
    rw [this, hmC _ (by unfold dEntryAddr OFF_D; omega) (Or.inr (by unfold dEntryAddr OFF_D OFF_B_ORIG; have := Nat.mul_le_mul (show m ≤ 65 by omega) hk65; omega))]
    unfold rdW MachineState.getMem; rw [hma4_H]
  have hT_b6 : certifiedTSq m 384 (fun i => getU b6 (dEntryAddr sb i) 14) < 2 ^ 128 := by
    rw [s0r_certifiedTSq_congr hD_b6]; exact hT_lt
  obtain ⟨sT, rT, hpT, hmT, hcsT, hTSq⟩ := biCertTSq_spec (ret := myBase + 107) hR.hCertTSq hR.hLog2 hR.hExp2 hR.hT.hU.hM.hL.hB
    hR.hbCertTSq hR.hbLog2 hR.hbExp2 mem (by omega) (by omega)
    (fun i hi => by rw [hD_b6 i hi]; exact hD_pos i hi) hT_b6 (ret_lt_pow64_of_small (by omega)) hpb6 hx1_b6
    (by rw [hrb6 .x10 (by decide), hrb5 .x10 (by decide), hx10_b4, hrb3 .x19, hrb2 .x19 (by decide), hrb1 .x19 (by decide), hcsC' .x19 (by decide) (by decide), h19])
    (by rw [hrb6 .x11 (by decide), hx11_b5, hrb4 .x23 (by decide), hrb3 .x23, hrb2 .x23 (by decide), hrb1 .x23 (by decide), hcsC' .x23 (by decide) (by decide), h23])
  have hcsT' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sT.getReg r = sH.getReg r := fun r hr h1 => (hcsT r hr).trans (hcs_b6 r hr h1)
  -- 3. fpDetSqFp32(sb, m) [107..109]
  obtain ⟨c1, rc1, hpc1, hmc1, hx10_c1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 107) (hfl 107 (by decide)) hpT) hpT (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 108) (hfl 108 (by decide)) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx1_c3, hrc3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 109) (hfl 109 (by decide)) hpc2) hpc2
    (pcAt_jl_small (by omega) (by have := hR.hbDetSqFp32; omega)) (by decide)
  have hmc3_T : c3.mem = sT.mem := hmc3.trans (hmc2.trans hmc1)
  have hcs_c3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c3.getReg r = sH.getReg r := fun r hr h1 =>
    (hrc3 r h1).trans ((hrc2 r (s0r_cs_ne hr).2.2.2.2.1).trans ((hrc1 r (s0r_cs_ne hr).2.2.2.1).trans (hcsT' r hr h1)))
  have hD_c3 : ∀ i < m, getU c3 (dEntryAddr sb i) 14 = getU sH (dEntryAddr sb i) 14 := fun i hi => getU_congr fun w hw => by
    have : rdW c3 (dEntryAddr sb i + 8 * w) = rdW sT (dEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmc3_T]
    rw [this, hmT.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold CertTSqMod InRange dEntryAddr OFF_D OFF_T_SQ OFF_DIVTMP; omega)]
    have : rdW b6 (dEntryAddr sb i + 8 * w) = rdW b3 (dEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmb6_3]
    rw [this, hfb3 _ (by unfold dEntryAddr OFF_D; omega) (by unfold dEntryAddr OFF_D OFF_M_ACTIVE; omega)]
    have : rdW b2 (dEntryAddr sb i + 8 * w) = rdW sC (dEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmb2, hmb1]
    rw [this, hmC _ (by unfold dEntryAddr OFF_D; omega) (Or.inr (by unfold dEntryAddr OFF_D OFF_B_ORIG; have := Nat.mul_le_mul (show m ≤ 65 by omega) hk65; omega))]
    unfold rdW MachineState.getMem; rw [hma4_H]
  have hsum_c3 : ∑ i ∈ Finset.range m, log2Fp32 (getU c3 (dEntryAddr sb i) 14) = ∑ i ∈ Finset.range m, log2Fp32 (getU sH (dEntryAddr sb i) 14) :=
    Finset.sum_congr rfl fun i hi => by rw [hD_c3 i (Finset.mem_range.mp hi)]
  obtain ⟨sD, rD, hpD, hmD, hcsD, hdetD, h10D, h11D⟩ := fpDetSqFp32_spec (m := m) (ret := myBase + 110) hR.hDetSqFp32 hR.hLog2 hR.hExp2 hR.hT.hU.hM.hL.hB
    hR.hbDetSqFp32 hR.hbLog2 hR.hbExp2 mem (by omega) (by omega)
    (fun i hi => by rw [hD_c3 i hi]; exact hD_pos i hi) (by rw [hsum_c3]; exact havg_lo) (by rw [hsum_c3]; exact havg_hi)
    (ret_lt_pow64_of_small (by omega)) hpc3 hx1_c3
    (by rw [hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, hcsT' .x19 (by decide) (by decide), h19])
    (by rw [hrc3 .x11 (by decide), hx11_c2, hrc1 .x23 (by decide), hcsT' .x23 (by decide) (by decide), h23])
  have hcsD' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sD.getReg r = sH.getReg r := fun r hr h1 => (hcsD r hr).trans (hcs_c3 r hr h1)
  -- 4. Return registers [110..114 -> 120] + s8Epi8 584 [120..129]
  obtain ⟨d1, rd1, hpd1, hmd1, hx12_d1, hrd1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 110) (hfl 110 (by decide)) hpD) hpD (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx13_d2, hrd2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 111) (hfl 111 (by decide)) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx11_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 112) (hfl 112 (by decide)) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx10_d4, hrd4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 113) (hfl 113 (by decide)) hpd3) hpd3 (by decide)
  obtain ⟨d5, rd5, hpd5, hmd5, hrd5⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 114) (hfl 114 (by decide)) hpd4) hpd4
    (s8m_pcAt_jl myBase (fromIdx := 114) (toIdx := 120) (by decide) (by decide))
  have hmd5_D : d5.mem = sD.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
  have hcs_d5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d5.getReg r = sH.getReg r := fun r hr h1 =>
    (hrd5 r).trans ((hrd4 r (s0r_cs_ne hr).2.2.2.1).trans ((hrd3 r (s0r_cs_ne hr).2.2.2.2.1).trans
      ((hrd2 r (s0r_cs_ne hr).2.2.2.2.2.2.1).trans ((hrd1 r (s0r_cs_ne hr).2.2.2.2.2.1).trans (hcsD' r hr h1)))))
  have hmem_D_H : MemExcept sH sD (fun a => InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * 65 * 65) ∨
      InRange a (sb + OFF_M_ACTIVE) (sb + OFF_M_ACTIVE + 8) ∨ CertTSqMod sb a ∨
      InRange a sb (sb + 16) ∨ InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 568)) := fun ad had hn => by
    have hn_det : ¬(InRange ad sb (sb + 16) ∨ InRange ad (sb + OFF_DIVTMP) (sb + OFF_DIVTMP + 80) ∨ InRange ad (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 568)) := by
      rintro (h | h | h); exact hn (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hn (Or.inr (Or.inr (Or.inl (Or.inr (by unfold InRange at h ⊢; omega))))); exact hn (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rw [hmD.rdW_eq had hn_det]
    have : rdW c3 ad = rdW sT ad := by unfold rdW MachineState.getMem; rw [hmc3_T]
    rw [this, hmT.rdW_eq had (fun h => hn (Or.inr (Or.inr (Or.inl h))))]
    have : rdW b6 ad = rdW b3 ad := by unfold rdW MachineState.getMem; rw [hmb6_3]
    rw [this, hfb3 ad had (by intro h; apply hn; right; left; unfold InRange; omega)]
    have : rdW b2 ad = rdW sC ad := by unfold rdW MachineState.getMem; rw [hmb2, hmb1]
    rw [this, hmC ad had (by have : m * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65; by_contra h; apply hn; left; unfold InRange; omega)]
    unfold rdW MachineState.getMem; rw [hma4_H]
  have hsave_d5 : ∀ i < 9, rdW d5 (sb + OFF_S0_STK + 584 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25 := fun i hi => by
    have : rdW d5 (sb + OFF_S0_STK + 584 + 8 * i) = rdW sD (sb + OFF_S0_STK + 584 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmd5_D]
    rw [this, hmem_D_H.rdW_eq (by unfold OFF_S0_STK; omega) (by unfold CertTSqMod InRange OFF_S0_STK OFF_B_ORIG OFF_M_ACTIVE OFF_T_SQ OFF_DIVTMP; omega)]
    exact hsave i hi
  obtain ⟨sf, repi, hpcf, hmf, hcsf, h10_sf, h11_sf, h12_sf, h13_sf⟩ := s8Epi8_spec hsl_epi mem (by decide) (by decide) hret hpd5
    ((hcs_d5 .x18 (by decide) (by decide)).trans h18) hsave_d5
    (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hcs_d5 r hr h1).trans (hcs_oth r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)) hra
  have hmf_D : sf.mem = sD.mem := hmf.trans hmd5_D
  have hD_sf : ∀ i < m, getU sf (dEntryAddr sb i) 14 = getU sH (dEntryAddr sb i) 14 := fun i hi => getU_congr fun w hw => by
    have : rdW sf (dEntryAddr sb i + 8 * w) = rdW sD (dEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmf_D]
    rw [this, hmem_D_H.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold CertTSqMod InRange dEntryAddr OFF_D OFF_B_ORIG OFF_M_ACTIVE OFF_T_SQ OFF_DIVTMP OFF_S0_STK; omega)]
  have hdet_sf : getU sf sb 2 = detSqFp32 m (fun i => getU sf (dEntryAddr sb i) 14) := by
    have h1 : getU sf sb 2 = getU sD sb 2 := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_D]
    rw [h1, hdetD]; exact s0r_detSqFp32_congr fun i hi => (hD_c3 i hi).trans (hD_sf i hi).symm
  have htsq_sf : getU sf (sb + OFF_T_SQ) 2 = certifiedTSq m 384 (fun i => getU sf (dEntryAddr sb i) 14) := by
    have h1 : getU sf (sb + OFF_T_SQ) 2 = getU sT (sb + OFF_T_SQ) 2 := getU_congr fun w hw => by
      have : rdW sf (sb + OFF_T_SQ + 8 * w) = rdW sD (sb + OFF_T_SQ + 8 * w) := by unfold rdW MachineState.getMem; rw [hmf_D]
      rw [this, hmD.rdW_eq (by unfold OFF_T_SQ; omega) (by unfold InRange OFF_T_SQ OFF_DIVTMP OFF_S0_STK; omega)]
      unfold rdW MachineState.getMem; rw [hmc3_T]
    rw [h1, hTSq]; exact s0r_certifiedTSq_congr fun i hi => (hD_b6 i hi).trans (hD_sf i hi).symm
  have r123 := ((((((GuardedRunsLe.of_exact (((ra1.thenDo ra2).thenDo ra3).thenDo ra4)).thenDo rC).thenDo
    (GuardedRunsLe.of_exact (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6))).thenDo rT).thenDo
    (GuardedRunsLe.of_exact ((rc1.thenDo rc2).thenDo rc3))).thenDo rD).thenDo
    (GuardedRunsLe.of_exact (((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo repi))
  have hcy_h : 4 + (32 * m * k + 15) + 6 + 600000 + 3 + (m * 850 + 210000) + 15 ≤ 1100000 := by
    have hmk65 : m * k ≤ 65 * 65 := Nat.mul_le_mul (by clear * - hmk hk65; omega) hk65
    have h32 : 32 * m * k = 32 * (m * k) := Nat.mul_assoc 32 m k
    clear * - hmk65 h32 hmk hk65; omega
  refine ⟨sf, r123.mono hcy_h hcy_h,
    hpcf,
    fun ad had hn => by
      have : rdW sf ad = rdW sD ad := by unfold rdW MachineState.getMem; rw [hmf_D]
      rw [this, hmem_D_H.rdW_eq had (by
        intro h; apply hn; unfold CertTSqMod at h; unfold Step0InnerMod S8WorkMod
        rcases h with h | h | (h | h) | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · left; right; left; unfold InRange OFF_DIVTMP at h; unfold OFF_FP_TB OFF_S0_STK; omega
        · exact Or.inr (Or.inl h)
        · left; left; unfold InRange at h ⊢; omega)],
    hcsf,
    Or.inr ⟨m, hm40, hmk,
      h10_sf.trans ((hrd5 .x10).trans (by rw [hx10_d4]; decide)),
      h11_sf.trans ((hrd5 .x11).trans ((hrd4 .x11 (by decide)).trans (hx11_d3.trans ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans ((hcsD' .x23 (by decide) (by decide)).trans h23)))))),
      by have : rdW sf (sb + OFF_M_ACTIVE) = rdW sD (sb + OFF_M_ACTIVE) := by unfold rdW MachineState.getMem; rw [hmf_D]
         rw [this, hmD.rdW_eq (by unfold OFF_M_ACTIVE; omega) (by unfold InRange OFF_M_ACTIVE OFF_DIVTMP OFF_S0_STK; omega)]
         have : rdW c3 (sb + OFF_M_ACTIVE) = rdW sT (sb + OFF_M_ACTIVE) := by unfold rdW MachineState.getMem; rw [hmc3_T]
         rw [this, hmT.rdW_eq (by unfold OFF_M_ACTIVE; omega) (by unfold CertTSqMod InRange OFF_M_ACTIVE OFF_T_SQ OFF_DIVTMP; omega)]
         have : rdW b6 (sb + OFF_M_ACTIVE) = rdW b3 (sb + OFF_M_ACTIVE + 8 * 0) := by unfold rdW MachineState.getMem; rw [hmb6_3, Nat.mul_zero, Nat.add_zero]
         rw [this, hwb3, hrb2 .x23 (by decide), hrb1 .x23 (by decide), hcsC' .x23 (by decide) (by decide), h23],
      hH_mem sD sf hmf_D.symm (hH_post sH sD hmem_D_H hHand),
      htsq_sf, hdet_sf,
      by rw [h12_sf, hrd5 .x12, hrd4 .x12 (by decide), hrd3 .x12 (by decide), hrd2 .x12 (by decide), hx12_d1, h10D, hdet_sf,
             s0r_detSqFp32_congr fun i hi => (hD_c3 i hi).trans (hD_sf i hi).symm],
      by rw [h13_sf, hrd5 .x13, hrd4 .x13 (by decide), hrd3 .x13 (by decide), hx13_d2, hrd1 .x11 (by decide), h11D, hdet_sf,
             s0r_detSqFp32_congr fun i hi => (hD_c3 i hi).trans (hD_sf i hi).symm],
      fun r hr c hc => by
        have hrkc : r * k + c < 65 * 65 := by
          have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h1 : getS sf (bOrigAddr sb k r c) 4 = getS sC (bOrigAddr sb k r c) 4 := getS_congr fun w hw => by
          have : rdW sf (bOrigAddr sb k r c + 8 * w) = rdW sD (bOrigAddr sb k r c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmf_D]
          rw [this, hmD.rdW_eq (by unfold bOrigAddr OFF_B_ORIG; omega) (by unfold InRange bOrigAddr OFF_B_ORIG OFF_DIVTMP OFF_S0_STK; omega)]
          have : rdW c3 (bOrigAddr sb k r c + 8 * w) = rdW sT (bOrigAddr sb k r c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmc3_T]
          rw [this, hmT.rdW_eq (by unfold bOrigAddr OFF_B_ORIG; omega) (by unfold CertTSqMod InRange bOrigAddr OFF_B_ORIG OFF_T_SQ OFF_DIVTMP; omega)]
          have : rdW b6 (bOrigAddr sb k r c + 8 * w) = rdW b3 (bOrigAddr sb k r c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmb6_3]
          rw [this, hfb3 _ (by unfold bOrigAddr OFF_B_ORIG; omega) (by unfold bOrigAddr OFF_B_ORIG OFF_M_ACTIVE; omega)]
          unfold rdW MachineState.getMem; rw [hmb2, hmb1]
        have h2 : getS sf (bEntryAddr sb k r c) 4 = getS sH (bEntryAddr sb k r c) 4 := getS_congr fun w hw => by
          have : rdW sf (bEntryAddr sb k r c + 8 * w) = rdW sD (bEntryAddr sb k r c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmf_D]
          rw [this, hmem_D_H.rdW_eq (by unfold bEntryAddr OFF_PB0; omega)
            (by unfold CertTSqMod InRange bEntryAddr OFF_PB0 OFF_B_ORIG OFF_M_ACTIVE OFF_T_SQ OFF_DIVTMP OFF_S0_STK; omega)]
        rw [h1, hBC r hr c hc, h2]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma4_H]⟩⟩


end Submission.Step0
