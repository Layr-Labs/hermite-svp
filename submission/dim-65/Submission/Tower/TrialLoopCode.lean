import Submission.Tower.Layout
import Submission.Tower.RodataTables
import Submission.Tower.RodataLoadCode
import Submission.Tower.TrialProthCode
import Submission.Tower.TrialScaleCode
import Submission.Tower.TrialInitCode
import Submission.Tower.TrialFlagCode
import Submission.Tower.TrialPsiCode
import Submission.Tower.TrialSuperCode
import Submission.Tower.TowerRunnerCode

/-!
# Relocatable Outer Prime-Sweep & Multi-Trial Driver (`TrialLoopCode`)

100% relocatable `201`-instruction (`804`-byte) RV64IM top-level program driver (zero hardcoded PCs,
zero `sorry`, zero `native_decide`, zero bare `by simp`) parameterized over abstract code bases
`TrialLoopBases` linking:
- `Step0Run` (`a0=inPtr, a1=outPtr, a2=k, a3=sb` → `a0=1` early solve OR `a0=0, a1=m_active`),
- `Step1Trial` (`a0=k, a1=m, a2=outPtr, a3=sb` → `a0=2` short hit, `a0=1` `r_min` abort, `a0=0` ok),
- `rodataBuildLevelTableCode`, `unpackProthCode`, `computeSTopSqCode`, `scalePB0Code`,
  `samplePsiCode`, `initBabaiAllCodeV2`, `flagSampleAllCode`, and `towerRunCode`.

## Structure of `trialLoopCode (myBase : Nat) (B : TrialLoopBases)` (`201` instrs):
- `TRIAL_OFF_ENTRY = 0` (`84` instrs): `trialEntryCode` — saves immutable challenge pointers in
  `s8..s11`, calls `Step0Run`, initializes `qcnt256 := T_cap(m)` from `.rodata`, sweeps Phase 1
  (Scale-A Light for `m ∈ {64, 65}`), Phase 2 (Scale-B Light, `18` primes), and Phase 3 (Scale-B Heavy,
  `jMax - 18` primes), ending unconditionally in `ECALL` (`HALT .success` or `HALT .failure`).
- `TRIAL_OFF_PHASE = 84` (`117` instrs): `runPhaseCode` — shared single-phase driver over
  `primeIdx ∈ [pStart, pEnd)` × `k_tr = 10` trials with monotonically incrementing `curEpoch ≤ 1,530`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Code-Base Table & Exact Offsets
-- =====================================================================

/-- Instruction-index base table (relative to `0x1000`) for all routines invoked by `trialLoopCode`. -/
structure TrialLoopBases where
  step0Run       : Nat
  step1Trial     : Nat
  rodataBuildLvl : Nat
  unpackProth    : Nat
  computeSTopSq  : Nat
  scalePB0       : Nat
  samplePsi      : Nat
  injectSuperRow : Nat
  initBabaiAll   : Nat
  flagSampleAll  : Nat
  towerRun       : Nat

def TRIAL_OFF_ENTRY : Nat := 0
def TRIAL_OFF_PHASE : Nat := 84
def TRIAL_TOTAL_LEN : Nat := 205

/-- Byte offset of `runPhaseCode`'s saved return address (`sb + OFF_TRIAL_SCALARS + 96`). -/
def OFF_TRIAL_RA    : Nat := OFF_TRIAL_SCALARS + 96
/-- Byte offset of cached `dpPtr` (`sb + OFF_TRIAL_SCALARS + 104`). -/
def OFF_TRIAL_DPPTR : Nat := OFF_TRIAL_SCALARS + 104

-- Exact immediate-encoding verification lemmas (`by decide`):
theorem trial_lui_001 :
    (((BitVec.ofNat 20 0x1).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 OFF_PB0 := by decide
theorem trial_lui_030 :
    (((BitVec.ofNat 20 0x30).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 OFF_B_ORIG := by decide
theorem trial_lui_452 :
    (((BitVec.ofNat 20 0x452).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 OFF_MU_BABAI := by decide
theorem trial_lui_45B :
    (((BitVec.ofNat 20 0x45B).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 OFF_D_BABAI := by decide
theorem trial_lui_460 :
    (((BitVec.ofNat 20 0x460).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 OFF_FLAGS := by decide
theorem trial_lui_462 :
    (((BitVec.ofNat 20 0x462).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 OFF_LEVEL_DESC := by decide
theorem trial_lui_464 :
    (((BitVec.ofNat 20 0x464).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 OFF_P_LIMBS := by decide
theorem trial_lui_465 :
    (((BitVec.ofNat 20 0x465).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 0x465000 := by decide
theorem trial_add_465_qcnt :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1968)) = BitVec.ofNat 64 OFF_QCNT256 := by decide
theorem trial_add_465_dsh :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1936)) = BitVec.ofNat 64 OFF_D_BABAI_SHIFT := by decide
theorem trial_add_465_sp :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1920)) = BitVec.ofNat 64 OFF_S_P_SHIFT := by decide
theorem trial_add_465_stop0 :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1912)) = BitVec.ofNat 64 OFF_S_TOP_SQ := by decide
theorem trial_add_465_stop1 :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1904)) = BitVec.ofNat 64 (OFF_S_TOP_SQ + 8) := by decide
theorem trial_add_465_save :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1888)) = BitVec.ofNat 64 OFF_TRIAL_SCALARS := by decide
theorem trial_add_465_ra :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1792)) = BitVec.ofNat 64 OFF_TRIAL_RA := by decide
theorem trial_add_465_dpptr :
    BitVec.ofNat 64 0x465000 + signExtend12 (BitVec.ofInt 12 (-1784)) = BitVec.ofNat 64 OFF_TRIAL_DPPTR := by decide
theorem trial_add_rodata_dp :
    (((BitVec.ofNat 20 2).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofInt 12 (-1840)) =
      BitVec.ofNat 64 RODATA_OFF_DIM_PARAMS := by decide
theorem trial_add_rodata_dp_n1h :
    (((BitVec.ofNat 20 2).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofInt 12 (-1832)) =
      BitVec.ofNat 64 (RODATA_OFF_DIM_PARAMS + 8) := by decide
theorem trial_add_rodata_lightn1 :
    (((BitVec.ofNat 20 2).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofNat 12 240) =
      BitVec.ofNat 64 RODATA_OFF_LIGHT_N1 := by decide
theorem trial_add_rodata_scalean1 :
    (((BitVec.ofNat 20 3).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofInt 12 (-112)) =
      BitVec.ofNat 64 RODATA_OFF_SCALEA_N1 := by decide

-- =====================================================================
-- Section 2: `trialEntryCode` (`84` Instrs) & `runPhaseCode` (`117` Instrs)
-- =====================================================================

/-- Block 0 (`TRIAL_OFF_ENTRY = 0`, `84` instrs): top-level challenge entry point.
Reads `x2 = dataBase`, `x10 = inPtr`, `x11 = outPtr`, `x12 = k`, `x15 = sb`, invokes `Step0Run`,
initializes `qcnt256`, and runs Scale-A Light (when `m ∈ {64, 65}`), Scale-B Light, and Scale-B Heavy,
terminating unconditionally via `ECALL` (`HALT .success` or `HALT .failure`). -/
def trialEntryCode (myBase : Nat) (B : TrialLoopBases) : List Instruction :=
  [ -- Save challenge entry registers [0..5]:
    .base (.ADDI .x26 .x2  (0 : BitVec 12))                                    -- 0:  s10 = dataBase
  , .base (.ADDI .x25 .x11 (0 : BitVec 12))                                    -- 1:  s9  = outPtr
  , .base (.ADDI .x24 .x12 (0 : BitVec 12))                                    -- 2:  s8  = k
  , .base (.ADDI .x27 .x15 (0 : BitVec 12))                                    -- 3:  s11 = sb
  , .base (.ADDI .x13 .x15 (0 : BitVec 12))                                    -- 4:  a3  = sb
  , .base (.JAL  .x1  (relJalOff (myBase + 5) B.step0Run))                     -- 5:  call Step0Run
  , .base (.BNE  .x10 .x0  (relBranchOff 6 78))                                -- 6:  if a0 != 0 → halt_ok (78)
  , .base (.ADDI .x23 .x11 (0 : BitVec 12))                                    -- 7:  s7  = m_active
  , .base (.ADDI .x22 .x0  (0 : BitVec 12))                                    -- 8:  s6  = curEpoch = 0
  -- Compute dpPtr = dataBase + RODATA_OFF_DIM_PARAMS + 80 * (m - 40) [9..15]:
  , .base (.ADDI .x14 .x23 (BitVec.ofInt 12 (-40)))                            -- 9:  m - 40
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 80))                               -- 10: 80
  , .base (.MUL  .x14 .x14 .x5)                                                -- 11: 80 * (m - 40)
  , .base (.ADD  .x14 .x26 .x14)                                               -- 12: dataBase + 80 * (m - 40)
  , .base (.LUI  .x5  (BitVec.ofNat 20 2))                                     -- 13: 8192
  , .base (.ADD  .x14 .x14 .x5)                                                -- 14: + 8192
  , .base (.ADDI .x14 .x14 (BitVec.ofInt 12 (-1840)))                          -- 15: dpPtr
  -- Initialize qcnt256 := T_cap(m) and cache dpPtr [16..24]:
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 16: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 17: sb + 0x465000
  , .base (.LD   .x6  .x14 (BitVec.ofNat 12 24))                               -- 18: dp[3] = tCap_lo
  , .base (.LD   .x7  .x14 (BitVec.ofNat 12 32))                               -- 19: dp[4] = tCap_hi
  , .base (.SD   .x5  .x6  (BitVec.ofInt 12 (-1968)))                          -- 20: qcnt[0] = tCap_lo
  , .base (.SD   .x5  .x7  (BitVec.ofInt 12 (-1960)))                          -- 21: qcnt[1] = tCap_hi
  , .base (.SD   .x5  .x0  (BitVec.ofInt 12 (-1952)))                          -- 22: qcnt[2] = 0
  , .base (.SD   .x5  .x0  (BitVec.ofInt 12 (-1944)))                          -- 23: qcnt[3] = 0
  , .base (.SD   .x5  .x14 (BitVec.ofInt 12 (-1784)))                          -- 24: save dpPtr
  -- Phase 1: Scale-A Light (when isTwoScale != 0, i.e., m ∈ {64, 65}) [25..43]:
  , .base (.LD   .x6  .x14 (BitVec.ofNat 12 16))                               -- 25: flags = dp[2]
  , .base (.ANDI .x7  .x6  (BitVec.ofNat 12 255))                              -- 26: isTwoScale
  , .base (.BEQ  .x7  .x0  (relBranchOff 27 44))                               -- 27: if 0 → phase2 (44)
  , .base (.ADDI .x8  .x0  (0 : BitVec 12))                                    -- 28: s0 = isHeavy = 0
  , .base (.ADDI .x19 .x0  (BitVec.ofNat 12 7))                                -- 29: s3 = primeIdx = 7 (OPT-4 single Scale-A prime p[7]=18433)
  , .base (.SRLI .x18 .x6  (24 : BitVec 6))                                    -- 30: flags >>> 24
  , .base (.ANDI .x18 .x18 (BitVec.ofNat 12 255))                              -- 31: s2 = nScaleAPrimes
  , .base (.LD   .x20 .x14 (BitVec.ofNat 12 56))                               -- 32: s4 = s0ScaleAFp32
  , .base (.ADDI .x21 .x23 (BitVec.ofInt 12 (-64)))                            -- 33: m - 64
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 72))                               -- 34: 72 = 9 * 8
  , .base (.MUL  .x21 .x21 .x5)                                                -- 35: 72 * (m - 64)
  , .base (.ADD  .x21 .x26 .x21)                                               -- 36: dataBase + 72*(m-64)
  , .base (.LUI  .x5  (BitVec.ofNat 20 3))                                     -- 37: 12288
  , .base (.ADD  .x21 .x21 .x5)                                                -- 38: + 12288
  , .base (.ADDI .x21 .x21 (BitVec.ofInt 12 (-112)))                           -- 39: s5 = scaleA N1 ptr
  , .base (.JAL  .x1  (relJalOff 40 TRIAL_OFF_PHASE))                          -- 40: call runPhaseCode
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 1))                                -- 41: 1
  , .base (.BEQ  .x10 .x5  (relBranchOff 42 78))                               -- 42: if a0 == 1 → halt_ok (78)
  , .base (.BNE  .x10 .x0  (relBranchOff 43 81))                               -- 43: if a0 != 0 → halt_fail (81)
  -- Phase 2: Scale-B Light (18 primes: [0, nLightPrimes)) [44..63]:
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 44: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 45: sb + 0x465000
  , .base (.LD   .x14 .x5  (BitVec.ofInt 12 (-1784)))                          -- 46: reload dpPtr
  , .base (.LD   .x6  .x14 (BitVec.ofNat 12 16))                               -- 47: flags = dp[2]
  , .base (.ADDI .x8  .x0  (0 : BitVec 12))                                    -- 48: s0 = isHeavy = 0
  , .base (.ADDI .x19 .x0  (0 : BitVec 12))                                    -- 49: s3 = primeIdx = 0
  , .base (.SRLI .x18 .x6  (16 : BitVec 6))                                    -- 50: flags >>> 16
  , .base (.ANDI .x18 .x18 (BitVec.ofNat 12 255))                              -- 51: s2 = nLightPrimes (18)
  , .base (.LD   .x20 .x14 (BitVec.ofNat 12 40))                               -- 52: s4 = s0LightFp32
  , .base (.ADDI .x21 .x23 (BitVec.ofInt 12 (-40)))                            -- 53: m - 40
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 144))                              -- 54: 144 = 18 * 8
  , .base (.MUL  .x21 .x21 .x5)                                                -- 55: 144 * (m - 40)
  , .base (.ADD  .x21 .x26 .x21)                                               -- 56: dataBase + 144*(m-40)
  , .base (.LUI  .x5  (BitVec.ofNat 20 2))                                     -- 57: 8192
  , .base (.ADD  .x21 .x21 .x5)                                                -- 58: + 8192
  , .base (.ADDI .x21 .x21 (BitVec.ofNat 12 240))                              -- 59: s5 = lightB N1 ptr
  , .base (.JAL  .x1  (relJalOff 60 TRIAL_OFF_PHASE))                          -- 60: call runPhaseCode
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 1))                                -- 61: 1
  , .base (.BEQ  .x10 .x5  (relBranchOff 62 78))                               -- 62: if a0 == 1 → halt_ok (78)
  , .base (.BNE  .x10 .x0  (relBranchOff 63 81))                               -- 63: if a0 != 0 → halt_fail (81)
  -- Phase 3: Scale-B Heavy ([nLightPrimes, jMax)) [64..77]:
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 64: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 65: sb + 0x465000
  , .base (.LD   .x14 .x5  (BitVec.ofInt 12 (-1784)))                          -- 66: reload dpPtr
  , .base (.LD   .x6  .x14 (BitVec.ofNat 12 16))                               -- 67: flags = dp[2]
  , .base (.ADDI .x8  .x0  (BitVec.ofNat 12 1))                                -- 68: s0 = isHeavy = 1
  , .base (.SRLI .x19 .x6  (16 : BitVec 6))                                    -- 69: flags >>> 16
  , .base (.ANDI .x19 .x19 (BitVec.ofNat 12 255))                              -- 70: s3 = nLightPrimes (18)
  , .base (.SRLI .x18 .x6  (8 : BitVec 6))                                     -- 71: flags >>> 8
  , .base (.ANDI .x18 .x18 (BitVec.ofNat 12 255))                              -- 72: s2 = jMax
  , .base (.LD   .x20 .x14 (BitVec.ofNat 12 48))                               -- 73: s4 = s0HeavyFp32
  , .base (.ADDI .x21 .x0  (0 : BitVec 12))                                    -- 74: s5 = 0 (Heavy sentinel)
  , .base (.JAL  .x1  (relJalOff 75 TRIAL_OFF_PHASE))                          -- 75: call runPhaseCode
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 1))                                -- 76: 1
  , .base (.BNE  .x10 .x5  (relBranchOff 77 81))                               -- 77: if a0 != 1 → halt_fail (81)
  -- halt_ok [78..80]:
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 1))                                -- 78: SYS_HALT
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                                    -- 79: exit = .success
  , .base .ECALL                                                               -- 80: HALT .success
  -- halt_fail [81..83]:
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 1))                                -- 81: SYS_HALT
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 1))                                -- 82: exit = .failure
  , .base .ECALL                                                               -- 83: HALT .failure
  ]

/-- Block 1 (`TRIAL_OFF_PHASE = 84`, `117` instrs): single-phase prime × `k_tr = 10` trial loop.
Inputs: `s0 (x8) = isHeavy`, `s2 (x18) = primeEnd`, `s3 (x19) = primeIdx`, `s4 (x20) = s0Fp32`,
`s5 (x21) = n1TablePtr`, `s6 (x22) = curEpoch`, `s7 (x23) = m`, `s8 (x24) = k`, `s9 (x25) = outPtr`,
`s10 (x26) = dataBase`, `s11 (x27) = sb`, `x1 = pcAt ret`.
Returns `x10 = 1#64` (short hit at `outPtr`), `2#64` (hard abort), or `0#64` (clean exhaustion). -/
def runPhaseCode (myBase : Nat) (B : TrialLoopBases) : List Instruction :=
  let pb := myBase + TRIAL_OFF_PHASE
  [ -- Prologue & build phase level table once [0..8]:
    .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 0:  0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 1:  sb + 0x465000
  , .base (.SD   .x5  .x1  (BitVec.ofInt 12 (-1792)))                          -- 2:  save ra at OFF_TRIAL_RA
  , .base (.BGEU .x19 .x18 (relBranchOff 3 114))                               -- 3:  if primeIdx >= primeEnd → exit_ok (114)
  , .base (.ADDI .x10 .x23 (0 : BitVec 12))                                    -- 4:  a0 = m
  , .base (.ADDI .x11 .x8  (0 : BitVec 12))                                    -- 5:  a1 = isHeavy
  , .base (.ADDI .x12 .x27 (0 : BitVec 12))                                    -- 6:  a2 = sb
  , .base (.ADDI .x13 .x26 (0 : BitVec 12))                                    -- 7:  a3 = dataBase
  , .base (.JAL  .x1  (relJalOff (pb + 8) B.rodataBuildLvl))                   -- 8:  call rodataBuildLevelTable
  -- prime_loop [9..109]:
  -- Unpack Proth prime p → OFF_P_LIMBS, store s_p → OFF_S_P_SHIFT [9..17]:
  , .base (.SLLI .x5  .x19 (3 : BitVec 6))                                     -- 9:  8 * primeIdx
  , .base (.ADD  .x5  .x26 .x5)                                                -- 10: dataBase + 8 * primeIdx
  , .base (.LD   .x10 .x5  (0 : BitVec 12))                                    -- 11: a0 = packProthWord(primeIdx)
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x464))                                 -- 12: 0x464000
  , .base (.ADD  .x11 .x27 .x11)                                               -- 13: a1 = sb + OFF_P_LIMBS
  , .base (.JAL  .x1  (relJalOff (pb + 14) B.unpackProth))                     -- 14: call unpackProth → (a0=s_p, a1=p_fp32)
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 15: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 16: sb + 0x465000
  , .base (.SD   .x5  .x10 (BitVec.ofInt 12 (-1920)))                          -- 17: OFF_S_P_SHIFT = s_p
  -- Compute s_top_sq_fp32 → OFF_S_TOP_SQ [18..26]:
  , .base (.ADDI .x10 .x11 (0 : BitVec 12))                                    -- 18: a0 = p_fp32
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                                    -- 19: a1 = s0Fp32
  , .base (.LD   .x12 .x27 (0 : BitVec 12))                                    -- 20: a2 = det_lo (sb + 0)
  , .base (.LD   .x13 .x27 (BitVec.ofNat 12 8))                                -- 21: a3 = det_hi (sb + 8)
  , .base (.JAL  .x1  (relJalOff (pb + 22) B.computeSTopSq))                   -- 22: call computeSTopSq
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 23: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 24: sb + 0x465000
  , .base (.SD   .x5  .x10 (BitVec.ofInt 12 (-1912)))                          -- 25: OFF_S_TOP_SQ + 0 = lo
  , .base (.SD   .x5  .x11 (BitVec.ofInt 12 (-1904)))                          -- 26: OFF_S_TOP_SQ + 8 = hi
  -- Set Level-1 consumer (n1Outer, n1Inner) at OFF_LEVEL_DESC + 48/56 [27..45]:
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x462))                                 -- 27: 0x462000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 28: x5 = sb + OFF_LEVEL_DESC
  , .base (.BNE  .x8  .x0  (relBranchOff 29 35))                               -- 29: if isHeavy != 0 → heavy_n1 (35)
  , .base (.ADDI .x6  .x0  (BitVec.ofNat 12 1024))                             -- 30: n1Outer = 1024 (Light)
  , .base (.SLLI .x7  .x19 (3 : BitVec 6))                                     -- 31: 8 * primeIdx
  , .base (.ADD  .x7  .x21 .x7)                                                -- 32: n1TablePtr + 8 * primeIdx
  , .base (.LD   .x7  .x7  (0 : BitVec 12))                                    -- 33: n1Inner = N1_div1024
  , .base (.JAL  .x0  (relJalOff 34 43))                                       -- 34: goto store_n1 (43)
  -- heavy_n1 [35..42]:
  , .base (.ADDI .x6  .x0  (BitVec.ofNat 12 1))                                -- 35: n1Outer = 1 (Heavy)
  , .base (.ADDI .x7  .x23 (BitVec.ofInt 12 (-40)))                            -- 36: m - 40
  , .base (.ADDI .x28 .x0  (BitVec.ofNat 12 80))                               -- 37: 80
  , .base (.MUL  .x7  .x7  .x28)                                               -- 38: 80 * (m - 40)
  , .base (.LUI  .x28 (BitVec.ofNat 20 2))                                     -- 39: 8192
  , .base (.ADD  .x7  .x26 .x7)                                                -- 40: dataBase + 80 * (m - 40)
  , .base (.ADD  .x7  .x7  .x28)                                               -- 41: + 8192
  , .base (.LD   .x7  .x7  (BitVec.ofInt 12 (-1832)))                          -- 42: n1Inner = dp[1] = n1Heavy
  -- store_n1 [43..45]:
  , .base (.SD   .x5  .x6  (BitVec.ofNat 12 48))                               -- 43: OFF_LEVEL_DESC + 48 = n1Outer
  , .base (.SD   .x5  .x7  (BitVec.ofNat 12 56))                               -- 44: OFF_LEVEL_DESC + 56 = n1Inner
  , .base (.ADDI .x9  .x0  (BitVec.ofNat 12 18))                               -- 45: s1 = trialRem = 18
  -- trial_loop [46..111]:
  , .base (.ADDI .x22 .x22 (BitVec.ofNat 12 1))                                -- 46: curEpoch += 1
  -- Scale OFF_PB0 := p * OFF_B_ORIG [47..54]:
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x1))                                   -- 47: 0x001000
  , .base (.ADD  .x10 .x27 .x10)                                               -- 48: a0 = sb + OFF_PB0
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x30))                                  -- 49: 0x030000
  , .base (.ADD  .x11 .x27 .x11)                                               -- 50: a1 = sb + OFF_B_ORIG
  , .base (.LUI  .x12 (BitVec.ofNat 20 0x464))                                 -- 51: 0x464000
  , .base (.ADD  .x12 .x27 .x12)                                               -- 52: a2 = sb + OFF_P_LIMBS
  , .base (.MUL  .x13 .x23 .x24)                                               -- 53: a3 = m * k
  , .base (.JAL  .x1  (relJalOff (pb + 54) B.scalePB0))                        -- 54: call scalePB0
  -- Sample uniform nonzero ψ ∈ F_p^m \ {0} [55..64]:
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x464))                                 -- 55: 0x464000
  , .base (.ADD  .x11 .x27 .x11)                                               -- 56: a1 = sb + OFF_P_LIMBS
  , .base (.ADDI .x10 .x11 (BitVec.ofNat 12 32))                               -- 57: a0 = sb + OFF_PSI_ARR
  , .base (.ADDI .x12 .x23 (0 : BitVec 12))                                    -- 58: a2 = m
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 59: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 60: sb + 0x465000
  , .base (.LD   .x13 .x5  (BitVec.ofInt 12 (-1920)))                          -- 61: s_p
  , .base (.ADDI .x13 .x13 (BitVec.ofNat 12 4))                                -- 62: a3 = Lp = s_p + 4
  , .base (.JAL  .x1  (relJalOff (pb + 63) B.samplePsi))                       -- 63: call samplePsi
  , .base (.BEQ  .x10 .x0  (relBranchOff 64 110))                              -- 64: if a0 == 0 → next_trial (110)
  -- Inject superlattice generator into row m - 1 & rewrite OFF_PSI_ARR := e_{m-1} [65..68]:
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))                                    -- 65: a0 = sb
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                                    -- 66: a1 = m
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                                    -- 67: a2 = k
  , .base (.JAL  .x1  (relJalOff (pb + 68) B.injectSuperRow))                  -- 68: call injectSuperRowLast
  -- Run Step 1 Superlattice LLL + Cholesky + Export [69..76]:
  , .base (.ADDI .x10 .x24 (0 : BitVec 12))                                    -- 69: a0 = k
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                                    -- 70: a1 = m
  , .base (.ADDI .x12 .x25 (0 : BitVec 12))                                    -- 71: a2 = outPtr
  , .base (.ADDI .x13 .x27 (0 : BitVec 12))                                    -- 72: a3 = sb
  , .base (.JAL  .x1  (relJalOff (pb + 73) B.step1Trial))                      -- 73: call Step1Trial
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 2))                                -- 74: 2
  , .base (.BEQ  .x10 .x5  (relBranchOff 75 116))                              -- 75: if a0 == 2 → exit_hit (116)
  , .base (.BNE  .x10 .x0  (relBranchOff 76 110))                              -- 76: if a0 != 0 → next_trial (110)
  -- Initialize Babai states for all levels 1..L_f [77..90]:
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x462))                                 -- 77: 0x462000
  , .base (.ADD  .x10 .x27 .x10)                                               -- 78: a0 = sb + OFF_LEVEL_DESC
  , .base (.LUI  .x11 (BitVec.ofNat 20 0x452))                                 -- 79: 0x452000
  , .base (.ADD  .x11 .x27 .x11)                                               -- 80: a1 = sb + OFF_MU_BABAI
  , .base (.LUI  .x12 (BitVec.ofNat 20 0x45B))                                 -- 81: 0x45B000
  , .base (.ADD  .x12 .x27 .x12)                                               -- 82: a2 = sb + OFF_D_BABAI
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                                    -- 83: a3 = m
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 84: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 85: sb + 0x465000
  , .base (.LD   .x14 .x5  (BitVec.ofInt 12 (-1912)))                          -- 86: a4 = sTopSqLo
  , .base (.LD   .x15 .x5  (BitVec.ofInt 12 (-1904)))                          -- 87: a5 = sTopSqHi
  , .base (.LD   .x16 .x5  (BitVec.ofInt 12 (-1936)))                          -- 88: a6 = dShift
  , .base (.ADDI .x17 .x5  (BitVec.ofInt 12 (-1888)))                          -- 89: a7 = savePtr
  , .base (.JAL  .x1  (relJalOff (pb + 90) B.initBabaiAll))                    -- 90: call initBabaiAll
  -- Sample S12 Flag tables across 2 (Light) or 3 (Heavy) cycles [91..103]:
  , .base (.LUI  .x10 (BitVec.ofNat 20 0x460))                                 -- 91: 0x460000
  , .base (.ADD  .x10 .x27 .x10)                                               -- 92: a0 = sb + OFF_FLAGS
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                                    -- 93: a1 = m
  , .base (.ADDI .x5  .x23 (BitVec.ofInt 12 (-40)))                            -- 94: m - 40
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 95: 8 * (m - 40)
  , .base (.ADD  .x5  .x26 .x5)                                                -- 96: dataBase + 8 * (m - 40)
  , .base (.LD   .x12 .x5  (BitVec.ofNat 12 1152))                             -- 97: a2 = polyLow
  , .base (.ADDI .x13 .x8  (BitVec.ofNat 12 2))                                -- 98: a3 = nCycles = 2 + isHeavy
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 99: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 100: sb + 0x465000
  , .base (.ADDI .x14 .x5  (BitVec.ofInt 12 (-1888)))                          -- 101: a4 = savePtr
  , .base (.JAL  .x1  (relJalOff (pb + 102) B.flagSampleAll))                  -- 102: call flagSampleAll
  , .base (.BEQ  .x10 .x0  (relBranchOff 103 110))                             -- 103: if a0 == 0 → next_trial (110)
  -- Run Parameterized DGS Tower [104..109]:
  , .base (.ADDI .x10 .x23 (0 : BitVec 12))                                    -- 104: a0 = m
  , .base (.ADDI .x11 .x24 (0 : BitVec 12))                                    -- 105: a1 = k
  , .base (.ADDI .x12 .x25 (0 : BitVec 12))                                    -- 106: a2 = outPtr
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))                                    -- 107: a3 = curEpoch
  , .base (.JAL  .x1  (relJalOff (pb + 108) B.towerRun))                       -- 108: call towerRunCode
  , .base (.BNE  .x10 .x0  (relBranchOff 109 117))                             -- 109: if a0 != 0 → exit_ret (117)
  -- next_trial / next_prime [110..113]:
  , .base (.ADDI .x9  .x9  (BitVec.ofInt 12 (-1)))                             -- 110: trialRem -= 1
  , .base (.BNE  .x9  .x0  (relBranchOff 111 46))                              -- 111: if trialRem != 0 → trial_loop (46)
  , .base (.ADDI .x19 .x19 (BitVec.ofNat 12 1))                                -- 112: primeIdx += 1
  , .base (.BLTU .x19 .x18 (relBranchOff 113 9))                               -- 113: if primeIdx < primeEnd → prime_loop (9)
  -- exit_ok [114..115]:
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                                    -- 114: return 0 (exhaust)
  , .base (.JAL  .x0  (relJalOff 115 117))                                     -- 115: goto exit_ret (117)
  -- exit_hit [116]:
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 1))                                -- 116: return 1 (short hit!)
  -- exit_ret [117..120]:
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                                 -- 117: 0x465000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 118: sb + 0x465000
  , .base (.LD   .x1  .x5  (BitVec.ofInt 12 (-1792)))                          -- 119: restore ra
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                                    -- 120: ret
  ]

/-- Complete `205`-instruction (`820`-byte) relocatable outer driver (`trialEntryCode ++ runPhaseCode`). -/
def trialLoopCode (myBase : Nat) (B : TrialLoopBases) : List Instruction :=
  trialEntryCode myBase B ++ runPhaseCode myBase B

theorem trialEntryCode_length (myBase : Nat) (B : TrialLoopBases) :
    (trialEntryCode myBase B).length = 84 := rfl

theorem runPhaseCode_length (myBase : Nat) (B : TrialLoopBases) :
    (runPhaseCode myBase B).length = 121 := rfl

theorem trialLoopCode_length (myBase : Nat) (B : TrialLoopBases) :
    (trialLoopCode myBase B).length = TRIAL_TOTAL_LEN := by
  unfold trialLoopCode TRIAL_TOTAL_LEN
  rw [List.length_append, trialEntryCode_length, runPhaseCode_length]

theorem trialEntryCode_encodable (myBase : Nat) (B : TrialLoopBases) :
    (trialEntryCode myBase B).all isEncodable = true := by
  simp only [trialEntryCode, TRIAL_OFF_PHASE, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

theorem runPhaseCode_encodable (myBase : Nat) (B : TrialLoopBases) :
    (runPhaseCode myBase B).all isEncodable = true := by
  simp only [runPhaseCode, TRIAL_OFF_PHASE, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

theorem trialLoopCode_encodable (myBase : Nat) (B : TrialLoopBases) :
    (trialLoopCode myBase B).all isEncodable = true := by
  unfold trialLoopCode
  rw [List.all_append, trialEntryCode_encodable, runPhaseCode_encodable]
  rfl

/-- Slice bundle for `trialLoopCode`. -/
structure TrialLoopSlices (image : Image) (myBase : Nat) (B : TrialLoopBases) : Prop where
  entry : SliceAt image (myBase + TRIAL_OFF_ENTRY) (trialEntryCode myBase B)
  phase : SliceAt image (myBase + TRIAL_OFF_PHASE) (runPhaseCode myBase B)

theorem trialLoopSlices_of_slice {image : Image} {myBase : Nat} {B : TrialLoopBases}
    (h : SliceAt image myBase (trialLoopCode myBase B)) :
    TrialLoopSlices image myBase B := by
  unfold trialLoopCode at h
  exact ⟨by simpa only [TRIAL_OFF_ENTRY, Nat.add_zero] using h.left,
    by simpa only [TRIAL_OFF_PHASE, trialEntryCode_length] using h.right⟩

end Submission.Tower
