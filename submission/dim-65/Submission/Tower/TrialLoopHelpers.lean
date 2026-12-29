import Submission.Tower.TrialLoopModel
import Submission.Tower.TrialProthCode
import Submission.Tower.TrialScaleCode
import Submission.Tower.TrialInitCode
import Submission.Tower.TrialFlagCode
import Submission.Tower.TrialPsiCode
import Submission.Tower.TrialSuperCode

/-!
# Outer Prime-Sweep Driver — Shared Invariants & Post-Step-1 Ready Continuation (`TrialLoopHelpers`)

Provides the shared relocatable slice bundle, memory/register invariants, framing helpers, and
post-Step-1-`.ready` specification (`runPhaseCode [73..106]`) used by `TrialLoopOneTrial`,
`TrialLoopPhaseSpec`, and `TrialLoopSpec`:
1. `TrialLoopAllSlices`, `PhaseWritten`, `scratch_sub_bufOk`, `phaseWritten_not_step0Core`,
   `phaseWritten_not_rodata`, `step1Written_sub_phaseWritten`, `towerWritten_sub_phaseWritten`,
   `kleinNDMemValid_of_rdW_eq`.
2. `TrialLoopRegs`, `TrialMemInv`, `trialMemInv_update`.
3. `runPhase_afterStep1Ready_spec`: proves `initBabaiAll` + `flagSampleAll` + `towerRun` + `BNE`
   (`runPhaseCode [73..106]`), matching the `.ready` branch of `oneTrialModel` in `ProbEq`!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand Submission.Math.ProthPrimes
open OracleComp

-- =====================================================================
-- Section 1: Slice Bundle, `PhaseWritten`, Framing & Helper Lemmas
-- =====================================================================

/-- Complete verified slice bundle for all routines called by `trialLoopCode`. -/
structure TrialLoopAllSlices (image : Image) (myBase : Nat) (B : TrialLoopBases) where
  babaiInitBase  : Nat
  flagSampleBase : Nat
  towerBase      : Nat
  TB             : TowerBases
  hTrial         : TrialLoopSlices image myBase B
  hRodataLvl     : SliceAt image B.rodataBuildLvl rodataBuildLevelTableCode
  hUnpackProth   : SliceAt image B.unpackProth unpackProthCode
  hComputeSTop   : SliceAt image B.computeSTopSq computeSTopSqCode
  hScalePB0      : SliceAt image B.scalePB0 scalePB0Code
  hSamplePsi     : SliceAt image B.samplePsi samplePsiCode
  hSuperRow      : SliceAt image B.injectSuperRow (injectSuperRowLastCode B.injectSuperRow B.scalePB0)
  hInitBabaiAll  : SliceAt image B.initBabaiAll (initBabaiAllCodeV2 B.initBabaiAll babaiInitBase)
  hBabaiInit     : SliceAt image babaiInitBase babaiInitCode
  hFlagSampleAll : SliceAt image B.flagSampleAll (flagSampleAllCode B.flagSampleAll flagSampleBase)
  hFlagSample    : SliceAt image flagSampleBase flagSampleTableCode
  hTowerSlices   : TowerRunnerSlices image towerBase TB
  hTowerBases    : TB.SlicesOk image
  hTowerRunEq    : B.towerRun = towerBase + TOWER_OFF_RUN
  hSuperRowSmall : B.injectSuperRow + 93 < 2 ^ 17
  hSmall         : myBase + TRIAL_TOTAL_LEN < 2 ^ 17 ∧ B.step0Run < 2 ^ 17 ∧ B.step1Trial < 2 ^ 17 ∧
                   B.rodataBuildLvl < 2 ^ 17 ∧ B.unpackProth < 2 ^ 17 ∧ B.computeSTopSq < 2 ^ 17 ∧
                   B.scalePB0 < 2 ^ 17 ∧ B.samplePsi < 2 ^ 17 ∧ B.initBabaiAll < 2 ^ 17 ∧
                   babaiInitBase < 2 ^ 17 ∧ B.flagSampleAll < 2 ^ 17 ∧ flagSampleBase < 2 ^ 17 ∧
                   towerBase < 2 ^ 17 ∧ B.towerRun < 2 ^ 17

/-- Complete memory footprint `runPhaseCode` may modify (strictly preserves `sb+0..16`, `OFF_B_ORIG`,
`OFF_T_SQ`, `OFF_TRIAL_DPPTR`, and `.rodata`!). -/
def PhaseWritten (sb outPtr m k a : Nat) : Prop :=
  InRange a (sb + 0x100) (sb + OFF_B_ORIG) ∨
  InRange a (sb + 0x052000) (sb + REGION_A_BYTES) ∨
  InRange a (sb + OFF_BABAI_STATES) (sb + OFF_T_SQ) ∨
  InRange a (sb + OFF_QCNT256) (sb + OFF_TRIAL_DPPTR) ∨
  InRange a (sb + OFF_TOWER_STACK) (sb + REGION_C_OFF + arenaTotalBytes m) ∨
  InRange a outPtr (outPtr + 8 * k)

/-- Scratch buffer-validity helper inside `dimensionRegions p k image` (`1 ≤ k ≤ p ≤ 65`, `40 ≤ m ≤ k`). -/
theorem scratch_sub_bufOk {image : Image} {p k m off words : Nat} {w : Bool}
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data.length ≤ MAX_DATA_BYTES)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) (hm40 : 40 ≤ m) (hmk : m ≤ k)
    (hAl : off % 8 = 0) (hEnd : off + 8 * words ≤ REGION_C_OFF + arenaTotalBytes m) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    BufOk regs image (regs.scratch.1 + off) words w := by
  dsimp only
  have hval := dimensionLayoutValid_all himg hdata hk hkp hp
  have hsbAl := (scratch_base_aligned (image := image) hk hkp hp).1
  have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
  exact bufOk_of_scratch hval hsbAl hAl (hEnd.trans hfit)

theorem output_end_le_scratch {image : Image} {p k : Nat}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 + 8 * k ≤
      (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 := by
  have ⟨houtEq, _⟩ := outputBytes_le hk hkp hp
  unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE
  dsimp only; rw [houtEq]

theorem phaseWritten_not_step0Core {sb outPtr m k a : Nat}
    (hm65 : m ≤ 65) (hk65 : k ≤ 65) (hOut : outPtr + 8 * k ≤ sb ∨ sb + REGION_C_OFF + arenaTotalBytes m ≤ outPtr)
    (h : InRange a sb (sb + 16) ∨ InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * m * k) ∨
         InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨ a = sb + OFF_TRIAL_DPPTR) :
    ¬PhaseWritten sb outPtr m k a := by
  have hmk : 32 * m * k ≤ 32 * (65 * 65) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 32 (Nat.mul_le_mul hm65 hk65)
  unfold PhaseWritten InRange at *
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    (rcases h with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | rfl <;>
      dsimp only [OFF_B_ORIG, REGION_A_BYTES, OFF_BABAI_STATES, OFF_T_SQ, OFF_QCNT256,
        OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS, OFF_TOWER_STACK, REGION_C_OFF] at * <;> omega)

theorem phaseWritten_not_rodata {image : Image} {p k m a : Nat}
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data.length ≤ MAX_DATA_BYTES)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) (hm40 : 40 ≤ m) (hmk : m ≤ k)
    (ha : Riscv.dataBase image ≤ a) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    ¬PhaseWritten regs.scratch.1 regs.output.1 m k a := by
  dsimp only
  have hval := dimensionLayoutValid_all himg hdata hk hkp hp
  have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
  have hsbEnd : (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
      REGION_C_OFF + arenaTotalBytes m ≤ Riscv.dataBase image := by
    have := hval.2.2; omega
  have houtEnd : (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 + 8 * k ≤
      (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 :=
    output_end_le_scratch hk hkp hp
  unfold PhaseWritten InRange
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    dsimp only [OFF_B_ORIG, REGION_A_BYTES, OFF_BABAI_STATES, OFF_T_SQ, OFF_QCNT256,
      OFF_TRIAL_DPPTR, OFF_TRIAL_SCALARS, OFF_TOWER_STACK, REGION_C_OFF] at * <;> omega

theorem step1Written_sub_phaseWritten {sb outPtr m k a : Nat}
    (h : Step1Written sb outPtr k a) : PhaseWritten sb outPtr m k a := by
  unfold Step1Written at h; unfold PhaseWritten InRange at *
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right; right; left
    unfold OFF_BABAI_STATES OFF_M_KLEIN OFF_KLEIN_META SIZE_KLEIN_META OFF_T_SQ at *; omega
  · right; right; left
    unfold OFF_BABAI_STATES OFF_PSI_ARR OFF_T_SQ at *; omega
  · right; right; right; left
    unfold OFF_QCNT256 OFF_D_BABAI_SHIFT OFF_TRIAL_DPPTR OFF_TRIAL_SCALARS at *; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

theorem superRowWritten_sub_phaseWritten {sb outPtr m k a : Nat}
    (hm65 : m ≤ 65) (hk65 : k ≤ 65)
    (h : SuperRowWritten sb m k a) : PhaseWritten sb outPtr m k a := by
  have hmk : 32 * m * k ≤ 32 * (65 * 65) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 32 (Nat.mul_le_mul hm65 hk65)
  unfold SuperRowWritten at h; unfold PhaseWritten InRange at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by unfold OFF_B_ORIG; omega⟩
  · exact Or.inl ⟨by omega, by unfold OFF_B_ORIG; omega⟩
  · right; right; left; unfold OFF_BABAI_STATES OFF_T_SQ; omega

theorem towerWritten_sub_phaseWritten {cfg : TowerConfig} {sb outPtr k a : Nat}
    (hk : cfg.k = k) (h : TowerWritten cfg sb outPtr a) : PhaseWritten sb outPtr cfg.m k a := by
  unfold TowerWritten ArenaWritten at h; unfold PhaseWritten InRange at *
  rcases h with h1 | h2 | h3 | h4 | h5 | ⟨h6, _⟩
  · right; right; left
    unfold OFF_BABAI_STATES KLEIN_OFF_SAVE OFF_T_SQ at *; omega
  · right; right; right; left
    unfold OFF_QCNT256 OFF_TRIAL_DPPTR OFF_TRIAL_SCALARS at *; omega
  · right; right; right; right; left
    unfold OFF_TOWER_STACK REGION_C_OFF at *; omega
  · right; right; right; right; left
    unfold OFF_TOWER_STACK OFF_VEC_SCRATCH OFF_VEC_SCRATCH_END REGION_C_OFF at *; omega
  · subst hk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
  · right; right; right; right; left
    unfold OFF_TOWER_STACK REGION_C_OFF at *; omega

/-- Direct congruence for `KleinNDMemValid`: only reads `[sb + KLEIN_OFF_M, +16*tri)` and `[sb + KLEIN_OFF_PARAMS, +32*m)`. -/
theorem kleinNDMemValid_of_rdW_eq {regions : MemoryRegions} {image : Image}
    {s s' : State} {sb outZPtr m : Nat} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam}
    (h : KleinNDMemValid regions image s sb outZPtr m M params)
    (hEq : ∀ a,
      (sb + KLEIN_OFF_M ≤ a ∧ a < sb + KLEIN_OFF_M + 16 * kleinTriWords m) ∨
      (sb + KLEIN_OFF_PARAMS ≤ a ∧ a < sb + KLEIN_OFF_PARAMS + 32 * m) →
      rdW s' a = rdW s a) :
    KleinNDMemValid regions image s' sb outZPtr m M params := by
  obtain ⟨hm1, hm65, hMbuf, hPbuf, hSbuf, hQbuf, hObuf, hdisj, hMval, hPval⟩ := h
  refine ⟨hm1, hm65, hMbuf, hPbuf, hSbuf, hQbuf, hObuf, hdisj, ?_, ?_⟩
  · intro j i hji him
    have hidx := kleinMIndex_lt_tri hji him
    rw [hEq _ (Or.inl ⟨by omega, by omega⟩), hEq _ (Or.inl ⟨by omega, by omega⟩)]
    exact hMval j i hji him
  · intro j hjm
    rw [hEq _ (Or.inr ⟨by omega, by omega⟩), hEq _ (Or.inr ⟨by omega, by omega⟩),
        hEq _ (Or.inr ⟨by omega, by omega⟩), hEq _ (Or.inr ⟨by omega, by omega⟩)]
    exact hPval j hjm

theorem pcAt_br_tl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem pcAt_jl_abs_tl {fromIdx toIdx : Nat}
    (hf : fromIdx < 2 ^ 17) (ht : toIdx < 2 ^ 17) :
    pcAt fromIdx + signExtend21 (relJalOff fromIdx toIdx) = pcAt toIdx := by
  simpa only [Nat.zero_add] using
    pcAt_add_signExtend21_rel (base := 0) (fromIdx := fromIdx) (toIdx := toIdx) (by omega) (by omega)

theorem isBabaiSaved_ne_tl {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
    r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem isBabaiSaved_of_calleeSaved {r : Reg} (hr : IsCalleeSaved r) : IsBabaiSaved r := by
  unfold IsCalleeSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isCalleeSaved_ne_tl {r : Reg} (hr : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
    r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 :=
  isBabaiSaved_ne_tl (isBabaiSaved_of_calleeSaved hr)

-- =====================================================================
-- Section 2: `TrialLoopRegs`, `TrialMemInv` & `trialMemInv_update`
-- =====================================================================

/-- Callee-saved register invariant inside `runPhaseCode`'s trial loop (`[46..107]`). -/
def TrialLoopRegs (isHeavy : Bool) (trialRem pEnd pIdx s0Fp32 n1TblPtr curEpoch m k outPtr dataBase sb : Nat)
    (s : State) : Prop :=
  s.getReg .x8  = BitVec.ofNat 64 (if isHeavy then 1 else 0) ∧
  s.getReg .x9  = BitVec.ofNat 64 trialRem ∧
  s.getReg .x18 = BitVec.ofNat 64 pEnd ∧
  s.getReg .x19 = BitVec.ofNat 64 pIdx ∧
  s.getReg .x20 = BitVec.ofNat 64 s0Fp32 ∧
  s.getReg .x21 = BitVec.ofNat 64 n1TblPtr ∧
  s.getReg .x22 = BitVec.ofNat 64 curEpoch ∧
  s.getReg .x23 = BitVec.ofNat 64 m ∧
  s.getReg .x24 = BitVec.ofNat 64 k ∧
  s.getReg .x25 = BitVec.ofNat 64 outPtr ∧
  s.getReg .x26 = BitVec.ofNat 64 dataBase ∧
  s.getReg .x27 = BitVec.ofNat 64 sb

/-- Memory invariant held before/after every trial at prime `pIdx` in `runPhaseCode`. -/
structure TrialMemInv {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m pIdx s0Fp32 detSqFp32 n1Out n1In maxEp q : Nat) (isHeavy : Bool) (s : State) : Prop where
  hpIdx     : pIdx < 144
  hpMode    : isHeavy = false → pIdx < 18
  hRo       : RodataLoaded image s
  hStep0    : C.Step0Post s m
  hDetLo    : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 0) =
                BitVec.ofNat 64 (detSqFp32 % 2 ^ 64)
  hDetHi    : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 8) =
                BitVec.ofNat 64 (detSqFp32 / 2 ^ 64)
  hLvlTbl   : LevelTableValid s (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 m isHeavy
  hN1OutMem : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_LEVEL_DESC + 48) =
                BitVec.ofNat 64 n1Out
  hN1InMem  : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_LEVEL_DESC + 56) =
                BitVec.ofNat 64 n1In
  hPLimbs   : getU s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_P_LIMBS) 4 =
                (prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)).val
  hP3Zero   : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_P_LIMBS + 24) = 0#64
  hSpMem    : rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_S_P_SHIFT) =
                BitVec.ofNat 64 (Nat.log2 (prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)).val - 3)
  hSTopLo   : let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
              let sp := Nat.log2 e.val - 3
              let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
              rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_S_TOP_SQ) =
                BitVec.ofNat 64 (sTopSq % 2 ^ 64)
  hSTopHi   : let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
              let sp := Nat.log2 e.val - 3
              let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
              rdW s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_S_TOP_SQ + 8) =
                BitVec.ofNat 64 (sTopSq / 2 ^ 64)
  hQcnt     : let sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
              qcnt256Val (rdW s (sb + OFF_QCNT256 + 0)) (rdW s (sb + OFF_QCNT256 + 8))
                         (rdW s (sb + OFF_QCNT256 + 16)) (rdW s (sb + OFF_QCNT256 + 24)) = q
  hEpochs   : RegionCEpochsLe s (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 m maxEp

/-- Framing helper: `TrialMemInv` is preserved by any write that touches none of its read-only metadata
(including `.rodata` in `[dataBase image, 2^64)`), keeps `qcnt256Val = q'`, and advances `RegionCEpochsLe`. -/
theorem trialMemInv_update {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    {C : Step0Step1Contract p k image B basis}
    {m pIdx s0Fp32 detSqFp32 n1Out n1In maxEp maxEp' q q' : Nat} {isHeavy : Bool} {s s' : State}
    (hInv : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In maxEp q isHeavy s)
    (hPres : ∀ a,
      InRange a (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 16) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_B_ORIG)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_B_ORIG + 32 * m * k) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_LEVEL_DESC)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_P_LIMBS)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_P_LIMBS + 32) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ + 16) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_S_P_SHIFT)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_S_TOP_SQ + 16) ∨
      InRange a (Riscv.dataBase image) (2 ^ 64) →
      rdW s' a = rdW s a)
    (hQ' : let sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
           qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                      (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q')
    (hEp' : RegionCEpochsLe s' (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 m maxEp') :
    TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In maxEp' q' isHeavy s' := by
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  have hLvlEq : ∀ off, off < LEVEL_TABLE_BYTES → rdW s' (sb + OFF_LEVEL_DESC + off) = rdW s (sb + OFF_LEVEL_DESC + off) :=
    fun off ho => hPres _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  refine
    { hpIdx := hInv.hpIdx
      hpMode := hInv.hpMode
      hRo := ⟨hInv.hRo.1, fun idx hidx => by
        have hdb := fullRodata_dataBase_eq hInv.hRo.1
        rw [fullRodataWords_length] at hidx
        have h1 := hPres (Riscv.dataBase image + 8 * idx)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Nat.le_add_right _ _, by rw [hdb]; unfold RODATA_TOTAL_BYTES RODATA_TOTAL_WORDS at *; omega⟩))))))
        exact h1.trans (hInv.hRo.2 idx (by rw [fullRodataWords_length]; exact hidx))⟩
      hStep0 := C.step0Post_congr (fun a ha => by
        rcases ha with h1 | h2 | h3
        · exact hPres a (Or.inl h1)
        · exact hPres a (Or.inr (Or.inl h2))
        · exact hPres a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))) hInv.hStep0
      hDetLo := (hPres _ (Or.inl ⟨by dsimp only [sb, regs]; omega, by dsimp only [sb, regs]; omega⟩)).trans hInv.hDetLo
      hDetHi := (hPres _ (Or.inl ⟨by dsimp only [sb, regs]; omega, by dsimp only [sb, regs]; omega⟩)).trans hInv.hDetHi
      hLvlTbl := by
        refine ⟨?_, fun l hl1 hlL => ?_⟩
        · rcases hInv.hLvlTbl.1 with ⟨r0, r1, r2, r3, r4, r5⟩
          exact ⟨(hLvlEq 0 (by decide)).trans r0, (hLvlEq 8 (by decide)).trans r1,
                 (hLvlEq 16 (by decide)).trans r2, (hLvlEq 24 (by decide)).trans r3,
                 (hLvlEq 32 (by decide)).trans r4, (hLvlEq 40 (by decide)).trans r5⟩
        · have hL13 : l ≤ 13 := by
            unfold towerLevels at hlL; cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlL <;> omega
          rcases hInv.hLvlTbl.2 l hl1 hlL with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
          have hSlot : ∀ off, off < 64 →
              rdW s' (levelSlotAddr sb l + off) = rdW s (levelSlotAddr sb l + off) := fun off ho => by
            rw [show levelSlotAddr sb l + off = sb + OFF_LEVEL_DESC + (LEVEL_DESC_STRIDE * l + off) by
              unfold levelSlotAddr; omega]
            exact hLvlEq _ (by unfold LEVEL_DESC_STRIDE LEVEL_TABLE_BYTES; omega)
          exact ⟨(hSlot 0 (by decide)).trans r0, (hSlot 8 (by decide)).trans r1,
                 (hSlot 16 (by decide)).trans r2, (hSlot 24 (by decide)).trans r3,
                 (hSlot 32 (by decide)).trans r4, (hSlot 40 (by decide)).trans r5,
                 (hSlot 48 (by decide)).trans r6, (hSlot 56 (by decide)).trans r7⟩
      hN1OutMem := (hLvlEq 48 (by decide)).trans hInv.hN1OutMem
      hN1InMem := (hLvlEq 56 (by decide)).trans hInv.hN1InMem
      hPLimbs := (getU_congr fun i hi => hPres _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [sb, regs]; omega, by dsimp only [sb, regs]; omega⟩))))).trans hInv.hPLimbs
      hP3Zero := (hPres _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [sb, regs]; omega, by dsimp only [sb, regs]; omega⟩))))).trans hInv.hP3Zero
      hSpMem := (hPres _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [sb, regs]; omega, by dsimp only [sb, regs, OFF_S_P_SHIFT, OFF_S_TOP_SQ]; omega⟩))))))).trans hInv.hSpMem
      hSTopLo := (hPres _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [sb, regs, OFF_S_P_SHIFT, OFF_S_TOP_SQ]; omega, by dsimp only [sb, regs]; omega⟩))))))).trans hInv.hSTopLo
      hSTopHi := (hPres _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [sb, regs, OFF_S_P_SHIFT, OFF_S_TOP_SQ]; omega, by dsimp only [sb, regs]; omega⟩))))))).trans hInv.hSTopHi
      hQcnt := hQ'
      hEpochs := hEp' }

-- =====================================================================
-- Section 3: Post-Step-1 `.ready` Continuation (`runPhaseCode [73..106]`)
-- =====================================================================

/-- Pure `ProbComp` model of the `.ready` continuation (`drawFlagPairs` + `towerRunModel`). -/
noncomputable def afterStep1ReadyModel (m k : Nat) (hm1 : 1 ≤ m) (isHeavy : Bool) (sb sTopSq dShift n1Out n1In q : Nat)
    (M_b : Fin m → Fin m → Int) (D_b : Fin m → Nat)
    (M_k : Nat → Nat → Int) (P_k : Nat → KleinCoordParam)
    (isShort : (Fin m → Int) → Bool) : ProbComp (Nat × Nat) :=
  let nCyc := if isHeavy then 3 else 2
  do
    let ps ← drawFlagPairs nCyc
    let alphasList := ps.map fun pr => (pr.1.toNat + pr.2.toNat * 2 ^ 64) % 2 ^ m
    if ∀ c, c < nCyc → alphasList.getD c 0 ≠ 0 then
      let alphas : Fin 3 → Nat := fun c => alphasList.getD c.val 0
      let babai : Nat → Babai2MParams m := fun l =>
        let d := towerLevelDesc m isHeavy l
        initParams M_b D_b (levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift)
      let cfg := mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k
      let r ← towerRunModel cfg hm1 isShort (TowerArenaState.empty m) q
      pure (if r.1 = 1 then 1 else 0, r.2.2.2)
    else
      pure (0, q)

/-- Exact specification of `runPhaseCode [73..106]` after `Step1Trial` returned `.ready`:
executes `initBabaiAll` (`[73..86]`), `flagSampleAll` (`[87..98]`), and `towerRun` + `BNE` (`[99..105]`),
matching `afterStep1ReadyModel` in `ProbEq` within `1410000 + maxTowerRunDetCyc m isHeavy n1Out n1In + 28 * (q - q')` cycles! -/
theorem runPhase_afterStep1Ready_spec {p k : Nat} {image : Image} {myBase : Nat} {B : TrialLoopBases}
    {basis : Basis k} (hS : TrialLoopAllSlices image myBase B)
    (C : Step0Step1Contract p k image B basis)
    (himg : image.byteSize < MAX_PROGRAM_BYTES) (hdata : image.data = fullRodata)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65)
    {m trialRem pEnd pIdx s0Fp32 detSqFp32 n1TblPtr curEpoch n1Out n1In q : Nat} {isHeavy : Bool}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hm1 : 1 ≤ m)
    (hEpLt : curEpoch + 1 < 2 ^ 15)
    (hN1Out : n1Out < 2 ^ 63) (hN1In : n1In < 2 ^ 63) (hN1Pos : n1Out = 0 ∨ 1 ≤ n1In)
    {M_b : Fin m → Fin m → Int} {D_b : Fin m → Nat} {dShift : Nat}
    {M_k : Nat → Nat → Int} {P_k : Nat → KleinCoordParam} {isShort : (Fin m → Int) → Bool}
    {s1 : State}
    (hInvS1 : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In curEpoch q isHeavy s1)
    (hpc73 : s1.pc = pcAt (myBase + TRIAL_OFF_PHASE + 77))
    (hR1 : TrialLoopRegs isHeavy trialRem pEnd pIdx s0Fp32 n1TblPtr (curEpoch + 1) m k
             (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).output.1 (Riscv.dataBase image)
             (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 s1)
    (hsTopLt :
      let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hInvS1.hpIdx)
      let sp := Nat.log2 e.val - 3
      computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32 < 2 ^ 124)
    (hdShLt : dShift < 2 ^ 20)
    (hCap :
      let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hInvS1.hpIdx)
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41)
    (hdShMem : rdW s1 ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_D_BABAI_SHIFT) =
      BitVec.ofNat 64 dShift)
    (hDMem : ∀ j : Fin m,
      rdW s1 ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_D_BABAI + 8 * j.val) =
        BitVec.ofNat 64 (D_b j) ∧ 0 < D_b j ∧ D_b j < 2 ^ 42)
    (hMMem : ∀ r j : Fin m, r < j →
      (rdW s1 ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_MU_BABAI + 8 * (j.val * m + r.val))).toInt =
        M_b j r ∧ -(2 ^ 63 : Int) ≤ M_b j r ∧ M_b j r < 2 ^ 63)
    (hKlMem : ∀ l, l ≤ 13 →
      KleinNDMemValid (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image s1
        (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + wCurOff l) m M_k P_k)
    (hBabW : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
      let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hInvS1.hpIdx)
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      let d := towerLevelDesc m isHeavy l
      let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
      wordsPerVec (initParams M_b D_b csSq).B ≤ towerSlotWords isHeavy)
    (hIsShEq : step3IsShort s1 (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 k m = isShort)
    (hVerHSVP : ∀ wOut v,
      Step3VerifiedVec s1 (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 k m wOut v →
      HermiteShortVector GAMMA_NUM GAMMA_DEN basis (fun i => (v i).toInt)) :
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hInvS1.hpIdx)
    let sp := Nat.log2 e.val - 3
    let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    let detLim := 820000 + maxTowerRunDetCyc m isHeavy n1Out n1In
    ∃ joint : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
      RandCps image (some regs) s1 (Prod.fst <$> joint) (detLim + 28 * q) (detLim + 28 * q) ∧
      ProbEq (Prod.snd <$> joint)
        (afterStep1ReadyModel m k hm1 isHeavy sb sTopSq dShift n1Out n1In q M_b D_b M_k P_k isShort) ∧
      ∀ res ∈ support joint,
        let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
        MemExcept s1 st' (PhaseWritten sb outPtr m k) ∧
        rdW st' (sb + OFF_TRIAL_RA) = rdW s1 (sb + OFF_TRIAL_RA) ∧
        (∀ r, IsBabaiSaved r → r ≠ .x1 → st'.getReg r = s1.getReg r) ∧
        q' ≤ q ∧ res.1.2.1 ≤ detLim + 28 * (q - q') ∧ cy ≤ detLim + 28 * (q - q') ∧
        (code = 0 →
          st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 110) ∧
          TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) q' isHeavy st' ∧
          TrialLoopRegs isHeavy trialRem pEnd pIdx s0Fp32 n1TblPtr (curEpoch + 1) m k outPtr (Riscv.dataBase image) sb st') ∧
        (code = 1 →
          st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 117) ∧ st'.getReg .x10 = 1#64 ∧
          HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
        (code = 2 → st'.pc = pcAt (myBase + TRIAL_OFF_PHASE + 117) ∧ st'.getReg .x10 = 2#64) ∧
        (code = 0 ∨ code = 1 ∨ code = 2) := by
  classical
  set regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  set outPtr := regs.output.1
  set db := Riscv.dataBase image
  set pb := myBase + TRIAL_OFF_PHASE
  have hpIdx := hInvS1.hpIdx
  set e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
  set sp := Nat.log2 e.val - 3
  set sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
  set detLim := 820000 + maxTowerRunDetCyc m isHeavy n1Out n1In
  have hdataLen : image.data.length ≤ MAX_DATA_BYTES := by rw [hdata]; exact fullRodata_length_le
  have hval := dimensionLayoutValid_all himg hdataLen hk hkp hp
  have hsbAl : sb % 8 = 0 := (scratch_base_aligned (image := image) hk hkp hp).1
  have hfit := arena_fits_scratch himg hk hkp hp hm40 (by omega)
  have hArenaEnd : sb + REGION_C_OFF + arenaTotalBytes m < 2 ^ 64 := by
    have h1 := hval.2.2
    have h2 : db < 2 ^ 64 := by
      have h3 : 0 < image.data.length := by rw [hdata, fullRodata_length]; decide
      unfold db Riscv.dataBase MEMORY_BYTES; omega
    dsimp only [sb, db, regs] at h1 h2 hfit ⊢; omega
  have hOutDisj : outPtr + 8 * k ≤ sb ∨ sb + REGION_C_OFF + arenaTotalBytes m ≤ outPtr :=
    Or.inl (output_end_le_scratch hk hkp hp)
  have hsbLt63 : sb + REGION_B_OFF + REGION_B_BYTES < 2 ^ 63 := by
    have h1 := (scratch_base_aligned (image := image) hk hkp hp).2
    dsimp only [sb, regs, REGION_B_OFF, REGION_B_BYTES] at *; omega
  have heBd := prothTable_entry_bounds ⟨pIdx, hpIdx⟩
  dsimp only at heBd
  -- 1. `[73..86]`: setup & call `initBabaiAll`
  obtain ⟨e0, re0, hpce0, hme0, hx10_e0, hre0⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 77) (by rw [runPhaseCode_length]; decide) hpc73) hpc73 (by decide)
  obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 78) (by rw [runPhaseCode_length]; decide) hpce0) hpce0 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx11_e2, hre2⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 79) (by rw [runPhaseCode_length]; decide) hpce1) hpce1 (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx11_e3, hre3⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 80) (by rw [runPhaseCode_length]; decide) hpce2) hpce2 (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx12_e4, hre4⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 81) (by rw [runPhaseCode_length]; decide) hpce3) hpce3 (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx12_e5, hre5⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 82) (by rw [runPhaseCode_length]; decide) hpce4) hpce4 (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx13_e6, hre6⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 83) (by rw [runPhaseCode_length]; decide) hpce5) hpce5 (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx5_e7, hre7⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 84) (by rw [runPhaseCode_length]; decide) hpce6) hpce6 (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx5_e8, hre8⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 85) (by rw [runPhaseCode_length]; decide) hpce7) hpce7 (by decide)
  have hme8 : e8.mem = s1.mem :=
    hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))))))
  have hx5_e8eq : e8.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_e8, hre7 .x27 (by decide), hre6 .x27 (by decide), hre5 .x27 (by decide), hre4 .x27 (by decide),
        hre3 .x27 (by decide), hre2 .x27 (by decide), hre1 .x27 (by decide), hre0 .x27 (by decide),
        hR1.2.2.2.2.2.2.2.2.2.2.2, hx5_e7, trial_lui_465, bv64_add]
  have hSTopBuf : BufOk regs image (sb + OFF_S_TOP_SQ) 2 false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S_TOP_SQ; decide)
      (by unfold OFF_S_TOP_SQ REGION_C_OFF; omega)
  have hDShBuf : BufOk regs image (sb + OFF_D_BABAI_SHIFT) 1 false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_D_BABAI_SHIFT; decide)
      (by unfold OFF_D_BABAI_SHIFT REGION_C_OFF; omega)
  obtain ⟨e9, re9, hpce9, hme9, hx14_e9, hre9⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 86) (by rw [runPhaseCode_length]; decide) hpce8) hpce8 hSTopBuf
      (i := 0) (by decide) (by rw [hx5_e8eq, ← bv64_add, BitVec.add_assoc, trial_add_465_stop0, Nat.mul_zero, Nat.add_zero, bv64_add]) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx15_e10, hre10⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 87) (by rw [runPhaseCode_length]; decide) hpce9) hpce9 hSTopBuf
      (i := 1) (by decide) (by rw [hre9 .x5 (by decide), hx5_e8eq, ← bv64_add, BitVec.add_assoc, trial_add_465_stop1, bv64_add]; exact congrArg (BitVec.ofNat 64) (by omega)) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx16_e11, hre11⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 88) (by rw [runPhaseCode_length]; decide) hpce10) hpce10 hDShBuf
      (i := 0) (by decide) (by rw [hre10 .x5 (by decide), hre9 .x5 (by decide), hx5_e8eq, ← bv64_add, BitVec.add_assoc, trial_add_465_dsh, Nat.mul_zero, Nat.add_zero, bv64_add]) (by decide)
  obtain ⟨e12, re12, hpce12, hme12, hx17_e12, hre12⟩ :=
    step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 89) (by rw [runPhaseCode_length]; decide) hpce11) hpce11 (by decide)
  obtain ⟨e13, re13, hpce13, hme13, hx1_e13, hre13⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 90) (by rw [runPhaseCode_length]; decide) hpce12) hpce12
      (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.2.2.2.2.2.2.1) (by decide)
  have re013 := (((re0.thenDo re1).thenDo (re2.thenDo re3)).thenDo
    (((re4.thenDo re5).thenDo (re6.thenDo re7)).thenDo ((re8.thenDo re9).thenDo (re10.thenDo re11)))).thenDo (re12.thenDo re13)
  have hme13_s1 : e13.mem = s1.mem := hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans hme8))))
  have hsav_e13 : ∀ r, IsBabaiSaved r → r ≠ .x1 → e13.getReg r = s1.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_tl hr
    exact (hre13 r h1).trans ((hre12 r hne.2.2.2.2.2.2.2.2.2.2.1).trans ((hre11 r hne.2.2.2.2.2.2.2.2.2.1).trans
      ((hre10 r hne.2.2.2.2.2.2.2.2.1).trans ((hre9 r hne.2.2.2.2.2.2.2.1).trans ((hre8 r hne.1).trans
        ((hre7 r hne.1).trans ((hre6 r hne.2.2.2.2.2.2.1).trans ((hre5 r hne.2.2.2.2.2.1).trans
          ((hre4 r hne.2.2.2.2.2.1).trans ((hre3 r hne.2.2.2.2.1).trans ((hre2 r hne.2.2.2.2.1).trans
            ((hre1 r hne.2.2.2.1).trans (hre0 r hne.2.2.2.1)))))))))))))
  have hBabStBuf : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy → BufOk regs image (sb + babaiStateOff l) (stateWords m) true := fun l hl1 hlL => by
    have hL13 : l ≤ 13 := by
      unfold towerLevels at hlL; cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlL <;> omega
    have hsw : 8 * stateWords m ≤ BABAI_STATE_STRIDE := by
      unfold stateWords triWords BABAI_STATE_STRIDE
      have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul (by omega) (by omega); omega
    exact scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk
      (by unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE; omega)
      (by unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE REGION_C_OFF at *; omega)
  have hMuBuf : BufOk regs image (sb + OFF_MU_BABAI) (m * m) false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_MU_BABAI; decide)
      (by have : m * m ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega); unfold OFF_MU_BABAI REGION_C_OFF; omega)
  have hDBuf : BufOk regs image (sb + OFF_D_BABAI) m false :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_D_BABAI; decide)
      (by unfold OFF_D_BABAI REGION_C_OFF; omega)
  have hDescBuf : BufOk regs image (levelHeaderAddr sb) LEVEL_TABLE_WORDS false := by
    unfold levelHeaderAddr
    exact scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_LEVEL_DESC; decide)
      (by unfold OFF_LEVEL_DESC LEVEL_TABLE_WORDS REGION_C_OFF; omega)
  have hSave12 : BufOk regs image (sb + OFF_TRIAL_SCALARS) 12 true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_TRIAL_SCALARS; decide)
      (by unfold OFF_TRIAL_SCALARS REGION_C_OFF; omega)
  have hLvlE13 : LevelTableValid e13 sb m isHeavy :=
    (trialMemInv_update hInvS1 (fun _ _ => by unfold rdW MachineState.getMem; rw [hme13_s1])
      (by unfold rdW MachineState.getMem; rw [hme13_s1])
      (regionCEpochsLe_of_nonArena hm40 (by omega) hInvS1.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hme13_s1])).hLvlTbl
  obtain ⟨sb1, rBab, hpcsb1, hme_sb1, hBabValid, hsav_sb1⟩ :=
    initBabaiAll_spec (regions := regs) (isHeavy := isHeavy) (M := M_b) (D := D_b)
      (sTopSq := sTopSq) (dShift := dShift) (savePtr := sb + OFF_TRIAL_SCALARS) (ret := pb + 91)
      hS.hInitBabaiAll hS.hBabaiInit
      ⟨hS.hSmall.2.2.2.2.2.2.2.2.1, hS.hSmall.2.2.2.2.2.2.2.2.2.1⟩
      hsbLt63 hBabStBuf hMuBuf hDBuf hDescBuf hSave12
      ⟨le_refl _, by unfold OFF_TRIAL_SCALARS OFF_TOWER_STACK; omega⟩
      hm40 (by omega)
      (fun r j hrj => by unfold rdW MachineState.getMem; rw [hme13_s1]; exact (hMMem r j hrj).1)
      (fun j r hrj => by have := hMMem r j hrj; omega)
      (fun j => by unfold rdW MachineState.getMem; rw [hme13_s1]; exact (hDMem j).1)
      (fun j => ⟨(hDMem j).2.1, (hDMem j).2.2⟩)
      hLvlE13.1 hLvlE13.2 hsTopLt hdShLt hCap
      (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hpce13 hx1_e13
      (by rw [hre13 .x10 (by decide), hre12 .x10 (by decide), hre11 .x10 (by decide), hre10 .x10 (by decide),
              hre9 .x10 (by decide), hre8 .x10 (by decide), hre7 .x10 (by decide), hre6 .x10 (by decide),
              hre5 .x10 (by decide), hre4 .x10 (by decide), hre3 .x10 (by decide), hre2 .x10 (by decide),
              hx10_e1, hre0 .x27 (by decide), hR1.2.2.2.2.2.2.2.2.2.2.2, hx10_e0, trial_lui_462, bv64_add])
      (by rw [hre13 .x11 (by decide), hre12 .x11 (by decide), hre11 .x11 (by decide), hre10 .x11 (by decide),
              hre9 .x11 (by decide), hre8 .x11 (by decide), hre7 .x11 (by decide), hre6 .x11 (by decide),
              hre5 .x11 (by decide), hre4 .x11 (by decide), hx11_e3, hre2 .x27 (by decide), hre1 .x27 (by decide),
              hre0 .x27 (by decide), hR1.2.2.2.2.2.2.2.2.2.2.2, hx11_e2, trial_lui_452, bv64_add])
      (by rw [hre13 .x12 (by decide), hre12 .x12 (by decide), hre11 .x12 (by decide), hre10 .x12 (by decide),
              hre9 .x12 (by decide), hre8 .x12 (by decide), hre7 .x12 (by decide), hre6 .x12 (by decide),
              hx12_e5, hre4 .x27 (by decide), hre3 .x27 (by decide), hre2 .x27 (by decide), hre1 .x27 (by decide),
              hre0 .x27 (by decide), hR1.2.2.2.2.2.2.2.2.2.2.2, hx12_e4, trial_lui_45B, bv64_add])
      (by rw [hre13 .x13 (by decide), hre12 .x13 (by decide), hre11 .x13 (by decide), hre10 .x13 (by decide),
              hre9 .x13 (by decide), hre8 .x13 (by decide), hre7 .x13 (by decide), hx13_e6, hre5 .x23 (by decide),
              hre4 .x23 (by decide), hre3 .x23 (by decide), hre2 .x23 (by decide), hre1 .x23 (by decide),
              hre0 .x23 (by decide), hR1.2.2.2.2.2.2.2.1])
      (by rw [hre13 .x14 (by decide), hre12 .x14 (by decide), hre11 .x14 (by decide), hre10 .x14 (by decide),
              hx14_e9, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [hme8]; exact hInvS1.hSTopLo)
      (by rw [hre13 .x15 (by decide), hre12 .x15 (by decide), hre11 .x15 (by decide), hx15_e10]
          unfold rdW MachineState.getMem; rw [hme9, hme8]; exact hInvS1.hSTopHi)
      (by rw [hre13 .x16 (by decide), hre12 .x16 (by decide), hx16_e11, Nat.mul_zero, Nat.add_zero]
          unfold rdW MachineState.getMem; rw [hme10, hme9, hme8]; exact hdShMem)
      (by rw [hre13 .x17 (by decide), hx17_e12, hre11 .x5 (by decide), hre10 .x5 (by decide), hre9 .x5 (by decide),
              hx5_e8eq, ← bv64_add, BitVec.add_assoc, trial_add_465_save, bv64_add])
  have hsav_sb1_s1 : ∀ r, IsBabaiSaved r → r ≠ .x1 → sb1.getReg r = s1.getReg r := fun r hr h1 =>
    (hsav_sb1 r hr).trans (hsav_e13 r hr h1)
  have hme_sb1_s1 : MemExcept s1 sb1 (PhaseWritten sb outPtr m k) :=
    (MemExcept.of_mem_eq hme13_s1 _).trans (fun a ha hn =>
      hme_sb1 a ha (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hn
        · right; right; left; unfold InRange; dsimp only [OFF_BABAI_STATES, BABAI_STATE_STRIDE, OFF_T_SQ] at *; omega
        · right; right; right; left; unfold InRange; dsimp only [OFF_QCNT256, OFF_TRIAL_SCALARS, OFF_TRIAL_DPPTR] at *; omega))
  have hRa_sb1 : rdW sb1 (sb + OFF_TRIAL_RA) = rdW s1 (sb + OFF_TRIAL_RA) := by
    rw [hme_sb1.rdW_eq (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS REGION_C_OFF at *; omega)
        (by unfold OFF_BABAI_STATES BABAI_STATE_STRIDE OFF_TRIAL_RA OFF_TRIAL_SCALARS at *; omega)]
    unfold rdW MachineState.getMem; rw [hme13_s1]
  -- 2. `[87..98]`: setup & call `flagSampleAll`
  obtain ⟨f0, rf0, hpcf0, hmf0, hx10_f0, hrf0⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 91) (by rw [runPhaseCode_length]; decide) hpcsb1) hpcsb1 (by decide)
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 92) (by rw [runPhaseCode_length]; decide) hpcf0) hpcf0 (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx11_f2, hrf2⟩ :=
    step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 93) (by rw [runPhaseCode_length]; decide) hpcf1) hpcf1 (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx5_f3, hrf3⟩ :=
    step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 94) (by rw [runPhaseCode_length]; decide) hpcf2) hpcf2 (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx5_f4, hrf4⟩ :=
    step_slli_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 95) (by rw [runPhaseCode_length]; decide) hpcf3) hpcf3 (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx5_f5, hrf5⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 96) (by rw [runPhaseCode_length]; decide) hpcf4) hpcf4 (by decide)
  have hRoBuf : BufOk regs image db RODATA_TOTAL_WORDS false := by
    have := bufOk_fullRodata (image := image) (p := p) (k := k) hdata (off := 0) (L := RODATA_TOTAL_WORDS)
      (by decide) (by decide)
    simpa only [Nat.add_zero] using this
  have hmf5 : f5.mem = sb1.mem := hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans (hmf1.trans hmf0))))
  have hx5_f5eq : f5.getReg .x5 = BitVec.ofNat 64 (db + 8 * (m - 40)) := by
    have hm40bv : BitVec.ofNat 64 m + signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (m - 40) := by
      have h1 : signExtend12 (BitVec.ofInt 12 (-40)) = BitVec.ofNat 64 (2 ^ 64 - 40) := by decide
      rw [h1, bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      rw [show m + (2 ^ 64 - 40) = (m - 40) + 2 ^ 64 by omega, Nat.add_mod_right]
    rw [hx5_f5, hrf4 .x26 (by decide), hrf3 .x26 (by decide), hrf2 .x26 (by decide),
        hrf1 .x26 (by decide), hrf0 .x26 (by decide), hsav_sb1_s1 .x26 (by decide) (by decide),
        hR1.2.2.2.2.2.2.2.2.2.2.1, hx5_f4, hx5_f3, hrf2 .x23 (by decide), hrf1 .x23 (by decide),
        hrf0 .x23 (by decide), hsav_sb1_s1 .x23 (by decide) (by decide), hR1.2.2.2.2.2.2.2.1,
        hm40bv, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨f6, rf6, hpcf6, hmf6, hx12_f6, hrf6⟩ :=
    step_ld_buf_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 97) (by rw [runPhaseCode_length]; decide) hpcf5) hpcf5 hRoBuf
      (i := RODATA_WORD_S12_POLY + (m - 40)) (by unfold RODATA_WORD_S12_POLY RODATA_TOTAL_WORDS; omega)
      (by rw [hx5_f5eq, Common.bv64_add_sext12_nat (by decide)]; congr 1; unfold RODATA_WORD_S12_POLY; omega) (by decide)
  obtain ⟨f7, rf7, hpcf7, hmf7, hx13_f7, hrf7⟩ :=
    step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 98) (by rw [runPhaseCode_length]; decide) hpcf6) hpcf6 (by decide)
  obtain ⟨f8, rf8, hpcf8, hmf8, hx5_f8, hrf8⟩ :=
    step_lui_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 99) (by rw [runPhaseCode_length]; decide) hpcf7) hpcf7 (by decide)
  obtain ⟨f9, rf9, hpcf9, hmf9, hx5_f9, hrf9⟩ :=
    step_add_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 100) (by rw [runPhaseCode_length]; decide) hpcf8) hpcf8 (by decide)
  obtain ⟨f10, rf10, hpcf10, hmf10, hx14_f10, hrf10⟩ :=
    step_addi_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 101) (by rw [runPhaseCode_length]; decide) hpcf9) hpcf9 (by decide)
  obtain ⟨f11, rf11, hpcf11, hmf11, hx1_f11, hrf11⟩ :=
    step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 102) (by rw [runPhaseCode_length]; decide) hpcf10) hpcf10
      (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.2.2.2.2.2.2.2.2.1) (by decide)
  have rf011 := (((rf0.thenDo rf1).thenDo (rf2.thenDo rf3)).thenDo ((rf4.thenDo rf5).thenDo (rf6.thenDo rf7))).thenDo
    ((rf8.thenDo rf9).thenDo (rf10.thenDo rf11))
  have hmf11 : f11.mem = sb1.mem := hmf11.trans (hmf10.trans (hmf9.trans (hmf8.trans (hmf7.trans (hmf6.trans hmf5)))))
  have hsav_f11 : ∀ r, IsBabaiSaved r → r ≠ .x1 → f11.getReg r = s1.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_tl hr
    exact (hrf11 r h1).trans ((hrf10 r hne.2.2.2.2.2.2.2.1).trans ((hrf9 r hne.1).trans
      ((hrf8 r hne.1).trans ((hrf7 r hne.2.2.2.2.2.2.1).trans ((hrf6 r hne.2.2.2.2.2.1).trans
        ((hrf5 r hne.1).trans ((hrf4 r hne.1).trans ((hrf3 r hne.1).trans ((hrf2 r hne.2.2.2.2.1).trans
          ((hrf1 r hne.2.2.2.1).trans ((hrf0 r hne.2.2.2.1).trans (hsav_sb1_s1 r hr h1))))))))))))
  set nCyc := if isHeavy then 3 else 2
  have hpolyLt30 : s12PolyLow m < 2 ^ 30 := by
    have h := s12PolyLow_lt_pow30 ⟨m - 40, by omega⟩; simpa only [show 40 + (m - 40) = m by omega] using h
  have hFlagBuf : ∀ c, c < nCyc → BufOk regs image (sb + OFF_FLAGS + c * FLAG_CYCLE_STRIDE) (2 * m) true := fun c hc => by
    have hc3 : c < 3 := by dsimp only [nCyc] at hc; cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc <;> omega
    have h := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk
      (off := OFF_FLAGS + c * FLAG_CYCLE_STRIDE) (words := 2 * m) (w := true)
      (by unfold OFF_FLAGS FLAG_CYCLE_STRIDE; omega) (by unfold OFF_FLAGS FLAG_CYCLE_STRIDE REGION_C_OFF; omega)
    simpa only [Nat.add_assoc] using h
  have hSave6 : BufOk regs image (sb + OFF_TRIAL_SCALARS) 6 true :=
    scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_TRIAL_SCALARS; decide)
      (by unfold OFF_TRIAL_SCALARS REGION_C_OFF; omega)
  have hRo_f5 : RodataLoaded image f5 :=
    rodataLoaded_of_mem_eq
      (rodataLoaded_of_memExcept (rodataLoaded_of_mem_eq hInvS1.hRo hme13_s1) hme_sb1 fun a ha => by
        have := hval.2.2
        dsimp only [OFF_BABAI_STATES, BABAI_STATE_STRIDE, OFF_TRIAL_SCALARS, REGION_C_OFF, sb, regs] at *; omega)
      hmf5
  have hCycLe3 : nCyc ≤ 3 := by dsimp only [nCyc]; cases isHeavy <;> decide
  have hFlagEnd : sb + OFF_FLAGS + nCyc * FLAG_CYCLE_STRIDE < 2 ^ 64 := by
    have : nCyc * FLAG_CYCLE_STRIDE ≤ 3 * 0x800 := Nat.mul_le_mul_right _ hCycLe3
    unfold OFF_FLAGS FLAG_CYCLE_STRIDE REGION_C_OFF at *; omega
  have hDisjSave : sb + OFF_TRIAL_SCALARS + 48 ≤ sb + OFF_FLAGS ∨
      sb + OFF_FLAGS + nCyc * FLAG_CYCLE_STRIDE ≤ sb + OFF_TRIAL_SCALARS := by
    right; have : nCyc * FLAG_CYCLE_STRIDE ≤ 3 * 0x800 := Nat.mul_le_mul_right _ hCycLe3
    unfold OFF_FLAGS FLAG_CYCLE_STRIDE OFF_TRIAL_SCALARS at *; omega
  obtain ⟨runFl, hFlRc, hFlSpec⟩ :=
    flagSampleAll_spec (regions := regs) (nCycles := nCyc) (polyLow := s12PolyLow m)
      (savePtr := sb + OFF_TRIAL_SCALARS) (ret := pb + 103)
      hS.hFlagSampleAll hS.hFlagSample
      ⟨hS.hSmall.2.2.2.2.2.2.2.2.2.2.1, hS.hSmall.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hFlagBuf hFlagEnd hSave6 hDisjSave
      hm40 (by omega) hpolyLt30 hCycLe3
      (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hpcf11 hx1_f11
      (by rw [hrf11 .x10 (by decide), hrf10 .x10 (by decide), hrf9 .x10 (by decide), hrf8 .x10 (by decide),
              hrf7 .x10 (by decide), hrf6 .x10 (by decide), hrf5 .x10 (by decide), hrf4 .x10 (by decide),
              hrf3 .x10 (by decide), hrf2 .x10 (by decide), hx10_f1, hrf0 .x27 (by decide),
              hsav_sb1_s1 .x27 (by decide) (by decide), hR1.2.2.2.2.2.2.2.2.2.2.2, hx10_f0, trial_lui_460, bv64_add])
      (by rw [hrf11 .x11 (by decide), hrf10 .x11 (by decide), hrf9 .x11 (by decide), hrf8 .x11 (by decide),
              hrf7 .x11 (by decide), hrf6 .x11 (by decide), hrf5 .x11 (by decide), hrf4 .x11 (by decide),
              hrf3 .x11 (by decide), hx11_f2, hrf1 .x23 (by decide), hrf0 .x23 (by decide),
              hsav_sb1_s1 .x23 (by decide) (by decide), hR1.2.2.2.2.2.2.2.1])
      (by rw [hrf11 .x12 (by decide), hrf10 .x12 (by decide), hrf9 .x12 (by decide), hrf8 .x12 (by decide),
              hrf7 .x12 (by decide), hx12_f6, show db + 8 * (RODATA_WORD_S12_POLY + (m - 40)) =
              Riscv.dataBase image + RODATA_OFF_S12_POLY + 8 * (m - 40) by unfold db RODATA_WORD_S12_POLY RODATA_OFF_S12_POLY; omega]
          exact (rodata_s12_read hRo_f5 hm40 (by omega)).1)
      (by rw [hrf11 .x13 (by decide), hrf10 .x13 (by decide), hrf9 .x13 (by decide), hrf8 .x13 (by decide),
              hx13_f7, hrf6 .x8 (by decide), hrf5 .x8 (by decide), hrf4 .x8 (by decide), hrf3 .x8 (by decide),
              hrf2 .x8 (by decide), hrf1 .x8 (by decide), hrf0 .x8 (by decide),
              hsav_sb1_s1 .x8 (by decide) (by decide), hR1.1, Common.bv64_add_sext12_nat (by decide)]
          congr 1; dsimp only [nCyc]; cases isHeavy <;> decide)
      (by rw [hrf11 .x14 (by decide), hx14_f10, hx5_f9, hrf8 .x27 (by decide), hrf7 .x27 (by decide),
              hrf6 .x27 (by decide), hrf5 .x27 (by decide), hrf4 .x27 (by decide), hrf3 .x27 (by decide),
              hrf2 .x27 (by decide), hrf1 .x27 (by decide), hrf0 .x27 (by decide),
              hsav_sb1_s1 .x27 (by decide) (by decide), hR1.2.2.2.2.2.2.2.2.2.2.2,
              hx5_f8, trial_lui_465, bv64_add, ← bv64_add, BitVec.add_assoc, trial_add_465_save, bv64_add])
  -- 3. Continuation after `flagSampleAll` returns `(runFl ps, ps)` at `pb + 103`:
  let jFl : ProbComp ((State × Nat × Nat) × List (BitVec 64 × BitVec 64)) :=
    (fun ps => (runFl ps, ps)) <$> drawFlagPairs nCyc
  have hFlRc' : RandCps image (some regs) f11 (Prod.fst <$> jFl) (nCyc * (20 * m + 38) + 20) (nCyc * (20 * m + 38) + 20) := by
    have : (Prod.fst <$> jFl) = (runFl <$> drawFlagPairs nCyc) := by simp only [jFl, Functor.map_map]
    rw [this]; exact hFlRc
  have hFlPeq : ProbEq (Prod.snd <$> jFl) (drawFlagPairs nCyc) := by
    have : (Prod.snd <$> jFl) = drawFlagPairs nCyc := by simp only [jFl, Functor.map_map, id_map']
    rw [this]; exact ProbEq.refl _
  let afterFlMdl (ps : List (BitVec 64 × BitVec 64)) : ProbComp (Nat × Nat) :=
    let alphasList := ps.map fun pr => (pr.1.toNat + pr.2.toNat * 2 ^ 64) % 2 ^ m
    if ∀ c, c < nCyc → alphasList.getD c 0 ≠ 0 then
      let alphas : Fin 3 → Nat := fun c => alphasList.getD c.val 0
      let babai : Nat → Babai2MParams m := fun l =>
        let d := towerLevelDesc m isHeavy l
        initParams M_b D_b (levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift)
      let cfg := mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k
      do
        let r ← towerRunModel cfg hm1 isShort (TowerArenaState.empty m) q
        pure (if r.1 = 1 then 1 else 0, r.2.2.2)
    else
      pure (0, q)
  have hFlLen : ∀ ps ∈ support (drawFlagPairs nCyc), ps.length = nCyc := by
    clear hFlRc hFlSpec
    suffices ∀ n (ps : List (BitVec 64 × BitVec 64)), ps ∈ support (drawFlagPairs n) → ps.length = n from
      this nCyc
    intro n; induction n with
    | zero => intro ps h; simp only [drawFlagPairs, support_pure, Set.mem_singleton_iff] at h; subst h; rfl
    | succ n ih =>
      intro ps h; simp only [drawFlagPairs, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
      rcases h with ⟨_, _, _, _, tl, htl, rfl⟩; simp only [List.length_cons, ih tl htl]
  have hAfterFl : ∀ pF ∈ support jFl,
      ∃ jT : ProbComp ((State × Nat × Nat) × (Nat × Nat)),
        RandCps image (some regs) pF.1.1 (Prod.fst <$> jT)
          (maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * q)
          (maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * q) ∧
        ProbEq (Prod.snd <$> jT) (afterFlMdl pF.2) ∧
        ∀ res ∈ support jT,
          let st' := res.1.1; let cy := res.1.2.2; let code := res.2.1; let q' := res.2.2
          MemExcept pF.1.1 st' (PhaseWritten sb outPtr m k) ∧
          rdW st' (sb + OFF_TRIAL_RA) = rdW pF.1.1 (sb + OFF_TRIAL_RA) ∧
          (∀ r, IsBabaiSaved r → r ≠ .x1 → st'.getReg r = s1.getReg r) ∧
          q' ≤ q ∧ res.1.2.1 ≤ maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * (q - q') ∧ cy ≤ maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * (q - q') ∧
          (code = 0 →
            st'.pc = pcAt (pb + 110) ∧
            TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) q' isHeavy st' ∧
            TrialLoopRegs isHeavy trialRem pEnd pIdx s0Fp32 n1TblPtr (curEpoch + 1) m k outPtr db sb st') ∧
          (code = 1 →
            st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 1#64 ∧
            HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec st' outPtr k)) ∧
          (code = 2 → st'.pc = pcAt (pb + 117) ∧ st'.getReg .x10 = 2#64) ∧
          (code = 0 ∨ code = 1 ∨ code = 2) := by
    intro pF hpF
    simp only [jFl, support_map, Set.mem_image] at hpF
    rcases hpF with ⟨ps, hps, rfl⟩; dsimp only
    have hlenPs := hFlLen ps hps
    obtain ⟨hpc99, hmeF, hsavF, hFlRes⟩ := hFlSpec ps hlenPs
    set stF := (runFl ps).1
    set alphasList := ps.map fun pr => (pr.1.toNat + pr.2.toNat * 2 ^ 64) % 2 ^ m
    have hAlGetD : ∀ c (hc : c < nCyc),
        alphasList.getD c 0 = alphasList[c]'(by rw [List.length_map, hlenPs]; exact hc) := fun c hc => by
      have hlen : c < alphasList.length := by rw [List.length_map, hlenPs]; exact hc
      change alphasList[c]?.getD 0 = alphasList[c]
      rw [List.getElem?_eq_getElem hlen, Option.getD_some]
    have hIffNz : (∀ c (hc : c < nCyc), alphasList[c]'(by rw [List.length_map, hlenPs]; exact hc) ≠ 0) ↔
        (∀ c, c < nCyc → alphasList.getD c 0 ≠ 0) :=
      ⟨fun h c hc => by rw [hAlGetD c hc]; exact h c hc,
       fun h c hc => by rw [← hAlGetD c hc]; exact h c hc⟩
    have hsavF_s1 : ∀ r, IsBabaiSaved r → r ≠ .x1 → stF.getReg r = s1.getReg r := fun r hr h1 =>
      (hsavF r hr).trans (hsav_f11 r hr h1)
    have hF_pres : ∀ a, a < 2 ^ 64 →
        (a < sb + OFF_FLAGS ∨ sb + OFF_FLAGS + nCyc * FLAG_CYCLE_STRIDE ≤ a) →
        (a < sb + OFF_TRIAL_SCALARS ∨ sb + OFF_TRIAL_SCALARS + 48 ≤ a) →
        rdW stF a = rdW sb1 a := fun a ha h1 h2 => by
      rw [hmeF.rdW_eq ha (by omega)]; unfold rdW MachineState.getMem; rw [hmf11]
    have hCycLe3' : nCyc * FLAG_CYCLE_STRIDE ≤ 3 * 0x800 :=
      Nat.mul_le_mul_right _ (by dsimp only [nCyc]; cases isHeavy <;> decide)
    have hSbArenaDb : sb + REGION_C_OFF + arenaTotalBytes m ≤ db := by
      have h1 := hval.2.2; dsimp only [sb, db, regs] at h1 ⊢; omega
    have hSbDb : sb + REGION_C_OFF ≤ db := by omega
    have hDb64 : db ≤ 2 ^ 64 := by unfold db Riscv.dataBase MEMORY_BYTES; omega
    have hmk32 : 32 * m * k ≤ 32 * 65 * 65 := by
      have h1 : m ≤ 65 := by omega
      have h2 : k ≤ 65 := by omega
      calc 32 * m * k = 32 * (m * k) := Nat.mul_assoc 32 m k
        _ ≤ 32 * (65 * 65) := Nat.mul_le_mul_left 32 (Nat.mul_le_mul h1 h2)
        _ = 32 * 65 * 65 := (Nat.mul_assoc 32 65 65).symm
    have hInvF : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In curEpoch q isHeavy stF :=
      trialMemInv_update hInvS1
        (fun a ha => by
          have haLt : a < 2 ^ 64 := by
            rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
              dsimp only [OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF, sb, db, regs] at * <;> omega
          have hsb1_eq : rdW sb1 a = rdW s1 a := by
            rw [hme_sb1.rdW_eq haLt
              (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                  dsimp only [OFF_BABAI_STATES, BABAI_STATE_STRIDE, OFF_TRIAL_SCALARS, OFF_B_ORIG, OFF_LEVEL_DESC,
                    LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF, sb, db, regs] at * <;>
                  omega)]
            unfold rdW MachineState.getMem; rw [hme13_s1]
          rw [hF_pres a haLt
            (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                dsimp only [OFF_FLAGS, FLAG_CYCLE_STRIDE, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS,
                  OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF, sb, db, regs] at * <;>
                omega)
            (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                dsimp only [OFF_TRIAL_SCALARS, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS,
                  OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF, sb, db, regs] at * <;>
                omega), hsb1_eq])
        (by have hq : ∀ off, off < 32 → rdW stF (sb + OFF_QCNT256 + off) = rdW s1 (sb + OFF_QCNT256 + off) := fun off ho => by
              rw [hF_pres _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                  (by dsimp only [OFF_FLAGS, OFF_QCNT256] at *; omega)
                  (by dsimp only [OFF_TRIAL_SCALARS, OFF_QCNT256]; omega),
                  hme_sb1.rdW_eq (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                  (by unfold OFF_BABAI_STATES BABAI_STATE_STRIDE OFF_TRIAL_SCALARS OFF_QCNT256; omega)]
              unfold rdW MachineState.getMem; rw [hme13_s1]
            dsimp only
            rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hInvS1.hQcnt)
        (regionCEpochsLe_of_nonArena hm40 (by omega) hInvS1.hEpochs fun a h1 h2 => by
          have h1' : sb + REGION_C_OFF ≤ a := h1
          have h2' : a < sb + REGION_C_OFF + arenaTotalBytes m := h2
          have hlt64 : a < 2 ^ 64 := lt_of_lt_of_le h2' (hSbArenaDb.trans hDb64)
          have hNotFl : a < sb + OFF_FLAGS ∨ sb + OFF_FLAGS + nCyc * FLAG_CYCLE_STRIDE ≤ a :=
            Or.inr (le_trans (Nat.le_trans (Nat.add_le_add_left hCycLe3' (sb + OFF_FLAGS))
              (by dsimp only [OFF_FLAGS, REGION_C_OFF]; omega)) h1')
          have hNotTr48 : a < sb + OFF_TRIAL_SCALARS ∨ sb + OFF_TRIAL_SCALARS + 48 ≤ a :=
            Or.inr (le_trans (by dsimp only [OFF_TRIAL_SCALARS, REGION_C_OFF]; omega) h1')
          have hNotSb1 : ¬(InRange a (sb + OFF_BABAI_STATES) (sb + OFF_BABAI_STATES + 14 * BABAI_STATE_STRIDE) ∨
              InRange a (sb + OFF_TRIAL_SCALARS) (sb + OFF_TRIAL_SCALARS + 96)) := by
            rintro (⟨_, hlt⟩ | ⟨_, hlt⟩)
            · have hb : sb + OFF_BABAI_STATES + 14 * BABAI_STATE_STRIDE ≤ sb + REGION_C_OFF := by
                dsimp only [OFF_BABAI_STATES, BABAI_STATE_STRIDE, REGION_C_OFF]; omega
              exact not_lt_of_ge (hb.trans h1') hlt
            · have hb : sb + OFF_TRIAL_SCALARS + 96 ≤ sb + REGION_C_OFF := by
                dsimp only [OFF_TRIAL_SCALARS, REGION_C_OFF]; omega
              exact not_lt_of_ge (hb.trans h1') hlt
          rw [hF_pres a hlt64 hNotFl hNotTr48, hme_sb1.rdW_eq hlt64 hNotSb1]
          unfold rdW MachineState.getMem; rw [hme13_s1])
    by_cases hAlNz : ∀ c, c < nCyc → alphasList.getD c 0 ≠ 0
    · have hAlNz' := hIffNz.mpr hAlNz
      rw [if_pos hAlNz'] at hFlRes
      -- `[99..104]`: BEQ nt + setup & call `towerRunCode`!
      obtain ⟨t0, rt0, hpct0, hmt0, hrt0⟩ :=
        step_beq_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 103) (by rw [runPhaseCode_length]; decide) hpc99) hpc99
          (by rw [hFlRes.1, getReg_x0]; decide)
      obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ :=
        step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 104) (by rw [runPhaseCode_length]; decide) hpct0) hpct0 (by decide)
      obtain ⟨t2, rt2, hpct2, hmt2, hx11_t2, hrt2⟩ :=
        step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 105) (by rw [runPhaseCode_length]; decide) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx12_t3, hrt3⟩ :=
        step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 106) (by rw [runPhaseCode_length]; decide) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx13_t4, hrt4⟩ :=
        step_mv_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 107) (by rw [runPhaseCode_length]; decide) hpct3) hpct3 (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx1_t5, hrt5⟩ :=
        step_jal_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 108) (by rw [runPhaseCode_length]; decide) hpct4) hpct4
          (pcAt_jl_abs_tl (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega) hS.hSmall.2.2.2.2.2.2.2.2.2.2.2.2.2) (by decide)
      have rt05 := ((((rt0.thenDo rt1).thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5
      have hmt5 : t5.mem = stF.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hmt0))))
      have hsav_t5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → t5.getReg r = s1.getReg r := fun r hr h1 => by
        have hne := isBabaiSaved_ne_tl hr
        exact (hrt5 r h1).trans ((hrt4 r hne.2.2.2.2.2.2.1).trans ((hrt3 r hne.2.2.2.2.2.1).trans
          ((hrt2 r hne.2.2.2.2.1).trans ((hrt1 r hne.2.2.2.1).trans ((hrt0 r).trans (hsavF_s1 r hr h1))))))
      let alphas : Fin 3 → Nat := fun c => alphasList.getD c.val 0
      let babai : Nat → Babai2MParams m := fun l =>
        let d := towerLevelDesc m isHeavy l
        initParams M_b D_b (levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift)
      set cfg := mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k
      have hAlphaBd : ∀ c : Fin 3, c.val < nCyc → 0 < alphas c ∧ alphas c < 2 ^ m := fun c hc => by
        dsimp only [alphas]
        have hne := hAlNz c.val hc
        rw [hAlGetD c.val hc] at hne ⊢
        have hget : alphasList[c.val]'(by rw [List.length_map]; omega) =
            ((ps[c.val]'(by omega)).1.toNat + (ps[c.val]'(by omega)).2.toNat * 2 ^ 64) % 2 ^ m :=
          List.getElem_map _
        exact ⟨Nat.pos_of_ne_zero hne, by rw [hget]; exact Nat.mod_lt _ (Nat.two_pow_pos m)⟩
      have hCfgValid : cfg.Valid sb :=
        mkTowerConfig_valid hm40 hmk (by omega) hsbAl hArenaEnd hN1Out hN1In hAlphaBd hBabW
          (fun l _ _ j r hrj => by
            change -(2 ^ 63 : Int) ≤ (initParams M_b D_b _).M j r ∧ (initParams M_b D_b _).M j r < 2 ^ 63
            exact ⟨(hMMem r j hrj).2.1, (hMMem r j hrj).2.2⟩)
      have hT5_s1 : ∀ a, a < 2 ^ 64 →
          (a < sb + OFF_BABAI_STATES ∨ sb + OFF_BABAI_STATES + 14 * BABAI_STATE_STRIDE ≤ a) →
          (a < sb + OFF_FLAGS ∨ sb + OFF_FLAGS + nCyc * FLAG_CYCLE_STRIDE ≤ a) →
          (a < sb + OFF_TRIAL_SCALARS ∨ sb + OFF_TRIAL_SCALARS + 96 ≤ a) →
          rdW t5 a = rdW s1 a := fun a ha h1 h2 h3 =>
        (by unfold rdW MachineState.getMem; rw [hmt5] : rdW t5 a = rdW stF a).trans
          ((hF_pres a ha h2 (by omega)).trans
            ((hme_sb1.rdW_eq ha (by omega)).trans
              (by unfold rdW MachineState.getMem; rw [hme13_s1])))
      have hStatic_t5 : TowerStaticValid regs image cfg sb outPtr t5 := by
        have hTriLe : 16 * kleinTriWords m ≤ 33280 := by
          unfold kleinTriWords
          have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul (by omega) (by omega); omega
        refine
          { hCfg := hCfgValid
            hDescBuf := fun l hl => by
              have hLf13 : cfg.L_f ≤ 13 := hCfgValid.hLf13
              have h := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk
                (off := OFF_LEVEL_DESC + 64 * l) (words := 8) (w := false)
                (by dsimp only [OFF_LEVEL_DESC]; omega)
                (by dsimp only [OFF_LEVEL_DESC, REGION_C_OFF]; omega)
              simpa only [Nat.add_assoc] using h
            hHeader := by
              rcases hInvF.hLvlTbl.1 with ⟨r0, r1, r2, r3, r4, r5⟩
              have hr : ∀ off, rdW t5 (sb + OFF_LEVEL_DESC + off) = rdW stF (sb + OFF_LEVEL_DESC + off) :=
                fun off => by unfold rdW MachineState.getMem; rw [hmt5]
              exact ⟨(hr 0).trans r0, (hr 8).trans r1, (hr 16).trans r2, (hr 24).trans r3,
                     (hr 32).trans r4, (hr 40).trans r5, (hr 48).trans hInvF.hN1OutMem, (hr 56).trans hInvF.hN1InMem⟩
            hDescMem := fun l hl1 hlL => by
              rcases hInvF.hLvlTbl.2 l hl1 hlL with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
              have hr : ∀ off, rdW t5 (sb + OFF_LEVEL_DESC + 64 * l + off) = rdW stF (levelSlotAddr sb l + off) :=
                fun off => by unfold rdW MachineState.getMem levelSlotAddr LEVEL_DESC_STRIDE; rw [hmt5]
              exact ⟨(hr 0).trans r0, (hr 8).trans r1, (hr 16).trans r2, (hr 24).trans r3,
                     (hr 32).trans r4, (hr 40).trans r5, (hr 48).trans r6, (hr 56).trans r7⟩
            hFlagBuf := fun l hl1 hlL => by
              have hlLe : l ≤ towerLevels isHeavy := hlL
              have htr := (towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by
                dsimp only [towerLevels] at hlLe ⊢; cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlLe ⊢ <;> omega⟩).2.2.2.1
              rw [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr
              have hc3 : (towerLevelDesc m isHeavy l).cycIdx < 3 := by
                cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at htr <;> omega
              exact scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk
                (off := flagTableOff (towerLevelDesc m isHeavy l).cycIdx) (words := 2 * m) (w := false)
                (by dsimp only [flagTableOff, OFF_FLAGS, FLAG_CYCLE_STRIDE]; omega)
                (by dsimp only [flagTableOff, OFF_FLAGS, FLAG_CYCLE_STRIDE, REGION_C_OFF]; omega)
            hFlagMem := fun l hl1 hlL i hi => by
              have hlLe : l ≤ towerLevels isHeavy := hlL
              have htr := (towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by
                dsimp only [towerLevels] at hlLe ⊢; cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlLe ⊢ <;> omega⟩).2.2.2.1
              rw [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr
              have hfm := hFlRes.2 (towerLevelDesc m isHeavy l).cycIdx htr i hi
              have hcyc3 : (towerLevelDesc m isHeavy l).cycIdx < 3 := by
                cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at htr <;> omega
              dsimp only [cfg, mkTowerConfig, alphas]
              rw [Nat.mod_eq_of_lt hcyc3, hAlGetD _ htr]
              simpa only [rdW, MachineState.getMem, hmt5, flagTableOff, Nat.add_assoc] using hfm
            hBabaiBuf := fun l hl1 hlL => (hBabStBuf l hl1 hlL).toRead
            hBabaiMem := fun l hl1 hlL => by
              have hL13 : l ≤ 13 := by
                dsimp only [cfg, mkTowerConfig, towerLevels] at hlL; cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlL <;> omega
              have hsw : stateBytes m ≤ BABAI_STATE_STRIDE := by
                unfold stateBytes stateWords triWords BABAI_STATE_STRIDE
                have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul (by omega) (by omega); omega
              have hOffLe : babaiStateOff l + stateBytes m ≤ OFF_BABAI_STATES + 14 * BABAI_STATE_STRIDE := by
                have hm1 : (l - 1) * BABAI_STATE_STRIDE ≤ 12 * BABAI_STATE_STRIDE :=
                  Nat.mul_le_mul_right BABAI_STATE_STRIDE (by omega)
                have hst : BABAI_STATE_STRIDE = 0x4400 := rfl
                dsimp only [babaiStateOff]; rw [hst] at hm1 ⊢; omega
              exact stateValid_of_mem_eq (hBabValid l hl1 hlL) fun idx hidx => by
                have hidx' : idx < stateWords m := hidx
                have hge : sb + babaiStateOff l ≤ (cfg.desc l).babaiStPtr + 8 * idx := by
                  change sb + babaiStateOff l ≤ sb + babaiStateOff l + 8 * idx; omega
                have hle : (cfg.desc l).babaiStPtr + 8 * idx < sb + babaiStateOff l + stateBytes m := by
                  change sb + babaiStateOff l + 8 * idx < sb + babaiStateOff l + 8 * stateWords m; omega
                have hlt : (cfg.desc l).babaiStPtr + 8 * idx < 2 ^ 64 := by
                  dsimp only [OFF_BABAI_STATES, BABAI_STATE_STRIDE, REGION_C_OFF] at *; omega
                have heq := hF_pres ((cfg.desc l).babaiStPtr + 8 * idx) hlt
                  (by dsimp only [OFF_BABAI_STATES, BABAI_STATE_STRIDE, OFF_FLAGS] at *; omega)
                  (by dsimp only [OFF_BABAI_STATES, BABAI_STATE_STRIDE, OFF_TRIAL_SCALARS] at *; omega)
                simpa only [rdW, MachineState.getMem, hmt5] using heq
            hMetaBuf := fun l hl1 hlL => (levelTable_bufOk himg hdataLen hk hkp hp hm40 (by omega) hl1 hlL).1
            hDataBuf := fun l hl1 hlL => (levelTable_bufOk himg hdataLen hk hkp hp hm40 (by omega) hl1 hlL).2
            hStackBuf := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_TOWER_STACK; decide)
              (by unfold OFF_TOWER_STACK REGION_C_OFF; omega)
            hWCurBuf := fun l hl => scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk
              (off := wCurOff l) (words := m) (w := true)
              (by dsimp only [wCurOff, OFF_VEC_SCRATCH, VEC_STRIDE]; omega)
              (by dsimp only [wCurOff, OFF_VEC_SCRATCH, VEC_STRIDE, REGION_C_OFF]; omega)
            hWShiftBuf := by
              dsimp only [cfg, mkTowerConfig]
              exact scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_W_SHIFT; decide)
                (by dsimp only [OFF_W_SHIFT, REGION_C_OFF]; omega)
            hWDecBuf := by
              dsimp only [cfg, mkTowerConfig]
              exact scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_W_DEC; decide)
                (by dsimp only [OFF_W_DEC, REGION_C_OFF]; omega)
            hKleinM := by
              dsimp only [cfg, mkTowerConfig]
              exact scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by dsimp only [KLEIN_OFF_M, OFF_M_KLEIN])
                (by dsimp only [KLEIN_OFF_M, OFF_M_KLEIN, REGION_C_OFF]; omega)
            hKleinP := by
              dsimp only [cfg, mkTowerConfig]
              exact scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by dsimp only [KLEIN_OFF_PARAMS, OFF_KLEIN_META])
                (by dsimp only [KLEIN_OFF_PARAMS, OFF_KLEIN_META, REGION_C_OFF]; omega)
            hKleinSave := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by dsimp only [KLEIN_OFF_SAVE, OFF_KLEIN_SAVE])
              (by dsimp only [KLEIN_OFF_SAVE, OFF_KLEIN_SAVE, REGION_C_OFF]; omega)
            hQcntBuf := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by dsimp only [OFF_QCNT256])
              (by dsimp only [OFF_QCNT256, REGION_C_OFF]; omega)
            hKleinMem := fun l hl => kleinNDMemValid_of_rdW_eq (hKlMem l hl) fun a ha => by
              have ha' : (sb + KLEIN_OFF_M ≤ a ∧ a < sb + KLEIN_OFF_M + 16 * kleinTriWords m) ∨
                  (sb + KLEIN_OFF_PARAMS ≤ a ∧ a < sb + KLEIN_OFF_PARAMS + 32 * m) := ha
              exact hT5_s1 a
                (by rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [KLEIN_OFF_M, OFF_M_KLEIN, KLEIN_OFF_PARAMS, OFF_KLEIN_META, REGION_C_OFF] at * <;> omega)
                (by rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [KLEIN_OFF_M, OFF_M_KLEIN, KLEIN_OFF_PARAMS, OFF_KLEIN_META, OFF_BABAI_STATES, BABAI_STATE_STRIDE] at * <;> omega)
                (by rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [KLEIN_OFF_M, OFF_M_KLEIN, KLEIN_OFF_PARAMS, OFF_KLEIN_META, OFF_FLAGS, FLAG_CYCLE_STRIDE] at * <;> omega)
                (by rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [KLEIN_OFF_M, OFF_M_KLEIN, KLEIN_OFF_PARAMS, OFF_KLEIN_META, OFF_TRIAL_SCALARS] at * <;> omega)
            hS3Vout := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S3_VOUT OFF_STEP3_SCRATCH; decide)
              (by unfold OFF_S3_VOUT OFF_STEP3_SCRATCH REGION_C_OFF; omega)
            hS3Acc := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S3_ACC OFF_STEP3_SCRATCH; decide)
              (by unfold OFF_S3_ACC OFF_STEP3_SCRATCH REGION_C_OFF; omega)
            hS3Q := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S3_Q OFF_STEP3_SCRATCH; decide)
              (by unfold OFF_S3_Q OFF_STEP3_SCRATCH REGION_C_OFF; omega)
            hS3Rem := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S3_REM OFF_STEP3_SCRATCH; decide)
              (by unfold OFF_S3_REM OFF_STEP3_SCRATCH REGION_C_OFF; omega)
            hS3Save := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_S3_SAVE OFF_STEP3_SCRATCH; decide)
              (by unfold OFF_S3_SAVE OFF_STEP3_SCRATCH REGION_C_OFF; omega)
            hpBuf := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_P_LIMBS; decide)
              (by unfold OFF_P_LIMBS REGION_C_OFF; omega)
            hPsiBuf := fun j hj => by
              dsimp only [cfg, mkTowerConfig] at hj ⊢
              have h := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk
                (off := OFF_PSI_ARR + 32 * j) (words := 4) (w := false)
                (by dsimp only [OFF_PSI_ARR]; omega) (by dsimp only [OFF_PSI_ARR, REGION_C_OFF]; omega)
              simpa only [Nat.add_assoc] using h
            hTsqBuf := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk (by unfold OFF_T_SQ; decide)
              (by unfold OFF_T_SQ REGION_C_OFF; omega)
            hPB0Buf := fun j hj i hi => by
              dsimp only [cfg, mkTowerConfig] at hj hi ⊢
              have h := scratch_sub_bufOk himg hdataLen hk hkp hp hm40 hmk
                (off := OFF_PB0 + 32 * (j * k + i)) (words := 4) (w := false)
                (by dsimp only [OFF_PB0]; omega)
                (by have h1 : (j + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [OFF_PB0, REGION_C_OFF]; omega)
              simpa only [Nat.add_assoc] using h
            houtBuf := bufOk_output hk hkp hp
            hOutDisj := hOutDisj
            hpPos := by
              have : getU t5 (sb + OFF_P_LIMBS) 4 = e.val :=
                (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt5]).trans hInvF.hPLimbs
              rw [this]; exact heBd.2.2.2.2.2.1 }
      have hMem_t5 : TowerMemValid regs image cfg sb outPtr (curEpoch + 1) t5 (TowerArenaState.empty m) q :=
        towerMemValid_fresh_epoch (by omega) hEpLt hStatic_t5
          (by unfold rdW MachineState.getMem; rw [hmt5]; exact hInvF.hQcnt)
          (metaTagsLe_of_regionCEpochsLe (regionCEpochsLe_of_nonArena hm40 (by omega)
            (regionCEpochsLe_mono (by omega : curEpoch ≤ curEpoch + 1 - 1) hInvF.hEpochs)
            fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmt5]))
      -- Call `towerRun_randCps_spec`!
      obtain ⟨jRun, hrcRun, hpeqRun, hsuppRun⟩ :=
        towerRun_randCps_spec (regions := regs) (hm1 := hm1) (ret := pb + 109)
          hS.hTowerSlices hS.hTowerBases hS.hSmall.2.2.2.2.2.2.2.2.2.2.2.2.1 hMem_t5 hN1Pos rfl
          (by have := hS.hSmall.1; dsimp only [pb, TRIAL_OFF_PHASE, TRIAL_TOTAL_LEN] at *; omega)
          (by rw [hpct5, hS.hTowerRunEq]) hx1_t5
          (by rw [hrt5 .x10 (by decide), hrt4 .x10 (by decide), hrt3 .x10 (by decide), hrt2 .x10 (by decide),
                  hx10_t1, hrt0 .x23, hsavF_s1 .x23 (by decide) (by decide), hR1.2.2.2.2.2.2.2.1]; rfl)
          (by rw [hrt5 .x11 (by decide), hrt4 .x11 (by decide), hrt3 .x11 (by decide), hx11_t2,
                  hrt1 .x24 (by decide), hrt0 .x24, hsavF_s1 .x24 (by decide) (by decide), hR1.2.2.2.2.2.2.2.2.1]; rfl)
          (by rw [hrt5 .x12 (by decide), hrt4 .x12 (by decide), hx12_t3, hrt2 .x25 (by decide),
                  hrt1 .x25 (by decide), hrt0 .x25, hsavF_s1 .x25 (by decide) (by decide), hR1.2.2.2.2.2.2.2.2.2.1])
          (by rw [hrt5 .x13 (by decide), hx13_t4, hrt3 .x22 (by decide), hrt2 .x22 (by decide),
                  hrt1 .x22 (by decide), hrt0 .x22, hsavF_s1 .x22 (by decide) (by decide), hR1.2.2.2.2.2.2.1])
          ((hsav_t5 .x27 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.2)
      -- Branch `[105]`: `BNE x10, x0, 113` (`1` step) and map `(code, optW, ar', q') ↦ (code, q')`!
      have hStep3Eq : ∀ w v, Step3VerifiedVec t5 sb k m w v ↔ Step3VerifiedVec s1 sb k m w v := fun w v => by
        have hEq : ∀ a, (sb + OFF_PB0 ≤ a ∧ a < sb + OFF_PB0 + 32 * 65 * 65 ∨
            sb + OFF_P_LIMBS ≤ a ∧ a < sb + OFF_T_SQ + 16) → rdW t5 a = rdW s1 a := fun a ha =>
          hT5_s1 a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [OFF_PB0, OFF_P_LIMBS, OFF_T_SQ, REGION_C_OFF] at * <;> omega)
            (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [OFF_PB0, OFF_P_LIMBS, OFF_T_SQ, OFF_BABAI_STATES, BABAI_STATE_STRIDE] at * <;> omega)
            (by dsimp only [nCyc]; cases isHeavy <;> rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [OFF_PB0, OFF_P_LIMBS, OFF_T_SQ, OFF_FLAGS, FLAG_CYCLE_STRIDE] at * <;> omega)
            (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [OFF_PB0, OFF_P_LIMBS, OFF_T_SQ, OFF_TRIAL_SCALARS] at * <;> omega)
        unfold Step3VerifiedVec
        have hP : getU t5 (sb + OFF_P_LIMBS) 4 = getU s1 (sb + OFF_P_LIMBS) 4 :=
          getU_congr fun _ _ => hEq _ (Or.inr ⟨by omega, by unfold OFF_P_LIMBS OFF_T_SQ; omega⟩)
        have hT0 : rdW t5 (sb + OFF_T_SQ) = rdW s1 (sb + OFF_T_SQ) := hEq _ (Or.inr ⟨by unfold OFF_P_LIMBS OFF_T_SQ; omega, by omega⟩)
        have hT8 : rdW t5 (sb + OFF_T_SQ + 8) = rdW s1 (sb + OFF_T_SQ + 8) := hEq _ (Or.inr ⟨by unfold OFF_P_LIMBS OFF_T_SQ; omega, by omega⟩)
        have hPsi : ∀ j : Fin m, getS t5 (sb + OFF_PSI_ARR + 32 * j.val) 4 = getS s1 (sb + OFF_PSI_ARR + 32 * j.val) 4 := fun j =>
          getS_congr fun _ _ => hEq _ (Or.inr ⟨by unfold OFF_P_LIMBS OFF_PSI_ARR; omega, by unfold OFF_PSI_ARR OFF_T_SQ; have := j.isLt; omega⟩)
        have hPB : ∀ (i : Fin k) (j : Fin m), getS t5 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 =
            getS s1 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 := fun i j =>
          getS_congr fun _ _ => hEq _ (Or.inl ⟨by omega, by
            have : (j.val + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this
            have h2 : 32 * i.val + j.val * (32 * k) = 32 * (j.val * k + i.val) := by ring
            omega⟩)
        simp only [hP, hT0, hT8, hPsi, hPB]
      have hIsShT5 : step3IsShort t5 sb k m = isShort := by
        rw [← hIsShEq]; funext w; unfold step3IsShort; simp only [hStep3Eq]
      change ProbEq (Prod.snd <$> jRun) (towerRunModel cfg hm1 (step3IsShort t5 sb k m) (TowerArenaState.empty m) q) at hpeqRun
      rw [hIsShT5] at hpeqRun
      have hStep105 : ∀ rR ∈ support jRun,
          ∃ sf : State, GuardedRuns regs image rR.1.1 sf 1 1 ∧
            sf.pc = (if rR.2.1 = 1 then pcAt (pb + 117) else pcAt (pb + 110)) ∧
            sf.mem = rR.1.1.mem ∧ (∀ r, sf.getReg r = rR.1.1.getReg r) := fun rR hrR => by
        obtain ⟨hpc105, _, _, _, _, _, hx10r, _, _, _, hcd⟩ := hsuppRun rR hrR
        rcases hcd with h0 | h1 | h2
        · rw [h0] at hx10r ⊢
          simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hx10r ⊢
          obtain ⟨sf, rsf, hpcsf, hmsf, hrsf⟩ :=
            step_bne_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 109) (by rw [runPhaseCode_length]; decide) hpc105) hpc105
              (by rw [hx10r, getReg_x0])
          exact ⟨sf, rsf, hpcsf, hmsf, hrsf⟩
        · rw [h1] at hx10r ⊢
          simp only [↓reduceIte] at hx10r ⊢
          obtain ⟨sf, rsf, hpcsf, hmsf, hrsf⟩ :=
            step_bne_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 109) (by rw [runPhaseCode_length]; decide) hpc105) hpc105
              (by rw [hx10r, getReg_x0]; decide) (pcAt_br_tl pb rfl (by decide) (by decide))
          exact ⟨sf, rsf, hpcsf, hmsf, hrsf⟩
        · rw [h2] at hx10r ⊢
          simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hx10r ⊢
          obtain ⟨sf, rsf, hpcsf, hmsf, hrsf⟩ :=
            step_bne_nt_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 109) (by rw [runPhaseCode_length]; decide) hpc105) hpc105
              (by rw [hx10r, getReg_x0])
          exact ⟨sf, rsf, hpcsf, hmsf, hrsf⟩
      let pick105 (stR : State) (mR : Nat × Option (Fin m → Int) × TowerArenaState m × Nat) : State × Nat × Nat :=
        if h : ∃ rR ∈ support jRun, rR.1.1 = stR ∧ rR.2 = mR then
          ((hStep105 h.choose h.choose_spec.1).choose, 1, 1)
        else (stR, 0, 0)
      have hRunLe : towerRunMaxDetCyc cfg ≤ maxTowerRunDetCyc m isHeavy n1Out n1In := by
        exact towerRunMaxDetCyc_le_max (k := k) (sb := sb) (n1Out := n1Out) (n1In := n1In)
          (alphas := alphas) (M_k := M_k) (P_k := P_k) hBabW
      have hB105 := joint_bind_tight (regions := regs) (image := image)
        (stTot := towerRunMaxDetCyc cfg + 1 + 28 * q) (cyTot := towerRunMaxDetCyc cfg + 1 + 28 * q)
        (st2 := fun _ _ => 1) (cy2 := fun _ _ => 1)
        (joint2 := fun stR mR => pure (pick105 stR mR, (if mR.1 = 1 then 1 else 0, mR.2.2.2)))
        (mdl2 := fun mR => pure (if mR.1 = 1 then 1 else 0, mR.2.2.2))
        hrcRun (by omega) hpeqRun
        (fun rR hrR => by
          have hex : ∃ r0 ∈ support jRun, r0.1.1 = rR.1.1 ∧ r0.2 = rR.2 := ⟨rR, hrR, rfl, rfl⟩
          dsimp only [pick105]; simp only [hex, ↓reduceDIte, map_pure]
          have hsp := (hStep105 hex.choose hex.choose_spec.1).choose_spec.1
          exact RandCps.of_guardedRuns (Eq.mp (congrArg (fun x => GuardedRuns regs image x _ 1 1) hex.choose_spec.2.1) hsp))
        (fun _ _ => by rw [map_pure]; exact ProbEq.refl _)
        (fun rR hrR => by
          have hb := hrcRun.1 rR.1 (by simp only [support_map, Set.mem_image]; exact ⟨rR, hrR, rfl⟩)
          exact ⟨by omega, by omega⟩)
      have hPreT := joint_det_pre_ex rt05 hB105.1 hB105.2.1
      have hPeqAl : afterFlMdl ps = (do let r ← towerRunModel cfg hm1 isShort (TowerArenaState.empty m) q; pure (if r.1 = 1 then 1 else 0, r.2.2.2)) := by
        dsimp only [afterFlMdl]; rw [if_pos hAlNz]
      refine ⟨_, hPreT.1.mono (by have := hRunLe; omega) (by have := hRunLe; omega), hPreT.2.1.trans (ProbEq.of_eq hPeqAl.symm), fun res hres => ?_⟩
      obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPreT.2.2 res hres
      obtain ⟨rR, hrR, rF, hrF, rfl⟩ := hB105.2.2 q0 hq0
      simp only [support_pure, Set.mem_singleton_iff] at hrF; subst hrF
      have hex : ∃ r0 ∈ support jRun, r0.1.1 = rR.1.1 ∧ r0.2 = rR.2 := ⟨rR, hrR, rfl, rfl⟩
      dsimp only [pick105] at h1eq hsteq hcyeq; simp only [hex, ↓reduceDIte] at h1eq hsteq hcyeq
      obtain ⟨_, hmeRun, hsavRun, hqLe, hstLe, hcyBd, hx10Run, hc0Run, hc1Run, hc2Run, hcdRun⟩ := hsuppRun rR hrR
      have hsp105 := (hStep105 hex.choose hex.choose_spec.1).choose_spec
      have hmf105 : (hStep105 hex.choose hex.choose_spec.1).choose.mem = rR.1.1.mem :=
        hsp105.2.2.1.trans (congrArg MachineState.mem hex.choose_spec.2.1)
      have hrf105 : ∀ r, (hStep105 hex.choose hex.choose_spec.1).choose.getReg r = rR.1.1.getReg r := fun r =>
        (hsp105.2.2.2 r).trans (congrArg (fun st => st.getReg r) hex.choose_spec.2.1)
      have hmeRunP : MemExcept t5 rR.1.1 (PhaseWritten sb outPtr m k) :=
        fun a ha hn => hmeRun a ha fun hw => hn (towerWritten_sub_phaseWritten rfl hw)
      rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
      have hOutLe : outPtr + 8 * k ≤ sb := output_end_le_scratch hk hkp hp
      have hmEqCfg : cfg.m = m := rfl
      have hkEqCfg : cfg.k = k := rfl
      have hRaNotTw : ¬TowerWritten cfg sb outPtr (sb + OFF_TRIAL_RA) := by
        unfold TowerWritten ArenaWritten InRange
        intro hw; rw [hmEqCfg, hkEqCfg] at hw
        rcases hw with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;>
          dsimp only [KLEIN_OFF_SAVE, OFF_QCNT256, OFF_TOWER_STACK,
            OFF_VEC_SCRATCH, OFF_VEC_SCRATCH_END, OFF_TRIAL_RA, OFF_TRIAL_SCALARS, REGION_C_OFF] at * <;>
          omega
      refine ⟨(MemExcept.of_mem_eq hmt5 _).trans (hmeRunP.trans (MemExcept.of_mem_eq hmf105 _)),
        by have h1 : rdW (hStep105 hex.choose hex.choose_spec.1).choose (sb + OFF_TRIAL_RA) = rdW rR.1.1 (sb + OFF_TRIAL_RA) := by
             unfold rdW MachineState.getMem; rw [hmf105]
           have hRaLt : sb + OFF_TRIAL_RA < 2 ^ 64 := by
             have : sb + REGION_C_OFF ≤ 2 ^ 64 := hSbDb.trans hDb64
             dsimp only [OFF_TRIAL_RA, OFF_TRIAL_SCALARS, REGION_C_OFF] at *; omega
           rw [h1, hmeRun.rdW_eq hRaLt hRaNotTw]
           unfold rdW MachineState.getMem; rw [hmt5],
        fun r hr h1 => (hrf105 r).trans ((hsavRun r hr).trans (hsav_t5 r hr h1)),
        hqLe,
        by calc 1 + 1 + 1 + 1 + 1 + 1 + (rR.1.2.1 + 1)
                  ≤ 7 + rR.1.2.2 := by omega
                _ ≤ 7 + (towerRunMaxDetCyc cfg + 28 * (q - rR.2.2.2.2)) := Nat.add_le_add_left hcyBd 7
                _ ≤ maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * (q - rR.2.2.2.2) :=
                    by have := hRunLe; omega,
        by calc 1 + 1 + 1 + 1 + 1 + 1 + (rR.1.2.2 + 1)
                  ≤ 7 + (towerRunMaxDetCyc cfg + 28 * (q - rR.2.2.2.2)) := by omega
                _ ≤ maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * (q - rR.2.2.2.2) :=
                    by have := hRunLe; omega,
        fun hc0 => by
          have hne1 : rR.2.1 ≠ 1 := by intro h1; rw [h1] at hc0; simp only [↓reduceIte] at hc0; cases hc0
          have hAS : TowerAbortSafe cfg sb (curEpoch + 1) rR.2.2.2.2 rR.1.1 := by
            rcases hcdRun with h0 | h1 | h2
            · exact towerAbortSafe_of_memValid (hc0Run h0)
            · exact absurd h1 hne1
            · exact hc2Run h2
          have hpc106 : (hStep105 hex.choose hex.choose_spec.1).choose.pc = pcAt (pb + 110) := by
            have hfst : hex.choose.2.1 = rR.2.1 := congrArg Prod.fst hex.choose_spec.2.2
            exact hsp105.2.1.trans (if_neg (by rw [hfst]; exact hne1))
          have hEpNew : RegionCEpochsLe (hStep105 hex.choose hex.choose_spec.1).choose sb m (curEpoch + 1) :=
            regionCEpochsLe_of_nonArena hm40 (by omega)
              (regionCEpochsLe_of_towerRun hm40 (by omega) hArenaEnd hOutDisj (by omega)
                (regionCEpochsLe_of_nonArena hm40 (by omega) hInvF.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmt5])
                hmeRun hAS.2)
              fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmf105]
          have hInvNew : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) rR.2.2.2.2 isHeavy
              (hStep105 hex.choose hex.choose_spec.1).choose :=
            trialMemInv_update hInvF
              (fun a ha => by
                have h1 : rdW (hStep105 hex.choose hex.choose_spec.1).choose a = rdW rR.1.1 a := by
                  unfold rdW MachineState.getMem; rw [hmf105]
                have ha' : InRange a sb (sb + 16) ∨
                    InRange a (sb + OFF_B_ORIG) (sb + OFF_B_ORIG + 32 * m * k) ∨
                    InRange a (sb + OFF_LEVEL_DESC) (sb + OFF_LEVEL_DESC + LEVEL_TABLE_BYTES) ∨
                    InRange a (sb + OFF_P_LIMBS) (sb + OFF_P_LIMBS + 32) ∨
                    InRange a (sb + OFF_T_SQ) (sb + OFF_T_SQ + 16) ∨
                    InRange a (sb + OFF_S_P_SHIFT) (sb + OFF_S_TOP_SQ + 16) ∨
                    InRange a db (2 ^ 64) := ha
                have hCoreLt : a < sb + REGION_C_OFF ∨ db ≤ a := by
                  rcases ha' with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨hge, _⟩
                  · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [REGION_C_OFF]; omega))
                  · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_B_ORIG, REGION_C_OFF] at h2 ⊢; omega))
                  · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, REGION_C_OFF] at h2 ⊢; omega))
                  · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_P_LIMBS, REGION_C_OFF] at h2 ⊢; omega))
                  · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_T_SQ, REGION_C_OFF] at h2 ⊢; omega))
                  · exact Or.inl (lt_of_lt_of_le h2 (by dsimp only [OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at h2 ⊢; omega))
                  · exact Or.inr hge
                have hCoreLt64 : a < 2 ^ 64 := by
                  rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hlt⟩ <;>
                    dsimp only [OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                have hNotTw : ¬TowerWritten cfg sb outPtr a := by
                  unfold TowerWritten ArenaWritten InRange
                  intro hw; rw [hmEqCfg, hkEqCfg] at hw
                  rcases hw with ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨⟨w1, w2⟩, _⟩
                  · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                      dsimp only [KLEIN_OFF_SAVE, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                  · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                      dsimp only [OFF_QCNT256, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                  · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                      dsimp only [OFF_TOWER_STACK, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                  · rcases ha' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
                      dsimp only [OFF_VEC_SCRATCH, OFF_VEC_SCRATCH_END, OFF_B_ORIG, OFF_LEVEL_DESC, LEVEL_TABLE_BYTES, OFF_P_LIMBS, OFF_T_SQ, OFF_S_P_SHIFT, OFF_S_TOP_SQ, REGION_C_OFF] at * <;> omega
                  · have hltSb : a < sb := lt_of_lt_of_le w2 hOutLe
                    rcases ha' with ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ | ⟨hge, _⟩ <;> omega
                  · rcases hCoreLt with hltC | hgeDb
                    · exact not_lt_of_ge w1 hltC
                    · exact not_lt_of_ge (hSbArenaDb.trans hgeDb) w2
                rw [h1, hmeRun.rdW_eq hCoreLt64 hNotTw]
                unfold rdW MachineState.getMem; rw [hmt5])
              (by unfold rdW MachineState.getMem; rw [hmf105]; exact hAS.1) hEpNew
          exact ⟨hpc106, hInvNew,
            (hrf105 .x8).trans ((hsavRun .x8 (by decide)).trans ((hsav_t5 .x8 (by decide) (by decide)).trans hR1.1)),
            (hrf105 .x9).trans ((hsavRun .x9 (by decide)).trans ((hsav_t5 .x9 (by decide) (by decide)).trans hR1.2.1)),
            (hrf105 .x18).trans ((hsavRun .x18 (by decide)).trans ((hsav_t5 .x18 (by decide) (by decide)).trans hR1.2.2.1)),
            (hrf105 .x19).trans ((hsavRun .x19 (by decide)).trans ((hsav_t5 .x19 (by decide) (by decide)).trans hR1.2.2.2.1)),
            (hrf105 .x20).trans ((hsavRun .x20 (by decide)).trans ((hsav_t5 .x20 (by decide) (by decide)).trans hR1.2.2.2.2.1)),
            (hrf105 .x21).trans ((hsavRun .x21 (by decide)).trans ((hsav_t5 .x21 (by decide) (by decide)).trans hR1.2.2.2.2.2.1)),
            (hrf105 .x22).trans ((hsavRun .x22 (by decide)).trans ((hsav_t5 .x22 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.1)),
            (hrf105 .x23).trans ((hsavRun .x23 (by decide)).trans ((hsav_t5 .x23 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.1)),
            (hrf105 .x24).trans ((hsavRun .x24 (by decide)).trans ((hsav_t5 .x24 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.1)),
            (hrf105 .x25).trans ((hsavRun .x25 (by decide)).trans ((hsav_t5 .x25 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.1)),
            (hrf105 .x26).trans ((hsavRun .x26 (by decide)).trans ((hsav_t5 .x26 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.1)),
            (hrf105 .x27).trans ((hsavRun .x27 (by decide)).trans ((hsav_t5 .x27 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.2))⟩,
        fun hc1 => by
          have h1 : rR.2.1 = 1 := by by_contra hne; simp only [hne, ↓reduceIte] at hc1; cases hc1
          obtain ⟨wOut, _, hVer⟩ := hc1Run h1
          have hpc113 : (hStep105 hex.choose hex.choose_spec.1).choose.pc = pcAt (pb + 117) := by
            have hfst : hex.choose.2.1 = rR.2.1 := congrArg Prod.fst hex.choose_spec.2.2
            exact hsp105.2.1.trans (ite_eq_left (by rw [hfst]; exact h1))
          refine ⟨hpc113, by rw [hrf105 .x10, hx10Run, h1]; simp only [↓reduceIte], ?_⟩
          have hSameOut : readOutVec (hStep105 hex.choose hex.choose_spec.1).choose outPtr k =
              fun i => (rdW rR.1.1 (outPtr + 8 * i.val)).toInt :=
            funext fun i => by simp only [readOutVec]; unfold rdW MachineState.getMem; rw [hmf105]
          rw [hSameOut]
          exact hVerHSVP wOut _ ((hStep3Eq wOut _).mp hVer),
        (fun hc2 => by split_ifs at hc2 <;> cases hc2),
        (by by_cases h1 : rR.2.1 = 1 <;> simp only [h1, ↓reduceIte] <;> [exact Or.inr (Or.inl trivial); exact Or.inl trivial])⟩
    · -- Flag α = 0 abort: `[99]` BEQ taken → `pb + 110` (`1` step)!
      have hAlNz' : ¬∀ c (hc : c < nCyc), alphasList[c]'(by rw [List.length_map, hlenPs]; exact hc) ≠ 0 :=
        fun h => hAlNz (hIffNz.mp h)
      rw [ite_eq_right hAlNz'] at hFlRes
      dsimp only [afterFlMdl]; rw [ite_eq_right hAlNz]
      obtain ⟨t0, rt0, hpct0, hmt0, hrt0⟩ :=
        step_beq_taken_ex (regions := regs) (fetch_of_slice hS.hTrial.phase (k := 103) (by rw [runPhaseCode_length]; decide) hpc99) hpc99
          (by rw [hFlRes, getReg_x0]) (pcAt_br_tl pb rfl (by decide) (by decide))
      have hJ := joint_of_guardedRuns (0, q) rt0
      refine ⟨_, hJ.1.mono (by omega) (by omega), ?_, fun res hres => ?_⟩
      · exact hJ.2
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
      have hInvT0 : TrialMemInv C m pIdx s0Fp32 detSqFp32 n1Out n1In (curEpoch + 1) q isHeavy t0 :=
        trialMemInv_update hInvF
          (fun _ _ => by unfold rdW MachineState.getMem; rw [hmt0])
          (by unfold rdW MachineState.getMem; rw [hmt0]; exact hInvF.hQcnt)
          (regionCEpochsLe_mono (by omega) (regionCEpochsLe_of_nonArena hm40 (by omega) hInvF.hEpochs fun _ _ _ => by unfold rdW MachineState.getMem; rw [hmt0]))
      refine ⟨MemExcept.of_mem_eq hmt0 _, by unfold rdW MachineState.getMem; rw [hmt0],
        fun r hr h1 => (hrt0 r).trans (hsavF_s1 r hr h1),
        le_refl _, by omega, by omega,
        fun _ => ⟨hpct0, hInvT0,
          (hrt0 .x8).trans ((hsavF_s1 .x8 (by decide) (by decide)).trans hR1.1),
          (hrt0 .x9).trans ((hsavF_s1 .x9 (by decide) (by decide)).trans hR1.2.1),
          (hrt0 .x18).trans ((hsavF_s1 .x18 (by decide) (by decide)).trans hR1.2.2.1),
          (hrt0 .x19).trans ((hsavF_s1 .x19 (by decide) (by decide)).trans hR1.2.2.2.1),
          (hrt0 .x20).trans ((hsavF_s1 .x20 (by decide) (by decide)).trans hR1.2.2.2.2.1),
          (hrt0 .x21).trans ((hsavF_s1 .x21 (by decide) (by decide)).trans hR1.2.2.2.2.2.1),
          (hrt0 .x22).trans ((hsavF_s1 .x22 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.1),
          (hrt0 .x23).trans ((hsavF_s1 .x23 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.1),
          (hrt0 .x24).trans ((hsavF_s1 .x24 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.1),
          (hrt0 .x25).trans ((hsavF_s1 .x25 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.1),
          (hrt0 .x26).trans ((hsavF_s1 .x26 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.1),
          (hrt0 .x27).trans ((hsavF_s1 .x27 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2.2.2.2)⟩,
        (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
  -- 4. Bind `jFl` with `hAfterFl` and prepend `re013 + rBab + rf011`!
  let pickFl (stF : State) (ps : List (BitVec 64 × BitVec 64)) : ProbComp ((State × Nat × Nat) × (Nat × Nat)) :=
    if h : ∃ pF ∈ support jFl, pF.1.1 = stF ∧ pF.2 = ps then (hAfterFl h.choose h.choose_spec.1).choose
    else pure ((stF, 0, 0), (0, q))
  have hBFl := joint_bind_tight (regions := regs) (image := image)
    (stTot := (nCyc * (20 * m + 38) + 20) + (maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * q))
    (cyTot := (nCyc * (20 * m + 38) + 20) + (maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * q))
    (st2 := fun _ _ => maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * q)
    (cy2 := fun _ _ => maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * q)
    (joint2 := pickFl) (mdl2 := afterFlMdl)
    hFlRc' (by omega) hFlPeq
    (fun pF hpF => by
      have hex : ∃ p0 ∈ support jFl, p0.1.1 = pF.1.1 ∧ p0.2 = pF.2 := ⟨pF, hpF, rfl, rfl⟩
      dsimp only [pickFl]; simp only [hex, ↓reduceDIte]
      have hsp := (hAfterFl hex.choose hex.choose_spec.1).choose_spec.1
      exact Eq.mp (congrArg (fun x => RandCps image (some regs) x _
        (maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * q)
        (maxTowerRunDetCyc m isHeavy n1Out n1In + 20 + 28 * q)) hex.choose_spec.2.1) hsp)
    (fun pF hpF => by
      have hex : ∃ p0 ∈ support jFl, p0.1.1 = pF.1.1 ∧ p0.2 = pF.2 := ⟨pF, hpF, rfl, rfl⟩
      dsimp only [pickFl]; simp only [hex, ↓reduceDIte]
      have hpe := (hAfterFl hex.choose hex.choose_spec.1).choose_spec.2.1
      exact Eq.mp (congrArg (fun ps => ProbEq _ (afterFlMdl ps)) hex.choose_spec.2.2) hpe)
    (fun pF hpF => by
      have hb := hFlRc'.1 pF.1 (by simp only [support_map, Set.mem_image]; exact ⟨pF, hpF, rfl⟩)
      exact ⟨by omega, by omega⟩)
  have hDetPre : GuardedRunsLe regs image s1 f11
      (14 + (towerLevels isHeavy * (initCycles m + 36) + 36) + 12)
      (14 + (towerLevels isHeavy * (initCycles m + 36) + 36) + 12) :=
    (((GuardedRunsLe.of_exact re013).thenDo rBab).thenDo (GuardedRunsLe.of_exact rf011)).mono
      (by have := Nat.mul_le_mul_left (towerLevels isHeavy) (show initCycles m + 32 ≤ initCycles m + 36 by omega); omega)
      (le_refl _)
  have hInitLe : towerLevels isHeavy * (initCycles m + 36) + 36 ≤ 800000 := by
    have hLf : towerLevels isHeavy ≤ 13 := by cases isHeavy <;> decide
    have hIC : initCycles m ≤ 60000 := by
      unfold initCycles triWords
      have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul (by omega) (by omega); omega
    have hMul := Nat.mul_le_mul hLf (show initCycles m + 36 ≤ 60036 by omega)
    omega
  obtain ⟨jPreFl, hrcPreFl, hpeqPreFl, hsuppPreFl⟩ := joint_det_pre_le hDetPre hBFl.1 hBFl.2.1
  have hFlCycLe : nCyc * (20 * m + 38) + 20 ≤ 5000 := by
    have h1 : nCyc ≤ 3 := by dsimp only [nCyc]; cases isHeavy <;> decide
    have h2 : nCyc * (20 * m + 38) ≤ 3 * (20 * 65 + 38) := Nat.mul_le_mul h1 (by omega)
    omega
  refine ⟨jPreFl, hrcPreFl.mono (by dsimp only [detLim]; omega) (by dsimp only [detLim]; omega),
    hpeqPreFl, fun res hres => ?_⟩
  obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq, _⟩ := hsuppPreFl res hres
  obtain ⟨pF, hpF, rT, hrT, rfl⟩ := hBFl.2.2 q0 hq0
  have hex : ∃ p0 ∈ support jFl, p0.1.1 = pF.1.1 ∧ p0.2 = pF.2 := ⟨pF, hpF, rfl, rfl⟩
  dsimp only [pickFl] at hrT; simp only [hex, ↓reduceDIte] at hrT
  have hspT := (hAfterFl hex.choose hex.choose_spec.1).choose_spec.2.2 rT hrT
  have hmeT : MemExcept pF.1.1 rT.1.1 (PhaseWritten sb outPtr m k) :=
    Eq.mp (congrArg (fun x => MemExcept x rT.1.1 (PhaseWritten sb outPtr m k)) hex.choose_spec.2.1) hspT.1
  have hRaT : rdW rT.1.1 (sb + OFF_TRIAL_RA) = rdW pF.1.1 (sb + OFF_TRIAL_RA) :=
    Eq.mp (congrArg (fun x => rdW rT.1.1 (sb + OFF_TRIAL_RA) = rdW x (sb + OFF_TRIAL_RA)) hex.choose_spec.2.1) hspT.2.1
  have hFlSub : MemExcept sb1 pF.1.1 (PhaseWritten sb outPtr m k) := by
    simp only [jFl, support_map, Set.mem_image] at hpF
    rcases hpF with ⟨ps0, hps0, hEq0⟩
    have hme0 := (hFlSpec ps0 (hFlLen ps0 hps0)).2.1
    have hstEq0 : (runFl ps0).1 = pF.1.1 := congrArg (fun x => x.1.1) hEq0
    rw [hstEq0] at hme0
    exact (MemExcept.of_mem_eq hmf11 _).trans (fun a ha hn => hme0 a ha (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hn
      · right; right; left; unfold InRange; dsimp only [nCyc] at h2; cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> dsimp only [OFF_BABAI_STATES, OFF_FLAGS, FLAG_CYCLE_STRIDE, OFF_T_SQ] at * <;> omega
      · right; right; right; left; unfold InRange; dsimp only [OFF_QCNT256, OFF_TRIAL_SCALARS, OFF_TRIAL_DPPTR] at *; omega))
  have hRa_pF : rdW pF.1.1 (sb + OFF_TRIAL_RA) = rdW s1 (sb + OFF_TRIAL_RA) := by
    simp only [jFl, support_map, Set.mem_image] at hpF
    rcases hpF with ⟨ps0, hps0, hEq0⟩
    have hme0 := (hFlSpec ps0 (hFlLen ps0 hps0)).2.1
    have hstEq0 : (runFl ps0).1 = pF.1.1 := congrArg (fun x => x.1.1) hEq0
    rw [hstEq0] at hme0
    rw [hme0.rdW_eq (by unfold OFF_TRIAL_RA OFF_TRIAL_SCALARS REGION_C_OFF at *; omega)
        (by dsimp only [nCyc]; cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [OFF_FLAGS, FLAG_CYCLE_STRIDE, OFF_TRIAL_RA, OFF_TRIAL_SCALARS] at * <;> omega)]
    have : rdW f11 (sb + OFF_TRIAL_RA) = rdW sb1 (sb + OFF_TRIAL_RA) := by unfold rdW MachineState.getMem; rw [hmf11]
    exact this.trans hRa_sb1
  have hFlBd := hFlRc'.1 pF.1 (by simp only [support_map, Set.mem_image]; exact ⟨pF, hpF, rfl⟩)
  rw [h1eq, h2eq]; dsimp only at hsteq hcyeq ⊢
  exact ⟨hme_sb1_s1.trans (hFlSub.trans hmeT), hRaT.trans hRa_pF,
    hspT.2.2.1, hspT.2.2.2.1, by dsimp only [detLim]; omega, by dsimp only [detLim]; omega,
    hspT.2.2.2.2.2.2.1, hspT.2.2.2.2.2.2.2.1, hspT.2.2.2.2.2.2.2.2.1, hspT.2.2.2.2.2.2.2.2.2⟩

end Submission.Tower
