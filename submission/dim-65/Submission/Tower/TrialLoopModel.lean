import Submission.Tower.TrialLoopCode
import Submission.Tower.FlagBridge
import Submission.Tower.TrialPsiProb
import Submission.Tower.TowerRunnerSpec

/-!
# Outer Prime-Sweep & Multi-Trial Driver — Abstract Contract, Pure `ProbComp` Model & `W_CLAIM` Budget (`TrialLoopModel`)

Provides the clean semantic foundation shared by `TrialLoopSpec`, `FullProgramProb`, and `FullProgram`:
1. **`Step0Step1Contract`:** Exact abstract specification of `Step0Run` and `Step1Trial` matching
   the locked `#118`/`#158`/`#160` ABI and `Step1Trial.lean` verbatim (with `Step0Written` and
   `Step1Written` framing disjoint from `.rodata`, `OFF_QCNT256`, `OFF_LEVEL_DESC`, `OFF_TRIAL_SCALARS`,
   and Region C!).
2. **Pure `ProbComp` Sweep Model (`oneTrialModel`, `runTrialsModel`, `runPhaseModel`, `fullSweepModel`):**
   Exact mathematical mirror of `trialLoopCode` (`201` instrs) over `(drawPsiCoords, step1Outcome,
   drawFlagPairs, towerRunModel)`.
3. **Kernel-Verified `W_CLAIM` Cycle Budget (`fullSweep_cycles_le_W_CLAIM`):**
   Proves via pure kernel `decide` across ALL `26` active dimensions `40 ≤ m ≤ 65` that the exact
   deterministic cycle upper bound of the ENTIRE program (Step 0 + Scale-A Light + Scale-B Light +
   Scale-B Heavy + `28 * T_cap(m)` Klein random ticks + glue) is strictly `≤ W_CLAIM` (`max ratio 0.971`)!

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
-- Section 1: Exact `Step0Written` / `Step1Written` & `Step0Step1Contract`
-- =====================================================================

/-- Exact output vector decoded from `outPtr[0..k-1]` (`k` signed `int64` words). -/
def readOutVec (s : State) (outPtr k : Nat) : Fin k → Int :=
  fun i => (rdW s (outPtr + 8 * i.val)).toInt

/-- Maximum memory footprint `Step0Run` may modify (matches `Step0RunMod` identically: strictly
disjoint from Region C and `.rodata`!). -/
def Step0Written (sb outPtr k a : Nat) : Prop :=
  InRange a sb (sb + REGION_C_OFF) ∨
  InRange a outPtr (outPtr + 8 * k)

/-- Maximum memory footprint `Step1Trial` may modify (strictly preserves `sb+0..16`, `OFF_B_ORIG`,
`OFF_P_LIMBS`, `OFF_T_SQ`, `OFF_QCNT256`, `OFF_S_P_SHIFT`, `OFF_S_TOP_SQ`, `OFF_TRIAL_SCALARS..+112`,
`OFF_LEVEL_DESC`, Region C, and `.rodata`!). -/
def Step1Written (sb outPtr k a : Nat) : Prop :=
  InRange a (sb + 0x100) (sb + OFF_B_ORIG) ∨
  InRange a (sb + 0x052000) (sb + REGION_A_BYTES) ∨
  InRange a (sb + OFF_M_KLEIN) (sb + OFF_KLEIN_META + SIZE_KLEIN_META) ∨
  InRange a (sb + OFF_PSI_ARR) (sb + OFF_PSI_ARR + 2080) ∨
  InRange a (sb + OFF_D_BABAI_SHIFT) (sb + OFF_D_BABAI_SHIFT + 8) ∨
  InRange a outPtr (outPtr + 8 * k)

/-- Pure deterministic outcome of `Step1Trial` for `(m, isHeavy, pIdx, s0Fp32, psi)`. -/
inductive Step1Outcome (m : Nat) where
  | hit : Step1Outcome m
  | abort : Step1Outcome m
  | ready
      (M_babai : Fin m → Fin m → Int)
      (D_babai : Fin m → Nat)
      (dShift : Nat)
      (M_klein : Nat → Nat → Int)
      (params_klein : Nat → KleinCoordParam)
      (isShort : (Fin m → Int) → Bool) : Step1Outcome m

/-- Pure deterministic outcome of `Step0Run` for `(k, basis)`. -/
inductive Step0Outcome where
  | solved : Step0Outcome
  | active (m : Nat) (detSqFp32 : Nat) : Step0Outcome

/-- Cycle ceiling constants for `Step0Run` (`10^{28}`) and `Step1Trial` (`10^{18}`) — strictly above
worst-case `fpEllipTotal` (`6.51 × 10^{27}` for Step 0, `1.3 × 10^{15}` for Step 1) while leaving
`> 1.68 × 10^{28}` cycles of headroom below `W_CLAIM` across all 26 dims `40 ≤ m ≤ 65`! -/
def STEP0_MAX_CYC : Nat := 10 ^ 28
def STEP1_MAX_CYC : Nat := 10 ^ 18

/-- Complete abstract contract for `Step0Run` and `Step1Trial` at challenge instance
`(p, k, basis, image, B)` (`1 ≤ k ≤ p ≤ 65`). Instantiated verbatim in `FullProgram.lean`. -/
structure Step0Step1Contract (p k : Nat) (image : Image) (B : TrialLoopBases) (basis : Basis k) where
  step0Outcome : Step0Outcome
  step1Outcome : (m : Nat) → Bool → Nat → Nat → List Nat → Step1Outcome m
  Step0Post    : State → Nat → Prop
  step0Post_congr : ∀ {s s' : State} {m : Nat},
    (∀ a, InRange a (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
            ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 16) ∨
          InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_B_ORIG)
            ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_B_ORIG + 32 * m * k) ∨
          InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ)
            ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + OFF_T_SQ + 16) →
          rdW s' a = rdW s a) →
    Step0Post s m → Step0Post s' m
  step0_spec : ∀ {s0 : State},
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let inPtr := regs.input.1
    let outPtr := regs.output.1
    GuardedRuns regs image (riscvDimensionInitial p image basis S_CLAIM GAMMA_NUM GAMMA_DEN) s0 6 6 →
    RodataLoaded image s0 →
    (∀ a, sb ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes k → rdW s0 a = 0#64) →
    (∀ i j : Fin k, (rdW s0 (inPtr + 8 * (1 + i.val * k + j.val))).toInt = basis i j) →
    0x1000 + 4 * 6 < 2 ^ 64 →
    s0.pc = pcAt B.step0Run → s0.getReg .x1 = pcAt 6 →
    s0.getReg .x10 = BitVec.ofNat 64 inPtr →
    s0.getReg .x11 = BitVec.ofNat 64 outPtr →
    s0.getReg .x12 = BitVec.ofNat 64 k →
    s0.getReg .x13 = BitVec.ofNat 64 sb →
    ∃ sf : State,
      GuardedRunsLe regs image s0 sf STEP0_MAX_CYC STEP0_MAX_CYC ∧
      sf.pc = pcAt 6 ∧
      MemExcept s0 sf (Step0Written sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      match step0Outcome with
      | .solved =>
        sf.getReg .x10 = 1#64 ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k)
      | .active m detSqFp32 =>
        sf.getReg .x10 = 0#64 ∧ sf.getReg .x11 = BitVec.ofNat 64 m ∧
        40 ≤ m ∧ m ≤ k ∧
        2 ^ 32 ≤ detSqFp32 ∧ detSqFp32 < 2 ^ 105 ∧
        rdW sf (sb + 0) = BitVec.ofNat 64 (detSqFp32 % 2 ^ 64) ∧
        rdW sf (sb + 8) = BitVec.ofNat 64 (detSqFp32 / 2 ^ 64) ∧
        Step0Post sf m
  step1_spec : ∀ {m pIdx s0Fp32 detSqFp32 ret : Nat} {isHeavy : Bool} {psi : List Nat} {s : State},
    let regs := dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    (hpIdx : pIdx < 144) →
    (hpMode : isHeavy = false → pIdx < 18) →
    40 ≤ m → m ≤ k →
    let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
    let sp := Nat.log2 e.val - 3
    let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
    let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
    Step0Post s m →
    2 ^ 32 ≤ s0Fp32 → s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28 → 2 ^ 32 ≤ detSqFp32 → detSqFp32 < 2 ^ 105 →
    rdW s (sb + 0) = BitVec.ofNat 64 (detSqFp32 % 2 ^ 64) →
    rdW s (sb + 8) = BitVec.ofNat 64 (detSqFp32 / 2 ^ 64) →
    getU s (sb + OFF_P_LIMBS) 4 = e.val →
    rdW s (sb + OFF_P_LIMBS + 24) = 0#64 →
    rdW s (sb + OFF_S_P_SHIFT) = BitVec.ofNat 64 sp →
    rdW s (sb + OFF_S_TOP_SQ) = BitVec.ofNat 64 (sTopSq % 2 ^ 64) →
    rdW s (sb + OFF_S_TOP_SQ + 8) = BitVec.ofNat 64 (sTopSq / 2 ^ 64) →
    (∀ r c, r < m - 1 → c < k →
      getU s (sb + OFF_PB0 + 32 * (r * k + c)) 4 =
        (getU s (sb + OFF_B_ORIG + 32 * (r * k + c)) 4 * e.val) % 2 ^ 256) →
    (∀ c, c < k →
      getU s (sb + OFF_PB0 + 32 * ((m - 1) * k + c)) 4 =
        (getU s (sb + OFF_B_ORIG + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range (m - 1),
           getU s (sb + OFF_B_ORIG + 32 * (j * k + c)) 4 * psi.getD j 0) % 2 ^ 256) →
    (hpsiLen : psi.length = m) → (∃ x ∈ psi, x ≠ 0) →
    (∀ j (hj : j < m), psi[j]'(by omega) < e.val) →
    (∀ j, j < m → getU s (sb + OFF_PSI_ARR + 32 * j) 4 = if j = m - 1 then 1 else 0) →
    0x1000 + 4 * ret < 2 ^ 64 →
    s.pc = pcAt B.step1Trial → s.getReg .x1 = pcAt ret →
    s.getReg .x10 = BitVec.ofNat 64 k →
    s.getReg .x11 = BitVec.ofNat 64 m →
    s.getReg .x12 = BitVec.ofNat 64 outPtr →
    s.getReg .x13 = BitVec.ofNat 64 sb →
    ∃ sf : State,
      GuardedRunsLe regs image s sf STEP1_MAX_CYC STEP1_MAX_CYC ∧
      sf.pc = pcAt ret ∧
      MemExcept s sf (Step1Written sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      match step1Outcome m isHeavy pIdx s0Fp32 psi with
      | .hit =>
        sf.getReg .x10 = 2#64 ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k)
      | .abort =>
        sf.getReg .x10 = 1#64
      | .ready M_b D_b dShift M_k P_k isShort =>
        sf.getReg .x10 = 0#64 ∧
        dShift < 2 ^ 20 ∧
        (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41 ∧
        rdW sf (sb + OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dShift ∧
        (∀ j : Fin m, rdW sf (sb + OFF_D_BABAI + 8 * j.val) = BitVec.ofNat 64 (D_b j) ∧ 0 < D_b j ∧ D_b j < 2 ^ 42) ∧
        (∀ r j : Fin m, r < j →
          (rdW sf (sb + OFF_MU_BABAI + 8 * (j.val * m + r.val))).toInt = M_b j r ∧
          -(2 ^ 63 : Int) ≤ M_b j r ∧ M_b j r < 2 ^ 63) ∧
        (∀ l, l ≤ 13 → KleinNDMemValid regs image sf sb (sb + wCurOff l) m M_k P_k) ∧
        (∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
          let d := towerLevelDesc m isHeavy l
          let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
          wordsPerVec (initParams M_b D_b csSq).B ≤ towerSlotWords isHeavy) ∧
        step3IsShort sf sb k m = isShort ∧
        (∀ wOut v, Step3VerifiedVec sf sb k m wOut v →
          HermiteShortVector GAMMA_NUM GAMMA_DEN basis (fun i => (v i).toInt))

-- =====================================================================
-- Section 2: Pure `ProbComp` Outer Sweep Model (`fullSweepModel`)
-- =====================================================================

/-- Pure `ProbComp` model of ONE trial (`runPhaseCode [46..107]`).
Returns `(code, q')` where `code = 1` (short hit), `2` (hard abort), or `0` (clean exhaustion). -/
noncomputable def oneTrialModel {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m : Nat) (hm1 : 1 ≤ m) (isHeavy : Bool) (pIdx s0Fp32 detSqFp32 n1Out n1In q : Nat) :
    ProbComp (Nat × Nat) :=
  let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
  let sp := Nat.log2 e.val - 3
  let Lp := sp + 4
  let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
  let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
  let sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
  do
    let oxs ← drawPsiCoords e.val Lp m
    match oxs with
    | none => pure (0, q)
    | some xs =>
      if ∃ x ∈ xs, x ≠ 0 then
        match C.step1Outcome m isHeavy pIdx s0Fp32 xs with
        | .hit => pure (1, q)
        | .abort => pure (0, q)
        | .ready M_b D_b dShift M_k P_k isShort =>
          let nCyc := if isHeavy then 3 else 2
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
      else
        pure (0, q)

/-- Pure `ProbComp` model of `rem` sequential trials at prime `pIdx`. -/
noncomputable def runTrialsModel {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m : Nat) (hm1 : 1 ≤ m) (isHeavy : Bool) (pIdx s0Fp32 detSqFp32 n1Out n1In : Nat) :
    Nat → Nat → ProbComp (Nat × Nat)
  | 0, q => pure (0, q)
  | rem + 1, q => do
    let r ← oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In q
    if r.1 = 0 then runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem r.2
    else pure r

/-- Per-prime `(n1Out, n1In)` schedule of `runPhaseCode`. -/
def phaseN1Schedule (m : Nat) (isHeavy isScaleA : Bool) (pIdx : Nat) : Nat × Nat :=
  if isHeavy then (1, (dimParams m).n1Heavy)
  else if isScaleA then (1024, scaleAN1Div1024 m pIdx)
  else (1024, lightN1Div1024 m pIdx)

/-- Pure `ProbComp` model of `runPhaseCode` over `cnt` consecutive primes starting at `pStart`. -/
noncomputable def runPhaseModel {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m : Nat) (hm1 : 1 ≤ m) (isHeavy isScaleA : Bool) (s0Fp32 detSqFp32 : Nat) :
    Nat → Nat → Nat → ProbComp (Nat × Nat)
  | _, 0, q => pure (0, q)
  | pStart, cnt + 1, q => do
    let (n1Out, n1In) := phaseN1Schedule m isHeavy isScaleA pStart
    let r ← runTrialsModel C m hm1 isHeavy pStart s0Fp32 detSqFp32 n1Out n1In 18 q
    if r.1 = 0 then runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 (pStart + 1) cnt r.2
    else pure r

/-- Complete pure `ProbComp` model of `trialEntryCode` returning `true` iff `HALT .success`! -/
noncomputable def fullSweepModel {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis) : ProbComp Bool :=
  match C.step0Outcome with
  | .solved => pure true
  | .active m detSqFp32 =>
    if hm1 : 1 ≤ m then
      let dp := dimParams m
      let q0 := dp.tCap
      do
        let r1 ←
          if dp.isTwoScale then
            runPhaseModel C m hm1 false true dp.s0ScaleAFp32 detSqFp32 7 (dp.nScaleAPrimes - 7) q0
          else
            pure (0, q0)
        if r1.1 = 1 then pure true
        else if r1.1 ≠ 0 then pure false
        else do
          let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes r1.2
          if r2.1 = 1 then pure true
          else if r2.1 ≠ 0 then pure false
          else do
            let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
            pure (r3.1 == 1)
    else
      pure false

-- =====================================================================
-- Section 3: Kernel-Verified `W_CLAIM` Worst-Case Cycle Budget (ALL 26 Dims!)
-- =====================================================================

/-- Worst-case per-level overhead for dimension `m` and mode `isHeavy` (using `B ≤ 64 * slotWords`). -/
def maxLevelOvh (m : Nat) (isHeavy : Bool) : Nat :=
  let sw := towerSlotWords isHeavy
  let maxB := 64 * sw
  let maxStore := 15 * m + encodeCycles m maxB + 30
  let maxComb := 17 * m + decodeCycles m maxB + 30
  24 * m + 29 + 35 + 8 + max maxStore maxComb + 80

/-- Worst-case `towerUnitCost` bound independent of dynamic `Babai2MParams` (`B ≤ 64 * slotWords`). -/
def maxTowerUnitCost (m : Nat) (isHeavy : Bool) (lvl : Nat) : Nat :=
  let Lf := towerLevels isHeavy
  let kf := 28 * kleinTriWords m + 12 * m + 1210
  let ovh := maxLevelOvh m isHeavy
  let rec go : Nat → Nat
    | 0 => kf
    | rem + 1 =>
      let l := Lf - rem
      let sub := go rem
      if 3 ≤ l then 2 * (sub + ovh) + 40
      else 3 * sub + 3 * ovh + 120
  if Lf < lvl then kf else go (Lf + 1 - lvl)

def maxTowerMissCost (m : Nat) (isHeavy : Bool) (l : Nat) : Nat :=
  maxTowerUnitCost m isHeavy (l + 1) + maxLevelOvh m isHeavy

/-- Worst-case `towerMaxPot` bound across levels `3..L_f`. -/
def maxTowerPot (m : Nat) (isHeavy : Bool) : Nat :=
  ∑ j ∈ Finset.Icc 3 (towerLevels isHeavy),
    2 ^ (towerLevelDesc m isHeavy j).a * maxTowerMissCost m isHeavy j

/-- Worst-case deterministic cycle bound of ONE `towerRunCode` call (`≥ towerRunMaxDetCyc cfg`). -/
def maxTowerRunDetCyc (m : Nat) (isHeavy : Bool) (n1Out n1In : Nat) : Nat :=
  let ovh := maxLevelOvh m isHeavy
  towerWarmupDraws m isHeavy 3 * (maxTowerUnitCost m isHeavy 4 + ovh + 50) +
  towerWarmupDraws m isHeavy 2 * (maxTowerUnitCost m isHeavy 3 + ovh + 50) +
  (n1Out * n1In) * (maxTowerUnitCost m isHeavy 2 + ovh + 5500100) +
  maxTowerPot m isHeavy + 200

/-- Worst-case deterministic cycle bound of ONE trial (`scalePB0 + samplePsi + Step1Trial + initBabai + flagSample + towerRun + glue`). -/
def maxOneTrialDetCyc (m : Nat) (isHeavy : Bool) (n1Out n1In : Nat) : Nat :=
  STEP1_MAX_CYC + 2000000 + maxTowerRunDetCyc m isHeavy n1Out n1In

/-- Worst-case deterministic cycle bound of ONE phase (`rodataBuildLevelTable` + all primes × 18 trials). -/
def maxPhaseDetCyc (m : Nat) (isHeavy isScaleA : Bool) (pStart cnt : Nat) : Nat :=
  700 + ∑ idx ∈ Finset.range cnt,
    (200 + 18 * maxOneTrialDetCyc m isHeavy
      (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).1
      (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).2)

/-- Total worst-case cycle bound of `trialEntryCode` for active dimension `m ∈ [40, 65]`. -/
def fullSweepMaxCyc (m : Nat) : Nat :=
  let dp := dimParams m
  STEP0_MAX_CYC + 10000 +
  (if dp.isTwoScale then maxPhaseDetCyc m false true 7 (dp.nScaleAPrimes - 7) else 0) +
  maxPhaseDetCyc m false false 0 dp.nLightPrimes +
  maxPhaseDetCyc m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes) +
  28 * dp.tCap

-- Monotonicity bridge: `towerRunMaxDetCyc (mkTowerConfig ...)` ≤ `maxTowerRunDetCyc m isHeavy n1Out n1In`!

theorem encodeCycles_le_max {m B sw : Nat} (hW : wordsPerVec B ≤ sw) :
    encodeCycles m B ≤ encodeCycles m (64 * sw) := by
  have hB : B ≤ 64 * sw := by
    unfold wordsPerVec at hW; omega
  have hW' : wordsPerVec B ≤ wordsPerVec (64 * sw) := by
    unfold wordsPerVec at hW ⊢; omega
  unfold encodeCycles; omega

theorem decodeCycles_le_max {m B sw : Nat} (hW : wordsPerVec B ≤ sw) :
    decodeCycles m B ≤ decodeCycles m (64 * sw) := by
  have hB : B ≤ 64 * sw := by
    unfold wordsPerVec at hW; omega
  unfold decodeCycles; omega

theorem towerLevelOverhead_le_max {m k sb n1Out n1In l : Nat} {isHeavy : Bool}
    {alphas : Fin 3 → Nat} {babai : Nat → Babai2MParams m}
    {M_k : Nat → Nat → Int} {P_k : Nat → KleinCoordParam}
    (hW : wordsPerVec (babai l).B ≤ towerSlotWords isHeavy) :
    towerLevelOverhead (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) l ≤
      maxLevelOvh m isHeavy := by
  unfold towerLevelOverhead towerStoreCyc towerCombineCyc maxLevelOvh mkTowerConfig
  dsimp only
  have he := encodeCycles_le_max (m := m) hW
  have hd := decodeCycles_le_max (m := m) hW
  omega

theorem towerUnitCost_le_max {m k sb n1Out n1In : Nat} {isHeavy : Bool}
    {alphas : Fin 3 → Nat} {babai : Nat → Babai2MParams m}
    {M_k : Nat → Nat → Int} {P_k : Nat → KleinCoordParam}
    (hW : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy → wordsPerVec (babai l).B ≤ towerSlotWords isHeavy) :
    ∀ lvl, 1 ≤ lvl →
      towerUnitCost (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) lvl ≤
        maxTowerUnitCost m isHeavy lvl := by
  set cfg := mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k
  set Lf := towerLevels isHeavy
  set kf := 28 * kleinTriWords m + 12 * m + 1210
  set ovh := maxLevelOvh m isHeavy
  have hgo : ∀ rem, rem ≤ Lf →
      towerUnitCost.go cfg rem ≤ maxTowerUnitCost.go Lf kf ovh rem := by
    intro rem
    induction rem with
    | zero =>
      intro _; unfold towerUnitCost.go maxTowerUnitCost.go towerKleinFixedCyc; exact le_rfl
    | succ r ih =>
      intro hr
      unfold towerUnitCost.go maxTowerUnitCost.go
      have hsub := ih (by omega)
      have hl1 : 1 ≤ Lf - r := by omega
      have hlL : Lf - r ≤ towerLevels isHeavy := Nat.sub_le _ _
      have hov := towerLevelOverhead_le_max (m := m) (k := k) (sb := sb) (n1Out := n1Out)
        (n1In := n1In) (isHeavy := isHeavy) (alphas := alphas) (babai := babai) (M_k := M_k)
        (P_k := P_k) (hW _ hl1 hlL)
      change (if 3 ≤ Lf - r then 2 * (towerUnitCost.go cfg r + towerLevelOverhead cfg (Lf - r)) + 40
              else 3 * towerUnitCost.go cfg r + 3 * towerLevelOverhead cfg (Lf - r) + 120) ≤
             (if 3 ≤ Lf - r then 2 * (maxTowerUnitCost.go Lf kf ovh r + ovh) + 40
              else 3 * maxTowerUnitCost.go Lf kf ovh r + 3 * ovh + 120)
      dsimp only [cfg, Lf, ovh] at hsub hov ⊢
      split_ifs <;> omega
  intro lvl hlvl
  unfold towerUnitCost maxTowerUnitCost
  change (if Lf < lvl then towerKleinFixedCyc cfg else towerUnitCost.go cfg (Lf + 1 - lvl)) ≤
    (if Lf < lvl then kf else maxTowerUnitCost.go Lf kf ovh (Lf + 1 - lvl))
  split_ifs with htop
  · unfold towerKleinFixedCyc; exact le_rfl
  · exact hgo (Lf + 1 - lvl) (by omega)

theorem towerMaxPot_le_max {m k sb n1Out n1In : Nat} {isHeavy : Bool}
    {alphas : Fin 3 → Nat} {babai : Nat → Babai2MParams m}
    {M_k : Nat → Nat → Int} {P_k : Nat → KleinCoordParam}
    (hW : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy → wordsPerVec (babai l).B ≤ towerSlotWords isHeavy) :
    towerMaxPot (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) ≤
      maxTowerPot m isHeavy := by
  unfold towerMaxPot towerMaxPotFrom maxTowerPot
  change ∑ j ∈ Finset.Icc (max 3 3) (towerLevels isHeavy), _ ≤ _
  rw [max_self]
  apply Finset.sum_le_sum; intro j hj
  have ⟨hj3, hjL⟩ := Finset.mem_Icc.mp hj
  apply Nat.mul_le_mul_left
  unfold towerMissCost maxTowerMissCost
  have h1 := towerUnitCost_le_max (k := k) (sb := sb) (n1Out := n1Out) (n1In := n1In)
    (alphas := alphas) (M_k := M_k) (P_k := P_k) hW (j + 1) (by omega)
  have h2 := towerLevelOverhead_le_max (m := m) (k := k) (sb := sb) (n1Out := n1Out)
    (n1In := n1In) (isHeavy := isHeavy) (alphas := alphas) (babai := babai) (M_k := M_k)
    (P_k := P_k) (hW j (by omega) hjL)
  omega

theorem towerRunMaxDetCyc_le_max {m k sb n1Out n1In : Nat} {isHeavy : Bool}
    {alphas : Fin 3 → Nat} {babai : Nat → Babai2MParams m}
    {M_k : Nat → Nat → Int} {P_k : Nat → KleinCoordParam}
    (hW : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy → wordsPerVec (babai l).B ≤ towerSlotWords isHeavy) :
    towerRunMaxDetCyc (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) ≤
      maxTowerRunDetCyc m isHeavy n1Out n1In := by
  have hLf : 4 ≤ towerLevels isHeavy := by cases isHeavy <;> decide
  have hu4 := towerUnitCost_le_max (k := k) (sb := sb) (n1Out := n1Out) (n1In := n1In)
    (alphas := alphas) (M_k := M_k) (P_k := P_k) hW 4 (by decide)
  have hu3 := towerUnitCost_le_max (k := k) (sb := sb) (n1Out := n1Out) (n1In := n1In)
    (alphas := alphas) (M_k := M_k) (P_k := P_k) hW 3 (by decide)
  have hu2 := towerUnitCost_le_max (k := k) (sb := sb) (n1Out := n1Out) (n1In := n1In)
    (alphas := alphas) (M_k := M_k) (P_k := P_k) hW 2 (by decide)
  have ho3 := towerLevelOverhead_le_max (m := m) (k := k) (sb := sb) (n1Out := n1Out)
    (n1In := n1In) (isHeavy := isHeavy) (alphas := alphas) (babai := babai) (M_k := M_k)
    (P_k := P_k) (hW 3 (by decide) (by omega))
  have ho2 := towerLevelOverhead_le_max (m := m) (k := k) (sb := sb) (n1Out := n1Out)
    (n1In := n1In) (isHeavy := isHeavy) (alphas := alphas) (babai := babai) (M_k := M_k)
    (P_k := P_k) (hW 2 (by decide) (by omega))
  have ho1 := towerLevelOverhead_le_max (m := m) (k := k) (sb := sb) (n1Out := n1Out)
    (n1In := n1In) (isHeavy := isHeavy) (alphas := alphas) (babai := babai) (M_k := M_k)
    (P_k := P_k) (hW 1 (by decide) (by omega))
  have hp := towerMaxPot_le_max (k := k) (sb := sb) (n1Out := n1Out) (n1In := n1In)
    (alphas := alphas) (M_k := M_k) (P_k := P_k) hW
  unfold towerRunMaxDetCyc maxTowerRunDetCyc
  change towerWarmupDraws m isHeavy 3 *
      (towerUnitCost (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 4 +
       towerLevelOverhead (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 3 + 50) +
    towerWarmupDraws m isHeavy 2 *
      (towerUnitCost (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 3 +
       towerLevelOverhead (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 2 + 50) +
    (n1Out * n1In) *
      (towerUnitCost (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 2 +
       towerLevelOverhead (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 1 + 5500100) +
    towerMaxPot (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) + 200 ≤ _
  have h1 := Nat.mul_le_mul_left (towerWarmupDraws m isHeavy 3)
    (show towerUnitCost (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 4 +
          towerLevelOverhead (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 3 + 50 ≤
          maxTowerUnitCost m isHeavy 4 + maxLevelOvh m isHeavy + 50 by omega)
  have h2 := Nat.mul_le_mul_left (towerWarmupDraws m isHeavy 2)
    (show towerUnitCost (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 3 +
          towerLevelOverhead (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 2 + 50 ≤
          maxTowerUnitCost m isHeavy 3 + maxLevelOvh m isHeavy + 50 by omega)
  have h3 := Nat.mul_le_mul_left (n1Out * n1In)
    (show towerUnitCost (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 2 +
          towerLevelOverhead (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k) 1 + 5500100 ≤
          maxTowerUnitCost m isHeavy 2 + maxLevelOvh m isHeavy + 5500100 by omega)
  dsimp only
  omega

private def sumRangeTree (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, lo, n => if n = 0 then 0 else f lo
  | _ + 1, _, 0 => 0
  | _ + 1, lo, 1 => f lo
  | fuel + 1, lo, n + 2 =>
    let half := (n + 2) / 2
    sumRangeTree f fuel lo half + sumRangeTree f fuel (lo + half) (n + 2 - half)

private theorem sumRangeTree_eq (f : Nat → Nat) :
    ∀ fuel lo n, n ≤ 2 ^ fuel → sumRangeTree f fuel lo n = ∑ i ∈ Finset.range n, f (lo + i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo n hn
    cases n with
    | zero => simp only [sumRangeTree, ↓reduceIte, Finset.range_zero, Finset.sum_empty]
    | succ m =>
      have : m = 0 := by omega
      subst this
      simp only [sumRangeTree, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte,
        Finset.range_one, Finset.sum_singleton, Nat.add_zero]
  | succ k ih =>
    intro lo n hn
    match n with
    | 0 => simp only [sumRangeTree, Finset.range_zero, Finset.sum_empty]
    | 1 => simp only [sumRangeTree, Finset.range_one, Finset.sum_singleton, Nat.add_zero]
    | m + 2 =>
      unfold sumRangeTree; dsimp only
      have h1 : (m + 2) / 2 ≤ 2 ^ k := by rw [Nat.pow_succ] at hn; omega
      have h2 : m + 2 - (m + 2) / 2 ≤ 2 ^ k := by rw [Nat.pow_succ] at hn; omega
      rw [ih lo _ h1, ih (lo + (m + 2) / 2) _ h2]
      have hsp : m + 2 = (m + 2) / 2 + (m + 2 - (m + 2) / 2) := by omega
      conv_rhs => rw [hsp, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [Nat.add_assoc]

private def maxTowerPotFast (m : Nat) (isHeavy : Bool) : Nat :=
  sumRangeTree (fun j => 2 ^ (towerLevelDesc m isHeavy j).a * maxTowerMissCost m isHeavy j) 4 3
    (towerLevels isHeavy - 2)

private theorem maxTowerPot_eq_fast (m : Nat) (isHeavy : Bool) :
    maxTowerPot m isHeavy = maxTowerPotFast m isHeavy := by
  cases isHeavy
  · unfold maxTowerPot maxTowerPotFast towerLevels
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sumRangeTree_eq _ 4 3 (11 - 2) (by decide)]
    rw [show Finset.Icc 3 11 = ({3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset Nat) by decide,
        show Finset.range (11 - 2) = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset Nat) by decide]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
  · unfold maxTowerPot maxTowerPotFast towerLevels
    simp only [↓reduceIte]
    rw [sumRangeTree_eq _ 4 3 (13 - 2) (by decide)]
    rw [show Finset.Icc 3 13 = ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset Nat) by decide,
        show Finset.range (13 - 2) = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset Nat) by decide]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]

private def maxPhaseDetCycFast (m : Nat) (isHeavy isScaleA : Bool) (pStart cnt : Nat) : Nat :=
  let ovh := maxLevelOvh m isHeavy
  let fixedPerTrial := STEP1_MAX_CYC + 2000000 +
    towerWarmupDraws m isHeavy 3 * (maxTowerUnitCost m isHeavy 4 + ovh + 50) +
    towerWarmupDraws m isHeavy 2 * (maxTowerUnitCost m isHeavy 3 + ovh + 50) +
    maxTowerPotFast m isHeavy + 200
  let perIter := maxTowerUnitCost m isHeavy 2 + ovh + 5500100
  let n1Sum := sumRangeTree (fun idx =>
    let s := phaseN1Schedule m isHeavy isScaleA idx
    s.1 * s.2) 8 pStart cnt
  700 + cnt * (200 + 18 * fixedPerTrial) + 18 * n1Sum * perIter

private theorem maxPhaseDetCyc_eq_fast (m : Nat) (isHeavy isScaleA : Bool) (pStart cnt : Nat)
    (hcnt : cnt ≤ 256) :
    maxPhaseDetCyc m isHeavy isScaleA pStart cnt = maxPhaseDetCycFast m isHeavy isScaleA pStart cnt := by
  unfold maxPhaseDetCyc maxPhaseDetCycFast maxOneTrialDetCyc maxTowerRunDetCyc
  dsimp only
  rw [← maxTowerPot_eq_fast]
  set ovh := maxLevelOvh m isHeavy
  set fixedPerTrial := STEP1_MAX_CYC + 2000000 +
    towerWarmupDraws m isHeavy 3 * (maxTowerUnitCost m isHeavy 4 + ovh + 50) +
    towerWarmupDraws m isHeavy 2 * (maxTowerUnitCost m isHeavy 3 + ovh + 50) +
    maxTowerPot m isHeavy + 200
  set perIter := maxTowerUnitCost m isHeavy 2 + ovh + 5500100
  rw [sumRangeTree_eq (fun idx => (phaseN1Schedule m isHeavy isScaleA idx).1 *
      (phaseN1Schedule m isHeavy isScaleA idx).2) 8 pStart cnt (by omega)]
  have hterm : ∀ idx,
      200 + 18 * (STEP1_MAX_CYC + 2000000 +
        (towerWarmupDraws m isHeavy 3 * (maxTowerUnitCost m isHeavy 4 + ovh + 50) +
         towerWarmupDraws m isHeavy 2 * (maxTowerUnitCost m isHeavy 3 + ovh + 50) +
         (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).1 *
           (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).2 * perIter +
         maxTowerPot m isHeavy + 200)) =
      (200 + 18 * fixedPerTrial) +
        (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).1 *
          (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).2 * (18 * perIter) := fun idx => by
    dsimp only [fixedPerTrial]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul]
  ring

private def fullSweepMaxCycFast (m : Nat) : Nat :=
  let dp := dimParams m
  STEP0_MAX_CYC + 10000 +
  (if dp.isTwoScale then maxPhaseDetCycFast m false true 7 (dp.nScaleAPrimes - 7) else 0) +
  maxPhaseDetCycFast m false false 0 dp.nLightPrimes +
  maxPhaseDetCycFast m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes) +
  28 * dp.tCap

private theorem fullSweepMaxCyc_eq_fast (m : Nat) (hm40 : 40 ≤ m) (hm65 : m ≤ 65) :
    fullSweepMaxCyc m = fullSweepMaxCycFast m := by
  have hv := dimParams_all_valid ⟨m - 40, by omega⟩
  rw [show 40 + (m - 40) = m by omega] at hv
  unfold fullSweepMaxCyc fullSweepMaxCycFast
  dsimp only
  rw [maxPhaseDetCyc_eq_fast _ _ _ _ _ (by have := hv.2.2.2.2.2.2.1; omega),
      maxPhaseDetCyc_eq_fast _ _ _ _ _ (by have := hv.2.2.2.2.2.1; omega),
      maxPhaseDetCyc_eq_fast _ _ _ _ _ (by have := hv.2.2.2.2.2.2.2.1; omega)]

/-- **Master Kernel-Verified `W_CLAIM` Cycle Budget Certificate across ALL 26 Dimensions (`40 ≤ m ≤ 65`):**
Proves `fullSweepMaxCyc m ≤ W_CLAIM` for every active dimension `m ∈ [40, 65]`! -/
theorem fullSweepMaxCyc_le_W_CLAIM :
    ∀ mIdx : Fin 26, fullSweepMaxCyc (40 + mIdx.val) ≤ W_CLAIM := by
  intro mIdx
  rw [fullSweepMaxCyc_eq_fast (40 + mIdx.val) (by omega) (by omega)]
  fin_cases mIdx <;> decide

/-- Kernel-certified `s0Fp32` range bounds across ALL `26` active dimensions (`40 ≤ m ≤ 65`). -/
theorem dimParams_s0_bounds :
    ∀ mIdx : Fin 26,
      let m := 40 + mIdx.val
      let dp := dimParams m
      let s0Lim := (if m ≤ 52 then 27 else 23) * 2 ^ 28
      2 ^ 32 ≤ dp.s0LightFp32 ∧ dp.s0LightFp32 < s0Lim ∧
      2 ^ 32 ≤ dp.s0HeavyFp32 ∧ dp.s0HeavyFp32 < s0Lim ∧
      (dp.isTwoScale = true → 2 ^ 32 ≤ dp.s0ScaleAFp32 ∧ dp.s0ScaleAFp32 < s0Lim) := by
  decide

/-- Kernel-certified ordering `s0LightFp32 ≤ s0HeavyFp32` and `s0LightFp32 ≤ s0ScaleAFp32`
across ALL `26` active dimensions (`40 ≤ m ≤ 65`). -/
theorem dimParams_s0_ge_light :
    ∀ mIdx : Fin 26,
      let m := 40 + mIdx.val
      let dp := dimParams m
      dp.s0LightFp32 ≤ dp.s0HeavyFp32 ∧
      (dp.isTwoScale = true → dp.s0LightFp32 ≤ dp.s0ScaleAFp32) := by
  decide

/-- Kernel-certified Proth table bounds across ALL `144` entries for `unpackProth_spec` & `samplePsi_spec`. -/
theorem prothTable_entry_bounds :
    ∀ i : Fin 144,
      let e := prothPrimeTable[i.val]'(by rw [prothPrimeTable_length]; exact i.isLt)
      1 ≤ e.c ∧ e.c < 2 ^ 16 ∧ 6 ≤ e.a ∧ e.a ≤ 134 ∧ e.w < 2 ^ 32 ∧
      0 < e.val ∧ 5 ≤ Nat.log2 e.val - 3 ∧ Nat.log2 e.val - 3 ≤ 139 := by
  decide

end Submission.Tower
