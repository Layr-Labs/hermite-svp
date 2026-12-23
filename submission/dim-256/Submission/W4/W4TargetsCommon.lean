import Submission.W4.W4Coroutine
import Submission.W4Math.W4FastCert
import Submission.Bkz.BkzW3TargetsCommon

/-!
# Wave-4 Master Target Helpers (`Submission/W4/W4TargetsCommon.lean`)

Universal verified constructors for ALL Wave-4 targets (`dim-256..1024`, BOTH `Eb` and `Tb` tiers):
1. `w4TotalCyclesClosed` + `w4TotalCyclesCap_le_closed`: O(1) pure-`Nat` closed-form cycle cap.
2. `mkW4SpaceOk`: `W4SpaceOk` builder via `w4Image_byteSize` (never unfolds `w4Image` in `decide`).
3. `mkW4BirthdayWitness`: universal power-of-2 `W4BirthdayWitness` (`rP = 8`, `E ≥ max(B+14, 2*mLog2+10)`).
4. `ChernoffSpec.shrink` + `chernoffSpec27`, `chernoffSpec29`, `chernoffSpec31`.
5. `BetaCertCE96_99` certificates for Wave-4 block sizes `β ∈ {27, 29, 31, 81, 82, 84, 85, 86, 87}`
   + `mkW4QualLow` (`1 ≤ k < w4MinDim` directly from Wave-3 preconditioner).
6. `mkW4SlideParams`: pure-`Nat` decidable verifiers for `hEscLin`, `hEscFuel`, `hEscT`!
7. `exp_fp_mul_pow2_le_sq`: 1-line `expIntUpperFp`-based verifier for `hm1_ok`, `hmLeβ_ok`,
   `hmGtβ_ok`, `T0`, and `(dlMax + dxMax + 1)/S` target inequalities!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.W4.TargetsCommon

open scoped ENNReal BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualBridge
open HermiteSVP.Bkz.W2Global HermiteSVP.Bkz.W2GlobalBlocks HermiteSVP.Bkz.W2GlobalCoroutine
open HermiteSVP.Bkz.W3DualPrep HermiteSVP.Bkz.W3DualInsert HermiteSVP.Bkz.W3ControlBlocks
open HermiteSVP.Bkz.W3MathBridge HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.W3MathTargets
open HermiteSVP.Bkz.W3Targets
open HermiteSVP.W4.Layout HermiteSVP.W4.Program HermiteSVP.W4.SlideMath
open HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.ExecutionEscape
open HermiteSVP.W4.ExecutionPrep HermiteSVP.W4.BabaiMath
open HermiteSVP.W4.ExecutionBitonic HermiteSVP.W4.RandMath HermiteSVP.W4.ExecutionRand
open HermiteSVP.W4.FarkasVerifier HermiteSVP.W4.StrassenCertCheck HermiteSVP.W4.CleanD
open HermiteSVP.W4.PolyBridge HermiteSVP.W4.Coroutine HermiteSVP.W4.FastCert

/-! ## Section 1: Pure-`Nat` O(1) Closed-Form Cycle Cap `w4TotalCyclesClosed` -/

private theorem hlLimbsAt_self_le_peakWith' {maxDim lg : Nat} (hlg : maxDim.log2 ≤ lg) :
    hlLimbsAt maxDim maxDim ≤ hlLimbsPeakWith maxDim lg := by
  unfold hlLimbsAt hlLimbsPeakWith; dsimp only
  refine le_trans (min_le_right _ _) ?_
  have hsub : maxDim - maxDim = 0 := Nat.sub_self maxDim
  rw [hsub, Nat.mul_zero, Nat.zero_add, show (22 : Nat) / 23 = 0 by decide, Nat.add_zero]
  have hbase : 2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1) ≤
      2 * riscvDimensionEntryBits maxDim + (lg + 1) := by omega
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left maxDim hbase) 1)) 1

private theorem enumCyclesBoundOf_mono_L' (cfg : BkzConfig) {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) (node : Nat) :
    enumCyclesBoundOf cfg L₁ node ≤ enumCyclesBoundOf cfg L₂ node := by
  unfold enumCyclesBoundOf enumNodeCycles blk07CyclesBound blk07BodyBound blk08CyclesBound
    blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound
  dsimp only; gcongr

private theorem blk37CyclesBound_mono_L' (s : Nat) {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    blk37CyclesBound s L₁ ≤ blk37CyclesBound s L₂ := by
  unfold blk37CyclesBound; gcongr

private theorem digit32Floor_budget_2L2_mono' {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    Digit32Floor.budget (2 * L₁ + 2) L₁ ≤ Digit32Floor.budget (2 * L₂ + 2) L₂ := by
  unfold Digit32Floor.budget
  have h1 : 2 * L₁ + 2 - L₁ + 1 = L₁ + 3 := by omega
  have h2 : 2 * L₂ + 2 - L₂ + 1 = L₂ + 3 := by omega
  rw [h1, h2]; gcongr

private theorem blk36CyclesBound_mono_L' (s : Nat) {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    blk36CyclesBound s L₁ ≤ blk36CyclesBound s L₂ := by
  unfold blk36CyclesBound
  have h1 := digit32Floor_budget_2L2_mono' hL
  have h2 := blk37CyclesBound_mono_L' s hL
  gcongr

private theorem blk39CyclesBound_mono_L' (cfg : BkzConfig) (s : Nat) {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    blk39CyclesBound cfg s L₁ ≤ blk39CyclesBound cfg s L₂ := by
  unfold blk39CyclesBound
  have h1 := blk37CyclesBound_mono_L' s hL
  gcongr

private theorem w3DirectStepCap_le_closed' {cfg : BkzConfig} {maxDim L0 nodeUB : Nat}
    (hL : hlLimbsAt maxDim maxDim ≤ L0) :
    w3DirectStepCap cfg maxDim maxDim nodeUB ≤ w3DirectStepClosed cfg maxDim L0 nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ w3CoreHi :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  have hLd : hlLimbsAt maxDim maxDim + 2 ≤ L0 + 2 := Nat.add_le_add_right hL 2
  unfold w3DirectStepCap w3DirectStepClosed; dsimp only
  have h1 := blk36CyclesBound_mono_L' cfg.beta hLd
  have h2 := enumCyclesBoundOf_mono_L' cfg hL nodeUB
  have h3 := blk39CyclesBound_mono_L' cfg cfg.beta hLd
  omega

private theorem w3DirectRunCap_le_closed' {cfg : BkzConfig} {maxDim L0 node0 : Nat}
    (hL : hlLimbsAt maxDim maxDim ≤ L0) (rep : Bool) :
    w3DirectRunCap cfg maxDim node0 rep ≤ w3DirectRunClosed cfg maxDim L0 node0 rep := by
  unfold w3DirectRunCap w3DirectRunClosed hlResetFuel1; dsimp only
  have hs := w3DirectStepCap_le_closed' (cfg := cfg) (nodeUB := node0) hL
  cases rep <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · omega
  · have hf : 69 * (32 * hlLimbsAt maxDim maxDim) + 1 ≤ 69 * (32 * L0) + 1 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul hf hs) 100

private theorem w3FrameRunCap_le_closed' {cfg : BkzConfig} {maxDim L0 b1 sMax ch0Node childCap childClosed nodeFinal : Nat}
    (hL : hlLimbsAt maxDim maxDim ≤ L0) (hchild : childCap ≤ childClosed) (rep : Bool) :
    w3FrameRunCap cfg maxDim b1 sMax ch0Node childCap nodeFinal rep ≤
      w3FrameRunClosed cfg maxDim L0 b1 sMax ch0Node childClosed nodeFinal rep := by
  have hdT := w3DirectRunCap_le_closed' (cfg := cfg) (node0 := ch0Node) hL true
  have hdF := w3DirectRunCap_le_closed' (cfg := cfg) (node0 := ch0Node) hL false
  have hstepF := w3DirectStepCap_le_closed' (cfg := cfg) (nodeUB := nodeFinal) hL
  have hinner : w3FrameInnerStepCap cfg maxDim b1 sMax ch0Node childCap ≤
      w3FrameInnerStepClosed cfg maxDim L0 b1 sMax ch0Node childClosed := by
    unfold w3FrameInnerStepCap w3FrameInnerStepClosed; dsimp only
    have hcB1 : (if b1 ≤ cfg.betaLvl1 then w3DirectRunCap cfg maxDim ch0Node true else childCap) ≤
        (if b1 ≤ cfg.betaLvl1 then w3DirectRunClosed cfg maxDim L0 ch0Node true else childClosed) := by
      by_cases hle : b1 ≤ cfg.betaLvl1
      · simp only [hle, ↓reduceIte]; exact hdT
      · simp only [hle, ↓reduceIte]; exact hchild
    have h1 := Nat.mul_le_mul_left (1 + (b1 - cfg.betaLvl1)) hcB1
    have h2 := Nat.mul_le_mul_left (sMax - b1 + cfg.betaLvl1) hdT
    have h3 : (sMax + 2) * (95 * hlLimbsAt maxDim maxDim + 800) ≤ (sMax + 2) * (95 * L0 + 800) := by gcongr
    omega
  have hpass : w3FramePassCap cfg maxDim b1 sMax ch0Node childCap nodeFinal ≤
      w3FramePassClosed cfg maxDim L0 b1 sMax ch0Node childClosed nodeFinal := by
    unfold w3FramePassCap w3FramePassClosed hlResetFuel3; dsimp only
    have hf3 : 69 * (96 * hlLimbsAt maxDim maxDim) + 1 ≤ 69 * (96 * L0) + 1 := by omega
    have h1 := Nat.mul_le_mul hf3 hinner
    have h2 : sMax * (28 * hlLimbsAt maxDim maxDim * hlLimbsAt maxDim maxDim + 130 * hlLimbsAt maxDim maxDim + 380) ≤
        sMax * (28 * L0 * L0 + 130 * L0 + 380) := by gcongr
    omega
  unfold w3FrameRunCap w3FrameRunClosed hlResetFuel1; dsimp only
  cases rep <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · omega
  · have hf1 : 69 * (32 * hlLimbsAt maxDim maxDim) + 1 ≤ 69 * (32 * L0) + 1 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul hf1 hpass) 120

theorem w3StageBStepCap_le_closed (cfg : BkzConfig) (maxDim L0 ch0Node node1Top node1Inner node2 : Nat)
    (hL : hlLimbsAt maxDim maxDim ≤ L0) :
    w3StageBStepCap cfg maxDim ch0Node node1Top node1Inner node2 ≤
      w3StageBStepClosed cfg maxDim L0 ch0Node node1Top node1Inner node2 := by
  have hdF := w3DirectRunCap_le_closed' (cfg := cfg) (node0 := ch0Node) hL false
  have hdT := w3DirectRunCap_le_closed' (cfg := cfg) (node0 := ch0Node) hL true
  unfold w3StageBStepCap w3StageBStepClosed; dsimp only
  have hL1 : (if cfg.betaLvl1 < cfg.beta then
      w3FrameRunCap cfg maxDim cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) ch0Node
        (w3DirectRunCap cfg maxDim ch0Node true) node1Top false else 0) ≤
      (if cfg.betaLvl1 < cfg.beta then
        w3FrameRunClosed cfg maxDim L0 cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) ch0Node
          (w3DirectRunClosed cfg maxDim L0 ch0Node true) node1Top false else 0) := by
    split_ifs
    · exact w3FrameRunCap_le_closed' hL hdT false
    · exact le_rfl
  have hL2 : (if 2 * cfg.betaLvl1 < cfg.beta then
      w3FrameRunCap cfg maxDim cfg.betaLvl2 cfg.beta ch0Node
        (w3FrameRunCap cfg maxDim cfg.betaLvl1 cfg.betaLvl2 ch0Node
          (w3DirectRunCap cfg maxDim ch0Node true) node1Inner true) node2 false else 0) ≤
      (if 2 * cfg.betaLvl1 < cfg.beta then
        w3FrameRunClosed cfg maxDim L0 cfg.betaLvl2 cfg.beta ch0Node
          (w3FrameRunClosed cfg maxDim L0 cfg.betaLvl1 cfg.betaLvl2 ch0Node
            (w3DirectRunClosed cfg maxDim L0 ch0Node true) node1Inner true) node2 false else 0) := by
    split_ifs
    · exact w3FrameRunCap_le_closed' hL (w3FrameRunCap_le_closed' hL hdT true) false
    · exact le_rfl
  exact Nat.add_le_add_right (max_le_max hdF (max_le_max hL1 hL2)) 60

def w4SlideCallClosed (w4 : W4Config) (maxDim L0 ch0Node node1Top node1In node2 : Nat) : Nat :=
  w3StageBStepClosed w4.bkzCfg maxDim L0 ch0Node node1Top node1In node2 + 120

def w4SlideLoopClosed (w4 : W4Config) (maxDim L0 ch0Node node1Top node1In node2 : Nat) : Nat :=
  (64 + w4.w4SlideFuel) * (w4SlideCallClosed w4 maxDim L0 ch0Node node1Top node1In node2 + w4SlideStepOverhead w4) +
    32 * (120 + 6 * w4.bkzCfg.capC) + 300

def w4EscapeClosed (w4 : W4Config) (esc : W4EscParams) (maxDim L0 ch0Node node1Top node1In node2 : Nat) : Nat :=
  esc.escTours * (maxDim * (w4SlideCallClosed w4 maxDim L0 ch0Node node1Top node1In node2 + 120) + 70) +
    maxDim * 560 + 800

def w4TotalCyclesClosed (w4 : W4Config) (esc : W4EscParams) (maxDim lg ch0Node node1Top node1In node2 : Nat) : Nat :=
  let L0 := hlLimbsPeakWith maxDim lg
  w3CoreHi + 220 +
    w4.bkzCfg.tours1 * w3StageATourClosed w4.bkzCfg maxDim L0 ch0Node +
    (w4.bkzCfg.tours - w4.bkzCfg.tours1) * w3StageBTourClosed w4.bkzCfg maxDim L0 ch0Node node1Top node1In node2 +
    45 + w4SlideLoopClosed w4 maxDim L0 ch0Node node1Top node1In node2 +
    max (w4EscapeClosed w4 esc maxDim L0 ch0Node node1Top node1In node2)
      (w4PrepCapFull w4 maxDim + w4BirthdayCap w4 maxDim) +
    300100

theorem w4TotalCyclesCap_le_closed (w4 : W4Config) (esc : W4EscParams) (maxDim lg ch0Node node1Top node1In node2 : Nat)
    (hlg : maxDim.log2 ≤ lg) :
    w4TotalCyclesCap w4 esc maxDim ch0Node node1Top node1In node2 ≤
      w4TotalCyclesClosed w4 esc maxDim lg ch0Node node1Top node1In node2 := by
  have hcore : CellRiscv64.coreBudget ≤ w3CoreHi :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  have hL : hlLimbsAt maxDim maxDim ≤ hlLimbsPeakWith maxDim lg := hlLimbsAt_self_le_peakWith' hlg
  have hA : w3StageATourCap w4.bkzCfg maxDim ch0Node ≤
      w3StageATourClosed w4.bkzCfg maxDim (hlLimbsPeakWith maxDim lg) ch0Node := by
    unfold w3StageATourCap w3StageATourClosed w3StageAStepCap w3StageAStepClosed
    exact Nat.add_le_add_right (Nat.mul_le_mul_left maxDim (Nat.add_le_add_right (w3DirectRunCap_le_closed' hL false) 60)) 80
  have hBstep := w3StageBStepCap_le_closed w4.bkzCfg maxDim (hlLimbsPeakWith maxDim lg) ch0Node node1Top node1In node2 hL
  have hB : w3StageBTourCap w4.bkzCfg maxDim ch0Node node1Top node1In node2 ≤
      w3StageBTourClosed w4.bkzCfg maxDim (hlLimbsPeakWith maxDim lg) ch0Node node1Top node1In node2 := by
    unfold w3StageBTourCap w3StageBTourClosed
    exact Nat.add_le_add_right (Nat.mul_le_mul_left maxDim hBstep) 80
  have hCall : w4SlideCallCap w4 maxDim ch0Node node1Top node1In node2 ≤
      w4SlideCallClosed w4 maxDim (hlLimbsPeakWith maxDim lg) ch0Node node1Top node1In node2 := by
    unfold w4SlideCallCap w4SlideCallClosed; omega
  have hSl : w4SlideLoopCap w4 maxDim ch0Node node1Top node1In node2 ≤
      w4SlideLoopClosed w4 maxDim (hlLimbsPeakWith maxDim lg) ch0Node node1Top node1In node2 := by
    unfold w4SlideLoopCap w4SlideLoopClosed
    have h1 := Nat.mul_le_mul_left (64 + w4.w4SlideFuel) (Nat.add_le_add_right hCall (w4SlideStepOverhead w4))
    omega
  have hEsc : w4EscapeCap w4 esc maxDim ch0Node node1Top node1In node2 ≤
      w4EscapeClosed w4 esc maxDim (hlLimbsPeakWith maxDim lg) ch0Node node1Top node1In node2 := by
    unfold w4EscapeCap w4EscapeClosed
    have h1 := Nat.mul_le_mul_left esc.escTours (Nat.add_le_add_right (Nat.mul_le_mul_left maxDim (Nat.add_le_add_right hCall 120)) 70)
    omega
  unfold w4TotalCyclesCap w4TotalCyclesClosed; dsimp only
  have hA' := Nat.mul_le_mul_left w4.bkzCfg.tours1 hA
  have hB' := Nat.mul_le_mul_left (w4.bkzCfg.tours - w4.bkzCfg.tours1) hB
  have hM := max_le_max hEsc (le_rfl : w4PrepCapFull w4 maxDim + w4BirthdayCap w4 maxDim ≤ _)
  gcongr

/-! ## Section 2: `mkW4SpaceOk` & Universal Power-of-2 `mkW4BirthdayWitness` -/

theorem mkW4SpaceOk (maxDim : Nat) (w4 : W4Config) (esc : W4EscParams) (S a b : Nat)
    (h1 : maxDim ≤ 1024) (h2 : maxDim ≤ w4.bkzCfg.maxDim) (h3 : w4.bkzCfg.valid)
    (hw3 : w4.bkzCfg.w3Mode = true) (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 0 < w4.w4WorkCap) (h6 : w4.w4WorkCap < 2 ^ 20) (h7 : w4.bkzCfg.capC < 2 ^ 25)
    (h8 : W4Region.w4Table.base w4 < 2 ^ 44)
    (h9 : 33 * WORD_BITS + 8 * (53804 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * w4TotalScratchBytes w4 + 8 ≤ S)
    (h10 : bkzHeap maxDim maxDim a b + S / 8 ≤ 2 ^ 64)
    (h11 : 33 * WORD_BITS + 8 * (34180 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * w3TotalScratchBytes w4.bkzCfg + 8 < 2 ^ 60) :
    W4SpaceOk maxDim w4 esc S a b where
  maxDim_le := h1
  dim_le_cfg := h2
  cfg_valid := h3
  w3_on := hw3
  outLimbs_le := h4
  w4_workCap_pos := h5
  w4_workCap_lt := h6
  capC_lt := h7
  w4_tbl_base_lt := h8
  space_ge := by
    unfold fixedSpaceBits
    rw [w4Image_byteSize w4 esc hw3]
    exact h9
  heap_space_le := h10
  w3_space_lt := by
    unfold w4SpaceBitsW3 fixedSpaceBits
    rw [bkzImage_byteSize_eq w4.bkzCfg, hw3]
    simp only [↓reduceIte]
    exact h11

private theorem ennreal_pow_le_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) {a b : Nat} (hab : a ≤ b) :
    x ^ b ≤ x ^ a := by
  have hsub : b = a + (b - a) := by omega
  rw [hsub, pow_add]
  calc x ^ a * x ^ (b - a) ≤ x ^ a * 1 := by gcongr; exact pow_le_one' hx _
    _ = x ^ a := mul_one _

private theorem ennreal_pow2_div_le {a b d : Nat} (h : a + d ≤ b) :
    ((2 ^ a : Nat) : ℝ≥0∞) / ((2 ^ b : Nat) : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / ((2 ^ d : Nat) : ℝ≥0∞) := by
  have hQ : ((2 ^ a : Nat) : ℝ) / ((2 ^ b : Nat) : ℝ) ≤ (1 : ℝ) / ((2 ^ d : Nat) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hN : 2 ^ a * 2 ^ d ≤ 2 ^ b := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) h
    exact_mod_cast hN
  have hE := ENNReal.ofReal_le_ofReal hQ
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)] at hE
  simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_one] using hE

/-- Universal power-of-2 `W4BirthdayWitness` (`mP = 2^(mLog2-2)`, `kP = 2^(B-mLog2+3)`, `rP = 8`). -/
def mkW4BirthdayWitness (w4 : W4Config)
    (hmLo : 6 ≤ w4.mLog2) (hmHi : w4.mLog2 ≤ 62)
    (hbLo : w4.mLog2 ≤ w4.bBits) (hbHi : w4.bBits ≤ 320) (heHi : w4.eBits ≤ 384)
    (htQ_eq : w4.tQueries = 2 ^ (w4.bBits - w4.mLog2 + 6))
    (htQ_lt : w4.tQueries < 2 ^ 256)
    (he_2m : 2 * w4.mLog2 + 10 ≤ w4.eBits)
    (he_mt : w4.bBits + 14 ≤ w4.eBits) :
    W4BirthdayWitness w4 where
  hmLog2_pos := by omega
  hmLog2_le := hmHi
  hbBits_le := hbHi
  heBits_le := heHi
  htQ_lt := htQ_lt
  mP := 2 ^ (w4.mLog2 - 2)
  kP := 2 ^ (w4.bBits - w4.mLog2 + 3)
  rP := 8
  hmM := by
    have h4 : 4 = 2 ^ 2 := rfl
    rw [h4, ← Nat.pow_add, show 2 + (w4.mLog2 - 2) = w4.mLog2 by omega]
  hkm := by
    rw [← Nat.pow_add, show (w4.bBits - w4.mLog2 + 3) + (w4.mLog2 - 2) = w4.bBits + 1 by omega,
      Nat.pow_succ, Nat.mul_comm]
  hkrT := by
    rw [htQ_eq, show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add,
      show (w4.bBits - w4.mLog2 + 3) + 3 = w4.bBits - w4.mLog2 + 6 by omega]
  hfail := by
    have hmP16 : 16 ≤ 2 ^ (w4.mLog2 - 2) := by
      have : 4 ≤ w4.mLog2 - 2 := by omega
      exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) this)
    have h81_le1 : (81 / 128 : ℝ≥0∞) ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
    have ht1 : (81 / 128 : ℝ≥0∞) ^ (2 ^ (w4.mLog2 - 2)) ≤ (1 / 1000 : ℝ≥0∞) := by
      refine le_trans (ennreal_pow_le_of_le_one h81_le1 hmP16) ?_
      have hR : (81 / 128 : ℝ) ^ 16 ≤ (1 / 1000 : ℝ) := by norm_num
      have hE := ENNReal.ofReal_le_ofReal hR
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num)] at hE
      simpa using hE
    have ht2 : (1 / 2 : ℝ≥0∞) ^ 8 ≤ (1 / 256 : ℝ≥0∞) := by
      have hR : (1 / 2 : ℝ) ^ 8 ≤ (1 / 256 : ℝ) := by norm_num
      have hE := ENNReal.ofReal_le_ofReal hR
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num)] at hE
      simpa using hE
    have ht3 : ((2 ^ w4.mLog2 : Nat) * (2 ^ w4.mLog2 : Nat) : ℝ≥0∞) / (2 ^ w4.eBits : ℝ≥0∞) ≤ (1 / 1024 : ℝ≥0∞) := by
      have hlhs : ((2 ^ w4.mLog2 : Nat) * (2 ^ w4.mLog2 : Nat) : ℝ≥0∞) = ((2 ^ (2 * w4.mLog2) : Nat) : ℝ≥0∞) := by
        norm_cast; rw [← Nat.pow_add, two_mul]
      have hrhs : (2 ^ w4.eBits : ℝ≥0∞) = ((2 ^ w4.eBits : Nat) : ℝ≥0∞) := by norm_cast
      rw [hlhs, hrhs]
      simpa using ennreal_pow2_div_le (a := 2 * w4.mLog2) (b := w4.eBits) (d := 10) he_2m
    have ht4 : ((2 ^ w4.mLog2 : Nat) * (w4.tQueries : Nat) : ℝ≥0∞) / (2 ^ w4.eBits : ℝ≥0∞) ≤ (1 / 256 : ℝ≥0∞) := by
      have hlhs : ((2 ^ w4.mLog2 : Nat) * (w4.tQueries : Nat) : ℝ≥0∞) = ((2 ^ (w4.bBits + 6) : Nat) : ℝ≥0∞) := by
        rw [htQ_eq]; norm_cast; rw [← Nat.pow_add, show w4.mLog2 + (w4.bBits - w4.mLog2 + 6) = w4.bBits + 6 by omega]
      have hrhs : (2 ^ w4.eBits : ℝ≥0∞) = ((2 ^ w4.eBits : Nat) : ℝ≥0∞) := by norm_cast
      rw [hlhs, hrhs]
      simpa using ennreal_pow2_div_le (a := w4.bBits + 6) (b := w4.eBits) (d := 8) (by omega)
    have hsum : (1 / 1000 : ℝ≥0∞) + (1 / 256 : ℝ≥0∞) + (1 / 1024 : ℝ≥0∞) + (1 / 256 : ℝ≥0∞) ≤ (1 / 100 : ℝ≥0∞) := by
      have hR : (1 / 1000 : ℝ) + (1 / 256 : ℝ) + (1 / 1024 : ℝ) + (1 / 256 : ℝ) ≤ (1 / 100 : ℝ) := by norm_num
      have hE := ENNReal.ofReal_le_ofReal hR
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num)] at hE
      simpa using hE
    exact le_trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) hsum

/-! ## Section 3: Tight `ChernoffSpec` for `b1 ∈ {27, 29, 31}` -/

private def chernoffHNatW4 (r : Nat → Nat) : Nat → Nat
  | 0 => 1024
  | 1 => 1024
  | u + 2 => 1024 + (r (u + 1) * chernoffHNatW4 r (u + 1) + 1023) / 1024

private def chernoffSNatW4 (r : Nat → Nat) : Nat → Nat
  | 0 => 2048
  | u + 1 => 2048 + chernoffSNatW4 r u + ((r (u + 1) - 1024) * chernoffHNatW4 r (u + 1) + 1023) / 1024

private theorem chernoffH_le_natW4 (r : Nat → Nat) :
    ∀ u, chernoffH (fun k => (r k : Rat) / 1024) u ≤ (chernoffHNatW4 r u : Rat) / 1024
  | 0 => by simp [chernoffH, chernoffHNatW4]
  | 1 => by simp [chernoffH, chernoffHNatW4]
  | u + 2 => by
      unfold chernoffH chernoffHNatW4
      have ih := chernoffH_le_natW4 r (u + 1)
      have hmul : ((r (u + 1) : Rat) / 1024) * chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
          ((r (u + 1) : Rat) / 1024) * ((chernoffHNatW4 r (u + 1) : Rat) / 1024) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have hdiv : r (u + 1) * chernoffHNatW4 r (u + 1) ≤
          1024 * ((r (u + 1) * chernoffHNatW4 r (u + 1) + 1023) / 1024) := by omega
      have hdivQ : ((r (u + 1) * chernoffHNatW4 r (u + 1) : Nat) : Rat) ≤
          ((1024 * ((r (u + 1) * chernoffHNatW4 r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢; linarith

private theorem chernoffS_le_natW4 (r : Nat → Nat) :
    ∀ u, chernoffS (fun k => (r k : Rat) / 1024) (fun k => ((r k - 1024 : Nat) : Rat) / 2048) u ≤
      (chernoffSNatW4 r u : Rat) / 2048
  | 0 => by simp [chernoffS, chernoffSNatW4]
  | u + 1 => by
      unfold chernoffS chernoffSNatW4
      have ihS := chernoffS_le_natW4 r u
      have ihH := chernoffH_le_natW4 r (u + 1)
      have hmul : (((r (u + 1) - 1024 : Nat) : Rat) / 2048) * chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
          (((r (u + 1) - 1024 : Nat) : Rat) / 2048) * ((chernoffHNatW4 r (u + 1) : Rat) / 1024) :=
        mul_le_mul_of_nonneg_left ihH (by positivity)
      have hdiv : (r (u + 1) - 1024) * chernoffHNatW4 r (u + 1) ≤
          1024 * (((r (u + 1) - 1024) * chernoffHNatW4 r (u + 1) + 1023) / 1024) := by omega
      have hdivQ : (((r (u + 1) - 1024) * chernoffHNatW4 r (u + 1) : Nat) : Rat) ≤
          ((1024 * (((r (u + 1) - 1024) * chernoffHNatW4 r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢; linarith

private theorem chernoffH_congr' (fZ1 fZ2 : Nat → Rat) :
    ∀ u, (∀ k < u, fZ1 k = fZ2 k) → chernoffH fZ1 u = chernoffH fZ2 u
  | 0, _ => rfl
  | 1, _ => rfl
  | u + 2, h => by
      unfold chernoffH
      rw [h (u + 1) (by omega), chernoffH_congr' fZ1 fZ2 (u + 1) (fun k hk => h k (by omega))]

private theorem chernoffS_congr' (fZ1 fP1 fZ2 fP2 : Nat → Rat) :
    ∀ u, (∀ k ≤ u, fZ1 k = fZ2 k ∧ fP1 k = fP2 k) → chernoffS fZ1 fP1 u = chernoffS fZ2 fP2 u
  | 0, _ => rfl
  | u + 1, h => by
      unfold chernoffS
      rw [chernoffS_congr' fZ1 fP1 fZ2 fP2 u (fun k hk => h k (by omega)),
          (h (u + 1) le_rfl).2,
          chernoffH_congr' fZ1 fZ2 (u + 1) (fun k hk => (h k (by omega)).1)]

private def r11NumW4 : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1030 | 3 => 1049 | 4 => 1103 | 5 => 1206 | 6 => 1363
  | 7 => 1573 | 8 => 1826 | 9 => 2123 | 10 => 2468 | 11 => 2868 | 12 => 3334 | 13 => 3876
  | 14 => 4505 | 15 => 5237 | 16 => 6087 | 17 => 7076 | 18 => 8226 | 19 => 9562 | 20 => 11115
  | 21 => 12921 | 22 => 15020 | 23 => 17460 | 24 => 20297 | 25 => 23594 | 26 => 27428 | 27 => 31884
  | _ => 1024

private def r13NumW4 : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1026 | 3 => 1035 | 4 => 1067 | 5 => 1146 | 6 => 1270
  | 7 => 1452 | 8 => 1680 | 9 => 1953 | 10 => 2270 | 11 => 2639 | 12 => 3067 | 13 => 3565
  | 14 => 4144 | 15 => 4817 | 16 => 5600 | 17 => 6509 | 18 => 7567 | 19 => 8796 | 20 => 10225
  | 21 => 11886 | 22 => 13817 | 23 => 16061 | 24 => 18671 | 25 => 21704 | 26 => 25230 | 27 => 29329
  | 28 => 34094 | 29 => 39633 | 30 => 46072 | 31 => 53558 | _ => 1024

private theorem expNat_le_of_fp {c expHi ep : Nat}
    (hexp : expIntUpperFpFast ((c * S_NAT : Nat) : Int) = some ep)
    (hle : ep ≤ expHi * S_NAT) :
    Real.exp ((c : Rat) : ℝ) ≤ ((expHi : Rat) : ℝ) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  have h1 := expIntUpperFpFast_sound hexp
  have harg : ((((c * S_NAT : Nat) : Int) : ℝ) / (S_NAT : ℝ)) = ((c : Rat) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_mul, Rat.cast_natCast, mul_div_cancel_right₀ (c : ℝ) hS.ne']
  rw [harg] at h1
  have h2 : (ep : ℝ) / (S_NAT : ℝ) ≤ ((expHi : Rat) : ℝ) := by
    rw [div_le_iff₀ hS, Rat.cast_natCast]; exact_mod_cast hle
  exact h1.trans h2

def ChernoffSpec.shrinkTight {b1 b2 expHi : Nat} (hb1 : 1 ≤ b1) (hle : b1 ≤ b2) (sp : ChernoffSpec b2)
    (r : Nat → Nat) (hexp : Real.exp (sp.c : ℝ) ≤ ((expHi : Rat) : ℝ))
    (heq : ∀ k < b1, sp.fZ k = (r k : Rat) / 1024 ∧ sp.fP k = ((r k - 1024 : Nat) : Rat) / 2048) :
    ChernoffSpec b1 where
  c := sp.c
  hc_pos := sp.hc_pos
  fZ := sp.fZ
  fP := sp.fP
  hfZ_nn := sp.hfZ_nn
  hfP_nn := sp.hfP_nn
  hfZ := fun u hu => sp.hfZ u (lt_of_lt_of_le hu hle)
  hfP := fun u hu => sp.hfP u (lt_of_lt_of_le hu hle)
  nodeUB := (expHi * chernoffSNatW4 r (b1 - 1) + 2047) / 2048
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS sp.fZ sp.fP (b1 - 1) : ℝ) := by
      have h1 := chernoffS_ge_one sp.fZ sp.fP sp.hfZ_nn sp.hfP_nn (b1 - 1)
      have h1R : (1 : ℝ) ≤ (chernoffS sp.fZ sp.fP (b1 - 1) : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp (sp.c : ℝ) * (chernoffS sp.fZ sp.fP (b1 - 1) : ℝ) ≤
        ((expHi : Rat) : ℝ) * (chernoffS sp.fZ sp.fP (b1 - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hexp hSnn
    have hS_eq : chernoffS sp.fZ sp.fP (b1 - 1) =
        chernoffS (fun k => (r k : Rat) / 1024) (fun k => ((r k - 1024 : Nat) : Rat) / 2048) (b1 - 1) := by
      apply chernoffS_congr'; intro k hk
      exact heq k (by omega)
    have hS : chernoffS sp.fZ sp.fP (b1 - 1) ≤ (chernoffSNatW4 r (b1 - 1) : Rat) / 2048 := by
      rw [hS_eq]; exact chernoffS_le_natW4 r (b1 - 1)
    have hdiv : expHi * chernoffSNatW4 r (b1 - 1) ≤
        2048 * ((expHi * chernoffSNatW4 r (b1 - 1) + 2047) / 2048) := by omega
    have hdivQ : ((expHi * chernoffSNatW4 r (b1 - 1) : Nat) : Rat) ≤
        ((2048 * ((expHi * chernoffSNatW4 r (b1 - 1) + 2047) / 2048) : Nat) : Rat) := by
      exact_mod_cast hdiv
    have hQ : (expHi : Rat) * chernoffS sp.fZ sp.fP (b1 - 1) ≤
        (((expHi * chernoffSNatW4 r (b1 - 1) + 2047) / 2048 : Nat) : Rat) := by
      have h1 : (expHi : Rat) * chernoffS sp.fZ sp.fP (b1 - 1) ≤
          (expHi : Rat) * ((chernoffSNatW4 r (b1 - 1) : Rat) / 2048) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      push_cast at hdivQ; linarith
    have hR : ((expHi : Rat) : ℝ) * (chernoffS sp.fZ sp.fP (b1 - 1) : ℝ) ≤
        (((expHi * chernoffSNatW4 r (b1 - 1) + 2047) / 2048 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

private theorem exp11_le_w4 : Real.exp (chernoffSpec28Tight.c : ℝ) ≤ ((59877 : Rat) : ℝ) :=
  expNat_le_of_fp (c := 11) (expHi := 59877) (ep := 1004563247458) (Eq.refl _) (by decide)

private theorem exp13_le_w4 : Real.exp (chernoffSpec32Tight.c : ℝ) ≤ ((442436 : Rat) : ℝ) :=
  expNat_le_of_fp (c := 13) (expHi := 442436) (ep := 7422830399281) (Eq.refl _) (by decide)

def chernoffSpec27Tight : ChernoffSpec 27 :=
  ChernoffSpec.shrinkTight (by decide) (by decide) chernoffSpec28Tight r11NumW4 exp11_le_w4
    (fun k hk => by interval_cases k <;> exact ⟨rfl, rfl⟩)
def chernoffSpec29Tight : ChernoffSpec 29 :=
  ChernoffSpec.shrinkTight (by decide) (by decide) chernoffSpec32Tight r13NumW4 exp13_le_w4
    (fun k hk => by interval_cases k <;> exact ⟨rfl, rfl⟩)
def chernoffSpec31Tight : ChernoffSpec 31 :=
  ChernoffSpec.shrinkTight (by decide) (by decide) chernoffSpec32Tight r13NumW4 exp13_le_w4
    (fun k hk => by interval_cases k <;> exact ⟨rfl, rfl⟩)

def node0_27 : Nat := chernoffSpec27Tight.nodeUB
def node0_29 : Nat := chernoffSpec29Tight.nodeUB
def node0_31 : Nat := chernoffSpec31Tight.nodeUB

/-! ## Section 4: `BetaCertCE96_99` for Wave-4 Block Sizes & `mkW4QualLow` -/

private def expLower8NatNum' (num den : Nat) : Nat :=
  5040 * den ^ 7 + 5040 * num * den ^ 6 + 2520 * num ^ 2 * den ^ 5 + 840 * num ^ 3 * den ^ 4 +
    210 * num ^ 4 * den ^ 3 + 42 * num ^ 5 * den ^ 2 + 7 * num ^ 6 * den + num ^ 7

private def expLower8NatDen' (den : Nat) : Nat := 5040 * den ^ 7

private theorem expLower8Nat'_eq (num den : Nat) (hd : 0 < den) :
    ((expLower8NatNum' num den : Rat) / (expLower8NatDen' den : Rat)) =
      expLowerRat 8 ((num : Rat) / (den : Rat)) := by
  have hdQ : (den : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  unfold expLower8NatNum' expLower8NatDen' expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast; field_simp [hdQ]; ring

private def dBeta96NatCheck' (muLoNum dHiNum s : Nat) : Bool :=
  if 2 ≤ s then
    let num := (s - 1) * s * muLoNum + 512 * dHiNum
    let den := 4 * s * 16777216
    decide (gammaBarCENum96 s * (expLower8NatDen' den) ^ 4 ≤ 99000 * (expLower8NatNum' num den) ^ 4)
  else true

private theorem dBeta_ce96_99_of_nat_check' {β muLoNum dHiNum : Nat} (hβ : 2 ≤ β) (h96 : β ≤ 96)
    (hmuLo : (((muLoNum : Rat) / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 β)
    (hall : (List.range (β + 1)).all (dBeta96NatCheck' muLoNum dHiNum) = true) :
    dBeta gammaBarRatCE96_99 β ≤ (((dHiNum : Rat) / 32768 : Rat) : ℝ) := by
  refine dBeta_le_of_cert_scaled gammaBarRatCE96_99 hβ (by positivity) (by positivity) hmuLo 8 2
    (fun s hs1 hs2 => gammaBarRatCE96_99_pos_rat s (by omega) (by omega)) (fun s hs1 hs2 => ?_)
  have hchk := List.all_eq_true.mp hall s (List.mem_range.mpr (by omega))
  unfold dBeta96NatCheck' at hchk; simp only [hs1, ↓reduceIte] at hchk
  have hnat := of_decide_eq_true hchk
  let num := (s - 1) * s * muLoNum + 512 * dHiNum
  let den := 4 * s * 16777216
  have hden_pos : 0 < den := by dsimp only [den]; omega
  have hsQ : (s : Rat) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have harg : (((s - 1 : Nat) : Rat) * ((muLoNum : Rat) / 16777216) + ((dHiNum : Rat) / 32768) / (s : Rat)) / ((2 ^ 2 : Nat) : Rat) =
      ((num : Rat) / (den : Rat)) := by
    dsimp only [num, den]; push_cast; field_simp [hsQ]; ring
  unfold expLowerScaled
  rw [harg, ← expLower8Nat'_eq num den hden_pos, div_pow]
  have hgb_eq : gammaBarRatCE96_99 s = (gammaBarCENum96 s : Rat) / 99000 := by
    unfold gammaBarRatCE96_99 gammaBarRatCE96; ring
  rw [hgb_eq, show (2 ^ 2 : Nat) = 4 by decide]
  have hden4 : (0 : Rat) < (expLower8NatDen' den : Rat) ^ 4 := by unfold expLower8NatDen'; positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 99000) hden4, mul_comm _ (99000 : Rat)]
  exact_mod_cast hnat

-- Wave-4 block sizes `β ∈ {27, 29, 31, 81, 82, 84, 86, 87}` (`28, 32, 83` already in `BkzW3MathTargets`!)
theorem muLo_ce96_99_27 : ((957974 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 27 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 27 (by omega) (by omega))
    (by norm_num) 8 2 (by omega) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem muHi_ce96_99_27 : muBeta gammaBarRatCE96_99 27 ≤ ((957979 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 27 (by omega) (by omega))
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem betaCertCE96_99_27 : BetaCertCE96_99 27 (957979 / 16777216 : Rat) (137203 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_27, dBeta_ce96_99_of_nat_check' (by omega) (by omega) muLo_ce96_99_27 (by decide)⟩

theorem muLo_ce96_99_29 : ((920749 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 29 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 29 (by omega) (by omega))
    (by norm_num) 8 2 (by omega) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem muHi_ce96_99_29 : muBeta gammaBarRatCE96_99 29 ≤ ((920754 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 29 (by omega) (by omega))
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem betaCertCE96_99_29 : BetaCertCE96_99 29 (920754 / 16777216 : Rat) (156213 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_29, dBeta_ce96_99_of_nat_check' (by omega) (by omega) muLo_ce96_99_29 (by decide)⟩

theorem muLo_ce96_99_31 : ((887559 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 31 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 31 (by omega) (by omega))
    (by norm_num) 8 2 (by omega) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem muHi_ce96_99_31 : muBeta gammaBarRatCE96_99 31 ≤ ((887564 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 31 (by omega) (by omega))
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem betaCertCE96_99_31 : BetaCertCE96_99 31 (887564 / 16777216 : Rat) (175636 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_31, dBeta_ce96_99_of_nat_check' (by omega) (by omega) muLo_ce96_99_31 (by decide)⟩

theorem muLo_ce96_99_81 : ((497679 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 81 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 81 (by omega) (by omega))
    (by norm_num) 8 2 (by omega) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem muHi_ce96_99_81 : muBeta gammaBarRatCE96_99 81 ≤ ((497684 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 81 (by omega) (by omega))
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem betaCertCE96_99_81 : BetaCertCE96_99 81 (497684 / 16777216 : Rat) (850727 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_81, dBeta_ce96_99_of_nat_check' (by omega) (by omega) muLo_ce96_99_81 (by decide)⟩

theorem muLo_ce96_99_82 : ((493849 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 82 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 82 (by omega) (by omega))
    (by norm_num) 8 2 (by omega) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem muHi_ce96_99_82 : muBeta gammaBarRatCE96_99 82 ≤ ((493854 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 82 (by omega) (by omega))
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem betaCertCE96_99_82 : BetaCertCE96_99 82 (493854 / 16777216 : Rat) (867604 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_82, dBeta_ce96_99_of_nat_check' (by omega) (by omega) muLo_ce96_99_82 (by decide)⟩

theorem muLo_ce96_99_84 : ((486208 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 84 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 84 (by omega) (by omega))
    (by norm_num) 8 2 (by omega) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem muHi_ce96_99_84 : muBeta gammaBarRatCE96_99 84 ≤ ((486213 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 84 (by omega) (by omega))
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem betaCertCE96_99_84 : BetaCertCE96_99 84 (486213 / 16777216 : Rat) (901271 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_84, dBeta_ce96_99_of_nat_check' (by omega) (by omega) muLo_ce96_99_84 (by decide)⟩

theorem muLo_ce96_99_86 : ((479017 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 86 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 86 (by omega) (by omega))
    (by norm_num) 8 2 (by omega) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem muHi_ce96_99_86 : muBeta gammaBarRatCE96_99 86 ≤ ((479022 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 86 (by omega) (by omega))
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem betaCertCE96_99_86 : BetaCertCE96_99 86 (479022 / 16777216 : Rat) (932957 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_86, dBeta_ce96_99_of_nat_check' (by omega) (by omega) muLo_ce96_99_86 (by decide)⟩

theorem muLo_ce96_99_87 : ((475341 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE96_99 87 :=
  le_muBeta_of_cert gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 87 (by omega) (by omega))
    (by norm_num) 8 2 (by omega) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem muHi_ce96_99_87 : muBeta gammaBarRatCE96_99 87 ≤ ((475346 / 16777216 : Rat) : ℝ) :=
  muBeta_le_of_cert_scaled gammaBarRatCE96_99 (by omega) (gammaBarRatCE96_99_pos_rat 87 (by omega) (by omega))
    (by norm_num) 8 2
    (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE96_99, gammaBarRatCE96, gammaBarCENum96, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
theorem betaCertCE96_99_87 : BetaCertCE96_99 87 (475346 / 16777216 : Rat) (949440 / 32768 : Rat) :=
  ⟨by omega, by norm_num, by norm_num, muHi_ce96_99_87, dBeta_ce96_99_of_nat_check' (by omega) (by omega) muLo_ce96_99_87 (by decide)⟩

/-- Low-dimension quality (`1 ≤ k < w4MinDim` where `w4MinDim ≤ β`): immediate from Wave-3 preconditioner! -/
theorem mkW4QualLow {maxDim β₁ β₂ T₁ T₂ gammaNum gammaDen : Nat}
    (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂) (hβ12 : β₁ ≤ β₂) (hβ96 : β₂ ≤ 96)
    (hmu_anti : muBeta gammaBarRatCE96_99 β₂ ≤ muBeta gammaBarRatCE96_99 β₁)
    (hT₂ : 1 ≤ T₂) (hden : 0 < gammaDen)
    (hsmall : gammaBarRatCE96_99 β₂ ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2) :
    ∀ {k : Nat} (hk0 : 1 ≤ k) (hkl : k < β₂) (_hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgGenBkzRunRelW3 hk0 hβ₁ hβ₂ (bkzFromBasis basis) bOut T₁ T₂ →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]) := by
  intro k hk0 hkl _ basis hdet bOut hprog
  refine progGenBkzRunRelW3_hermiteShortVector_gs (n := β₂) (by omega) hβ12 hβ96 hmu_anti hT₂
    gammaNum gammaDen (fun j hj1 hjβ => ?_) basis hdet bOut hprog
  have hsvp := progBkzHermiteBound_ce96_99_svp_le_rat (n := β₂) (β₁ := β₁) hβ₂ hβ96 hden hsmall j hj1 hjβ
  by_cases hj1_eq : j = 1
  · simpa [progBkzHermiteBound, hj1_eq] using hsvp
  · simpa [progBkzHermiteBound, hj1_eq, hjβ] using hsvp

/-! ## Section 5: Pure-`Nat` Verifiers for `hEscT`, `hEscLin`, `hEscFuel`, & Target `exp` Bounds -/

private theorem sNat_cast_eq' : (S_NAT : ℝ) = (16777216 : ℝ) := by unfold S_NAT; norm_num

def expFpMulPow2Aux (gammaNum gammaDen : Nat) : Option Nat → Bool
  | none => false
  | some ep => Nat.ble (ep * gammaDen * gammaDen) (gammaNum * gammaNum * S_NAT)

/-- Prove `Real.exp (u / S_NAT) * 2 ^ (2 / (65536 * m)) ≤ (gammaNum / gammaDen)^2` via ONE structural `Nat` check! -/
def expFpMulPow2Ok (u : Int) (m gammaNum gammaDen : Nat) : Bool :=
  let q : Nat := (23258300 + 65536 * m - 1) / (65536 * m)
  expFpMulPow2Aux gammaNum gammaDen (expIntUpperFpFast (u + (q : Int)))

theorem exp_fp_mul_pow2_le_sq {u : Int} {m gammaNum gammaDen : Nat}
    (hm : 1 ≤ m) (hden : 0 < gammaDen)
    (hchk : expFpMulPow2Ok u m gammaNum gammaDen = true) :
    Real.exp ((u : ℝ) / (S_NAT : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) ≤
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  unfold expFpMulPow2Ok at hchk; dsimp only at hchk
  set q : Nat := (23258300 + 65536 * m - 1) / (65536 * m)
  generalize hexp : expIntUpperFpFast (u + (q : Int)) = o at hchk
  cases o with
  | none => simp [expFpMulPow2Aux] at hchk
  | some ep =>
    simp only [expFpMulPow2Aux] at hchk
    have hnat : ep * gammaDen * gammaDen ≤ gammaNum * gammaNum * S_NAT := Nat.le_of_ble_eq_true hchk
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hq_ge : 23258300 ≤ q * (65536 * m) := by
      have hpos : 0 < 65536 * m := by omega
      have hdm := Nat.div_add_mod (23258300 + 65536 * m - 1) (65536 * m)
      have hmod := Nat.mod_lt (23258300 + 65536 * m - 1) hpos
      dsimp only [q]; rw [Nat.mul_comm]; omega
    have h2pow : (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) ≤ Real.exp ((q : ℝ) / (S_NAT : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have h2ln : 2 * Real.log 2 ≤ ((23258300 : Nat) : ℝ) / (S_NAT : ℝ) := by
        simpa only [show (TWO_LN2_HI : ℝ) = ((23258300 : Nat) : ℝ) by rfl] using two_log_two_bounds.2
      have hqR : ((23258300 : Nat) : ℝ) ≤ (q : ℝ) * (65536 * (m : ℝ)) := by exact_mod_cast hq_ge
      have h1 : Real.log 2 * ((2 : ℝ) / (65536 * (m : ℝ))) = (2 * Real.log 2) / (65536 * (m : ℝ)) := by ring
      rw [h1]
      have h2 : (2 * Real.log 2) / (65536 * (m : ℝ)) ≤ (((23258300 : Nat) : ℝ) / (S_NAT : ℝ)) / (65536 * (m : ℝ)) :=
        div_le_div_of_nonneg_right h2ln (by positivity)
      have h3 : (((23258300 : Nat) : ℝ) / (S_NAT : ℝ)) / (65536 * (m : ℝ)) ≤ (q : ℝ) / (S_NAT : ℝ) := by
        rw [div_div, div_le_div_iff₀ (by positivity) hS]; nlinarith
      exact h2.trans h3
    have hprod : Real.exp ((u : ℝ) / (S_NAT : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) ≤
        (ep : ℝ) / (S_NAT : ℝ) := by
      calc Real.exp ((u : ℝ) / (S_NAT : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ)))
          ≤ Real.exp ((u : ℝ) / (S_NAT : ℝ)) * Real.exp ((q : ℝ) / (S_NAT : ℝ)) :=
            mul_le_mul_of_nonneg_left h2pow (Real.exp_pos _).le
        _ = Real.exp (((u + (q : Nat) : Int) : ℝ) / (S_NAT : ℝ)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ (ep : ℝ) / (S_NAT : ℝ) := expIntUpperFpFast_sound hexp
    have hchkR : (ep : ℝ) * (gammaDen : ℝ) * (gammaDen : ℝ) ≤
        (gammaNum : ℝ) * (gammaNum : ℝ) * (S_NAT : ℝ) := by
      have h1 : ((ep * gammaDen * gammaDen : Nat) : ℝ) ≤ ((gammaNum * gammaNum * S_NAT : Nat) : ℝ) :=
        Nat.cast_le.mpr hnat
      simp only [Nat.cast_mul] at h1
      exact h1
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    have hfin : (ep : ℝ) / (S_NAT : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hS (by positivity)]; nlinarith
    exact hprod.trans hfin

/-- Prove `hEscT`: `((escT2Log2 : ℝ) / 65536) * Real.log 2 ≤ 2 * Real.log (gammaNum / gammaDen)` via ONE structural check! -/
def escTOk (escT2Log2 gammaNum gammaDen : Nat) : Bool :=
  let u : Nat := (escT2Log2 * 23258300 + 131071) / 131072
  expFpMulPow2Aux gammaNum gammaDen (expIntUpperFpFast (u : Int))

theorem mkEscT {escT2Log2 gammaNum gammaDen : Nat} (hnum : 0 < gammaNum) (hden : 0 < gammaDen)
    (hchk : escTOk escT2Log2 gammaNum gammaDen = true) :
    ((escT2Log2 : ℝ) / (65536 : ℝ)) * Real.log 2 ≤ 2 * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ)) := by
  unfold escTOk at hchk; dsimp only at hchk
  set u : Nat := (escT2Log2 * 23258300 + 131071) / 131072
  generalize hexp : expIntUpperFpFast (u : Int) = o at hchk
  cases o with
  | none => simp [expFpMulPow2Aux] at hchk
  | some ep =>
    simp only [expFpMulPow2Aux] at hchk
    have hnat : ep * gammaDen * gammaDen ≤ gammaNum * gammaNum * S_NAT := Nat.le_of_ble_eq_true hchk
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hnumR : (0 : ℝ) < (gammaNum : ℝ) := by exact_mod_cast hnum
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    have hu_ge : escT2Log2 * 23258300 ≤ u * 131072 := by
      have hdm := Nat.div_add_mod (escT2Log2 * 23258300 + 131071) 131072
      have hmod := Nat.mod_lt (escT2Log2 * 23258300 + 131071) (by decide : 0 < 131072)
      dsimp only [u]; rw [Nat.mul_comm]; omega
    have harg_le : ((escT2Log2 : ℝ) / (65536 : ℝ)) * Real.log 2 ≤ (u : ℝ) / (S_NAT : ℝ) := by
      have h2ln : 2 * Real.log 2 ≤ ((23258300 : Nat) : ℝ) / (S_NAT : ℝ) := by
        simpa only [show (TWO_LN2_HI : ℝ) = ((23258300 : Nat) : ℝ) by rfl] using two_log_two_bounds.2
      have huR : (escT2Log2 : ℝ) * ((23258300 : Nat) : ℝ) ≤ (u : ℝ) * 131072 := by exact_mod_cast hu_ge
      have h1 : ((escT2Log2 : ℝ) / 65536) * Real.log 2 = (escT2Log2 : ℝ) * (2 * Real.log 2) / 131072 := by ring
      rw [h1]
      have h2 : (escT2Log2 : ℝ) * (2 * Real.log 2) / 131072 ≤ (escT2Log2 : ℝ) * (((23258300 : Nat) : ℝ) / (S_NAT : ℝ)) / 131072 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2ln (Nat.cast_nonneg _)) (by norm_num)
      have h3 : (escT2Log2 : ℝ) * (((23258300 : Nat) : ℝ) / (S_NAT : ℝ)) / 131072 ≤ (u : ℝ) / (S_NAT : ℝ) := by
        rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) hS]; nlinarith
      exact h2.trans h3
    have hexp_le : Real.exp (((escT2Log2 : ℝ) / 65536) * Real.log 2) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
      have h1 : Real.exp (((escT2Log2 : ℝ) / 65536) * Real.log 2) ≤ (ep : ℝ) / (S_NAT : ℝ) :=
        (Real.exp_le_exp.mpr harg_le).trans (expIntUpperFpFast_sound hexp)
      have hchkR : (ep : ℝ) * (gammaDen : ℝ) * (gammaDen : ℝ) ≤
          (gammaNum : ℝ) * (gammaNum : ℝ) * (S_NAT : ℝ) := by
        have h1 : ((ep * gammaDen * gammaDen : Nat) : ℝ) ≤ ((gammaNum * gammaNum * S_NAT : Nat) : ℝ) :=
          Nat.cast_le.mpr hnat
        simp only [Nat.cast_mul] at h1
        exact h1
      have h2 : (ep : ℝ) / (S_NAT : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hS (by positivity)]; nlinarith
      exact h1.trans h2
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog; exact hlog

/-- Pure-`Nat` contraction upper bound `(1 - 1 / bkzNGS n β)^T ≤ cNum / cDen` via ONE GMP `Nat.ble` (`< 1 ms`!). -/
def contractionNatOk (n β T cNum cDen : Nat) : Bool :=
  let g := bkzNGS n β
  Nat.ble ((g - 1) ^ T * cDen) (g ^ T * cNum)

theorem contraction_le_of_nat {n β T cNum cDen : Nat} (hcDen : 0 < cDen)
    (hchk : contractionNatOk n β T cNum cDen = true) :
    (1 - 1 / (bkzNGS n β : ℝ)) ^ T ≤ (cNum : ℝ) / (cDen : ℝ) := by
  unfold contractionNatOk at hchk
  have hnat := Nat.le_of_ble_eq_true hchk
  have hg_pos : 0 < bkzNGS n β := bkzNGS_pos n β
  have hgR : (0 : ℝ) < (bkzNGS n β : ℝ) := by exact_mod_cast hg_pos
  have hcR : (0 : ℝ) < (cDen : ℝ) := by exact_mod_cast hcDen
  have hsub : 1 - 1 / (bkzNGS n β : ℝ) = ((bkzNGS n β - 1 : Nat) : ℝ) / (bkzNGS n β : ℝ) := by
    rw [Nat.cast_sub hg_pos, Nat.cast_one, sub_div, div_self hgR.ne']
  rw [hsub, div_pow, div_le_div_iff₀ (pow_pos hgR T) hcR]
  have hR : (((bkzNGS n β - 1) ^ T * cDen : Nat) : ℝ) ≤ (((bkzNGS n β) ^ T * cNum : Nat) : ℝ) :=
    Nat.cast_le.mpr hnat
  simp only [Nat.cast_mul, Nat.cast_pow] at hR
  linarith

/-- `hEscLin` pure-`Nat`/`Int` checker over `r ∈ [1, maxDim - 1]` (ZERO `Rat`, `< 5 ms` by `Eq.refl true`!).
`slopeHiNum / 2^24` upper-bounds `muHi2 + ceff`, and `dHiNum / 32768 = dHi2`. -/
def escLinNatCheckAt (β₂ escA escB slopeHiNum dHiNum r : Nat) : Bool :=
  if Nat.ble r 0 then true
  else if Nat.beq r 1 then Nat.ble 2 (escA + escB)
  else if Nat.ble r β₂ then
    Nat.ble 2 (escA + escB * r) &&
      Nat.ble ((w4BlockRhsFast r).toNat * 131072) (r * (escA + escB * r - 2) * 23258000)
  else
    Nat.ble 2 (escA + escB * r) &&
      Nat.ble (((r - 1) * r * slopeHiNum + 512 * dHiNum) * 131072)
        (r * (escA + escB * r - 2) * 23258000)

private theorem lllLogSlope_le_rat' : lllLogSlope (99 / 100) ≤ (39467 / 262144 : ℝ) := by
  unfold lllLogSlope
  have h50 : (1 : ℝ) / (((99 / 100 : Rat) : ℝ) - 1 / 4) = (50 / 37 : ℝ) := by norm_num
  rw [h50]
  have hexp_ge : (50 / 37 : ℝ) ≤ Real.exp (39467 / 131072 : ℝ) := by
    have h1 : (50 / 37 : Rat) ≤ expLowerRat 8 (39467 / 131072) := by
      norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
    have h1R : ((50 / 37 : Rat) : ℝ) ≤ (expLowerRat 8 (39467 / 131072) : ℝ) := (Rat.cast_le (K := ℝ)).mpr h1
    have h2 : ((50 / 37 : Rat) : ℝ) ≤ Real.exp (((39467 / 131072 : Rat) : ℝ)) :=
      h1R.trans (expLowerRat_le_exp (x := (39467 / 131072 : Rat)) (by norm_num) 8)
    push_cast at h2; exact h2
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 50 / 37) hexp_ge
  rw [Real.log_exp] at hlog
  linarith

private theorem log_gammaBarCE96_99_le_w4BlockRhs {s : Nat} (hs2 : 2 ≤ s) (hs96 : s ≤ 96) :
    Real.log (gammaBarRatCE96_99 s : ℝ) ≤ (w4BlockRhs s : ℝ) / ((s : ℝ) * (W4_SCALE : ℝ)) := by
  have hgb := lnGbCENat96_spec hs2 hs96
  have hpos : (0 : ℝ) < (gammaBarRatCE96 s : ℝ) := by
    have h99 : (0 : ℝ) < (gammaBarRatCE96_99 s : ℝ) := by exact_mod_cast gammaBarRatCE96_99_pos_rat s (by omega) hs96
    unfold gammaBarRatCE96_99 at h99; push_cast at h99; linarith
  have h100 : Real.log ((100 : ℝ) / 99) ≤ (168621 : ℝ) / 16777216 := by
    have hexp : (100 / 99 : ℝ) ≤ Real.exp (168621 / 16777216 : ℝ) := by
      have h1 : (100 / 99 : Rat) ≤ expLowerRat 4 (168621 / 16777216) := by
        norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
      have h1R : ((100 / 99 : Rat) : ℝ) ≤ (expLowerRat 4 (168621 / 16777216) : ℝ) := (Rat.cast_le (K := ℝ)).mpr h1
      have h2 := h1R.trans (expLowerRat_le_exp (x := (168621 / 16777216 : Rat)) (by norm_num) 4)
      push_cast at h2; exact h2
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 100 / 99) hexp
    rwa [Real.log_exp] at hlog
  have hlog99 : Real.log (gammaBarRatCE96_99 s : ℝ) = Real.log (gammaBarRatCE96 s : ℝ) + Real.log ((100 : ℝ) / 99) := by
    unfold gammaBarRatCE96_99; push_cast; rw [Real.log_mul (by norm_num) hpos.ne', add_comm]
  rw [hlog99]
  unfold w4BlockRhs W4_SCALE
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hrew : ((((s * (lnGbCENat96 s + 168621) : Nat) : Int) : ℝ) / ((s : ℝ) * ((16777216 : Nat) : ℝ))) =
      ((lnGbCENat96 s : ℝ) + 168621) / 16777216 := by
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_add]; norm_num; field_simp [hs_pos.ne']
  rw [hrew]; linarith

private theorem w4BlockRhs_toNat_cast {s : Nat} (hs2 : 2 ≤ s) (hs96 : s ≤ 96) :
    (((w4BlockRhsFast s).toNat : Nat) : ℝ) = (w4BlockRhs s : ℝ) := by
  rw [w4BlockRhsFast_eq hs2 hs96]
  have hnn : (0 : Int) ≤ w4BlockRhs s := by unfold w4BlockRhs; positivity
  have hI : ((w4BlockRhs s).toNat : Int) = w4BlockRhs s := Int.toNat_of_nonneg hnn
  exact_mod_cast hI

theorem mkEscLin {maxDim β₁ T₁ β₂ T₂ escA escB slopeHiNum dHiNum c1Num c1Den c2Num c2Den : Nat}
    (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂) (hβ96 : β₂ ≤ 96)
    {muHi1 dHi1 muHi2 muLo2 : Rat}
    (hcert1 : BetaCertCE96_99 β₁ muHi1 dHi1)
    (hcert2 : BetaCertCE96_99 β₂ muHi2 ((dHiNum : Rat) / 32768))
    (hmuLo2 : (muLo2 : ℝ) ≤ muBeta gammaBarRatCE96_99 β₂)
    (hmu12 : (muLo2 : ℝ) ≤ (muHi1 : ℝ))
    (hc1 : (1 - 1 / (bkzNGS (maxDim - 1) β₁ : ℝ)) ^ T₁ ≤ (c1Num : ℝ) / (c1Den : ℝ))
    (hc2 : (1 - 1 / (bkzNGS (maxDim - 1) β₂ : ℝ)) ^ T₂ ≤ (c2Num : ℝ) / (c2Den : ℝ))
    (hslope : (muHi2 : ℝ) + (if T₁ = 0 then ((c2Num : ℝ) / (c2Den : ℝ)) * (39467 / 262144)
      else ((c2Num : ℝ) / (c2Den : ℝ)) * (((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144) + ((muHi1 : ℝ) - (muLo2 : ℝ)))) ≤
      (slopeHiNum : ℝ) / (S_NAT : ℝ))
    (hall : (List.range maxDim).all (escLinNatCheckAt β₂ escA escB slopeHiNum dHiNum) = true) :
    ∀ rStar, 1 ≤ rStar → rStar < maxDim →
      2 * Real.log (progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) rStar β₁ T₁ β₂ T₂) ≤
        (((escA + escB * rStar : Nat) : ℝ) - 2) / (65536 : ℝ) * Real.log 2 := by
  intro r hr1 hrm
  have hchk := List.all_eq_true.mp hall r (List.mem_range.mpr hrm)
  unfold escLinNatCheckAt at hchk
  have hr0 : Nat.ble r 0 = false := by
    cases hb : Nat.ble r 0
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega
  rw [hr0, ite_eq_right Bool.false_ne_true] at hchk
  have hln2_lo : ((23258000 : ℝ) / (2 * (S_NAT : ℝ))) ≤ Real.log 2 := by
    have h2 : ((23258000 : ℝ) / (S_NAT : ℝ)) ≤ 2 * Real.log 2 := by
      simpa only [show (TWO_LN2_LO : ℝ) = (23258000 : ℝ) by rfl] using two_log_two_bounds.1
    linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    simp only [Nat.beq_refl, ↓reduceIte] at hchk
    have h2le := Nat.le_of_ble_eq_true hchk
    have hge : (2 : ℝ) ≤ (escA + escB : ℝ) := by exact_mod_cast h2le
    simp only [progBkzHermiteBound, ↓reduceIte, Real.log_one, mul_zero, Nat.mul_one, Nat.cast_add]
    exact mul_nonneg (by linarith) hln2_pos.le
  · have hr1b : Nat.beq r 1 = false := by
      cases hb : Nat.beq r 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hr_eq1
    rw [hr1b, ite_eq_right Bool.false_ne_true] at hchk
    by_cases hrβ : r ≤ β₂
    · simp only [Nat.ble_eq.mpr hrβ, ↓reduceIte, Bool.and_eq_true] at hchk
      have h2le := Nat.le_of_ble_eq_true hchk.1
      have hmul := Nat.le_of_ble_eq_true hchk.2
      have hgb_pos : (0 : ℝ) < (gammaBarRatCE96_99 r : ℝ) := by exact_mod_cast gammaBarRatCE96_99_pos_rat r (by omega) (by omega)
      have hlog_eq : 2 * Real.log (progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) r β₁ T₁ β₂ T₂) =
          Real.log (gammaBarRatCE96_99 r : ℝ) := by
        simp only [progBkzHermiteBound, hr_eq1, hrβ, ↓reduceIte, Real.log_sqrt hgb_pos.le]; ring
      rw [hlog_eq]
      have hblk := log_gammaBarCE96_99_le_w4BlockRhs (s := r) (by omega) (by omega)
      have hW : (W4_SCALE : ℝ) = (S_NAT : ℝ) := by unfold W4_SCALE S_NAT; norm_num
      rw [hW] at hblk
      have hmulR : (((w4BlockRhsFast r).toNat : Nat) : ℝ) * 131072 ≤
          (r : ℝ) * (((escA + escB * r - 2 : Nat) : ℝ)) * 23258000 := by
        have h' : (((w4BlockRhsFast r).toNat * 131072 : Nat) : ℝ) ≤
            ((r * (escA + escB * r - 2) * 23258000 : Nat) : ℝ) := Nat.cast_le.mpr hmul
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
      rw [w4BlockRhs_toNat_cast (by omega) (by omega)] at hmulR
      have hsubR : (((escA + escB * r - 2 : Nat) : ℝ)) = (((escA + escB * r : Nat) : ℝ) - 2) := by
        rw [Nat.cast_sub h2le]; norm_num
      rw [hsubR] at hmulR
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have h1 : (w4BlockRhs r : ℝ) / ((r : ℝ) * (S_NAT : ℝ)) ≤
          ((((escA + escB * r : Nat) : ℝ) - 2) / 65536) * ((23258000 : ℝ) / (2 * (S_NAT : ℝ))) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hr_pos hS) (by positivity)]
        nlinarith
      have hnn : 0 ≤ (((escA + escB * r : Nat) : ℝ) - 2) / 65536 := by
        have : (2 : ℝ) ≤ ((escA + escB * r : Nat) : ℝ) := by exact_mod_cast h2le
        linarith
      exact hblk.trans (h1.trans (mul_le_mul_of_nonneg_left hln2_lo hnn))
    · have hrβf : Nat.ble r β₂ = false := by
        cases hb : Nat.ble r β₂
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) hrβ
      rw [hrβf, ite_eq_right Bool.false_ne_true] at hchk
      simp only [Bool.and_eq_true] at hchk
      have h2le := Nat.le_of_ble_eq_true hchk.1
      have hmul := Nat.le_of_ble_eq_true hchk.2
      have hcf1 : 1 - 1 / (bkzNGS r β₁ : ℝ) ≤ 1 - 1 / (bkzNGS (maxDim - 1) β₁ : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS r β₁ : ℝ) := by exact_mod_cast bkzNGS_pos r β₁
        have h2 : (bkzNGS r β₁ : ℝ) ≤ (bkzNGS (maxDim - 1) β₁ : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := β₁) (by omega)
        linarith [one_div_le_one_div_of_le h1 h2]
      have hp1 : (1 - 1 / (bkzNGS r β₁ : ℝ)) ^ T₁ ≤ (c1Num : ℝ) / (c1Den : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg r β₁) hcf1 T₁).trans hc1
      have hcf2 : 1 - 1 / (bkzNGS r β₂ : ℝ) ≤ 1 - 1 / (bkzNGS (maxDim - 1) β₂ : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS r β₂ : ℝ) := by exact_mod_cast bkzNGS_pos r β₂
        have h2 : (bkzNGS r β₂ : ℝ) ≤ (bkzNGS (maxDim - 1) β₂ : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := β₂) (by omega)
        linarith [one_div_le_one_div_of_le h1 h2]
      have hp2 : (1 - 1 / (bkzNGS r β₂ : ℝ)) ^ T₂ ≤ (c2Num : ℝ) / (c2Den : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg r β₂) hcf2 T₂).trans hc2
      have hlog_eq : 2 * Real.log (progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) r β₁ T₁ β₂ T₂) =
          ((r : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ + dBeta gammaBarRatCE96_99 β₂ / (r : ℝ) +
          ((r : ℝ) - 1) * (if T₁ = 0 then (1 - 1 / (bkzNGS r β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)
            else (1 - 1 / (bkzNGS r β₂ : ℝ)) ^ T₂ *
              ((1 - 1 / (bkzNGS r β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂))) := by
        simp only [progBkzHermiteBound, hr_eq1, hrβ, ↓reduceIte]
        split_ifs <;> rw [Real.log_exp] <;> ring
      rw [hlog_eq]
      have hslope_lll := lllLogSlope_le_rat'
      have hsl_nn : 0 ≤ lllLogSlope (99 / 100) := by
        unfold lllLogSlope; apply div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
      have hc1_nn : 0 ≤ (c1Num : ℝ) / (c1Den : ℝ) := by positivity
      have hc2_nn : 0 ≤ (c2Num : ℝ) / (c2Den : ℝ) := by positivity
      have hceff_le :
          (if T₁ = 0 then (1 - 1 / (bkzNGS r β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)
            else (1 - 1 / (bkzNGS r β₂ : ℝ)) ^ T₂ *
              ((1 - 1 / (bkzNGS r β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂))) ≤
          (if T₁ = 0 then ((c2Num : ℝ) / (c2Den : ℝ)) * (39467 / 262144)
            else ((c2Num : ℝ) / (c2Den : ℝ)) * (((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144) + ((muHi1 : ℝ) - (muLo2 : ℝ)))) := by
        by_cases hT1 : T₁ = 0
        · simp only [hT1, ↓reduceIte]
          exact mul_le_mul hp2 hslope_lll hsl_nn hc2_nn
        · simp only [hT1, ↓reduceIte]
          have hp2_nn : 0 ≤ (1 - 1 / (bkzNGS r β₂ : ℝ)) ^ T₂ := pow_nonneg (gsContractionFactor_nonneg r β₂) T₂
          have h1 : (1 - 1 / (bkzNGS r β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) ≤
              ((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144 : ℝ) :=
            mul_le_mul hp1 hslope_lll hsl_nn hc1_nn
          have h2 : muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂ ≤ (muHi1 : ℝ) - (muLo2 : ℝ) := by
            linarith [hcert1.hmuHi]
          have hbr_nn : 0 ≤ ((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144 : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
            linarith [mul_nonneg hc1_nn (by norm_num : (0 : ℝ) ≤ 39467 / 262144)]
          exact (mul_le_mul_of_nonneg_left (by linarith) hp2_nn).trans (mul_le_mul_of_nonneg_right hp2 hbr_nn)
      have hr1_nn : 0 ≤ (r : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hmulR : (((r - 1 : Nat) : ℝ) * (r : ℝ) * (slopeHiNum : ℝ) + 512 * (dHiNum : ℝ)) * 131072 ≤
          (r : ℝ) * (((escA + escB * r - 2 : Nat) : ℝ)) * 23258000 := by
        have h' : ((((r - 1) * r * slopeHiNum + 512 * dHiNum) * 131072 : Nat) : ℝ) ≤
            ((r * (escA + escB * r - 2) * 23258000 : Nat) : ℝ) := Nat.cast_le.mpr hmul
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h'
      have hrm1 : ((r - 1 : Nat) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
      have hsubR : ((escA + escB * r - 2 : Nat) : ℝ) = ((escA + escB * r : Nat) : ℝ) - 2 := by
        rw [Nat.cast_sub h2le]; norm_num
      rw [hrm1, hsubR] at hmulR
      have hd_eq : (((dHiNum : Rat) / 32768 : Rat) : ℝ) = 512 * (dHiNum : ℝ) / (S_NAT : ℝ) := by
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; unfold S_NAT; push_cast; ring
      have hboundR : ((r : ℝ) - 1) * ((slopeHiNum : ℝ) / (S_NAT : ℝ)) + (512 * (dHiNum : ℝ) / (S_NAT : ℝ)) / (r : ℝ) ≤
          ((((escA + escB * r : Nat) : ℝ) - 2) / 65536) * ((23258000 : ℝ) / (2 * (S_NAT : ℝ))) := by
        have hlhs : ((r : ℝ) - 1) * ((slopeHiNum : ℝ) / (S_NAT : ℝ)) + (512 * (dHiNum : ℝ) / (S_NAT : ℝ)) / (r : ℝ) =
            (((r : ℝ) - 1) * (r : ℝ) * (slopeHiNum : ℝ) + 512 * (dHiNum : ℝ)) / ((r : ℝ) * (S_NAT : ℝ)) := by
          field_simp [hr_pos.ne', hS.ne']
        rw [hlhs, div_mul_div_comm, div_le_div_iff₀ (mul_pos hr_pos hS) (by positivity)]
        nlinarith
      have hnn : 0 ≤ (((escA + escB * r : Nat) : ℝ) - 2) / 65536 := by
        have : (2 : ℝ) ≤ ((escA + escB * r : Nat) : ℝ) := by exact_mod_cast h2le
        linarith
      have htot_slope : muBeta gammaBarRatCE96_99 β₂ +
          (if T₁ = 0 then (1 - 1 / (bkzNGS r β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)
            else (1 - 1 / (bkzNGS r β₂ : ℝ)) ^ T₂ *
              ((1 - 1 / (bkzNGS r β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂))) ≤
          (slopeHiNum : ℝ) / (S_NAT : ℝ) := by
        linarith [hcert2.hmuHi]
      have h1 := mul_le_mul_of_nonneg_left htot_slope hr1_nn
      have h2 : dBeta gammaBarRatCE96_99 β₂ / (r : ℝ) ≤ (512 * (dHiNum : ℝ) / (S_NAT : ℝ)) / (r : ℝ) := by
        rw [← hd_eq]; exact div_le_div_of_nonneg_right hcert2.hdHi hr_pos.le
      linarith [mul_le_mul_of_nonneg_left hln2_lo hnn]

/-- Pure-`Int` per-cut upper bound for `w4EscCutCap` scaled by `k * 131072 * S_NAT` (ZERO `Rat`!). -/
def escCutCapInt (k escA escB escT2Log2 slopeHiNum dHiNum r : Nat) : Int :=
  let gb : Int :=
    if Nat.ble (r + 1) k then
      (((slopeHiNum * r * (k - r) * k + 512 * dHiNum * r) * 131072 : Nat) : Int)
    else 0
  let linNum : Int := (r : Int) * ((escA + escB * r : Int) - (escT2Log2 : Int)) + 2
  let ln2I : Int := if 0 ≤ linNum then 23258300 else 23258000
  gb + (k : Int) * linNum * ln2I

def escFuelNatCheckAt (w4MinDim βSlide escA escB escT2Log2 fuel slopeHiNum dHiNum k : Nat) : Bool :=
  if Nat.ble (k + 1) w4MinDim then true
  else
    let sP : Int := ((List.range (w4QP k βSlide)).map fun q =>
      escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum (q * βSlide + 1)).sum
    let sD : Int := ((List.range (w4QD k βSlide)).map fun q =>
      escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum ((q + 1) * βSlide)).sum
    decide ((5 * sP + 7 * sD) * 10000000 ≤ (fuel : Int) * 100503 * (k : Int) * 131072 * (S_NAT : Int))

private theorem log_100_99_ge : ((100503 / 10000000 : Rat) : ℝ) ≤ Real.log ((100 : ℝ) / 99) := by
  have hexp : Real.exp (((100503 / 10000000 : Rat) : ℝ)) ≤ (100 : ℝ) / 99 := by
    have h1 : expUpperRat 6 0 (100503 / 10000000) ≤ 100 / 99 := by
      norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
    have h1R : (expUpperRat 6 0 (100503 / 10000000) : ℝ) ≤ ((100 / 99 : Rat) : ℝ) := (Rat.cast_le (K := ℝ)).mpr h1
    have h2 := exp_le_expUpperRat (x := (100503 / 10000000 : Rat)) (by norm_num) 6 0 (by decide) (by norm_num)
    exact h2.trans (by push_cast at h1R; exact h1R)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private theorem w4EscCutCap_le_int {maxDim k β₁ T₁ β₂ T₂ escA escB escT2Log2 slopeHiNum dHiNum c1Num c1Den c2Num c2Den r : Nat}
    (hk0 : 0 < k) (hk : k ≤ maxDim) (hrk : r < k)
    {muHi1 dHi1 muHi2 muLo2 : Rat}
    (hcert1 : BetaCertCE96_99 β₁ muHi1 dHi1)
    (hcert2 : BetaCertCE96_99 β₂ muHi2 ((dHiNum : Rat) / 32768))
    (hmuLo2 : (muLo2 : ℝ) ≤ muBeta gammaBarRatCE96_99 β₂)
    (hmu12 : (muLo2 : ℝ) ≤ (muHi1 : ℝ))
    (hc1 : (1 - 1 / (bkzNGS maxDim β₁ : ℝ)) ^ T₁ ≤ (c1Num : ℝ) / (c1Den : ℝ))
    (hc2 : (1 - 1 / (bkzNGS maxDim β₂ : ℝ)) ^ T₂ ≤ (c2Num : ℝ) / (c2Den : ℝ))
    (hslope : (muHi2 : ℝ) + (if T₁ = 0 then ((c2Num : ℝ) / (c2Den : ℝ)) * (39467 / 262144)
      else ((c2Num : ℝ) / (c2Den : ℝ)) * (((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144) + ((muHi1 : ℝ) - (muLo2 : ℝ)))) ≤
      (slopeHiNum : ℝ) / (S_NAT : ℝ)) :
    w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 r ≤
      (escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum r : ℝ) / ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
  unfold w4EscCutCap progBkzGBarBound progBkzInitDecay gBar escCutCapInt
  have hble : Nat.ble (r + 1) k = true := Nat.ble_eq.mpr hrk
  simp only [hrk, hble, ↓reduceIte]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  have hcf1 : 1 - 1 / (bkzNGS k β₁ : ℝ) ≤ 1 - 1 / (bkzNGS maxDim β₁ : ℝ) := by
    have h1 : (0 : ℝ) < (bkzNGS k β₁ : ℝ) := by exact_mod_cast bkzNGS_pos k β₁
    have h2 : (bkzNGS k β₁ : ℝ) ≤ (bkzNGS maxDim β₁ : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := β₁) hk
    linarith [one_div_le_one_div_of_le h1 h2]
  have hp1 : (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ ≤ (c1Num : ℝ) / (c1Den : ℝ) :=
    (pow_le_pow_left₀ (gsContractionFactor_nonneg k β₁) hcf1 T₁).trans hc1
  have hcf2 : 1 - 1 / (bkzNGS k β₂ : ℝ) ≤ 1 - 1 / (bkzNGS maxDim β₂ : ℝ) := by
    have h1 : (0 : ℝ) < (bkzNGS k β₂ : ℝ) := by exact_mod_cast bkzNGS_pos k β₂
    have h2 : (bkzNGS k β₂ : ℝ) ≤ (bkzNGS maxDim β₂ : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := β₂) hk
    linarith [one_div_le_one_div_of_le h1 h2]
  have hp2 : (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ ≤ (c2Num : ℝ) / (c2Den : ℝ) :=
    (pow_le_pow_left₀ (gsContractionFactor_nonneg k β₂) hcf2 T₂).trans hc2
  have hslope_lll := lllLogSlope_le_rat'
  have hsl_nn : 0 ≤ lllLogSlope (99 / 100) := by
    unfold lllLogSlope; apply div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hc1_nn : 0 ≤ (c1Num : ℝ) / (c1Den : ℝ) := by positivity
  have hc2_nn : 0 ≤ (c2Num : ℝ) / (c2Den : ℝ) := by positivity
  have hdec :
      (if T₁ = 0 then (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)
        else (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
          ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂))) ≤
      (if T₁ = 0 then ((c2Num : ℝ) / (c2Den : ℝ)) * (39467 / 262144)
        else ((c2Num : ℝ) / (c2Den : ℝ)) * (((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144) + ((muHi1 : ℝ) - (muLo2 : ℝ)))) := by
    by_cases hT1 : T₁ = 0
    · simp only [hT1, ↓reduceIte]
      exact mul_le_mul hp2 hslope_lll hsl_nn hc2_nn
    · simp only [hT1, ↓reduceIte]
      have hp2_nn : 0 ≤ (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ := pow_nonneg (gsContractionFactor_nonneg k β₂) T₂
      have h1 : (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) ≤
          ((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144 : ℝ) :=
        mul_le_mul hp1 hslope_lll hsl_nn hc1_nn
      have h2 : muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂ ≤ (muHi1 : ℝ) - (muLo2 : ℝ) := by
        linarith [hcert1.hmuHi]
      have hbr_nn : 0 ≤ ((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144 : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
        linarith [mul_nonneg hc1_nn (by norm_num : (0 : ℝ) ≤ 39467 / 262144)]
      exact (mul_le_mul_of_nonneg_left (by linarith) hp2_nn).trans (mul_le_mul_of_nonneg_right hp2 hbr_nn)
  have hmw_eq : martingaleWeight k r = ((r * (k - r) : Nat) : ℝ) := by unfold martingaleWeight; push_cast; rfl
  have hmw_nn : 0 ≤ martingaleWeight k r := martingaleWeight_nonneg k r
  have hd_eq : (((dHiNum : Rat) / 32768 : Rat) : ℝ) = 512 * (dHiNum : ℝ) / (S_NAT : ℝ) := by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; unfold S_NAT; push_cast; ring
  have htot_slope : muBeta gammaBarRatCE96_99 β₂ +
      (if T₁ = 0 then (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)
        else (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
          ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂))) ≤
      (slopeHiNum : ℝ) / (S_NAT : ℝ) := by
    linarith [hcert2.hmuHi]
  have hgb_le : muBeta gammaBarRatCE96_99 β₂ * martingaleWeight k r + ((r : ℝ) / (k : ℝ)) * dBeta gammaBarRatCE96_99 β₂ +
      (if T₁ = 0 then (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)
        else (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
          ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂))) * martingaleWeight k r ≤
      ((((slopeHiNum * r * (k - r) * k + 512 * dHiNum * r) * 131072 : Nat) : Int) : ℝ) / ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right htot_slope hmw_nn
    have h2 : ((r : ℝ) / (k : ℝ)) * dBeta gammaBarRatCE96_99 β₂ ≤ ((r : ℝ) / (k : ℝ)) * (512 * (dHiNum : ℝ) / (S_NAT : ℝ)) := by
      rw [← hd_eq]; exact mul_le_mul_of_nonneg_left hcert2.hdHi (by positivity)
    have hrew : ((slopeHiNum : ℝ) / (S_NAT : ℝ)) * ((r * (k - r) : Nat) : ℝ) +
        ((r : ℝ) / (k : ℝ)) * (512 * (dHiNum : ℝ) / (S_NAT : ℝ)) =
        ((((slopeHiNum * r * (k - r) * k + 512 * dHiNum * r) * 131072 : Nat) : Int) : ℝ) / ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
      push_cast; field_simp [hkR.ne', hS.ne']
    rw [hmw_eq] at h1 ⊢; rw [add_mul] at h1; linarith
  set linNum : Int := (r : Int) * ((escA + escB * r : Int) - (escT2Log2 : Int)) + 2
  have hlin_le : ((linNum : ℝ) / 65536) * Real.log 2 ≤
      (((k : Int) * linNum * (if 0 ≤ linNum then 23258300 else 23258000 : Int) : Int) : ℝ) / ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
    by_cases hpos : 0 ≤ linNum
    · simp only [hpos, ↓reduceIte, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      have hln_hi : Real.log 2 ≤ (23258300 : ℝ) / (2 * (S_NAT : ℝ)) := by
        have h2 : 2 * Real.log 2 ≤ (23258300 : ℝ) / (S_NAT : ℝ) := by
          simpa only [show (TWO_LN2_HI : ℝ) = (23258300 : ℝ) by rfl] using two_log_two_bounds.2
        linarith
      have hposR : (0 : ℝ) ≤ (linNum : ℝ) := by exact_mod_cast hpos
      have h1 := mul_le_mul_of_nonneg_left hln_hi (div_nonneg hposR (by norm_num : (0 : ℝ) ≤ 65536))
      have hrew : ((linNum : ℝ) / 65536) * ((23258300 : ℝ) / (2 * (S_NAT : ℝ))) =
          ((k : ℝ) * (linNum : ℝ) * 23258300) / ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
        field_simp [hkR.ne', hS.ne']; ring
      linarith
    · simp only [hpos, ↓reduceIte, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      have hln_lo : (23258000 : ℝ) / (2 * (S_NAT : ℝ)) ≤ Real.log 2 := by
        have h2 : (23258000 : ℝ) / (S_NAT : ℝ) ≤ 2 * Real.log 2 := by
          simpa only [show (TWO_LN2_LO : ℝ) = (23258000 : ℝ) by rfl] using two_log_two_bounds.1
        linarith
      have hnegR : (linNum : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hpos)
      have hneg : (linNum : ℝ) / 65536 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnegR (by norm_num)
      have h1 : ((linNum : ℝ) / 65536) * Real.log 2 ≤ ((linNum : ℝ) / 65536) * ((23258000 : ℝ) / (2 * (S_NAT : ℝ))) := by
        nlinarith
      have hrew : ((linNum : ℝ) / 65536) * ((23258000 : ℝ) / (2 * (S_NAT : ℝ))) =
          ((k : ℝ) * (linNum : ℝ) * 23258000) / ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
        field_simp [hkR.ne', hS.ne']; ring
      linarith
  have hlin_term : ((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) = (linNum : ℝ) := by
    dsimp only [linNum]; push_cast; ring
  have hcomb := add_le_add hgb_le hlin_le
  rw [← add_div, ← Int.cast_add] at hcomb
  rwa [hlin_term]

theorem mkEscFuel {maxDim w4MinDim βSlide β₁ T₁ β₂ T₂ escA escB escT2Log2 fuel slopeHiNum dHiNum c1Num c1Den c2Num c2Den : Nat}
    (hβ_pos : 1 ≤ βSlide) (hmin2 : 2 ≤ w4MinDim)
    {muHi1 dHi1 muHi2 muLo2 : Rat}
    (hcert1 : BetaCertCE96_99 β₁ muHi1 dHi1)
    (hcert2 : BetaCertCE96_99 β₂ muHi2 ((dHiNum : Rat) / 32768))
    (hmuLo2 : (muLo2 : ℝ) ≤ muBeta gammaBarRatCE96_99 β₂)
    (hmu12 : (muLo2 : ℝ) ≤ (muHi1 : ℝ))
    (hc1 : (1 - 1 / (bkzNGS maxDim β₁ : ℝ)) ^ T₁ ≤ (c1Num : ℝ) / (c1Den : ℝ))
    (hc2 : (1 - 1 / (bkzNGS maxDim β₂ : ℝ)) ^ T₂ ≤ (c2Num : ℝ) / (c2Den : ℝ))
    (hslope : (muHi2 : ℝ) + (if T₁ = 0 then ((c2Num : ℝ) / (c2Den : ℝ)) * (39467 / 262144)
      else ((c2Num : ℝ) / (c2Den : ℝ)) * (((c1Num : ℝ) / (c1Den : ℝ)) * (39467 / 262144) + ((muHi1 : ℝ) - (muLo2 : ℝ)))) ≤
      (slopeHiNum : ℝ) / (S_NAT : ℝ))
    (hall : (List.range (maxDim + 1)).all (escFuelNatCheckAt w4MinDim βSlide escA escB escT2Log2 fuel slopeHiNum dHiNum) = true) :
    ∀ k, w4MinDim ≤ k → k ≤ maxDim →
      5 * (∑ q ∈ Finset.range (w4QP k βSlide),
        w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 (q * βSlide + 1)) +
      7 * (∑ q ∈ Finset.range (w4QD k βSlide),
        w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 ((q + 1) * βSlide)) ≤
      (fuel : ℝ) * Real.log ((100 : ℝ) / 99) := by
  intro k hkMin hkMax
  have hchk := List.all_eq_true.mp hall k (List.mem_range.mpr (by omega))
  unfold escFuelNatCheckAt at hchk
  have hnotlt : Nat.ble (k + 1) w4MinDim = false := by
    cases hb : Nat.ble (k + 1) w4MinDim
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega
  rw [hnotlt, ite_eq_right Bool.false_ne_true] at hchk
  have hI := of_decide_eq_true hchk
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
  have hDpos : (0 : ℝ) < (k : ℝ) * 131072 * (S_NAT : ℝ) := by positivity
  have hsum_eq : ∀ (n : Nat) (f : Nat → Int),
      (((List.range n).map f).sum : ℝ) = ∑ q ∈ Finset.range n, (f q : ℝ) := by
    intro n f
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Int.cast_add, ih, Finset.sum_range_succ]
  have hP : (∑ q ∈ Finset.range (w4QP k βSlide), w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 (q * βSlide + 1)) ≤
      ((((List.range (w4QP k βSlide)).map fun q =>
        escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum (q * βSlide + 1)).sum : Int) : ℝ) /
      ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
    rw [hsum_eq, Finset.sum_div]
    apply Finset.sum_le_sum; intro q hq
    have hlt := (lt_w4QP_iff (by omega) hβ_pos).mp (Finset.mem_range.mp hq)
    exact w4EscCutCap_le_int hk0 hkMax hlt hcert1 hcert2 hmuLo2 hmu12 hc1 hc2 hslope
  have hD : (∑ q ∈ Finset.range (w4QD k βSlide), w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 ((q + 1) * βSlide)) ≤
      ((((List.range (w4QD k βSlide)).map fun q =>
        escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum ((q + 1) * βSlide)).sum : Int) : ℝ) /
      ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
    rw [hsum_eq, Finset.sum_div]
    apply Finset.sum_le_sum; intro q hq
    have hlt : (q + 1) * βSlide < k := by
      have h1 : q < (k - 1) / βSlide := Finset.mem_range.mp hq
      have h2 : q + 1 ≤ (k - 1) / βSlide := by omega
      have h3 : (q + 1) * βSlide ≤ ((k - 1) / βSlide) * βSlide := Nat.mul_le_mul_right βSlide h2
      have h4 : ((k - 1) / βSlide) * βSlide ≤ k - 1 := Nat.div_mul_le_self (k - 1) βSlide
      omega
    exact w4EscCutCap_le_int hk0 hkMax hlt hcert1 hcert2 hmuLo2 hmu12 hc1 hc2 hslope
  have hIR : (5 * ((((List.range (w4QP k βSlide)).map fun q =>
        escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum (q * βSlide + 1)).sum : Int) : ℝ) +
      7 * ((((List.range (w4QD k βSlide)).map fun q =>
        escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum ((q + 1) * βSlide)).sum : Int) : ℝ)) * 10000000 ≤
      (fuel : ℝ) * 100503 * ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
    have h' := (Int.cast_le (R := ℝ)).mpr hI
    simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] at h'
    linarith
  have hdiv : (5 * ((((List.range (w4QP k βSlide)).map fun q =>
        escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum (q * βSlide + 1)).sum : Int) : ℝ) +
      7 * ((((List.range (w4QD k βSlide)).map fun q =>
        escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum ((q + 1) * βSlide)).sum : Int) : ℝ)) /
      ((k : ℝ) * 131072 * (S_NAT : ℝ)) ≤ (fuel : ℝ) * ((100503 / 10000000 : Rat) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]
    linarith
  have hlog := mul_le_mul_of_nonneg_left log_100_99_ge (Nat.cast_nonneg fuel)
  have hcomb : 5 * (∑ q ∈ Finset.range (w4QP k βSlide),
        w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 (q * βSlide + 1)) +
      7 * (∑ q ∈ Finset.range (w4QD k βSlide),
        w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 ((q + 1) * βSlide)) ≤
      (5 * ((((List.range (w4QP k βSlide)).map fun q =>
        escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum (q * βSlide + 1)).sum : Int) : ℝ) +
      7 * ((((List.range (w4QD k βSlide)).map fun q =>
        escCutCapInt k escA escB escT2Log2 slopeHiNum dHiNum ((q + 1) * βSlide)).sum : Int) : ℝ)) /
      ((k : ℝ) * 131072 * (S_NAT : ℝ)) := by
    rw [add_div, mul_div_assoc, mul_div_assoc]; linarith
  exact hcomb.trans (hdiv.trans hlog)

/-- Prove `hmLeβ_ok` for ALL `m ∈ [2, β]` via ONE structural `List.all` check! -/
def hmLeBetaCheckAt (gammaNum gammaDen : Nat) (m : Nat) : Bool :=
  if Nat.ble m 1 then true
  else
    let u : Int := (w4BlockRhsFast m + (m : Int) - 1) / (m : Int)
    expFpMulPow2Ok u m gammaNum gammaDen

theorem mkHmLeBeta (β gammaNum gammaDen : Nat) (hβ96 : β ≤ 96) (hden : 0 < gammaDen)
    (hall : (List.range (β + 1)).all (hmLeBetaCheckAt gammaNum gammaDen) = true) :
    ∀ mStar, 2 ≤ mStar → mStar ≤ β →
      Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  intro m hm2 hmβ
  have hchk := List.all_eq_true.mp hall m (List.mem_range.mpr (by omega))
  unfold hmLeBetaCheckAt at hchk
  have hm1f : Nat.ble m 1 = false := by
    cases hb : Nat.ble m 1
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega
  rw [hm1f, ite_eq_right Bool.false_ne_true, w4BlockRhsFast_eq hm2 (le_trans hmβ hβ96)] at hchk
  set u : Int := (w4BlockRhs m + (m : Int) - 1) / (m : Int)
  have hu_ge : (w4BlockRhs m : ℝ) / ((m : ℝ) * (W4_SCALE : ℝ)) ≤ (u : ℝ) / (S_NAT : ℝ) := by
    have hW : (W4_SCALE : ℝ) = (S_NAT : ℝ) := by unfold W4_SCALE S_NAT; norm_num
    rw [hW]
    have hm_pos : (0 : Int) < (m : Int) := by exact_mod_cast (by omega : 0 < m)
    have hmod := Int.emod_lt_of_pos (w4BlockRhs m + (m : Int) - 1) hm_pos
    have hdm := Int.mul_ediv_add_emod (w4BlockRhs m + (m : Int) - 1) (m : Int)
    have hleI : w4BlockRhs m ≤ u * (m : Int) := by
      have hmc : u * (m : Int) = (m : Int) * u := Int.mul_comm _ _
      dsimp only [u] at hmc ⊢; omega
    have hleR : (w4BlockRhs m : ℝ) ≤ (u : ℝ) * (m : ℝ) := by exact_mod_cast hleI
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_div_iff₀ (mul_pos hmR hS) hS]
    have hrew : (u : ℝ) * ((m : ℝ) * (S_NAT : ℝ)) = ((u : ℝ) * (m : ℝ)) * (S_NAT : ℝ) := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right hleR hS.le
  have hstep := exp_fp_mul_pow2_le_sq (u := u) (m := m) (gammaNum := gammaNum) (gammaDen := gammaDen) (by omega) hden hchk
  have hexp := Real.exp_le_exp.mpr hu_ge
  have h2nn : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) := by positivity
  exact (mul_le_mul_of_nonneg_right hexp h2nn).trans hstep

def colBoundAux (dlMaxNum dxMaxNum gammaNum gammaDen : Nat) : Option Nat → Bool
  | none => false
  | some ep =>
      let tot : Nat := dlMaxNum + dxMaxNum + 1
      Nat.ble (tot * tot * ep * gammaDen * gammaDen) (gammaNum * gammaNum * S_NAT * S_NAT * S_NAT)

/-- Pure-`Nat` verifier for `((dlMaxNum + dxMaxNum + 1)/S)^2 * 2^(2/(65536*m)) ≤ (gammaNum/gammaDen)^2`. -/
def colBoundOk (dlMaxNum dxMaxNum m gammaNum gammaDen : Nat) : Bool :=
  let q : Nat := (23258300 + 65536 * m - 1) / (65536 * m)
  colBoundAux dlMaxNum dxMaxNum gammaNum gammaDen (expIntUpperFpFast (q : Int))

theorem colBound_le_sq {dlMaxNum dxMaxNum m gammaNum gammaDen : Nat}
    (hm : 1 ≤ m) (hden : 0 < gammaDen)
    (hchk : colBoundOk dlMaxNum dxMaxNum m gammaNum gammaDen = true) :
    (((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
      (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  unfold colBoundOk at hchk; dsimp only at hchk
  set q : Nat := (23258300 + 65536 * m - 1) / (65536 * m)
  generalize hexp : expIntUpperFpFast (q : Int) = o at hchk
  cases o with
  | none => simp [colBoundAux] at hchk
  | some ep =>
    simp only [colBoundAux] at hchk
    have hnat : (dlMaxNum + dxMaxNum + 1) * (dlMaxNum + dxMaxNum + 1) * ep * gammaDen * gammaDen ≤
        gammaNum * gammaNum * S_NAT * S_NAT * S_NAT := Nat.le_of_ble_eq_true hchk
    have hS : (0 : ℝ) < (S_NAT : ℝ) := by unfold S_NAT; norm_num
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    have hq_ge : 23258300 ≤ q * (65536 * m) := by
      have hpos : 0 < 65536 * m := by omega
      have hdm := Nat.div_add_mod (23258300 + 65536 * m - 1) (65536 * m)
      have hmod := Nat.mod_lt (23258300 + 65536 * m - 1) hpos
      dsimp only [q]; rw [Nat.mul_comm]; omega
    have h2pow : (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) ≤ (ep : ℝ) / (S_NAT : ℝ) := by
      have h1 : (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) ≤ Real.exp ((q : ℝ) / (S_NAT : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have h2ln : 2 * Real.log 2 ≤ ((23258300 : Nat) : ℝ) / (S_NAT : ℝ) := by
          simpa only [show (TWO_LN2_HI : ℝ) = ((23258300 : Nat) : ℝ) by rfl] using two_log_two_bounds.2
        have hqR : ((23258300 : Nat) : ℝ) ≤ (q : ℝ) * (65536 * (m : ℝ)) := by exact_mod_cast hq_ge
        have hr1 : Real.log 2 * ((2 : ℝ) / (65536 * (m : ℝ))) = (2 * Real.log 2) / (65536 * (m : ℝ)) := by ring
        rw [hr1]
        have hr2 : (2 * Real.log 2) / (65536 * (m : ℝ)) ≤ (((23258300 : Nat) : ℝ) / (S_NAT : ℝ)) / (65536 * (m : ℝ)) :=
          div_le_div_of_nonneg_right h2ln (by positivity)
        have hr3 : (((23258300 : Nat) : ℝ) / (S_NAT : ℝ)) / (65536 * (m : ℝ)) ≤ (q : ℝ) / (S_NAT : ℝ) := by
          rw [div_div, div_le_div_iff₀ (by positivity) hS]; nlinarith
        exact hr2.trans hr3
      exact h1.trans (by simpa using expIntUpperFpFast_sound hexp)
    have hchkR : (((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) ^ 2 * (ep : ℝ)) * (gammaDen : ℝ) ^ 2 ≤
        (gammaNum : ℝ) ^ 2 * (S_NAT : ℝ) ^ 3 := by
      have h' : (((dlMaxNum + dxMaxNum + 1) * (dlMaxNum + dxMaxNum + 1) * ep * gammaDen * gammaDen : Nat) : ℝ) ≤
          ((gammaNum * gammaNum * S_NAT * S_NAT * S_NAT : Nat) : ℝ) := Nat.cast_le.mpr hnat
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h'
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h2pow (sq_nonneg (((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)))
    have hfin : (((dlMaxNum : ℝ) + (dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 * ((ep : ℝ) / (S_NAT : ℝ)) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
      rw [div_pow, div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hS3 : (S_NAT : ℝ) ^ 2 * (S_NAT : ℝ) = (S_NAT : ℝ) ^ 3 := by ring
      rw [hS3]; exact hchkR
    exact hmul.trans hfin

/-- One-shot structural verifier for a single `W4FastPrefixCert` meeting ALL `hPrefixCert` obligations! -/
def fastPrefixTargetOk (m β b1 B E gammaNum gammaDen : Nat) (cert : W4FastPrefixCert) : Bool :=
  Nat.beq cert.m m && Nat.beq cert.β β && Nat.beq cert.b1 b1 &&
  Nat.beq cert.B B && Nat.beq cert.E E &&
  decide (512 ≤ cert.prefixSlackRhs) && Nat.ble 1024 cert.epsNum &&
  checkW4FastPrefixCert cert &&
  expFpMulPow2Ok cert.d0Rhs m gammaNum gammaDen &&
  colBoundOk cert.dlMaxNum cert.dxMaxNum m gammaNum gammaDen

theorem fastPrefixTargetOk_sound {m β b1 B E gammaNum gammaDen : Nat}
    (hm : 1 ≤ m) (hden : 0 < gammaDen) (cert : W4FastPrefixCert)
    (hchk : fastPrefixTargetOk m β b1 B E gammaNum gammaDen cert = true) :
    ∃ T0 : ℝ,
      checkW4FastPrefixCert cert = true ∧
      cert.m = m ∧ cert.β = β ∧ cert.b1 = b1 ∧ cert.B = B ∧ cert.E = E ∧
      512 ≤ cert.prefixSlackRhs ∧ 1024 ≤ cert.epsNum ∧
      0 < T0 ∧
      (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T0 ∧
      T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 ∧
      (((cert.dlMaxNum : ℝ) + (cert.dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (m : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  unfold fastPrefixTargetOk at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcm, hcβ⟩, hcb1⟩, hcB⟩, hcE⟩, hpref⟩, heps⟩, hcert⟩, hd0⟩, hcol⟩
  refine ⟨Real.exp ((cert.d0Rhs : ℝ) / (2 * (S_NAT : ℝ))), hcert,
    Nat.eq_of_beq_eq_true hcm, Nat.eq_of_beq_eq_true hcβ, Nat.eq_of_beq_eq_true hcb1,
    Nat.eq_of_beq_eq_true hcB, Nat.eq_of_beq_eq_true hcE, hpref, Nat.le_of_ble_eq_true heps,
    Real.exp_pos _, ?_, ?_, colBound_le_sq hm hden hcol⟩
  · rw [Real.log_exp]
    have hW : (W4_SCALE : ℝ) = (S_NAT : ℝ) := by unfold W4_SCALE S_NAT; norm_num
    rw [hW]; ring_nf; exact le_rfl
  · have hsq : (Real.exp ((cert.d0Rhs : ℝ) / (2 * (S_NAT : ℝ)))) ^ 2 = Real.exp ((cert.d0Rhs : ℝ) / (S_NAT : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsq]
    exact exp_fp_mul_pow2_le_sq hm hden hd0

end HermiteSVP.W4.TargetsCommon

#print axioms HermiteSVP.W4.TargetsCommon.w4TotalCyclesCap_le_closed
#print axioms HermiteSVP.W4.TargetsCommon.mkW4SpaceOk
#print axioms HermiteSVP.W4.TargetsCommon.mkW4BirthdayWitness
#print axioms HermiteSVP.W4.TargetsCommon.mkW4QualLow
#print axioms HermiteSVP.W4.TargetsCommon.mkEscLin
#print axioms HermiteSVP.W4.TargetsCommon.mkEscFuel
#print axioms HermiteSVP.W4.TargetsCommon.mkEscT
#print axioms HermiteSVP.W4.TargetsCommon.mkHmLeBeta
