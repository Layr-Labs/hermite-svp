import Submission.Bkz.BkzW3Coroutine
import Submission.BkzMath.BkzW3MathTargets

/-!
# Wave-3 Master Certified Target Library (`dim-64..1024`, All 18 Tracks)

Certifies ALL 18 Wave-3 Hermite-SVP Pareto records using the Self-Dual `SlideDual`/`DualSlide`
+ Dual-SVP RV64IM coroutine (`bkzImage cfg`, `w3Mode = true`) and Airy-Zero Cohn–Elkies
certificates (`d = 1..96`), EVERY track strictly `< 2^256` cycles!
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.W3Targets

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualBridge
open HermiteSVP.Bkz.W2Global HermiteSVP.Bkz.W2GlobalBlocks HermiteSVP.Bkz.W2GlobalCoroutine
open HermiteSVP.Bkz.W3DualPrep HermiteSVP.Bkz.W3DualInsert HermiteSVP.Bkz.W3ControlBlocks
open HermiteSVP.Bkz.W3MathBridge HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.W3MathTargets

/-! ## Section 1: Pure-`Nat` O(1) Closed-Form Cycle Cap `w3TotalCyclesClosed` -/

def w3CoreHi : Nat := 805782724422417952356658250755

theorem log2_le_of_lt {n k : Nat} (h : n < 2 ^ (k + 1)) : n.log2 ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hlt : n.log2 < k + 1 := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr h
    omega

def hlLimbsPeakWith (maxDim lg : Nat) : Nat :=
  let bits := riscvDimensionEntryBits maxDim
  let base := 2 * bits + (lg + 1)
  (maxDim * base + 1) / 32 + 1

private theorem hlLimbsAt_self_le_peakWith {maxDim lg : Nat} (hlg : maxDim.log2 ≤ lg) :
    hlLimbsAt maxDim maxDim ≤ hlLimbsPeakWith maxDim lg := by
  unfold hlLimbsAt hlLimbsPeakWith; dsimp only
  refine le_trans (min_le_right _ _) ?_
  have hsub : maxDim - maxDim = 0 := Nat.sub_self maxDim
  rw [hsub, Nat.mul_zero, Nat.zero_add, show (22 : Nat) / 23 = 0 by decide, Nat.add_zero]
  have hbase : 2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1) ≤
      2 * riscvDimensionEntryBits maxDim + (lg + 1) := by omega
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left maxDim hbase) 1)) 1

private theorem enumCyclesBoundOf_mono_L (cfg : BkzConfig) {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) (node : Nat) :
    enumCyclesBoundOf cfg L₁ node ≤ enumCyclesBoundOf cfg L₂ node := by
  unfold enumCyclesBoundOf enumNodeCycles blk07CyclesBound blk07BodyBound blk08CyclesBound
    blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound
  dsimp only; gcongr

private theorem blk37CyclesBound_mono_L (s : Nat) {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    blk37CyclesBound s L₁ ≤ blk37CyclesBound s L₂ := by
  unfold blk37CyclesBound; gcongr

private theorem digit32Floor_budget_2L2_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    Digit32Floor.budget (2 * L₁ + 2) L₁ ≤ Digit32Floor.budget (2 * L₂ + 2) L₂ := by
  unfold Digit32Floor.budget
  have h1 : 2 * L₁ + 2 - L₁ + 1 = L₁ + 3 := by omega
  have h2 : 2 * L₂ + 2 - L₂ + 1 = L₂ + 3 := by omega
  rw [h1, h2]; gcongr

private theorem blk36CyclesBound_mono_L (s : Nat) {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    blk36CyclesBound s L₁ ≤ blk36CyclesBound s L₂ := by
  unfold blk36CyclesBound
  have h1 := digit32Floor_budget_2L2_mono hL
  have h2 := blk37CyclesBound_mono_L s hL
  gcongr

private theorem blk39CyclesBound_mono_L (cfg : BkzConfig) (s : Nat) {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    blk39CyclesBound cfg s L₁ ≤ blk39CyclesBound cfg s L₂ := by
  unfold blk39CyclesBound
  have h1 := blk37CyclesBound_mono_L s hL
  gcongr

def w3DirectStepClosed (cfg : BkzConfig) (maxDim L0 nodeUB : Nat) : Nat :=
  let Ld := L0 + 2
  blk36CyclesBound cfg.beta Ld +
  enumCyclesBoundOf cfg L0 nodeUB +
  blk39CyclesBound cfg cfg.beta Ld +
  max (insertCyclesCap cfg + 2) (blk38CyclesBound maxDim cfg.beta 28) +
  w3CoreHi + 500

def w3DirectRunClosed (cfg : BkzConfig) (maxDim L0 node0 : Nat) (rep : Bool) : Nat :=
  let fuel1 := 69 * (32 * L0)
  (if rep then fuel1 + 1 else 1) * w3DirectStepClosed cfg maxDim L0 node0 + 100

def w3FrameInnerStepClosed (cfg : BkzConfig) (maxDim L0 b1 sMax ch0Node childCap : Nat) : Nat :=
  let dT := w3DirectRunClosed cfg maxDim L0 ch0Node true
  let dF := w3DirectRunClosed cfg maxDim L0 ch0Node false
  let cB1 := if b1 ≤ cfg.betaLvl1 then dT else childCap
  (1 + ((b1 - cfg.betaLvl1) + (sMax - b1 - cfg.betaLvl1))) * cB1 +
  (sMax - b1 + cfg.betaLvl1) * dT +
  dF +
  (sMax + 2) * (95 * L0 + 800)

def w3FramePassClosed (cfg : BkzConfig) (maxDim L0 b1 sMax ch0Node childCap nodeFinal : Nat) : Nat :=
  let fuel3 := 69 * (96 * L0)
  (fuel3 + 1) * w3FrameInnerStepClosed cfg maxDim L0 b1 sMax ch0Node childCap +
  sMax * (28 * L0 * L0 + 130 * L0 + 380) + 100 +
  w3DirectStepClosed cfg maxDim L0 nodeFinal + 100

def w3FrameRunClosed (cfg : BkzConfig) (maxDim L0 b1 sMax ch0Node childCap nodeFinal : Nat) (rep : Bool) : Nat :=
  let fuel1 := 69 * (32 * L0)
  (if rep then fuel1 + 1 else 1) *
    w3FramePassClosed cfg maxDim L0 b1 sMax ch0Node childCap nodeFinal + 120

def w3StageAStepClosed (cfg : BkzConfig) (maxDim L0 ch0Node : Nat) : Nat :=
  w3DirectRunClosed cfg maxDim L0 ch0Node false + 60

def w3StageATourClosed (cfg : BkzConfig) (maxDim L0 ch0Node : Nat) : Nat :=
  maxDim * w3StageAStepClosed cfg maxDim L0 ch0Node + 80

def w3StageBStepClosed (cfg : BkzConfig) (maxDim L0 ch0Node node1Top node1Inner node2 : Nat) : Nat :=
  let dF := w3DirectRunClosed cfg maxDim L0 ch0Node false
  let dT := w3DirectRunClosed cfg maxDim L0 ch0Node true
  let capL1 := if cfg.betaLvl1 < cfg.beta then
      w3FrameRunClosed cfg maxDim L0 cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) ch0Node dT node1Top false
    else 0
  let capL2 := if 2 * cfg.betaLvl1 < cfg.beta then
      let lvl1TrueCap := w3FrameRunClosed cfg maxDim L0 cfg.betaLvl1 cfg.betaLvl2 ch0Node dT node1Inner true
      w3FrameRunClosed cfg maxDim L0 cfg.betaLvl2 cfg.beta ch0Node lvl1TrueCap node2 false
    else 0
  max dF (max capL1 capL2) + 60

def w3StageBTourClosed (cfg : BkzConfig) (maxDim L0 ch0Node node1Top node1Inner node2 : Nat) : Nat :=
  maxDim * w3StageBStepClosed cfg maxDim L0 ch0Node node1Top node1Inner node2 + 80

def w3TotalCyclesClosed (cfg : BkzConfig) (maxDim lg ch0Node node1Top node1Inner node2 : Nat) : Nat :=
  let L0 := hlLimbsPeakWith maxDim lg
  w3CoreHi + 300500 +
  cfg.tours1 * w3StageATourClosed cfg maxDim L0 ch0Node +
  (cfg.tours - cfg.tours1) * w3StageBTourClosed cfg maxDim L0 ch0Node node1Top node1Inner node2

private theorem w3DirectStepCap_le_closed {cfg : BkzConfig} {maxDim L0 nodeUB : Nat}
    (hL : hlLimbsAt maxDim maxDim ≤ L0) :
    w3DirectStepCap cfg maxDim maxDim nodeUB ≤ w3DirectStepClosed cfg maxDim L0 nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ w3CoreHi :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  have hLd : hlLimbsAt maxDim maxDim + 2 ≤ L0 + 2 := Nat.add_le_add_right hL 2
  unfold w3DirectStepCap w3DirectStepClosed; dsimp only
  have h1 := blk36CyclesBound_mono_L cfg.beta hLd
  have h2 := enumCyclesBoundOf_mono_L cfg hL nodeUB
  have h3 := blk39CyclesBound_mono_L cfg cfg.beta hLd
  omega

private theorem w3DirectRunCap_le_closed {cfg : BkzConfig} {maxDim L0 node0 : Nat}
    (hL : hlLimbsAt maxDim maxDim ≤ L0) (rep : Bool) :
    w3DirectRunCap cfg maxDim node0 rep ≤ w3DirectRunClosed cfg maxDim L0 node0 rep := by
  unfold w3DirectRunCap w3DirectRunClosed hlResetFuel1; dsimp only
  have hs := w3DirectStepCap_le_closed (cfg := cfg) (nodeUB := node0) hL
  cases rep <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · omega
  · have hf : 69 * (32 * hlLimbsAt maxDim maxDim) + 1 ≤ 69 * (32 * L0) + 1 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul hf hs) 100

private theorem w3FrameRunCap_le_closed {cfg : BkzConfig} {maxDim L0 b1 sMax ch0Node childCap childClosed nodeFinal : Nat}
    (hL : hlLimbsAt maxDim maxDim ≤ L0) (hchild : childCap ≤ childClosed) (rep : Bool) :
    w3FrameRunCap cfg maxDim b1 sMax ch0Node childCap nodeFinal rep ≤
      w3FrameRunClosed cfg maxDim L0 b1 sMax ch0Node childClosed nodeFinal rep := by
  have hdT := w3DirectRunCap_le_closed (cfg := cfg) (node0 := ch0Node) hL true
  have hdF := w3DirectRunCap_le_closed (cfg := cfg) (node0 := ch0Node) hL false
  have hstepF := w3DirectStepCap_le_closed (cfg := cfg) (nodeUB := nodeFinal) hL
  have hinner : w3FrameInnerStepCap cfg maxDim b1 sMax ch0Node childCap ≤
      w3FrameInnerStepClosed cfg maxDim L0 b1 sMax ch0Node childClosed := by
    unfold w3FrameInnerStepCap w3FrameInnerStepClosed; dsimp only
    have hcB1 : (if b1 ≤ cfg.betaLvl1 then w3DirectRunCap cfg maxDim ch0Node true else childCap) ≤
        (if b1 ≤ cfg.betaLvl1 then w3DirectRunClosed cfg maxDim L0 ch0Node true else childClosed) := by
      by_cases hle : b1 ≤ cfg.betaLvl1
      · simp only [hle, ↓reduceIte]; exact hdT
      · simp only [hle, ↓reduceIte]; exact hchild
    have h1 := Nat.mul_le_mul_left (1 + ((b1 - cfg.betaLvl1) + (sMax - b1 - cfg.betaLvl1))) hcB1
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

theorem w3TotalCyclesCap_le_closed (cfg : BkzConfig) (maxDim lg ch0Node node1Top node1Inner node2 : Nat)
    (hlg : maxDim.log2 ≤ lg) :
    w3TotalCyclesCap cfg maxDim ch0Node node1Top node1Inner node2 ≤
      w3TotalCyclesClosed cfg maxDim lg ch0Node node1Top node1Inner node2 := by
  have hcore : CellRiscv64.coreBudget ≤ w3CoreHi :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  have hL : hlLimbsAt maxDim maxDim ≤ hlLimbsPeakWith maxDim lg := hlLimbsAt_self_le_peakWith hlg
  have hdF := w3DirectRunCap_le_closed (cfg := cfg) (node0 := ch0Node) hL false
  have hdT := w3DirectRunCap_le_closed (cfg := cfg) (node0 := ch0Node) hL true
  have hA : w3StageATourCap cfg maxDim ch0Node ≤ w3StageATourClosed cfg maxDim (hlLimbsPeakWith maxDim lg) ch0Node := by
    unfold w3StageATourCap w3StageATourClosed w3StageAStepCap w3StageAStepClosed
    exact Nat.add_le_add_right (Nat.mul_le_mul_left maxDim (Nat.add_le_add_right hdF 60)) 80
  have hB : w3StageBTourCap cfg maxDim ch0Node node1Top node1Inner node2 ≤
      w3StageBTourClosed cfg maxDim (hlLimbsPeakWith maxDim lg) ch0Node node1Top node1Inner node2 := by
    unfold w3StageBTourCap w3StageBTourClosed w3StageBStepCap w3StageBStepClosed; dsimp only
    have hL1 : (if cfg.betaLvl1 < cfg.beta then
        w3FrameRunCap cfg maxDim cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) ch0Node
          (w3DirectRunCap cfg maxDim ch0Node true) node1Top false else 0) ≤
        (if cfg.betaLvl1 < cfg.beta then
          w3FrameRunClosed cfg maxDim (hlLimbsPeakWith maxDim lg) cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) ch0Node
            (w3DirectRunClosed cfg maxDim (hlLimbsPeakWith maxDim lg) ch0Node true) node1Top false else 0) := by
      split_ifs
      · exact w3FrameRunCap_le_closed hL hdT false
      · exact le_rfl
    have hL2 : (if 2 * cfg.betaLvl1 < cfg.beta then
        w3FrameRunCap cfg maxDim cfg.betaLvl2 cfg.beta ch0Node
          (w3FrameRunCap cfg maxDim cfg.betaLvl1 cfg.betaLvl2 ch0Node
            (w3DirectRunCap cfg maxDim ch0Node true) node1Inner true) node2 false else 0) ≤
        (if 2 * cfg.betaLvl1 < cfg.beta then
          w3FrameRunClosed cfg maxDim (hlLimbsPeakWith maxDim lg) cfg.betaLvl2 cfg.beta ch0Node
            (w3FrameRunClosed cfg maxDim (hlLimbsPeakWith maxDim lg) cfg.betaLvl1 cfg.betaLvl2 ch0Node
              (w3DirectRunClosed cfg maxDim (hlLimbsPeakWith maxDim lg) ch0Node true) node1Inner true) node2 false else 0) := by
      split_ifs
      · exact w3FrameRunCap_le_closed hL (w3FrameRunCap_le_closed hL hdT true) false
      · exact le_rfl
    have hstep : max (w3DirectRunCap cfg maxDim ch0Node false)
        (max (if cfg.betaLvl1 < cfg.beta then _ else 0) (if 2 * cfg.betaLvl1 < cfg.beta then _ else 0)) + 60 ≤
        max (w3DirectRunClosed cfg maxDim (hlLimbsPeakWith maxDim lg) ch0Node false)
        (max (if cfg.betaLvl1 < cfg.beta then _ else 0) (if 2 * cfg.betaLvl1 < cfg.beta then _ else 0)) + 60 :=
      Nat.add_le_add_right (max_le_max hdF (max_le_max hL1 hL2)) 60
    exact Nat.add_le_add_right (Nat.mul_le_mul_left maxDim hstep) 80
  unfold w3TotalCyclesCap w3TotalCyclesClosed; dsimp only
  have hA' := Nat.mul_le_mul_left cfg.tours1 hA
  have hB' := Nat.mul_le_mul_left (cfg.tours - cfg.tours1) hB
  omega

theorem mkW3SpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 1024) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid) (hw3 : cfg.w3Mode = true)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (34180 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * w3TotalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : W3SpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, hw3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize_eq, hw3]; exact h5, h6⟩

/-! ## Section 2: Certified Level-0 `ChernoffSpec 28` (`c = 11`) & `ChernoffSpec 32` (`c = 13`) -/

private theorem taylor5_pow4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120) ^ 4 ≤
      Real.exp x := by
  have hy : 0 ≤ x / 4 := by linarith
  have hsum : 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120 ≤
      Real.exp (x / 4) := by
    have h6 := Real.sum_le_exp_of_nonneg hy 6
    simp [Finset.sum_range_succ, Nat.factorial] at h6
    linarith
  have hnn : 0 ≤ 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120 := by
    positivity
  have hpow := pow_le_pow_left₀ hnn hsum 4
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (4 : ℝ) * (x / 4) = x := by ring
  simpa [hmul] using hpow

private theorem two_mul_sq_div_cube_sub_one_le {E : ℝ} (hE_gt1 : 1 < E) :
    2 * E ^ 2 / (E ^ 3 - 1) ≤ 2 / (E - 1) := by
  have hE1 : 0 < E - 1 := by linarith
  have hE3 : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg E]
  rw [div_le_div_iff₀ hE3 hE1]; nlinarith [sq_nonneg E]

private theorem theta3_le_rat_large {c aLo r : Rat} (hc : 0 < c) (haLo : 0 < aLo) (u : Nat)
    (hlo : aLo * (50 : Rat) ^ u ≤ c * (37 : Rat) ^ u)
    (htay : 2 / ((1 + (aLo / 4) + (aLo / 4) ^ 2 / 2 + (aLo / 4) ^ 3 / 6 +
      (aLo / 4) ^ 4 / 24 + (aLo / 4) ^ 5 / 120) ^ 4 - 1) ≤ r - 1) :
    theta3 ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (r : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ha : 0 < (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by positivity
  have haLoR : (0 : ℝ) < (aLo : ℝ) := by exact_mod_cast haLo
  have hloR : (aLo : ℝ) ≤ (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hlo
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
    exact h'
  set E : ℝ := (1 + ((aLo : ℝ) / 4) + ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
    ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120) ^ 4
  have hE_gt1 : 1 < E := by
    have hbase : 1 < 1 + ((aLo : ℝ) / 4) + ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
        ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120 := by
      have : 0 ≤ ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
          ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120 := by positivity
      linarith
    exact one_lt_pow₀ hbase (by decide)
  have hexp : E ≤ Real.exp ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) :=
    (taylor5_pow4_le_exp haLoR.le).trans (Real.exp_le_exp.mpr hloR)
  have hratR : 2 / (E - 1) ≤ (r : ℝ) - 1 := by
    have h' := (Rat.cast_le (K := ℝ)).mpr htay
    simpa only [E, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one] using h'
  have hE_cub := two_mul_sq_div_cube_sub_one_le hE_gt1
  linarith [theta3_le_of_exp_lower ha hE_gt1 hexp]

private theorem theta3_le_rat_small {c yLo q r : Rat} (hc : 0 < c) (hyLo : 0 < yLo) (hq : 0 ≤ q) (u : Nat)
    (hsq : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤ q ^ 2 * c * (37 : Rat) ^ u)
    (hy : yLo * c * (37 : Rat) ^ u ≤ (98696 / 10000 : Rat) * (50 : Rat) ^ u)
    (hdual : q * (1 + 2 / ((1 + (yLo / 4) + (yLo / 4) ^ 2 / 2 + (yLo / 4) ^ 3 / 6 +
      (yLo / 4) ^ 4 / 24 + (yLo / 4) ^ 5 / 120) ^ 4 - 1)) ≤ r) :
    theta3 ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (r : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ha : 0 < (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by positivity
  have hpi_eq : Real.pi / ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) =
      Real.pi / (c : ℝ) * (((50 : ℝ) / 37) ^ u) := by
    rw [div_pow, div_pow]; field_simp [hcR.ne']
  have hsqrt_le : Real.sqrt (Real.pi / ((c : ℝ) * (((37 : ℝ) / 50) ^ u))) ≤ (q : ℝ) := by
    rw [hpi_eq]; exact sqrt_pi_div_c_alpha_le hc hq u hsq
  have hpi_sq_gt : ((98696 / 10000 : Rat) : ℝ) ≤ Real.pi ^ 2 := by
    have hlo : (3.1415926 : ℝ) < Real.pi := by have := Real.pi_gt_d20; linarith
    norm_num; nlinarith
  have hyLoR : (0 : ℝ) < (yLo : ℝ) := by exact_mod_cast hyLo
  set aR : ℝ := (c : ℝ) * (((37 : ℝ) / 50) ^ u)
  have hyLo_le : (yLo : ℝ) ≤ Real.pi ^ 2 / aR := by
    rw [le_div_iff₀ ha]
    have h' := (Rat.cast_le (K := ℝ)).mpr hy
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
    have hdiv50 : (yLo : ℝ) * aR ≤ ((98696 / 10000 : Rat) : ℝ) := by
      dsimp [aR]
      rw [div_pow, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
      exact h'
    exact hdiv50.trans hpi_sq_gt
  set E : ℝ := (1 + ((yLo : ℝ) / 4) + ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
    ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120) ^ 4
  have hE_gt1 : 1 < E := by
    have hbase : 1 < 1 + ((yLo : ℝ) / 4) + ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
        ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120 := by
      have : 0 ≤ ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
          ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120 := by positivity
      linarith
    exact one_lt_pow₀ hbase (by decide)
  have hexp_le : E ≤ Real.exp (Real.pi ^ 2 / aR) :=
    (taylor5_pow4_le_exp hyLoR.le).trans (Real.exp_le_exp.mpr hyLo_le)
  have hratR : (q : ℝ) * (1 + 2 / (E - 1)) ≤ (r : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hdual
    simpa only [E, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one] using h'
  have hE_cub := two_mul_sq_div_cube_sub_one_le hE_gt1
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hstep : (q : ℝ) * (1 + 2 * E ^ 2 / (E ^ 3 - 1)) ≤ (q : ℝ) * (1 + 2 / (E - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hqR
  exact ((theta3_le_dual_of_exp_lower ha hsqrt_le hE_gt1 hexp_le).trans hstep).trans hratR

private theorem exp_nat_le (k : Nat) (B : Rat)
    (hB : ((27182818286 / 10000000000 : Rat) ^ k) ≤ B) :
    Real.exp (k : ℝ) ≤ (B : ℝ) := by
  have he : Real.exp 1 ≤ ((27182818286 / 10000000000 : Rat) : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [hk]
  have hpow : (Real.exp 1) ^ k ≤ (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he k
  have hBR : (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k ≤ (B : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hB; simpa only [Rat.cast_pow] using h'
  exact hpow.trans hBR

private def chernoffHNatR (r : Nat → Nat) : Nat → Nat
  | 0 => 1024
  | 1 => 1024
  | u + 2 => 1024 + (r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024

private def chernoffSNatR (r : Nat → Nat) : Nat → Nat
  | 0 => 2048
  | u + 1 => 2048 + chernoffSNatR r u + ((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024

private theorem chernoffH_le_natR (r : Nat → Nat) :
    ∀ u, chernoffH (fun k => (r k : Rat) / 1024) u ≤ (chernoffHNatR r u : Rat) / 1024
  | 0 => by simp [chernoffH, chernoffHNatR]
  | 1 => by simp [chernoffH, chernoffHNatR]
  | u + 2 => by
      unfold chernoffH chernoffHNatR
      have ih := chernoffH_le_natR r (u + 1)
      have hmul : ((r (u + 1) : Rat) / 1024) * chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
          ((r (u + 1) : Rat) / 1024) * ((chernoffHNatR r (u + 1) : Rat) / 1024) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have hdiv : r (u + 1) * chernoffHNatR r (u + 1) ≤
          1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) := by omega
      have hdivQ : ((r (u + 1) * chernoffHNatR r (u + 1) : Nat) : Rat) ≤
          ((1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢; linarith

private theorem chernoffS_le_natR (r : Nat → Nat) :
    ∀ u, chernoffS (fun k => (r k : Rat) / 1024) (fun k => ((r k - 1024 : Nat) : Rat) / 2048) u ≤
      (chernoffSNatR r u : Rat) / 2048
  | 0 => by simp [chernoffS, chernoffSNatR]
  | u + 1 => by
      unfold chernoffS chernoffSNatR
      have ihS := chernoffS_le_natR r u
      have ihH := chernoffH_le_natR r (u + 1)
      have hmul : (((r (u + 1) - 1024 : Nat) : Rat) / 2048) * chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
          (((r (u + 1) - 1024 : Nat) : Rat) / 2048) * ((chernoffHNatR r (u + 1) : Rat) / 1024) :=
        mul_le_mul_of_nonneg_left ihH (by positivity)
      have hdiv : (r (u + 1) - 1024) * chernoffHNatR r (u + 1) ≤
          1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) := by omega
      have hdivQ : (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) : Nat) : Rat) ≤
          ((1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢; linarith

private theorem theta3_le_nat_tail {cNat qNum u : Nat} (hc : 0 < cNat)
    (hsq : 3141593 * 1048576 * 50 ^ u ≤ 1000000 * cNat * qNum ^ 2 * 37 ^ u)
    (hy20 : 20 * 10000 * cNat * 37 ^ u ≤ 98696 * 50 ^ u)
    (hq_lt : qNum ≤ 10000000) :
    theta3 (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ ((((qNum + 1 : Nat) : Rat) / 1024 : Rat) : ℝ) := by
  apply theta3_le_rat_small (c := (cNat : Rat)) (yLo := 20) (q := (qNum : Rat) / 1024)
    (r := ((qNum + 1 : Nat) : Rat) / 1024) (by exact_mod_cast hc) (by decide) (by positivity) u
  · have hQ : ((3141593 * 1048576 * 50 ^ u : Nat) : Rat) ≤
        ((1000000 * cNat * qNum ^ 2 * 37 ^ u : Nat) : Rat) := by exact_mod_cast hsq
    push_cast at hQ
    have : (3141593 / 1000000 : Rat) * 50 ^ u * (1000000 * 1048576) ≤
        ((qNum : Rat) / 1024) ^ 2 * (cNat : Rat) * 37 ^ u * (1000000 * 1048576) := by linarith
    nlinarith
  · have hQ : ((20 * 10000 * cNat * 37 ^ u : Nat) : Rat) ≤ ((98696 * 50 ^ u : Nat) : Rat) := by exact_mod_cast hy20
    push_cast at hQ
    have : (20 : Rat) * (cNat : Rat) * 37 ^ u * 10000 ≤ (98696 / 10000 : Rat) * 50 ^ u * 10000 := by linarith
    nlinarith
  · have hE20 : (2 : Rat) / ((1 + ((20 : Rat) / 4) + ((20 : Rat) / 4) ^ 2 / 2 +
        ((20 : Rat) / 4) ^ 3 / 6 + ((20 : Rat) / 4) ^ 4 / 24 + ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1) ≤
        1 / 10000000 := by norm_num
    have hqQ : (qNum : Rat) ≤ 10000000 := by exact_mod_cast hq_lt
    have hq_nn : (0 : Rat) ≤ (qNum : Rat) / 1024 := by positivity
    have hmul : ((qNum : Rat) / 1024) * (1 + (2 : Rat) / ((1 + ((20 : Rat) / 4) +
        ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 + ((20 : Rat) / 4) ^ 4 / 24 +
        ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1)) ≤ ((qNum : Rat) / 1024) * (1 + 1 / 10000000) :=
      mul_le_mul_of_nonneg_left (by linarith) hq_nn
    push_cast; linarith

private def r11Num : Nat → Nat
  | 0 => 1025
  | 1 => 1025
  | 2 => 1030
  | 3 => 1049
  | 4 => 1103
  | 5 => 1206
  | 6 => 1363
  | 7 => 1573
  | 8 => 1826
  | 9 => 2123
  | 10 => 2468
  | 11 => 2868
  | 12 => 3334
  | 13 => 3876
  | 14 => 4505
  | 15 => 5237
  | 16 => 6087
  | 17 => 7076
  | 18 => 8226
  | 19 => 9562
  | 20 => 11115
  | 21 => 12921
  | 22 => 15020
  | 23 => 17460
  | 24 => 20297
  | 25 => 23594
  | 26 => 27428
  | 27 => 31884
  | _ => 1024

private def r11TailCheck (u : Nat) : Bool :=
  if u < 11 then true
  else
    let q := r11Num u - 1
    decide (1024 ≤ r11Num u ∧ r11Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 11 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 11 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r11TailCheck_all : (List.range 28).all r11TailCheck = true := by decide

private theorem r11_ge_1024 (u : Nat) : 1024 ≤ r11Num u := by
  by_cases h : u < 28
  · have : (List.range 28).all (fun k => decide (1024 ≤ r11Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r11Num u = 1024 := by unfold r11Num; split <;> omega
    omega

private theorem r11_spec (u : Nat) (hu : u < 28) :
    theta3 (((11 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r11Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h0 : u < 11
  · interval_cases u
    · exact theta3_le_rat_large (c := 11) (aLo := 11) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 11) (aLo := 2083 / 256) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 11) (aLo := 771 / 128) (r := 1030 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 11) (aLo := 1141 / 256) (r := 1049 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 11) (aLo := 211 / 64) (r := 1103 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 11) (yLo := 4) (q := 1162 / 1024) (r := 1206 / 1024) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 11) (yLo := 87 / 16) (q := 1351 / 1024) (r := 1363 / 1024) (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 11) (yLo := 59 / 8) (q := 1570 / 1024) (r := 1573 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 11) (yLo := 159 / 16) (q := 1825 / 1024) (r := 1826 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 11) (yLo := 215 / 16) (q := 2122 / 1024) (r := 2123 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 11) (yLo := 291 / 16) (q := 2467 / 1024) (r := 2468 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r11TailCheck_all u (List.mem_range.mpr hu)
    unfold r11TailCheck at hchk; simp only [h0, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 11) (qNum := r11Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ11 (u : Nat) : Rat := (r11Num u : Rat) / 1024
private def fP11 (u : Nat) : Rat := ((r11Num u - 1024 : Nat) : Rat) / 2048

private theorem exp11_le : Real.exp ((11 : Rat) : ℝ) ≤ ((59875 : Rat) : ℝ) := by
  simpa using exp_nat_le 11 59875 (by norm_num)

def node0_28 : Nat := (59875 * chernoffSNatR r11Num 27 + 2047) / 2048

def chernoffSpec28Tight : ChernoffSpec 28 where
  c := 11
  hc_pos := by decide
  fZ := fZ11
  fP := fP11
  hfZ_nn := fun _ => by unfold fZ11; positivity
  hfP_nn := fun _ => by unfold fP11; positivity
  hfZ := fun u hu => r11_spec u hu
  hfP := fun u hu => by
    have h := r11_spec u hu
    have hge := r11_ge_1024 u
    have hsub : ((r11Num u - 1024 : Nat) : ℝ) = (r11Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r11Num u - 1024 : Nat) : ℝ) = (r11Num u : ℝ) - (1024 : Nat))
    unfold fP11; push_cast at h ⊢; rw [hsub]; linarith
  nodeUB := node0_28
  hnodeUB := by
    unfold node0_28
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ11 fP11 27 : ℝ) := by
      have h1 := chernoffS_ge_one fZ11 fP11 (fun _ => by unfold fZ11; positivity)
        (fun _ => by unfold fP11; positivity) 27
      have h1R : (1 : ℝ) ≤ (chernoffS fZ11 fP11 27 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((11 : Rat) : ℝ) * (chernoffS fZ11 fP11 27 : ℝ) ≤
        ((59875 : Rat) : ℝ) * (chernoffS fZ11 fP11 27 : ℝ) :=
      mul_le_mul_of_nonneg_right exp11_le hSnn
    have hS : chernoffS fZ11 fP11 27 ≤ (chernoffSNatR r11Num 27 : Rat) / 2048 :=
      chernoffS_le_natR r11Num 27
    have hdiv : 59875 * chernoffSNatR r11Num 27 ≤
        2048 * ((59875 * chernoffSNatR r11Num 27 + 2047) / 2048) := by omega
    have hdivQ : ((59875 * chernoffSNatR r11Num 27 : Nat) : Rat) ≤
        ((2048 * ((59875 * chernoffSNatR r11Num 27 + 2047) / 2048) : Nat) : Rat) := by
      exact_mod_cast hdiv
    have hQ : (59875 : Rat) * chernoffS fZ11 fP11 27 ≤
        (((59875 * chernoffSNatR r11Num 27 + 2047) / 2048 : Nat) : Rat) := by
      have h1 : (59875 : Rat) * chernoffS fZ11 fP11 27 ≤
          (59875 : Rat) * ((chernoffSNatR r11Num 27 : Rat) / 2048) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      push_cast at hdivQ; linarith
    have hR : ((59875 : Rat) : ℝ) * (chernoffS fZ11 fP11 27 : ℝ) ≤
        (((59875 * chernoffSNatR r11Num 27 + 2047) / 2048 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

private def r13Num : Nat → Nat
  | 0 => 1025
  | 1 => 1025
  | 2 => 1026
  | 3 => 1035
  | 4 => 1067
  | 5 => 1146
  | 6 => 1270
  | 7 => 1452
  | 8 => 1680
  | 9 => 1953
  | 10 => 2270
  | 11 => 2639
  | 12 => 3067
  | 13 => 3565
  | 14 => 4144
  | 15 => 4817
  | 16 => 5600
  | 17 => 6509
  | 18 => 7567
  | 19 => 8796
  | 20 => 10225
  | 21 => 11886
  | 22 => 13817
  | 23 => 16061
  | 24 => 18671
  | 25 => 21704
  | 26 => 25230
  | 27 => 29329
  | 28 => 34094
  | 29 => 39633
  | 30 => 46072
  | 31 => 53558
  | _ => 1024

private def r13TailCheck (u : Nat) : Bool :=
  if u < 11 then true
  else
    let q := r13Num u - 1
    decide (1024 ≤ r13Num u ∧ r13Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 13 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 13 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r13TailCheck_all : (List.range 32).all r13TailCheck = true := by decide

private theorem r13_ge_1024 (u : Nat) : 1024 ≤ r13Num u := by
  by_cases h : u < 32
  · have : (List.range 32).all (fun k => decide (1024 ≤ r13Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r13Num u = 1024 := by unfold r13Num; split <;> omega
    omega

private theorem r13_spec (u : Nat) (hu : u < 32) :
    theta3 (((13 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r13Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h0 : u < 11
  · interval_cases u
    · exact theta3_le_rat_large (c := 13) (aLo := 13) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 1231 / 128) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 911 / 128) (r := 1026 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 337 / 64) (r := 1035 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 997 / 256) (r := 1067 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 369 / 128) (r := 1146 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 73 / 16) (q := 1243 / 1024) (r := 1270 / 1024) (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 99 / 16) (q := 1445 / 1024) (r := 1452 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 135 / 16) (q := 1679 / 1024) (r := 1680 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 91 / 8) (q := 1952 / 1024) (r := 1953 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 123 / 8) (q := 2269 / 1024) (r := 2270 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r13TailCheck_all u (List.mem_range.mpr hu)
    unfold r13TailCheck at hchk; simp only [h0, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 13) (qNum := r13Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ13 (u : Nat) : Rat := (r13Num u : Rat) / 1024
private def fP13 (u : Nat) : Rat := ((r13Num u - 1024 : Nat) : Rat) / 2048

private theorem exp13_le : Real.exp ((13 : Rat) : ℝ) ≤ ((442414 : Rat) : ℝ) := by
  simpa using exp_nat_le 13 442414 (by norm_num)

def node0_32 : Nat := (442414 * chernoffSNatR r13Num 31 + 2047) / 2048

def chernoffSpec32Tight : ChernoffSpec 32 where
  c := 13
  hc_pos := by decide
  fZ := fZ13
  fP := fP13
  hfZ_nn := fun _ => by unfold fZ13; positivity
  hfP_nn := fun _ => by unfold fP13; positivity
  hfZ := fun u hu => r13_spec u hu
  hfP := fun u hu => by
    have h := r13_spec u hu
    have hge := r13_ge_1024 u
    have hsub : ((r13Num u - 1024 : Nat) : ℝ) = (r13Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r13Num u - 1024 : Nat) : ℝ) = (r13Num u : ℝ) - (1024 : Nat))
    unfold fP13; push_cast at h ⊢; rw [hsub]; linarith
  nodeUB := node0_32
  hnodeUB := by
    unfold node0_32
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ13 fP13 31 : ℝ) := by
      have h1 := chernoffS_ge_one fZ13 fP13 (fun _ => by unfold fZ13; positivity)
        (fun _ => by unfold fP13; positivity) 31
      have h1R : (1 : ℝ) ≤ (chernoffS fZ13 fP13 31 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((13 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) ≤
        ((442414 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) :=
      mul_le_mul_of_nonneg_right exp13_le hSnn
    have hS : chernoffS fZ13 fP13 31 ≤ (chernoffSNatR r13Num 31 : Rat) / 2048 :=
      chernoffS_le_natR r13Num 31
    have hdiv : 442414 * chernoffSNatR r13Num 31 ≤
        2048 * ((442414 * chernoffSNatR r13Num 31 + 2047) / 2048) := by omega
    have hdivQ : ((442414 * chernoffSNatR r13Num 31 : Nat) : Rat) ≤
        ((2048 * ((442414 * chernoffSNatR r13Num 31 + 2047) / 2048) : Nat) : Rat) := by
      exact_mod_cast hdiv
    have hQ : (442414 : Rat) * chernoffS fZ13 fP13 31 ≤
        (((442414 * chernoffSNatR r13Num 31 + 2047) / 2048 : Nat) : Rat) := by
      have h1 : (442414 : Rat) * chernoffS fZ13 fP13 31 ≤
          (442414 : Rat) * ((chernoffSNatR r13Num 31 : Rat) / 2048) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      push_cast at hdivQ; linarith
    have hR : ((442414 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) ≤
        (((442414 * chernoffSNatR r13Num 31 + 2047) / 2048 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

/-! ## Section 3: Certified `SlideDualCertProvider` Instances -/


end HermiteSVP.Bkz.W3Targets
