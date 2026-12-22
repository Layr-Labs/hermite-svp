import Submission.Bkz.BkzW3CoroutineBase

/-!
# Wave-3 Recursive `SlideDual` / `DualSlide` Frame Coroutine & Master Theorem (`Sections 3–4`)

Continuation of `Submission.Bkz.BkzW3CoroutineBase`:
- **Section 3**: Parametric `SlideDual` / `DualSlide` frame coroutine (`w3_frame_run_at`,
  `w3_level1_solve_at`, `w3_level2_solve_at`) via Barrier Domino Induction.
- **Section 4**: Progressive outer loop (`0 ≤ cfg.tours1 < cfg.tours`), `w3_execute_at`,
  and `w3_prefix_certificate`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.W3Coroutine

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution HermiteSVP.Bkz.Chernoff
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.DualEnumModel HermiteSVP.Bkz.DualSvp
open HermiteSVP.Bkz.DualInsert
open HermiteSVP.Bkz.W2Global HermiteSVP.Bkz.W2GlobalBlocks HermiteSVP.Bkz.W2GlobalCoroutine
open HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3DualModel
open HermiteSVP.Bkz.W3DualPrep HermiteSVP.Bkz.W3DualInsert HermiteSVP.Bkz.W3ControlBlocks
open HermiteSVP.Bkz.W3MathBridge

/-- Cycle caps for ONE inner frame pass, ONE full frame pass (inner loop + trim + final direct),
and ONE complete frame run (`rep ∈ {false, true}`). -/
def w3FrameInnerStepCap (cfg : BkzConfig) (maxDim b1 sMax ch0Node childFrameTrueCap : Nat) : Nat :=
  let L := hlLimbsAt maxDim maxDim
  let dT := w3DirectRunCap cfg maxDim ch0Node true
  let dF := w3DirectRunCap cfg maxDim ch0Node false
  let cB1 := if b1 ≤ cfg.betaLvl1 then dT else childFrameTrueCap
  let nBig := (b1 - cfg.betaLvl1) + (sMax - b1 - cfg.betaLvl1)
  (1 + nBig) * cB1 + (sMax - b1 + cfg.betaLvl1) * dT + dF + (sMax + 2) * (95 * L + 800)

def w3FramePassCap (cfg : BkzConfig) (maxDim b1 sMax ch0Node childFrameTrueCap nodeFinal : Nat) : Nat :=
  let L := hlLimbsAt maxDim maxDim
  (hlResetFuel3 maxDim + 1) * w3FrameInnerStepCap cfg maxDim b1 sMax ch0Node childFrameTrueCap +
  sMax * (28 * L * L + 130 * L + 380) + 100 +
  w3DirectStepCap cfg maxDim maxDim nodeFinal + 100

def w3FrameRunCap (cfg : BkzConfig) (maxDim b1 sMax ch0Node childFrameTrueCap nodeFinal : Nat) (rep : Bool) : Nat :=
  (if rep then hlResetFuel1 maxDim + 1 else 1) *
    w3FramePassCap cfg maxDim b1 sMax ch0Node childFrameTrueCap nodeFinal + 120

/-- Parametric child-solver interface used inside a frame at stack depth `spFrame ∈ {1, 2}`:
handles every sub-block `subStop - subBase ≤ b1` with `rep = true` (Phases 0, 1, 2). -/
structure W3ChildRunner {maxDim S a b p k : Nat} (cfg : BkzConfig) (basis : Basis k)
    (spFrame b1 ch0Node childFrameTrueCap : Nat) : Prop where
  run : ∀ (subBase subStop outerPos : Nat) (subMode och0 : Bool)
      (hpos : subBase + 2 ≤ subStop) (hstop : subStop ≤ k) (hle : subStop - subBase ≤ b1)
      (hop : outerPos < 2 ^ 63) (b0 : Hex.Matrix Int k k) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word),
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
        live w3Live cells w3Cells words w3Words →
      s0.pc = pcAt IDX_W3_LAUNCH_SUB →
      s0.getReg .x21 = BitVec.ofNat 64 subBase →
      s0.getReg .x22 = BitVec.ofNat 64 subStop →
      s0.getReg .x23 = BitVec.ofNat 64 (if subMode then 1 else 0) →
      s0.getReg .x24 = BitVec.ofNat 64 1 →
      w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 spFrame →
      w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos →
      w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) →
      ∃ (b1' : Hex.Matrix Int k k) (och1 lastCh : Bool) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ (if subStop - subBase ≤ cfg.betaLvl1 then w3DirectRunCap cfg maxDim ch0Node true else childFrameTrueCap) ∧
        cycles ≤ (if subStop - subBase ≤ cfg.betaLvl1 then w3DirectRunCap cfg maxDim ch0Node true else childFrameTrueCap) ∧
        t.pc = pcAt IDX_W3_FRAME_STEP ∧
        W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1' t
          live' w3Live' cells' w3Cells' words' w3Words' ∧
        W3SubWordsFrame spFrame w3Words w3Words' ∧
        W3SubCellsFrame spFrame w3Live w3Live' w3Cells w3Cells' ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
        w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        W3SubRel subBase subStop hpos hstop subMode true och0 och1 lastCh b0 b1'

/-- Helper: preserve `HasW3Frame w (sp - 1) fr` across `W3SubWordsFrame sp w w'`. -/
theorem hasW3Frame_of_subWordsFrame {sp : Nat} (hsp1 : 1 ≤ sp) {fr : W3Frame}
    {w0 w1 : W3Word → Word} (hFr : HasW3Frame w0 (sp - 1) fr) (hwf : W3SubWordsFrame sp w0 w1) :
    HasW3Frame w1 (sp - 1) fr := by
  have hlt : sp - 1 < sp := by omega
  have hf := fun f (hf' : f < 8) => hwf.2.2 (sp - 1) hlt f hf'
  exact ⟨(hf 0 (by decide)).trans hFr.1, (hf 1 (by decide)).trans hFr.2.1,
    (hf 2 (by decide)).trans hFr.2.2.1, (hf 3 (by decide)).trans hFr.2.2.2.1,
    (hf 4 (by decide)).trans hFr.2.2.2.2.1, (hf 5 (by decide)).trans hFr.2.2.2.2.2.1,
    (hf 6 (by decide)).trans hFr.2.2.2.2.2.2.1, (hf 7 (by decide)).trans hFr.2.2.2.2.2.2.2⟩

/-- Helper: execute `blk44_frameStep_boundary_at` and translate `dropped : Bool` into either
a strict `(99/100)` drop of `D[base] * D[cut] * D[stop]` (at `IDX_W3_FRAME_START`) OR exact
`D'[r] = D[r] ∧ PrefixSpanEq` at all three of `{base, cut, stop}` (at `pcAt 7859`)! -/
theorem w3_frame_boundary_check_at {maxDim S a b p k sp : Nat} {cfg : BkzConfig}
    (fr : W3Frame)
    (hs : W3SpaceOk maxDim cfg S a b)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hph : fr.phase < 4)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1 : fr.b1 < fr.stop - fr.base) (hstop : fr.stop ≤ k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (bStart bPrev bCur : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bCur s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_FRAME_STEP)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hFr : HasW3Frame w3Words (sp - 1) fr)
    (hLiveSd : ∀ j < 3, w3Live ⟨.w3SavedDet, 3 * (sp - 1) + j⟩)
    (hStartInd : bStart.independent)
    (hStartL : ∀ r (hr : r ≤ fr.stop),
      Hex.GramSchmidt.Int.gramDet bStart r (by omega) < 2 ^ (32 * hlLimbsAt maxDim maxDim))
    (hSd0 : w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr.base (by omega) : Int))
    (hSd1 : w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ =
      (Hex.GramSchmidt.Int.gramDet bStart (if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1) (by split_ifs <;> omega) : Int))
    (hSd2 : w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr.stop hstop : Int))
    (hPrevEq : Hex.GramSchmidt.Int.gramDet bPrev fr.base (by omega) = Hex.GramSchmidt.Int.gramDet bStart fr.base (by omega) ∧
      Hex.GramSchmidt.Int.gramDet bPrev (if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1) (by split_ifs <;> omega) =
        Hex.GramSchmidt.Int.gramDet bStart (if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1) (by split_ifs <;> omega) ∧
      Hex.GramSchmidt.Int.gramDet bPrev fr.stop hstop = Hex.GramSchmidt.Int.gramDet bStart fr.stop hstop)
    (hSodB : SpanOrDrop99 bPrev bCur fr.base (by omega))
    (hSodC : SpanOrDrop99 bPrev bCur (if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1) (by split_ifs <;> omega))
    (hSodS : SpanOrDrop99 bPrev bCur fr.stop hstop) :
    let cut := if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1
    let L := hlLimbsAt maxDim maxDim
    ∃ (dropped : Bool) (t : State) (steps cycles : Nat) (cells' : AnyCell → Int),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ 95 * L + 600 ∧ cycles ≤ 95 * L + 600 ∧
      t.pc = pcAt (if dropped then IDX_W3_FRAME_START else 7859) ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bCur t
        live w3Live cells' w3Cells words w3Words ∧
      (dropped = true →
        100 * (Hex.GramSchmidt.Int.gramDet bCur fr.base (by omega) *
               Hex.GramSchmidt.Int.gramDet bCur cut (by dsimp only [cut]; split_ifs <;> omega) *
               Hex.GramSchmidt.Int.gramDet bCur fr.stop hstop) <
          99 * (Hex.GramSchmidt.Int.gramDet bStart fr.base (by omega) *
                Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) *
                Hex.GramSchmidt.Int.gramDet bStart fr.stop hstop)) ∧
      (dropped = false →
        (Hex.GramSchmidt.Int.gramDet bCur fr.base (by omega) = Hex.GramSchmidt.Int.gramDet bPrev fr.base (by omega) ∧
          PrefixSpanEq bPrev bCur fr.base (by omega)) ∧
        (Hex.GramSchmidt.Int.gramDet bCur cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet bPrev cut (by dsimp only [cut]; split_ifs <;> omega) ∧
          PrefixSpanEq bPrev bCur cut (by dsimp only [cut]; split_ifs <;> omega)) ∧
        (Hex.GramSchmidt.Int.gramDet bCur fr.stop hstop = Hex.GramSchmidt.Int.gramDet bPrev fr.stop hstop ∧
          PrefixSpanEq bPrev bCur fr.stop hstop)) := by
  intro cut L
  have hm1 : 1 ≤ maxDim := by omega
  have hLpos : 0 < L := hlLimbsAt_pos maxDim maxDim
  have hLle : L ≤ detLimbBound cfg :=
    le_trans (Nat.le_add_right _ 2) (hlLimbsAt_add_two_le_det hm1 hs.maxDim_le le_rfl hs.dim_le_cfg)
  obtain ⟨sSt, hbCur, hB, hR, hV⟩ := core0.nativeState
  have hnat := hasNativeBase_of_nativeView hV core0.constOne
  have hdet_eq : ∀ r (hr : r ≤ k), cells (.base ⟨.determinant, r⟩) = (Hex.GramSchmidt.Int.gramDet bCur r hr : Int) := fun r hr => by
    rw [hnat.det_eq r hr, hB.valid.d_eq r (Nat.lt_succ_of_le hr), hbCur]
  have hdet_lt : ∀ r (hr : r ≤ k), (cells (.base ⟨.determinant, r⟩)).natAbs < 2 ^ (32 * L) := fun r hr => by
    rw [hnat.det_eq r hr]
    have h1 := det_natAbs_lt_hlLimbs hk1 hkp hp le_rfl basis hinput sSt hB (hbCur ▸ hR) (hbCur ▸ core0.fullDet) ⟨r, by omega⟩ hr
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 (w3_hlLimbsAt_mono (hkp.trans hp) le_rfl)))
  have hsd_lt : ∀ (r : Nat) (hr : r ≤ fr.stop),
      ((Hex.GramSchmidt.Int.gramDet bStart r (by omega) : Int)).natAbs < 2 ^ (32 * L) := fun r hr => by
    simpa using hStartL r hr
  obtain ⟨t, st, cy, cells', hc, hst, hcy, hpc, hreal, hbnw, _, hsl, h29, h30⟩ :=
    blk44_frameStep_boundary_at fr hs.cfg_valid hs.w3_on hLpos hLle hsp1 hsp2 hph hmode hb1
      (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) hWSp hFr
      (hLiveSd 0 (by decide)) (hLiveSd 1 (by decide)) (hLiveSd 2 (by decide))
      (hdet_lt fr.base (by omega)) (hdet_lt cut (by dsimp only [cut]; split_ifs <;> omega)) (hdet_lt fr.stop hstop)
      (by rw [hSd0]; exact hsd_lt fr.base (by omega))
      (by rw [hSd1]; exact hsd_lt cut (by dsimp only [cut]; split_ifs <;> omega))
      (by rw [hSd2]; exact hsd_lt fr.stop le_rfl)
      (hs.w3Access hkp hp) s0 hpc0 core0.reg29 core0.realizes
  let dropped : Bool :=
    decide (cells (.base ⟨.determinant, fr.base⟩) < w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩) ||
    decide (cells (.base ⟨.determinant, cut⟩) < w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩) ||
    decide (cells (.base ⟨.determinant, fr.stop⟩) < w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩)
  have hcore' : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bCur t
      live w3Live cells' w3Cells words w3Words :=
    ⟨h29, h30.trans core0.reg30, (hsl 1 (by decide)).trans core0.slotDest, (hsl 2 (by decide)).trans core0.slotDim,
     hreal, ⟨(hbnw _ (by decide)).trans core0.consts.1, (hbnw _ (by decide)).trans core0.consts.2⟩,
     (hbnw constantOne (by decide)).trans core0.constOne,
     ⟨sSt, hbCur, hB, hR, nativeView_of_baseNonWideEq hbnw hV⟩, core0.memLattice, core0.fullDet⟩
  have ⟨hPB, hPC, hPS⟩ := hPrevEq
  change Hex.GramSchmidt.Int.gramDet bPrev cut (by dsimp only [cut]; split_ifs <;> omega) =
    Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) at hPC
  change SpanOrDrop99 bPrev bCur cut (by dsimp only [cut]; split_ifs <;> omega) at hSodC
  refine ⟨dropped, t, st, cy, cells', hc, hst, hcy, hpc, hcore', ?_, ?_⟩
  · intro hdT
    have hlt_or : Hex.GramSchmidt.Int.gramDet bCur fr.base (by omega) < Hex.GramSchmidt.Int.gramDet bStart fr.base (by omega) ∨
        Hex.GramSchmidt.Int.gramDet bCur cut (by dsimp only [cut]; split_ifs <;> omega) < Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ∨
        Hex.GramSchmidt.Int.gramDet bCur fr.stop hstop < Hex.GramSchmidt.Int.gramDet bStart fr.stop hstop := by
      dsimp only [dropped] at hdT
      rw [hdet_eq fr.base (by omega), hdet_eq cut (by dsimp only [cut]; split_ifs <;> omega), hdet_eq fr.stop hstop, hSd0, hSd1, hSd2] at hdT
      simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.cast_lt] at hdT
      rcases hdT with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hdrop_or : 100 * Hex.GramSchmidt.Int.gramDet bCur fr.base (by omega) < 99 * Hex.GramSchmidt.Int.gramDet bStart fr.base (by omega) ∨
        100 * Hex.GramSchmidt.Int.gramDet bCur cut (by dsimp only [cut]; split_ifs <;> omega) < 99 * Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ∨
        100 * Hex.GramSchmidt.Int.gramDet bCur fr.stop hstop < 99 * Hex.GramSchmidt.Int.gramDet bStart fr.stop hstop := by
      rcases hlt_or with h | h | h
      · left; rcases hSodB with ⟨heq, _⟩ | hlt <;> omega
      · right; left; rcases hSodC with ⟨heq, _⟩ | hlt <;> omega
      · right; right; rcases hSodS with ⟨heq, _⟩ | hlt <;> omega
    exact reset_fuel_drop_triple (gramDet_pos_all bStart hStartInd fr.base (by omega))
      (gramDet_pos_all bStart hStartInd cut (by dsimp only [cut]; split_ifs <;> omega)) (gramDet_pos_all bStart hStartInd fr.stop hstop)
      (by have := hSodB.le; omega) (by have := hSodC.le; omega) (by have := hSodS.le; omega) hdrop_or
  · intro hdF
    have hge_all : Hex.GramSchmidt.Int.gramDet bStart fr.base (by omega) ≤ Hex.GramSchmidt.Int.gramDet bCur fr.base (by omega) ∧
        Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ≤ Hex.GramSchmidt.Int.gramDet bCur cut (by dsimp only [cut]; split_ifs <;> omega) ∧
        Hex.GramSchmidt.Int.gramDet bStart fr.stop hstop ≤ Hex.GramSchmidt.Int.gramDet bCur fr.stop hstop := by
      dsimp only [dropped] at hdF
      rw [hdet_eq fr.base (by omega), hdet_eq cut (by dsimp only [cut]; split_ifs <;> omega), hdet_eq fr.stop hstop, hSd0, hSd1, hSd2] at hdF
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Nat.cast_le] at hdF
      exact ⟨hdF.1.1, hdF.1.2, hdF.2⟩
    refine ⟨?_, ?_, ?_⟩
    · exact hSodB.eq_and_span_of_ge (by omega)
    · exact hSodC.eq_and_span_of_ge (by omega)
    · exact hSodS.eq_and_span_of_ge (by omega)

/-- Partial Phase-1 cleanliness invariant (after Phase 0 and all Phase-1 indices `i > kCur`). -/
def W3Phase1Inv {k : Nat} (B : Hex.Matrix Int k k) (mode base stop b1 kCur : Nat) (hstop : stop ≤ k) : Prop :=
  if mode = 0 then
    PrimalClean99 B base (base + b1) ∧
    (∀ i, kCur < i → (hi : i < stop - base) → DualClean99 B (base + b1) (base + i + 1) (by omega))
  else
    DualClean99 B (stop - b1) stop hstop ∧
    (∀ i, kCur < i → i < stop - base → PrimalClean99 B (stop - 1 - i) (stop - b1))

/-- Partial Phase-2 cleanliness invariant (Phase 0 + all Phase-1 + all Phase-2 indices `i > kCur`). -/
def W3Phase2Inv {k : Nat} (B : Hex.Matrix Int k k) (mode base stop b1 kCur : Nat) (hstop : stop ≤ k) : Prop :=
  W3Phase1Inv B mode base stop b1 b1 hstop ∧
  if mode = 0 then
    ∀ i, kCur < i → (hi : i ≤ b1) → (his : i < stop - base) → DualClean99 B (base + 1) (base + i + 1) (by omega)
  else
    ∀ i, kCur < i → i ≤ b1 → PrimalClean99 B (stop - 1 - i) (stop - 1)

/-- **Barrier Domino Step for Phase 1** (`b1 < kCur < stop - base`):
preserves `W3Phase1Inv` and adds index `kCur` when boundaries `{base, cut, stop}` did not drop! -/
theorem w3_domino_phase1_step {k : Nat} (B B' : Hex.Matrix Int k k)
    (hind : B.independent) (hind' : B'.independent)
    (mode base stop b1 kCur : Nat) (hmode : mode = 0 ∨ mode = 1)
    (hb1_2 : 2 ≤ b1) (hk_lo : b1 < kCur) (hk_hi : kCur < stop - base) (hstop : stop ≤ k)
    (hInv : W3Phase1Inv B mode base stop b1 kCur hstop)
    (hEqB : Hex.GramSchmidt.Int.gramDet B' base (by omega) = Hex.GramSchmidt.Int.gramDet B base (by omega) ∧
      PrefixSpanEq B B' base (by omega))
    (hEqC : Hex.GramSchmidt.Int.gramDet B' (if mode = 1 then stop - b1 else base + b1) (by split_ifs <;> omega) =
      Hex.GramSchmidt.Int.gramDet B (if mode = 1 then stop - b1 else base + b1) (by split_ifs <;> omega) ∧
      PrefixSpanEq B B' (if mode = 1 then stop - b1 else base + b1) (by split_ifs <;> omega))
    (hEqS : Hex.GramSchmidt.Int.gramDet B' stop hstop = Hex.GramSchmidt.Int.gramDet B stop hstop ∧
      PrefixSpanEq B B' stop hstop)
    (hOut : ∀ r (hr : r ≤ k),
      (r ≤ (if mode = 0 then base + b1 else stop - 1 - kCur) ∨
        (if mode = 0 then base + kCur + 1 else stop - b1) ≤ r) → SpanOrDrop99 B B' r hr)
    (hNew : if mode = 0 then DualClean99 B' (base + b1) (base + kCur + 1) (by omega)
            else PrimalClean99 B' (stop - 1 - kCur) (stop - b1)) :
    W3Phase1Inv B' mode base stop b1 (kCur - 1) hstop := by
  rcases hmode with rfl | rfl
  · simp only [W3Phase1Inv, ↓reduceIte, Nat.zero_ne_one] at hInv hEqC hOut hNew ⊢
    obtain ⟨hP0, hDhi⟩ := hInv
    have hP0' := (primalClean99_of_prefixSpanEq B B' hind hind' base (base + b1) (by omega) (by omega)
      hP0 hEqB.2 hEqC.2 hEqB.1 (hOut (base + 1) (by omega) (Or.inl (by omega))).le).1
    refine ⟨hP0', fun i hi1 hi2 => ?_⟩
    by_cases hik : i = kCur
    · subst hik; exact hNew
    · have hhi_ge : kCur + 1 ≤ stop - base - 1 := by omega
      have hdom := (w3_domino_dual_descend B B' hind hind' base (base + b1) (kCur + 1) (stop - base - 1)
        (by omega) (by omega) (by omega) hEqC.2
        ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ stop (by omega) hstop (by omega),
                Hex.GramSchmidt.Int.gramDet_subst_val B _ stop (by omega) hstop (by omega)]; exact hEqS.1,
         by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
              intro r₁ r₂ _ _ heq h; subst heq; exact h
            exact hgen stop _ hstop (by omega) (by omega) hEqS.2⟩
        (fun j hj1 hj2 => hDhi j (by omega) (by omega))
        (fun j hj1 hj2 => hOut (base + j) (by omega) (Or.inr (by omega)))).1
      exact hdom i (by omega) (by omega)
  · simp only [W3Phase1Inv, Nat.one_ne_zero, ↓reduceIte] at hInv hEqC hOut hNew ⊢
    obtain ⟨hD0, hPhi⟩ := hInv
    have hD0' := (dualClean99_of_prefixSpanEq B B' hind hind' (stop - b1) stop (by omega) hstop
      hD0 hEqC.2 hEqS.2 hEqS.1 (hOut (stop - 1) (by omega) (Or.inr (by omega))).le).1
    refine ⟨hD0', fun i hi1 hi2 => ?_⟩
    by_cases hik : i = kCur
    · subst hik; exact hNew
    · have hdom := (w3_domino_primal_descend B B' hind hind' stop (stop - b1) (kCur + 1) (stop - base - 1)
        hstop (by omega) (by omega) (by omega) hEqC.2
        ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ base (by omega) (by omega) (by omega),
                Hex.GramSchmidt.Int.gramDet_subst_val B _ base (by omega) (by omega) (by omega)]; exact hEqB.1,
         by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
              intro r₁ r₂ _ _ heq h; subst heq; exact h
            exact hgen base _ (by omega) (by omega) (by omega) hEqB.2⟩
        (fun j hj1 hj2 => hPhi j (by omega) (by omega))
        (fun j hj1 hj2 => hOut (stop - j) (by omega) (Or.inl (by omega)))).1
      exact hdom i (by omega) (by omega)

/-- **Barrier Domino Step for Phase 2** (`2 ≤ kCur ≤ b1`, uniformly covering both `kCur = b1` and `kCur < b1`):
preserves `W3Phase2Inv` and adds index `kCur` when boundaries `{base, cut, stop}` did not drop! -/
theorem w3_domino_phase2_step {k : Nat} (B B' : Hex.Matrix Int k k)
    (hind : B.independent) (hind' : B'.independent)
    (mode base stop b1 kCur : Nat) (hmode : mode = 0 ∨ mode = 1)
    (hb1_2 : 2 ≤ b1) (hb1_lt : b1 < stop - base) (hk_lo : 2 ≤ kCur) (hk_hi : kCur ≤ b1) (hstop : stop ≤ k)
    (hInv : W3Phase2Inv B mode base stop b1 kCur hstop)
    (hEqB : Hex.GramSchmidt.Int.gramDet B' base (by omega) = Hex.GramSchmidt.Int.gramDet B base (by omega) ∧
      PrefixSpanEq B B' base (by omega))
    (hEqC : Hex.GramSchmidt.Int.gramDet B' (if mode = 1 then stop - b1 else base + b1) (by split_ifs <;> omega) =
      Hex.GramSchmidt.Int.gramDet B (if mode = 1 then stop - b1 else base + b1) (by split_ifs <;> omega) ∧
      PrefixSpanEq B B' (if mode = 1 then stop - b1 else base + b1) (by split_ifs <;> omega))
    (hEqS : Hex.GramSchmidt.Int.gramDet B' stop hstop = Hex.GramSchmidt.Int.gramDet B stop hstop ∧
      PrefixSpanEq B B' stop hstop)
    (hOut : ∀ r (hr : r ≤ k),
      (r ≤ (if mode = 0 then base + 1 else stop - 1 - kCur) ∨
        (if mode = 0 then base + kCur + 1 else stop - 1) ≤ r) → SpanOrDrop99 B B' r hr)
    (hNew : if mode = 0 then DualClean99 B' (base + 1) (base + kCur + 1) (by omega)
            else PrimalClean99 B' (stop - 1 - kCur) (stop - 1)) :
    W3Phase2Inv B' mode base stop b1 (kCur - 1) hstop := by
  rcases hmode with rfl | rfl
  · simp only [W3Phase2Inv, W3Phase1Inv, ↓reduceIte, Nat.zero_ne_one] at hInv hEqC hOut hNew ⊢
    obtain ⟨⟨hP0, hD1⟩, hD2⟩ := hInv
    have hP0_step := primalClean99_of_prefixSpanEq B B' hind hind' base (base + b1) (by omega) (by omega)
      hP0 hEqB.2 hEqC.2 hEqB.1 (hOut (base + 1) (by omega) (Or.inl le_rfl)).le
    have hEqB1 := (hOut (base + 1) (by omega) (Or.inl le_rfl)).eq_and_span_of_ge hP0_step.2
    have hdom1 := w3_domino_dual_descend B B' hind hind' base (base + b1) (b1 + 1) (stop - base - 1)
      (by omega) (by omega) (by omega) hEqC.2
      ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ stop (by omega) hstop (by omega),
              Hex.GramSchmidt.Int.gramDet_subst_val B _ stop (by omega) hstop (by omega)]; exact hEqS.1,
       by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
            intro r₁ r₂ _ _ heq h; subst heq; exact h
          exact hgen stop _ hstop (by omega) (by omega) hEqS.2⟩
      (fun j hj1 hj2 => hD1 j (by omega) (by omega))
      (fun j hj1 hj2 => hOut (base + j) (by omega) (Or.inr (by omega)))
    have hEqC1 : Hex.GramSchmidt.Int.gramDet B' (base + b1 + 1) (by omega) =
        Hex.GramSchmidt.Int.gramDet B (base + b1 + 1) (by omega) ∧
        PrefixSpanEq B B' (base + b1 + 1) (by omega) := by
      by_cases h1 : b1 + 1 ≤ stop - base - 1
      · have h := hdom1.2 h1
        have heq : base + (b1 + 1) = base + b1 + 1 := by omega
        exact ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ heq.symm, Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ heq.symm]; exact h.1,
               by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
                    intro r₁ r₂ _ _ heq h; subst heq; exact h
                  exact hgen _ _ _ _ heq h.2⟩
      · have heq : stop = base + b1 + 1 := by omega
        exact ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ heq.symm, Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ heq.symm]; exact hEqS.1,
               by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
                    intro r₁ r₂ _ _ heq h; subst heq; exact h
                  exact hgen _ _ _ _ heq hEqS.2⟩
    refine ⟨⟨hP0_step.1, fun i hi1 hi2 => hdom1.1 i (by omega) (by omega)⟩, fun i hi1 hi2 his => ?_⟩
    by_cases hik : i = kCur
    · subst hik; exact hNew
    · have hdom2 := (w3_domino_dual_descend B B' hind hind' base (base + 1) (kCur + 1) b1
        (by omega) (by omega) (by omega) hEqB1.2 hEqC1
        (fun j hj1 hj2 => hD2 j (by omega) hj2 (by omega))
        (fun j hj1 hj2 => hOut (base + j) (by omega) (Or.inr (by omega)))).1
      exact hdom2 i (by omega) hi2
  · simp only [W3Phase2Inv, W3Phase1Inv, Nat.one_ne_zero, ↓reduceIte] at hInv hEqC hOut hNew ⊢
    obtain ⟨⟨hD0, hP1⟩, hP2⟩ := hInv
    have hD0_step := dualClean99_of_prefixSpanEq B B' hind hind' (stop - b1) stop (by omega) hstop
      hD0 hEqC.2 hEqS.2 hEqS.1 (hOut (stop - 1) (by omega) (Or.inr le_rfl)).le
    have hEqS1 := (hOut (stop - 1) (by omega) (Or.inr le_rfl)).eq_and_span_of_ge hD0_step.2
    have hdom1 := w3_domino_primal_descend B B' hind hind' stop (stop - b1) (b1 + 1) (stop - base - 1)
      hstop (by omega) (by omega) (by omega) hEqC.2
      ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ base (by omega) (by omega) (by omega),
              Hex.GramSchmidt.Int.gramDet_subst_val B _ base (by omega) (by omega) (by omega)]; exact hEqB.1,
       by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
            intro r₁ r₂ _ _ heq h; subst heq; exact h
          exact hgen base _ (by omega) (by omega) (by omega) hEqB.2⟩
      (fun j hj1 hj2 => hP1 j (by omega) (by omega))
      (fun j hj1 hj2 => hOut (stop - j) (by omega) (Or.inl (by omega)))
    have hEqC1 : Hex.GramSchmidt.Int.gramDet B' (stop - 1 - b1) (by omega) =
        Hex.GramSchmidt.Int.gramDet B (stop - 1 - b1) (by omega) ∧
        PrefixSpanEq B B' (stop - 1 - b1) (by omega) := by
      by_cases h1 : b1 + 1 ≤ stop - base - 1
      · have h := hdom1.2 h1
        have heq : stop - (b1 + 1) = stop - 1 - b1 := by omega
        exact ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ heq.symm, Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ heq.symm]; exact h.1,
               by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
                    intro r₁ r₂ _ _ heq h; subst heq; exact h
                  exact hgen _ _ _ _ heq h.2⟩
      · have heq : base = stop - 1 - b1 := by omega
        exact ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ heq.symm, Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ heq.symm]; exact hEqB.1,
               by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
                    intro r₁ r₂ _ _ heq h; subst heq; exact h
                  exact hgen _ _ _ _ heq hEqB.2⟩
    refine ⟨⟨hD0_step.1, fun i hi1 hi2 => hdom1.1 i (by omega) (by omega)⟩, fun i hi1 hi2 => ?_⟩
    by_cases hik : i = kCur
    · subst hik; exact hNew
    · have hdom2 := (w3_domino_primal_descend B B' hind hind' stop (stop - 1) (kCur + 1) b1
        hstop (by omega) (by omega) (by omega) hEqS1.2 hEqC1
        (fun j hj1 hj2 => hP2 j (by omega) (by omega))
        (fun j hj1 hj2 => hOut (stop - j) (by omega) (Or.inl (by omega)))).1
      exact hdom2 i (by omega) hi2

/-- Framing predicate INSIDE a running frame at stack depth `sp ≥ 1`: preserves `W3P_OUTER_TOUR`,
keeps `W3P_SP = sp`, and preserves all strictly lower caller frame slots `< sp - 1`. -/
def W3FrameWordsPres (sp : Nat) (w0 w1 : W3Word → Word) : Prop :=
  w1 ⟨.w3Persist, W3P_OUTER_TOUR⟩ = w0 ⟨.w3Persist, W3P_OUTER_TOUR⟩ ∧
  w1 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp ∧
  (∀ slot < sp - 1, ∀ f < 8,
    w1 ⟨.w3Persist, W3P_FRAME_BASE + 8 * slot + f⟩ = w0 ⟨.w3Persist, W3P_FRAME_BASE + 8 * slot + f⟩)

theorem W3FrameWordsPres.refl (sp : Nat) (w : W3Word → Word)
    (hsp : w ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp) : W3FrameWordsPres sp w w :=
  ⟨rfl, hsp, fun _ _ _ _ => rfl⟩

theorem W3FrameWordsPres.trans {sp : Nat} {w0 w1 w2 : W3Word → Word}
    (h1 : W3FrameWordsPres sp w0 w1) (h2 : W3FrameWordsPres sp w1 w2) :
    W3FrameWordsPres sp w0 w2 :=
  ⟨h2.1.trans h1.1, h2.2.1, fun slot hs f hf => (h2.2.2 slot hs f hf).trans (h1.2.2 slot hs f hf)⟩

theorem W3FrameWordsPres.of_subWordsFrame {sp : Nat} {w0 w1 : W3Word → Word}
    (h : W3SubWordsFrame sp w0 w1) : W3FrameWordsPres sp w0 w1 :=
  ⟨h.1, h.2.1, fun slot hs f hf => h.2.2 slot (by omega) f hf⟩

/-- **Phase-1 Loop** (`kCur` descending from `fr.stop - fr.base - 1` down to `fr.b1 + 1`):
telescopes exact child cycle caps (`subLen = rem + 1 > cfg.betaLvl1` uses `childFrameTrueCap`;
`subLen ≤ cfg.betaLvl1` uses `w3DirectRunCap ... true`), handling ALL `s ≤ 2 * fr.b1`!
Either restarts early at `IDX_W3_FRAME_START` with a `(99/100)` drop of `D[base]*D[cut]*D[stop]`,
or transitions cleanly to `IDX_W3_LAUNCH_SUB` for Phase 2 (`phase = 2, k = fr.b1`)! -/
theorem w3_frame_phase1_loop_at {maxDim S a b p k sp outerPos ch0Node childFrameTrueCap : Nat}
    {cfg : BkzConfig} (fr0 : W3Frame)
    (hs : W3SpaceOk maxDim cfg S a b)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (hmode : fr0.mode = 0 ∨ fr0.mode = 1) (hb1_2 : 2 ≤ fr0.b1) (hb1_lt : fr0.b1 < fr0.stop - fr0.base)
    (hstop : fr0.stop ≤ k)
    (hP1_b1 : fr0.stop - fr0.base - fr0.b1 ≤ fr0.b1)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (child : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis sp fr0.b1 ch0Node childFrameTrueCap)
    (bStart : Hex.Matrix Int k k) (hStartInd : bStart.independent)
    (hStartL : ∀ r (hr : r ≤ fr0.stop),
      Hex.GramSchmidt.Int.gramDet bStart r (by omega) < 2 ^ (32 * hlLimbsAt maxDim maxDim))
    (rem : Nat) :
    let cut := if fr0.mode = 1 then fr0.stop - fr0.b1 else fr0.base + fr0.b1
    let tgt := if fr0.mode = 1 then fr0.stop - 1 else fr0.base + 1
    let L := hlLimbsAt maxDim maxDim
    let dT := w3DirectRunCap cfg maxDim ch0Node true
    ∀ (kCur : Nat) (hrem : kCur = fr0.b1 + rem) (hrem1 : 1 ≤ rem) (hk_hi : kCur < fr0.stop - fr0.base)
      (och0 : Bool) (b0 : Hex.Matrix Int k k) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word),
      let frCur := { fr0 with phase := 1, k := kCur }
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
        live w3Live cells w3Cells words w3Words →
      s0.pc = pcAt IDX_W3_LAUNCH_SUB →
      s0.getReg .x21 = BitVec.ofNat 64 (if fr0.mode = 0 then fr0.base + fr0.b1 else fr0.stop - 1 - kCur) →
      s0.getReg .x22 = BitVec.ofNat 64 (if fr0.mode = 0 then fr0.base + kCur + 1 else fr0.stop - fr0.b1) →
      s0.getReg .x23 = BitVec.ofNat 64 (if fr0.mode = 0 then 1 else 0) →
      s0.getReg .x24 = BitVec.ofNat 64 1 →
      w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp →
      w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos →
      w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) →
      HasW3Frame w3Words (sp - 1) frCur →
      (∀ j < 3, w3Live ⟨.w3SavedDet, 3 * (sp - 1) + j⟩) →
      w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) : Int) →
      w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) : Int) →
      w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop : Int) →
      (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) = Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) ∧
        Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ∧
        Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop = Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop) →
      W3Phase1Inv b0 fr0.mode fr0.base fr0.stop fr0.b1 kCur hstop →
      let cap := (rem + 1 - cfg.betaLvl1) * childFrameTrueCap + (min (rem + 1) cfg.betaLvl1 - 1) * dT + rem * (95 * L + 800)
      ∃ (restarted : Bool) (b1 : Hex.Matrix Int k k) (och1 : Bool) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ cap ∧
        cycles ≤ cap ∧
        W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
          live' w3Live' cells' w3Cells' words' w3Words' ∧
        W3FrameWordsPres sp w3Words w3Words' ∧
        W3SubCellsFrame sp w3Live w3Live' w3Cells w3Cells' ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
        (och0 = true → och1 = true) ∧
        (och1 = false → b1 = b0 ∧ och0 = false) ∧
        (∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 b1 r hr) ∧
        SpanOrDrop99 b0 b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) ∧
        (restarted = true →
          t.pc = pcAt IDX_W3_FRAME_START ∧
          (∃ ph k', HasW3Frame w3Words' (sp - 1) { fr0 with phase := ph, k := k' }) ∧
          100 * (Hex.GramSchmidt.Int.gramDet b1 fr0.base (by omega) *
                 Hex.GramSchmidt.Int.gramDet b1 cut (by dsimp only [cut]; split_ifs <;> omega) *
                 Hex.GramSchmidt.Int.gramDet b1 fr0.stop hstop) <
            99 * (Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) *
                  Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) *
                  Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop)) ∧
        (restarted = false →
          t.pc = pcAt IDX_W3_LAUNCH_SUB ∧
          HasW3Frame w3Words' (sp - 1) { fr0 with phase := 2, k := fr0.b1 } ∧
          t.getReg .x21 = BitVec.ofNat 64 (if fr0.mode = 0 then fr0.base + 1 else fr0.stop - 1 - fr0.b1) ∧
          t.getReg .x22 = BitVec.ofNat 64 (if fr0.mode = 0 then fr0.base + fr0.b1 + 1 else fr0.stop - 1) ∧
          t.getReg .x23 = BitVec.ofNat 64 (if fr0.mode = 0 then 1 else 0) ∧
          t.getReg .x24 = BitVec.ofNat 64 1 ∧
          (Hex.GramSchmidt.Int.gramDet b1 fr0.base (by omega) = Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) ∧
            Hex.GramSchmidt.Int.gramDet b1 cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ∧
            Hex.GramSchmidt.Int.gramDet b1 fr0.stop hstop = Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop) ∧
          W3Phase2Inv b1 fr0.mode fr0.base fr0.stop fr0.b1 fr0.b1 hstop) := by
  intro cut tgt L dT
  induction rem with
  | zero => intro _ _ hrem1; omega
  | succ rem' ih =>
    intro kCur hrem _ hk_hi och0 b0 s0 live w3Live cells w3Cells words w3Words frCur
      core0 hpc0 h21 h22 h23 h24 hWSp hWPos hWOCh hFr hLiveSd hSd0 hSd1 hSd2 hPrevEq hInv cap
    let subBase := if fr0.mode = 0 then fr0.base + fr0.b1 else fr0.stop - 1 - kCur
    let subStop := if fr0.mode = 0 then fr0.base + kCur + 1 else fr0.stop - fr0.b1
    let subMode : Bool := decide (fr0.mode = 0)
    have hsub_pos : subBase + 2 ≤ subStop := by dsimp only [subBase, subStop]; split_ifs <;> omega
    have hsub_stop : subStop ≤ k := by dsimp only [subStop]; split_ifs <;> omega
    have hsub_len : subStop - subBase ≤ fr0.b1 := by dsimp only [subBase, subStop]; split_ifs <;> omega
    have hsub_size : subStop - subBase = rem' + 2 := by dsimp only [subBase, subStop]; split_ifs <;> omega
    have h23' : s0.getReg .x23 = BitVec.ofNat 64 (if subMode then 1 else 0) := by
      dsimp only [subMode]; rcases hmode with hm | hm <;> simp [hm, h23]
    obtain ⟨b1, och1, _, s1, st1, cy1, live1, w3Live1, cells1, w3Cells1, words1, w3W1,
        hc1, hst1, hcy1, hpc1, core1, hwf1, hcf1, h1_och, _, h1_pos, hrel1⟩ :=
      child.run subBase subStop outerPos subMode och0 hsub_pos hsub_stop hsub_len hop
        b0 s0 live w3Live cells w3Cells words w3Words core0 hpc0 h21 h22 h23' h24 hWSp hWPos hWOCh
    rw [hsub_size] at hst1 hcy1
    have hFr1 : HasW3Frame w3W1 (sp - 1) frCur := hasW3Frame_of_subWordsFrame hsp1 hFr hwf1
    have hLiveSd1 : ∀ j < 3, w3Live1 ⟨.w3SavedDet, 3 * (sp - 1) + j⟩ :=
      fun j hj => hcf1.1 _ (hLiveSd j hj)
    have hSd1_0 : w3Cells1 ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) : Int) :=
      (hcf1.2 (sp - 1) (by omega) 0 (by decide)).trans hSd0
    have hSd1_1 : w3Cells1 ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) : Int) :=
      (hcf1.2 (sp - 1) (by omega) 1 (by decide)).trans hSd1
    have hSd1_2 : w3Cells1 ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop : Int) :=
      (hcf1.2 (sp - 1) (by omega) 2 (by decide)).trans hSd2
    have hOut_all : ∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 b1 r hr :=
      fun r hr hout => hrel1.outside r hr (by dsimp only [subBase, subStop]; split_ifs <;> omega)
    have hSodB : SpanOrDrop99 b0 b1 fr0.base (by omega) := hOut_all fr0.base (by omega) (Or.inl le_rfl)
    have hSodC : SpanOrDrop99 b0 b1 cut (by dsimp only [cut]; split_ifs <;> omega) :=
      hrel1.outside cut (by dsimp only [cut]; split_ifs <;> omega) (by dsimp only [cut, subBase, subStop]; rcases hmode with h | h <;> simp [h] <;> omega)
    have hSodS : SpanOrDrop99 b0 b1 fr0.stop hstop := hOut_all fr0.stop hstop (Or.inr le_rfl)
    have hSodT : SpanOrDrop99 b0 b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) :=
      hrel1.outside tgt (by dsimp only [tgt]; split_ifs <;> omega) (by dsimp only [tgt, subBase, subStop]; rcases hmode with h | h <;> simp [h] <;> omega)
    obtain ⟨dropped, s2, st2, cy2, cells2, hc2, hst2, hcy2, hpc2, core2, hDrop, hNoDrop⟩ :=
      w3_frame_boundary_check_at frCur hs hk1 hkp hp hsp1 hsp2 (by dsimp only [frCur]; decide)
        hmode hb1_lt hstop basis hinput bStart b0 b1 s1 core1 hpc1 hwf1.2.1 hFr1 hLiveSd1
        hStartInd hStartL hSd1_0 hSd1_1 hSd1_2 hPrevEq hSodB hSodC hSodS
    have hwp1 : W3FrameWordsPres sp w3Words w3W1 := W3FrameWordsPres.of_subWordsFrame hwf1
    change st1 ≤ if rem' + 2 ≤ cfg.betaLvl1 then dT else childFrameTrueCap at hst1
    change cy1 ≤ if rem' + 2 ≤ cfg.betaLvl1 then dT else childFrameTrueCap at hcy1
    change st2 ≤ 95 * L + 600 at hst2
    change cy2 ≤ 95 * L + 600 at hcy2
    have hstep_cost : (if rem' + 2 ≤ cfg.betaLvl1 then dT else childFrameTrueCap) + (95 * L + 800) ≤ cap := by
      dsimp only [cap]
      by_cases hle : rem' + 2 ≤ cfg.betaLvl1
      · rw [ite_eq_left hle]
        have h1 : 1 ≤ min (rem' + 1 + 1) cfg.betaLvl1 - 1 := by omega
        have h2 : dT ≤ (min (rem' + 1 + 1) cfg.betaLvl1 - 1) * dT := Nat.le_mul_of_pos_left dT (by omega)
        have h3 : 95 * L + 800 ≤ (rem' + 1) * (95 * L + 800) := Nat.le_mul_of_pos_left _ (Nat.succ_pos rem')
        omega
      · rw [ite_eq_right hle]
        have h1 : 1 ≤ rem' + 1 + 1 - cfg.betaLvl1 := by omega
        have h2 : childFrameTrueCap ≤ (rem' + 1 + 1 - cfg.betaLvl1) * childFrameTrueCap := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : 95 * L + 800 ≤ (rem' + 1) * (95 * L + 800) := Nat.le_mul_of_pos_left _ (Nat.succ_pos rem')
        omega
    cases dropped with
    | true =>
      simp only [↓reduceIte] at hpc2
      refine ⟨true, b1, och1, s2, st1 + st2, cy1 + cy2, live1, w3Live1, cells2, w3Cells1, words1, w3W1,
        hc1.trans hc2, by omega, by omega, core2, hwp1, hcf1, h1_pos, h1_och,
        hrel1.och_mono, hrel1.unchanged_eq, hOut_all, hSodT,
        fun _ => ⟨hpc2, ⟨1, kCur, hFr1⟩, hDrop rfl⟩, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
      obtain ⟨hEqB, hEqC, hEqS⟩ := hNoDrop rfl
      obtain ⟨sSt0, hb0s, hB0, _, _⟩ := core0.nativeState
      have hNew : if fr0.mode = 0 then DualClean99 b1 (fr0.base + fr0.b1) (fr0.base + kCur + 1) (by omega)
                  else PrimalClean99 b1 (fr0.stop - 1 - kCur) (fr0.stop - fr0.b1) := by
        have hcl := hrel1.clean_of_rep rfl
        rcases hmode with h0 | h1
        · simp only [h0, subMode, subBase, subStop, ↓reduceIte, decide_true] at hcl ⊢; exact hcl
        · simp only [h1, subMode, subBase, subStop, Nat.one_ne_zero, ↓reduceIte, decide_false, Bool.false_eq_true] at hcl ⊢; exact hcl
      have hInv1 : W3Phase1Inv b1 fr0.mode fr0.base fr0.stop fr0.b1 (kCur - 1) hstop :=
        w3_domino_phase1_step b0 b1 (hb0s ▸ hB0.independent) hrel1.ind fr0.mode fr0.base fr0.stop fr0.b1 kCur
          hmode hb1_2 (by omega) hk_hi hstop hInv hEqB hEqC hEqS hrel1.outside hNew
      have hEqStart1 : Hex.GramSchmidt.Int.gramDet b1 fr0.base (by omega) = Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) ∧
          Hex.GramSchmidt.Int.gramDet b1 cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ∧
          Hex.GramSchmidt.Int.gramDet b1 fr0.stop hstop = Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop :=
        ⟨hEqB.1.trans hPrevEq.1, hEqC.1.trans hPrevEq.2.1, hEqS.1.trans hPrevEq.2.2⟩
      obtain ⟨s3, bs3, w3W3, hc3, hbs3, hpc3, hreal3, h3_oth, h3_cont, h3_done, hctrl3, h3_29, h3_30⟩ :=
        blk44_phase1_at frCur hs.cfg_valid hs.w3_on hsp1 hsp2 rfl hmode hb1_2 hb1_lt
          (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) (by dsimp only [frCur]; omega) (by dsimp only [frCur]; omega)
          hwf1.2.1 hFr1 (hs.w3Access hkp hp) s2 hpc2 core2.reg29 core2.realizes
      have hne_f45 : ∀ w : W3Word, (w.kind = .w3Persist → w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 4 ∧
          w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 5) → w3W3 w = w3W1 w := fun w hw =>
        h3_oth w (fun h => by rw [h] at hw; exact (hw rfl).1 rfl) (fun h => by rw [h] at hw; exact (hw rfl).2 rfl)
      have hwp13 : W3FrameWordsPres sp w3W1 w3W3 := by
        refine ⟨hne_f45 _ (fun _ => by dsimp only; unfold W3P_OUTER_TOUR W3P_FRAME_BASE; omega),
          (hne_f45 _ (fun _ => by dsimp only; unfold W3P_SP W3P_FRAME_BASE; omega)).trans hwf1.2.1,
          fun slot hsl f hf => hne_f45 _ (fun _ => by dsimp only; unfold W3P_FRAME_BASE; omega)⟩
      have h3_pos : w3W3 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
        (hne_f45 _ (fun _ => by dsimp only; unfold W3P_OUTER_POS W3P_FRAME_BASE; omega)).trans h1_pos
      have h3_och : w3W3 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) :=
        (hne_f45 _ (fun _ => by dsimp only; unfold W3P_OUTER_CHANGED W3P_FRAME_BASE; omega)).trans h1_och
      have core3 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 s3
          live1 w3Live1 cells2 w3Cells1 words1 w3W3 :=
        ⟨h3_29, h3_30.trans core2.reg30, (hctrl3 1 (by decide)).trans core2.slotDest,
         (hctrl3 2 (by decide)).trans core2.slotDim, hreal3, core2.consts, core2.constOne,
         core2.nativeState, core2.memLattice, core2.fullDet⟩
      by_cases hrem0 : rem' = 0
      · subst hrem0
        obtain ⟨hFr3, h3_21, h3_22, h3_23, h3_24⟩ := h3_done (by dsimp only [frCur]; omega)
        have hInv2 : W3Phase2Inv b1 fr0.mode fr0.base fr0.stop fr0.b1 fr0.b1 hstop := by
          refine ⟨by simpa only [show kCur - 1 = fr0.b1 by omega] using hInv1, ?_⟩
          split_ifs
          · intro i hi1 hi2 _; omega
          · intro i hi1 hi2; omega
        refine ⟨false, b1, och1, s3, st1 + st2 + bs3, cy1 + cy2 + bs3, live1, w3Live1, cells2, w3Cells1, words1, w3W3,
          (hc1.trans hc2).trans hc3, by omega, by omega, core3, hwp1.trans hwp13, hcf1, h3_pos, h3_och,
          hrel1.och_mono, hrel1.unchanged_eq, hOut_all, hSodT, fun h => Bool.noConfusion h,
          fun _ => ⟨hpc3, hFr3, h3_21, h3_22, h3_23, h3_24, hEqStart1, hInv2⟩⟩
      · obtain ⟨hFr3, h3_21, h3_22, h3_23, h3_24⟩ := h3_cont (by dsimp only [frCur]; omega)
        obtain ⟨restarted, b2, och2, s4, stR, cyR, live4, w3Live4, cells4, w3Cells4, words4, w3W4,
            hcR, hstR, hcyR, core4, hwpR, hcfR, h4_pos, h4_och, hR_om, hR_un, hR_out, hR_tgt, hR_rst, hR_done⟩ :=
          ih (kCur - 1) (by omega) (by omega) (by omega) och1 b1 s3 live1 w3Live1 cells2 w3Cells1 words1 w3W3
            core3 hpc3 h3_21 h3_22 h3_23 h3_24 hwp13.2.1 h3_pos h3_och hFr3 hLiveSd1 hSd1_0 hSd1_1 hSd1_2 hEqStart1 hInv1
        have hcap_split : (if rem' + 2 ≤ cfg.betaLvl1 then dT else childFrameTrueCap) + (95 * L + 800) +
            ((rem' + 1 - cfg.betaLvl1) * childFrameTrueCap + (min (rem' + 1) cfg.betaLvl1 - 1) * dT + rem' * (95 * L + 800)) = cap := by
          dsimp only [cap]
          by_cases hle : rem' + 2 ≤ cfg.betaLvl1
          · rw [ite_eq_left hle]
            have h1 : rem' + 1 + 1 - cfg.betaLvl1 = 0 := by omega
            have h2 : rem' + 1 - cfg.betaLvl1 = 0 := by omega
            have h3 : min (rem' + 1 + 1) cfg.betaLvl1 = rem' + 2 := Nat.min_eq_left (by omega)
            have h4 : min (rem' + 1) cfg.betaLvl1 = rem' + 1 := Nat.min_eq_left (by omega)
            rw [h1, h2, h3, h4]
            have h5 : dT + (rem' + 1 - 1) * dT = (rem' + 2 - 1) * dT := by
              have hr : rem' + 2 - 1 = (rem' + 1 - 1) + 1 := by omega
              conv_rhs => rw [hr]
              ring
            have h6 : (95 * L + 800) + rem' * (95 * L + 800) = (rem' + 1) * (95 * L + 800) := by ring
            omega
          · rw [ite_eq_right hle]
            have h1 : rem' + 1 + 1 - cfg.betaLvl1 = (rem' + 1 - cfg.betaLvl1) + 1 := by omega
            have h2 : min (rem' + 1 + 1) cfg.betaLvl1 = cfg.betaLvl1 := Nat.min_eq_right (by omega)
            have h3 : min (rem' + 1) cfg.betaLvl1 = cfg.betaLvl1 := Nat.min_eq_right (by omega)
            rw [h1, h2, h3]; ring
        refine ⟨restarted, b2, och2, s4, (st1 + st2 + bs3) + stR, (cy1 + cy2 + bs3) + cyR,
          live4, w3Live4, cells4, w3Cells4, words4, w3W4, ((hc1.trans hc2).trans hc3).trans hcR,
          by omega, by omega, core4, (hwp1.trans hwp13).trans hwpR, hcf1.trans hcfR, h4_pos, h4_och,
          fun h => hR_om (hrel1.och_mono h),
          fun h => by
            have ⟨hb21, ho1⟩ := hR_un h
            have ⟨hb10, ho0⟩ := hrel1.unchanged_eq ho1
            exact ⟨hb21.trans hb10, ho0⟩,
          fun r hr hout => (hOut_all r hr hout).trans (hR_out r hr hout),
          hSodT.trans hR_tgt, hR_rst, hR_done⟩

/-- **Phase-2 Loop** (`kCur` descending from `fr0.b1` down to `2`):
telescopes exact child cycle caps (`kCur > cfg.betaLvl1` uses `childFrameTrueCap`; `kCur ≤ cfg.betaLvl1`
uses `w3DirectRunCap ... true`), handles BOTH `kCur = fr0.b1` (via `target_sod`!) and `kCur < fr0.b1`,
and either restarts early at `IDX_W3_FRAME_START` with a `(99/100)` triple-det drop OR lands at
`IDX_W3_LAUNCH_SUB` ready for Phase 3 (`phase = 3`) with all `2 ≤ i < stop - base` clean! -/
theorem w3_frame_phase2_loop_at {maxDim S a b p k sp outerPos ch0Node childFrameTrueCap : Nat}
    {cfg : BkzConfig} (fr0 : W3Frame)
    (hs : W3SpaceOk maxDim cfg S a b)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (hmode : fr0.mode = 0 ∨ fr0.mode = 1) (hb1_2 : 2 ≤ fr0.b1) (hb1_lt : fr0.b1 < fr0.stop - fr0.base)
    (hstop : fr0.stop ≤ k) (hbL1_64 : cfg.betaLvl1 ≤ 64)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (child : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis sp fr0.b1 ch0Node childFrameTrueCap)
    (bStart : Hex.Matrix Int k k) (hStartInd : bStart.independent)
    (hStartL : ∀ r (hr : r ≤ fr0.stop),
      Hex.GramSchmidt.Int.gramDet bStart r (by omega) < 2 ^ (32 * hlLimbsAt maxDim maxDim))
    (rem : Nat) :
    let cut := if fr0.mode = 1 then fr0.stop - fr0.b1 else fr0.base + fr0.b1
    let tgt := if fr0.mode = 1 then fr0.stop - 1 else fr0.base + 1
    let len := min (fr0.b1 + cfg.betaLvl1 - 1) (fr0.stop - fr0.base)
    let L := hlLimbsAt maxDim maxDim
    let dT := w3DirectRunCap cfg maxDim ch0Node true
    ∀ (kCur : Nat) (hrem : kCur = rem + 1) (hrem1 : 1 ≤ rem) (hk_hi : kCur ≤ fr0.b1)
      (och0 : Bool) (b0 : Hex.Matrix Int k k) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word),
      let frCur := { fr0 with phase := 2, k := kCur }
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
        live w3Live cells w3Cells words w3Words →
      s0.pc = pcAt IDX_W3_LAUNCH_SUB →
      s0.getReg .x21 = BitVec.ofNat 64 (if fr0.mode = 0 then fr0.base + 1 else fr0.stop - 1 - kCur) →
      s0.getReg .x22 = BitVec.ofNat 64 (if fr0.mode = 0 then fr0.base + kCur + 1 else fr0.stop - 1) →
      s0.getReg .x23 = BitVec.ofNat 64 (if fr0.mode = 0 then 1 else 0) →
      s0.getReg .x24 = BitVec.ofNat 64 1 →
      w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp →
      w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos →
      w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) →
      HasW3Frame w3Words (sp - 1) frCur →
      (∀ j < 3, w3Live ⟨.w3SavedDet, 3 * (sp - 1) + j⟩) →
      w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) : Int) →
      w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) : Int) →
      w3Cells ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop : Int) →
      (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) = Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) ∧
        Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ∧
        Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop = Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop) →
      W3Phase2Inv b0 fr0.mode fr0.base fr0.stop fr0.b1 kCur hstop →
      let cap := (kCur - cfg.betaLvl1) * childFrameTrueCap + (min kCur cfg.betaLvl1 - 1) * dT + rem * (95 * L + 800)
      ∃ (restarted : Bool) (b1 : Hex.Matrix Int k k) (och1 : Bool) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ cap ∧ cycles ≤ cap ∧
        W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
          live' w3Live' cells' w3Cells' words' w3Words' ∧
        W3FrameWordsPres sp w3Words w3Words' ∧
        W3SubCellsFrame sp w3Live w3Live' w3Cells w3Cells' ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
        (och0 = true → och1 = true) ∧
        (och1 = false → b1 = b0 ∧ och0 = false) ∧
        (∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 b1 r hr) ∧
        SpanOrDrop99 b0 b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) ∧
        (restarted = true →
          t.pc = pcAt IDX_W3_FRAME_START ∧
          (∃ ph k', HasW3Frame w3Words' (sp - 1) { fr0 with phase := ph, k := k' }) ∧
          100 * (Hex.GramSchmidt.Int.gramDet b1 fr0.base (by omega) *
                 Hex.GramSchmidt.Int.gramDet b1 cut (by dsimp only [cut]; split_ifs <;> omega) *
                 Hex.GramSchmidt.Int.gramDet b1 fr0.stop hstop) <
            99 * (Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) *
                  Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) *
                  Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop)) ∧
        (restarted = false →
          t.pc = pcAt IDX_W3_LAUNCH_SUB ∧
          HasW3Frame w3Words' (sp - 1) { fr0 with phase := 3, k := 1 } ∧
          t.getReg .x21 = BitVec.ofNat 64 (if fr0.mode = 0 then fr0.base + fr0.b1 - 1 else fr0.stop - len) ∧
          t.getReg .x22 = BitVec.ofNat 64 (if fr0.mode = 0 then fr0.base + len else fr0.stop - fr0.b1 + 1) ∧
          t.getReg .x23 = BitVec.ofNat 64 fr0.mode ∧
          t.getReg .x24 = BitVec.ofNat 64 0 ∧
          (Hex.GramSchmidt.Int.gramDet b1 fr0.base (by omega) = Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) ∧
            Hex.GramSchmidt.Int.gramDet b1 cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ∧
            Hex.GramSchmidt.Int.gramDet b1 fr0.stop hstop = Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop) ∧
          W3Phase2Inv b1 fr0.mode fr0.base fr0.stop fr0.b1 1 hstop) := by
  intro cut tgt len L dT
  induction rem with
  | zero => intro _ _ hrem1; omega
  | succ rem' ih =>
    intro kCur hrem _ hk_hi och0 b0 s0 live w3Live cells w3Cells words w3Words frCur
      core0 hpc0 h21 h22 h23 h24 hWSp hWPos hWOCh hFr hLiveSd hSd0 hSd1 hSd2 hPrevEq hInv cap
    let subBase := if fr0.mode = 0 then fr0.base + 1 else fr0.stop - 1 - kCur
    let subStop := if fr0.mode = 0 then fr0.base + kCur + 1 else fr0.stop - 1
    let subMode : Bool := decide (fr0.mode = 0)
    have hsub_pos : subBase + 2 ≤ subStop := by dsimp only [subBase, subStop]; split_ifs <;> omega
    have hsub_stop : subStop ≤ k := by dsimp only [subStop]; split_ifs <;> omega
    have hsub_size : subStop - subBase = kCur := by dsimp only [subBase, subStop]; split_ifs <;> omega
    have h23' : s0.getReg .x23 = BitVec.ofNat 64 (if subMode then 1 else 0) := by
      dsimp only [subMode]; rcases hmode with hm | hm <;> simp [hm, h23]
    obtain ⟨b1, och1, _, s1, st1, cy1, live1, w3Live1, cells1, w3Cells1, words1, w3W1,
        hc1, hst1, hcy1, hpc1, core1, hwf1, hcf1, h1_och, _, h1_pos, hrel1⟩ :=
      child.run subBase subStop outerPos subMode och0 hsub_pos hsub_stop (by omega) hop
        b0 s0 live w3Live cells w3Cells words w3Words core0 hpc0 h21 h22 h23' h24 hWSp hWPos hWOCh
    rw [hsub_size] at hst1 hcy1
    have hFr1 : HasW3Frame w3W1 (sp - 1) frCur := hasW3Frame_of_subWordsFrame hsp1 hFr hwf1
    have hLiveSd1 : ∀ j < 3, w3Live1 ⟨.w3SavedDet, 3 * (sp - 1) + j⟩ := fun j hj => hcf1.1 _ (hLiveSd j hj)
    have hSd1_0 : w3Cells1 ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) : Int) :=
      (hcf1.2 (sp - 1) (by omega) 0 (by decide)).trans hSd0
    have hSd1_1 : w3Cells1 ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) : Int) :=
      (hcf1.2 (sp - 1) (by omega) 1 (by decide)).trans hSd1
    have hSd1_2 : w3Cells1 ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop : Int) :=
      (hcf1.2 (sp - 1) (by omega) 2 (by decide)).trans hSd2
    have hOut_all : ∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 b1 r hr :=
      fun r hr hout => hrel1.outside r hr (by dsimp only [subBase, subStop]; split_ifs <;> omega)
    have hSodB : SpanOrDrop99 b0 b1 fr0.base (by omega) := hOut_all fr0.base (by omega) (Or.inl le_rfl)
    have hSodS : SpanOrDrop99 b0 b1 fr0.stop hstop := hOut_all fr0.stop hstop (Or.inr le_rfl)
    have hSodT : SpanOrDrop99 b0 b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) :=
      hrel1.outside tgt (by dsimp only [tgt]; split_ifs <;> omega) (by dsimp only [tgt, subBase, subStop]; rcases hmode with h | h <;> simp [h] <;> omega)
    -- `SpanOrDrop99` at `cut` uses `target_sod` when `kCur = fr0.b1` and `outside` when `kCur < fr0.b1`!
    have hSodC : SpanOrDrop99 b0 b1 cut (by dsimp only [cut]; split_ifs <;> omega) := by
      by_cases hkb : kCur = fr0.b1
      · have hcut_eq : cut = (if subMode then subStop - 1 else subBase + 1) := by
          dsimp only [cut, subMode, subBase, subStop]; rcases hmode with h | h <;> simp [h] <;> omega
        have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → SpanOrDrop99 b0 b1 r₁ h1 → SpanOrDrop99 b0 b1 r₂ h2 := by
          intro r₁ r₂ _ _ heq h; subst heq; exact h
        exact hgen _ _ _ _ hcut_eq.symm hrel1.target_sod
      · exact hrel1.outside cut (by dsimp only [cut]; split_ifs <;> omega) (by dsimp only [cut, subBase, subStop]; rcases hmode with h | h <;> simp [h] <;> omega)
    obtain ⟨dropped, s2, st2, cy2, cells2, hc2, hst2, hcy2, hpc2, core2, hDrop, hNoDrop⟩ :=
      w3_frame_boundary_check_at frCur hs hk1 hkp hp hsp1 hsp2 (by dsimp only [frCur]; decide)
        hmode hb1_lt hstop basis hinput bStart b0 b1 s1 core1 hpc1 hwf1.2.1 hFr1 hLiveSd1
        hStartInd hStartL hSd1_0 hSd1_1 hSd1_2 hPrevEq hSodB hSodC hSodS
    have hwp1 : W3FrameWordsPres sp w3Words w3W1 := W3FrameWordsPres.of_subWordsFrame hwf1
    change st1 ≤ if kCur ≤ cfg.betaLvl1 then dT else childFrameTrueCap at hst1
    change cy1 ≤ if kCur ≤ cfg.betaLvl1 then dT else childFrameTrueCap at hcy1
    change st2 ≤ 95 * L + 600 at hst2
    change cy2 ≤ 95 * L + 600 at hcy2
    have hstep_cost : (if kCur ≤ cfg.betaLvl1 then dT else childFrameTrueCap) + (95 * L + 800) ≤ cap := by
      dsimp only [cap]
      by_cases hle : kCur ≤ cfg.betaLvl1
      · rw [ite_eq_left hle]
        have h1 : 1 ≤ min kCur cfg.betaLvl1 - 1 := by omega
        have h2 : dT ≤ (min kCur cfg.betaLvl1 - 1) * dT := Nat.le_mul_of_pos_left dT (by omega)
        have h3 : 95 * L + 800 ≤ (rem' + 1) * (95 * L + 800) := Nat.le_mul_of_pos_left _ (Nat.succ_pos rem')
        omega
      · rw [ite_eq_right hle]
        have h1 : 1 ≤ kCur - cfg.betaLvl1 := by omega
        have h2 : childFrameTrueCap ≤ (kCur - cfg.betaLvl1) * childFrameTrueCap := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : 95 * L + 800 ≤ (rem' + 1) * (95 * L + 800) := Nat.le_mul_of_pos_left _ (Nat.succ_pos rem')
        omega
    cases dropped with
    | true =>
      simp only [↓reduceIte] at hpc2
      refine ⟨true, b1, och1, s2, st1 + st2, cy1 + cy2, live1, w3Live1, cells2, w3Cells1, words1, w3W1,
        hc1.trans hc2, by omega, by omega, core2, hwp1, hcf1, h1_pos, h1_och,
        hrel1.och_mono, hrel1.unchanged_eq, hOut_all, hSodT,
        fun _ => ⟨hpc2, ⟨2, kCur, hFr1⟩, hDrop rfl⟩, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
      obtain ⟨hEqB, hEqC, hEqS⟩ := hNoDrop rfl
      obtain ⟨sSt0, hb0s, hB0, _, _⟩ := core0.nativeState
      have hNew : if fr0.mode = 0 then DualClean99 b1 (fr0.base + 1) (fr0.base + kCur + 1) (by omega)
                  else PrimalClean99 b1 (fr0.stop - 1 - kCur) (fr0.stop - 1) := by
        have hcl := hrel1.clean_of_rep rfl
        rcases hmode with h0 | h1
        · simp only [h0, subMode, subBase, subStop, ↓reduceIte, decide_true] at hcl ⊢; exact hcl
        · simp only [h1, subMode, subBase, subStop, Nat.one_ne_zero, ↓reduceIte, decide_false, Bool.false_eq_true] at hcl ⊢; exact hcl
      have hInv1 : W3Phase2Inv b1 fr0.mode fr0.base fr0.stop fr0.b1 (kCur - 1) hstop :=
        w3_domino_phase2_step b0 b1 (hb0s ▸ hB0.independent) hrel1.ind fr0.mode fr0.base fr0.stop fr0.b1 kCur
          hmode hb1_2 hb1_lt (by omega) hk_hi hstop hInv hEqB hEqC hEqS hrel1.outside hNew
      have hEqStart1 : Hex.GramSchmidt.Int.gramDet b1 fr0.base (by omega) = Hex.GramSchmidt.Int.gramDet bStart fr0.base (by omega) ∧
          Hex.GramSchmidt.Int.gramDet b1 cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet bStart cut (by dsimp only [cut]; split_ifs <;> omega) ∧
          Hex.GramSchmidt.Int.gramDet b1 fr0.stop hstop = Hex.GramSchmidt.Int.gramDet bStart fr0.stop hstop :=
        ⟨hEqB.1.trans hPrevEq.1, hEqC.1.trans hPrevEq.2.1, hEqS.1.trans hPrevEq.2.2⟩
      obtain ⟨s3, bs3, w3W3, hc3, hbs3, hpc3, hreal3, h3_oth, h3_cont, h3_done, hctrl3, h3_29, h3_30⟩ :=
        blk44_phase2_at frCur hs.cfg_valid hs.w3_on hsp1 hsp2 rfl hmode hb1_2 hb1_lt
          (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) (by dsimp only [frCur]; omega) (by dsimp only [frCur]; omega) hbL1_64
          hwf1.2.1 hFr1 (hs.w3Access hkp hp) s2 hpc2 core2.reg29 core2.realizes
      have hne_f45 : ∀ w : W3Word, (w.kind = .w3Persist → w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 4 ∧
          w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 5) → w3W3 w = w3W1 w := fun w hw =>
        h3_oth w (fun h => by rw [h] at hw; exact (hw rfl).1 rfl) (fun h => by rw [h] at hw; exact (hw rfl).2 rfl)
      have hwp13 : W3FrameWordsPres sp w3W1 w3W3 := by
        refine ⟨hne_f45 _ (fun _ => by dsimp only; unfold W3P_OUTER_TOUR W3P_FRAME_BASE; omega),
          (hne_f45 _ (fun _ => by dsimp only; unfold W3P_SP W3P_FRAME_BASE; omega)).trans hwf1.2.1,
          fun slot hsl f hf => hne_f45 _ (fun _ => by dsimp only; unfold W3P_FRAME_BASE; omega)⟩
      have h3_pos : w3W3 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
        (hne_f45 _ (fun _ => by dsimp only; unfold W3P_OUTER_POS W3P_FRAME_BASE; omega)).trans h1_pos
      have h3_och : w3W3 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) :=
        (hne_f45 _ (fun _ => by dsimp only; unfold W3P_OUTER_CHANGED W3P_FRAME_BASE; omega)).trans h1_och
      have core3 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 s3
          live1 w3Live1 cells2 w3Cells1 words1 w3W3 :=
        ⟨h3_29, h3_30.trans core2.reg30, (hctrl3 1 (by decide)).trans core2.slotDest,
         (hctrl3 2 (by decide)).trans core2.slotDim, hreal3, core2.consts, core2.constOne,
         core2.nativeState, core2.memLattice, core2.fullDet⟩
      by_cases hrem0 : rem' = 0
      · subst hrem0
        obtain ⟨hFr3, h3_21, h3_22, h3_23, h3_24⟩ := h3_done (by dsimp only [frCur]; omega)
        have h3_23' : s3.getReg .x23 = BitVec.ofNat 64 fr0.mode := by
          dsimp only [frCur] at h3_23; rcases hmode with hm | hm <;> simp [hm] at h3_23 ⊢ <;> exact h3_23
        refine ⟨false, b1, och1, s3, st1 + st2 + bs3, cy1 + cy2 + bs3, live1, w3Live1, cells2, w3Cells1, words1, w3W3,
          (hc1.trans hc2).trans hc3, by omega, by omega, core3, hwp1.trans hwp13, hcf1, h3_pos, h3_och,
          hrel1.och_mono, hrel1.unchanged_eq, hOut_all, hSodT, fun h => Bool.noConfusion h,
          fun _ => ⟨hpc3, by dsimp only [frCur] at hFr3; simpa only [show kCur - 1 = 1 by omega] using hFr3,
            h3_21, h3_22, h3_23', h3_24,
            hEqStart1, by simpa only [show kCur - 1 = 1 by omega] using hInv1⟩⟩
      · obtain ⟨hFr3, h3_21, h3_22, h3_23, h3_24⟩ := h3_cont (by dsimp only [frCur]; omega)
        obtain ⟨restarted, b2, och2, s4, stR, cyR, live4, w3Live4, cells4, w3Cells4, words4, w3W4,
            hcR, hstR, hcyR, core4, hwpR, hcfR, h4_pos, h4_och, hR_om, hR_un, hR_out, hR_tgt, hR_rst, hR_done⟩ :=
          ih (kCur - 1) (by omega) (by omega) (by omega) och1 b1 s3 live1 w3Live1 cells2 w3Cells1 words1 w3W3
            core3 hpc3 h3_21 h3_22 h3_23 h3_24 hwp13.2.1 h3_pos h3_och hFr3 hLiveSd1 hSd1_0 hSd1_1 hSd1_2 hEqStart1 hInv1
        have hcap_split : (if kCur ≤ cfg.betaLvl1 then dT else childFrameTrueCap) + (95 * L + 800) +
            ((kCur - 1 - cfg.betaLvl1) * childFrameTrueCap + (min (kCur - 1) cfg.betaLvl1 - 1) * dT + rem' * (95 * L + 800)) = cap := by
          dsimp only [cap]
          by_cases hle : kCur ≤ cfg.betaLvl1
          · rw [ite_eq_left hle]
            have h1 : kCur - cfg.betaLvl1 = 0 := by omega
            have h2 : kCur - 1 - cfg.betaLvl1 = 0 := by omega
            have h3 : min kCur cfg.betaLvl1 = kCur := Nat.min_eq_left hle
            have h4 : min (kCur - 1) cfg.betaLvl1 = kCur - 1 := Nat.min_eq_left (by omega)
            rw [h1, h2, h3, h4]
            have h5 : dT + (kCur - 1 - 1) * dT = (kCur - 1) * dT := by
              have hk2 : kCur - 1 = (kCur - 1 - 1) + 1 := by omega
              conv_rhs => rw [hk2]
              ring
            have h6 : (95 * L + 800) + rem' * (95 * L + 800) = (rem' + 1) * (95 * L + 800) := by ring
            omega
          · rw [ite_eq_right hle]
            have h1 : kCur - cfg.betaLvl1 = (kCur - 1 - cfg.betaLvl1) + 1 := by omega
            have h2 : min kCur cfg.betaLvl1 = cfg.betaLvl1 := Nat.min_eq_right (by omega)
            have h3 : min (kCur - 1) cfg.betaLvl1 = cfg.betaLvl1 := Nat.min_eq_right (by omega)
            rw [h1, h2, h3]; ring
        refine ⟨restarted, b2, och2, s4, (st1 + st2 + bs3) + stR, (cy1 + cy2 + bs3) + cyR,
          live4, w3Live4, cells4, w3Cells4, words4, w3W4, ((hc1.trans hc2).trans hc3).trans hcR,
          by omega, by omega, core4, (hwp1.trans hwp13).trans hwpR, hcf1.trans hcfR, h4_pos, h4_och,
          fun h => hR_om (hrel1.och_mono h),
          fun h => by
            have ⟨hb21, ho1⟩ := hR_un h
            have ⟨hb10, ho0⟩ := hrel1.unchanged_eq ho1
            exact ⟨hb21.trans hb10, ho0⟩,
          fun r hr hout => (hOut_all r hr hout).trans (hR_out r hr hout),
          hSodT.trans hR_tgt, hR_rst, hR_done⟩


end HermiteSVP.Bkz.W3Coroutine
