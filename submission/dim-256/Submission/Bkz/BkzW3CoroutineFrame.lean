import Submission.Bkz.BkzW3CoroutineMid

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

/-- Predicate saying frame `fr'` agrees with `fr` on all immutable frame fields (`mode, base, stop, b1, rep`). -/
def W3FrameSameCfg (fr fr' : W3Frame) : Prop :=
  fr'.mode = fr.mode ∧ fr'.base = fr.base ∧ fr'.stop = fr.stop ∧ fr'.b1 = fr.b1 ∧ fr'.rep = fr.rep

private theorem w3FrameInnerStepCap_eq (cfg : BkzConfig) (maxDim b1 sMax ch0Node childFrameTrueCap : Nat) :
    w3FrameInnerStepCap cfg maxDim b1 sMax ch0Node childFrameTrueCap =
      (1 + (b1 - cfg.betaLvl1)) * (if b1 ≤ cfg.betaLvl1 then w3DirectRunCap cfg maxDim ch0Node true else childFrameTrueCap) +
      (sMax - b1 + cfg.betaLvl1) * w3DirectRunCap cfg maxDim ch0Node true +
      w3DirectRunCap cfg maxDim ch0Node false +
      (sMax + 2) * (95 * hlLimbsAt maxDim maxDim + 800) := rfl

private theorem w3FramePassCap_eq (cfg : BkzConfig) (maxDim b1 sMax ch0Node childFrameTrueCap nodeFinal : Nat) :
    w3FramePassCap cfg maxDim b1 sMax ch0Node childFrameTrueCap nodeFinal =
      (hlResetFuel3 maxDim + 1) * w3FrameInnerStepCap cfg maxDim b1 sMax ch0Node childFrameTrueCap +
      sMax * (28 * hlLimbsAt maxDim maxDim * hlLimbsAt maxDim maxDim + 130 * hlLimbsAt maxDim maxDim + 380) + 100 +
      w3DirectStepCap cfg maxDim maxDim nodeFinal + 100 := rfl

private theorem w3FrameRunCap_eq (cfg : BkzConfig) (maxDim b1 sMax ch0Node childFrameTrueCap nodeFinal : Nat) (rep : Bool) :
    w3FrameRunCap cfg maxDim b1 sMax ch0Node childFrameTrueCap nodeFinal rep =
      (if rep then hlResetFuel1 maxDim + 1 else 1) *
        w3FramePassCap cfg maxDim b1 sMax ch0Node childFrameTrueCap nodeFinal + 120 := rfl

attribute [local irreducible] w3DirectStepCap w3DirectRunCap w3FrameInnerStepCap w3FramePassCap w3FrameRunCap

private theorem w3_inner_cap_p0 {b1 bL1 sMax cB1 dT dF L : Nat} :
    cB1 + 2 * (95 * L + 800) ≤
      (1 + (b1 - bL1)) * cB1 + (sMax - b1 + bL1) * dT + dF + (sMax + 2) * (95 * L + 800) := by
  have h1 : cB1 ≤ (1 + (b1 - bL1)) * cB1 := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 * (95 * L + 800) ≤ (sMax + 2) * (95 * L + 800) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem w3_inner_cap_p1 {b1 bL1 sMax sLen cB1 dT dF L : Nat}
    (hsMax : sLen ≤ sMax) :
    cB1 + (sLen - b1 - 1) * (dT + (95 * L + 800)) + 2 * (95 * L + 800) ≤
      (1 + (b1 - bL1)) * cB1 + (sMax - b1 + bL1) * dT + dF + (sMax + 2) * (95 * L + 800) := by
  have h1 : cB1 ≤ (1 + (b1 - bL1)) * cB1 := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (sLen - b1 - 1) * dT ≤ (sMax - b1 + bL1) * dT := Nat.mul_le_mul_right dT (by omega)
  have h3 : (sLen - b1 - 1) * (95 * L + 800) + 2 * (95 * L + 800) ≤ (sMax + 2) * (95 * L + 800) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add]; omega

private theorem w3_inner_cap_p2 {b1 bL1 sMax sLen dT dF childCap L : Nat}
    (hb1_2 : 2 ≤ b1) (hb1_lt : b1 < sLen) (hsMax : sLen ≤ sMax) :
    let cB1 := if b1 ≤ bL1 then dT else childCap
    cB1 + (sLen - b1 - 1) * (dT + (95 * L + 800)) +
      ((b1 - bL1) * childCap + (min b1 bL1 - 1) * dT + (b1 - 1) * (95 * L + 800)) +
      dF + 3 * (95 * L + 800) ≤
      (1 + (b1 - bL1)) * cB1 + (sMax - b1 + bL1) * dT + dF + (sMax + 2) * (95 * L + 800) := by
  intro cB1
  have hbig : cB1 + (b1 - bL1) * childCap ≤ (1 + (b1 - bL1)) * cB1 := by
    by_cases hle : b1 ≤ bL1
    · have h0 : b1 - bL1 = 0 := by omega
      rw [h0]; simp
    · dsimp only [cB1]; rw [ite_eq_right hle]; ring_nf; exact le_rfl
  have hdir : (sLen - b1 - 1) * dT + (min b1 bL1 - 1) * dT ≤ (sMax - b1 + bL1) * dT := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right dT (by omega)
  have hov : (sLen - b1 - 1) * (95 * L + 800) + (b1 - 1) * (95 * L + 800) + 3 * (95 * L + 800) ≤
      (sMax + 2) * (95 * L + 800) := by
    rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add]; omega

/-- **Single Frame Inner Pass** (`IDX_W3_FRAME_START` → Phases 0 → 1 → 2 → 3 → either early restart
at `IDX_W3_FRAME_START` with `(99/100)` drop of `D[base]*D[cut]*D[stop]`, OR clean arrival at
`IDX_W3_PH_4_TRIM` with `W3FrameClean`!). -/
private theorem w3_frame_inner_step_at {maxDim S a b p k sp outerPos sMax childFrameTrueCap : Nat}
    {cfg : BkzConfig} (fr : W3Frame)
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_64 : cfg.betaLvl1 ≤ 64) (hb1_lt33 : cfg.betaLvl1 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (hmode : fr.mode = 0 ∨ fr.mode = 1) (hb1_2 : 2 ≤ fr.b1) (hb1_lt : fr.b1 < fr.stop - fr.base)
    (hstop : fr.stop ≤ k) (hsMax : fr.stop - fr.base ≤ sMax)
    (hsB : fr.stop - fr.base ≤ cfg.beta) (hsD : fr.stop - fr.base ≤ dualNuDim cfg)
    (hP1_le : fr.stop - fr.base - fr.b1 ≤ cfg.betaLvl1)
    (hP1_b1 : fr.stop - fr.base - fr.b1 ≤ fr.b1)
    (hP3_le : min fr.b1 (fr.stop - fr.base - fr.b1 + 1) ≤ cfg.betaLvl1)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (child : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis sp fr.b1 ch0.nodeUB childFrameTrueCap)
    (och0 : Bool) (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_FRAME_START)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0))
    (hFr : HasW3Frame w3Words (sp - 1) fr) :
    let cut := if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1
    let tgt := if fr.mode = 1 then fr.stop - 1 else fr.base + 1
    ∃ (restarted : Bool) (b1 : Hex.Matrix Int k k) (och1 : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word) (fr' : W3Frame),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ w3FrameInnerStepCap cfg maxDim fr.b1 sMax ch0.nodeUB childFrameTrueCap ∧
      cycles ≤ w3FrameInnerStepCap cfg maxDim fr.b1 sMax ch0.nodeUB childFrameTrueCap ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3FrameWordsPres sp w3Words w3Words' ∧
      W3SubCellsFrame (sp - 1) w3Live w3Live' w3Cells w3Cells' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      W3FrameSameCfg fr fr' ∧
      HasW3Frame w3Words' (sp - 1) fr' ∧
      (och0 = true → och1 = true) ∧
      (och1 = false → b1 = b0 ∧ och0 = false) ∧
      (∀ r (hr : r ≤ k), (r ≤ fr.base ∨ fr.stop ≤ r) → SpanOrDrop99 b0 b1 r hr) ∧
      SpanOrDrop99 b0 b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) ∧
      PrefixEqOfCutEq fr.base (by omega) b0 b1 ∧
      SuffixEqOfCutEq fr.stop hstop b0 b1 ∧
      (restarted = true →
        t.pc = pcAt IDX_W3_FRAME_START ∧
        100 * (Hex.GramSchmidt.Int.gramDet b1 fr.base (by omega) *
               Hex.GramSchmidt.Int.gramDet b1 cut (by dsimp only [cut]; split_ifs <;> omega) *
               Hex.GramSchmidt.Int.gramDet b1 fr.stop hstop) <
          99 * (Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) *
                Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) *
                Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop)) ∧
      (restarted = false →
        t.pc = pcAt IDX_W3_PH_4_TRIM ∧
        W3FrameClean b1 fr.mode fr.base fr.stop fr.b1 (by omega) hstop) := by
  intro cut tgt
  let L := hlLimbsAt maxDim maxDim
  let dT := w3DirectRunCap cfg maxDim ch0.nodeUB true
  let dF := w3DirectRunCap cfg maxDim ch0.nodeUB false
  let cB1 := if fr.b1 ≤ cfg.betaLvl1 then dT else childFrameTrueCap
  have hm1 : 1 ≤ maxDim := by omega
  have hLpos : 0 < L := hlLimbsAt_pos maxDim maxDim
  have hLle : L ≤ detLimbBound cfg :=
    le_trans (Nat.le_add_right _ 2) (hlLimbsAt_add_two_le_det hm1 hs.maxDim_le le_rfl hs.dim_le_cfg)
  obtain ⟨sSt0, hb0s, hB0, hR0, hV0⟩ := core0.nativeState
  have hStartInd : b0.independent := hb0s ▸ hB0.independent
  have hnat0 := hasNativeBase_of_nativeView hV0 core0.constOne
  have hStartL : ∀ r (hr : r ≤ fr.stop), Hex.GramSchmidt.Int.gramDet b0 r (by omega) < 2 ^ (32 * L) := fun r hr => by
    have h1 := det_natAbs_lt_hlLimbs hk1 hkp hp le_rfl basis hinput sSt0 hB0 (hb0s ▸ hR0) (hb0s ▸ core0.fullDet) ⟨r, by omega⟩ (by omega)
    rw [hB0.valid.d_eq r (by omega), hb0s] at h1
    exact lt_of_lt_of_le (by simpa using h1) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 (w3_hlLimbsAt_mono (hkp.trans hp) le_rfl)))
  have hdet0_eq : ∀ r (hr : r ≤ k), cells (.base ⟨.determinant, r⟩) = (Hex.GramSchmidt.Int.gramDet b0 r hr : Int) := fun r hr => by
    rw [hnat0.det_eq r hr, hB0.valid.d_eq r (Nat.lt_succ_of_le hr), hb0s]
  have hdet0_lt : ∀ r (hr : r ≤ fr.stop), (cells (.base ⟨.determinant, r⟩)).natAbs < 2 ^ (32 * L) := fun r hr => by
    rw [hdet0_eq r (by omega)]; simpa using hStartL r hr
  -- Step 1: `blk43_w3FrameStart_at` (`IDX_W3_FRAME_START` → `IDX_W3_LAUNCH_SUB` for Phase 0)
  obtain ⟨s1, bs1, bc1, w3Live1, w3C1, w3W1, hc1, hbs1, hbc1, hpc1, hreal1, hlive1_mono, hsd1_0, hsd1_1, hsd1_2,
      hC1_0, hC1_1, hC1_2, hC1_oth, hFr1, hW1_oth, h1_21, h1_22, h1_23, h1_24, hsl01, h1_29, h1_30⟩ :=
    blk43_w3FrameStart_at fr hs.cfg_valid hs.w3_on hLpos hLle hsp1 hsp2 hmode hb1_lt
      (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) hWSp hFr
      (hdet0_lt fr.base (by omega)) (hdet0_lt cut (by dsimp only [cut]; split_ifs <;> omega)) (hdet0_lt fr.stop le_rfl)
      (hs.w3Access hkp hp) s0 hpc0 core0.reg29 core0.realizes
  have hcf01 : W3SubCellsFrame (sp - 1) w3Live w3Live1 w3Cells w3C1 := by
    refine ⟨hlive1_mono, fun slot hsl j hj => hC1_oth _ ?_ ?_ ?_⟩ <;>
      (intro h; injection h with _ hi; omega)
  have hwp01 : W3FrameWordsPres sp w3Words w3W1 := by
    refine ⟨hW1_oth _ (by intro h; injection h with _ hi; unfold W3P_OUTER_TOUR W3P_FRAME_BASE at hi; omega),
      (hW1_oth _ (by intro h; injection h with _ hi; unfold W3P_SP W3P_FRAME_BASE at hi; omega)).trans hWSp,
      fun slot hsl f hf => hW1_oth _ (by intro h; injection h with _ hi; omega)⟩
  have h1_pos : w3W1 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
    (hW1_oth _ (by intro h; injection h with _ hi; unfold W3P_OUTER_POS W3P_FRAME_BASE at hi; omega)).trans hWPos
  have h1_och : w3W1 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) :=
    (hW1_oth _ (by intro h; injection h with _ hi; unfold W3P_OUTER_CHANGED W3P_FRAME_BASE at hi; omega)).trans hWOCh
  have core1 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s1
      live w3Live1 cells w3C1 words w3W1 :=
    ⟨h1_29, h1_30.trans core0.reg30, (hsl01 1 (by decide)).trans core0.slotDest,
     (hsl01 2 (by decide)).trans core0.slotDim, hreal1, core0.consts, core0.constOne,
     core0.nativeState, core0.memLattice, core0.fullDet⟩
  have hLiveSd1 : ∀ j < 3, w3Live1 ⟨.w3SavedDet, 3 * (sp - 1) + j⟩ := fun j hj => by
    match j with | 0 => exact hsd1_0 | 1 => exact hsd1_1 | 2 => exact hsd1_2 | _ + 3 => omega
  have hSd1_0 : w3C1 ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) : Int) :=
    hC1_0.trans (hdet0_eq fr.base (by omega))
  have hSd1_1 : w3C1 ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) : Int) :=
    hC1_1.trans (hdet0_eq cut (by dsimp only [cut]; split_ifs <;> omega))
  have hSd1_2 : w3C1 ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop : Int) :=
    hC1_2.trans (hdet0_eq fr.stop hstop)
  -- Step 2: Phase 0 child call on `[base, cut)` (mode 0) or `[cut, stop)` (mode 1) with `rep = true`!
  let p0Base := if fr.mode = 1 then cut else fr.base
  let p0Stop := if fr.mode = 1 then fr.stop else cut
  let p0Mode : Bool := decide (fr.mode = 1)
  have hp0_size : p0Stop - p0Base = fr.b1 := by dsimp only [p0Base, p0Stop, cut]; split_ifs <;> omega
  have h1_23' : s1.getReg .x23 = BitVec.ofNat 64 (if p0Mode then 1 else 0) := by
    rw [h1_23]; dsimp only [p0Mode]; rcases hmode with h | h <;> simp [h]
  obtain ⟨bP0, ochP0, _, s2, stP0, cyP0, live2, w3Live2, cells2, w3C2, words2, w3W2,
      hcP0, hstP0, hcyP0, hpc2, core2, hwf2, hcf2, h2_och, _, h2_pos, hrelP0⟩ :=
    child.run p0Base p0Stop outerPos p0Mode och0 (by omega) (by dsimp only [p0Stop, cut]; split_ifs <;> omega) (by omega) hop
      b0 s1 live w3Live1 cells w3C1 words w3W1 core1 hpc1 h1_21 h1_22 h1_23' h1_24 hwp01.2.1 h1_pos h1_och
  rw [hp0_size] at hstP0 hcyP0
  change stP0 ≤ cB1 at hstP0
  change cyP0 ≤ cB1 at hcyP0
  have hFr2 : HasW3Frame w3W2 (sp - 1) { fr with phase := 0 } := hasW3Frame_of_subWordsFrame hsp1 hFr1 hwf2
  have hLiveSd2 : ∀ j < 3, w3Live2 ⟨.w3SavedDet, 3 * (sp - 1) + j⟩ := fun j hj => hcf2.1 _ (hLiveSd1 j hj)
  have hSd2_0 : w3C2 ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) : Int) :=
    (hcf2.2 (sp - 1) (by omega) 0 (by decide)).trans hSd1_0
  have hSd2_1 : w3C2 ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) : Int) :=
    (hcf2.2 (sp - 1) (by omega) 1 (by decide)).trans hSd1_1
  have hSd2_2 : w3C2 ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop : Int) :=
    (hcf2.2 (sp - 1) (by omega) 2 (by decide)).trans hSd1_2
  have hOutP0 : ∀ r (hr : r ≤ k), (r ≤ fr.base ∨ fr.stop ≤ r) → SpanOrDrop99 b0 bP0 r hr :=
    fun r hr hout => hrelP0.outside r hr (by dsimp only [p0Base, p0Stop, cut]; split_ifs <;> omega)
  have hSodP0_B : SpanOrDrop99 b0 bP0 fr.base (by omega) := hOutP0 fr.base (by omega) (Or.inl le_rfl)
  have hSodP0_C : SpanOrDrop99 b0 bP0 cut (by dsimp only [cut]; split_ifs <;> omega) :=
    hrelP0.outside cut (by dsimp only [cut]; split_ifs <;> omega) (by dsimp only [p0Base, p0Stop, cut]; split_ifs <;> omega)
  have hSodP0_S : SpanOrDrop99 b0 bP0 fr.stop hstop := hOutP0 fr.stop hstop (Or.inr le_rfl)
  have hSodP0_T : SpanOrDrop99 b0 bP0 tgt (by dsimp only [tgt]; split_ifs <;> omega) := by
    have heq : tgt = (if p0Mode then p0Stop - 1 else p0Base + 1) := by
      dsimp only [tgt, p0Mode, p0Base, p0Stop, cut]; rcases hmode with h | h <;> simp [h]
    have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → SpanOrDrop99 b0 bP0 r₁ h1 → SpanOrDrop99 b0 bP0 r₂ h2 := by
      intro r₁ r₂ _ _ h h'; subst h; exact h'
    exact hgen _ _ _ _ heq.symm hrelP0.target_sod
  have hwp02 : W3FrameWordsPres sp w3Words w3W2 := hwp01.trans (W3FrameWordsPres.of_subWordsFrame hwf2)
  have hcf02 : W3SubCellsFrame (sp - 1) w3Live w3Live2 w3Cells w3C2 := hcf01.trans (hcf2.weaken (by omega))
  -- Step 3: Phase-0 boundary check!
  obtain ⟨drop0, s3, stB0, cyB0, cells3, hcB0, hstB0, hcyB0, hpc3, core3, hDrop0, hNoDrop0⟩ :=
    w3_frame_boundary_check_at { fr with phase := 0 } hs hk1 hkp hp hsp1 hsp2 (by dsimp only; omega)
      hmode hb1_lt hstop basis hinput b0 b0 bP0 s2 core2 hpc2 hwf2.2.1 hFr2 hLiveSd2
      hStartInd hStartL hSd2_0 hSd2_1 hSd2_2 ⟨rfl, rfl, rfl⟩ hSodP0_B hSodP0_C hSodP0_S
  change stB0 ≤ 95 * L + 600 at hstB0
  change cyB0 ≤ 95 * L + 600 at hcyB0
  have hCap_P0 : cB1 + 2 * (95 * L + 800) ≤ w3FrameInnerStepCap cfg maxDim fr.b1 sMax ch0.nodeUB childFrameTrueCap := by
    rw [w3FrameInnerStepCap_eq]; exact w3_inner_cap_p0
  cases drop0 with
  | true =>
    simp only [↓reduceIte] at hpc3
    refine ⟨true, bP0, ochP0, s3, bs1 + stP0 + stB0, bc1 + cyP0 + cyB0, live2, w3Live2, cells3, w3C2, words2, w3W2,
      { fr with phase := 0 }, (hc1.trans hcP0).trans hcB0, by omega, by omega, core3, hwp02, hcf02,
      h2_pos, h2_och, ⟨rfl, rfl, rfl, rfl, rfl⟩, hFr2, hrelP0.och_mono, hrelP0.unchanged_eq,
      hOutP0, hSodP0_T, hrelP0.prefix_eq_of_cut_eq.weaken (by dsimp only [p0Base, cut]; split_ifs <;> omega),
      hrelP0.suffix_eq_of_cut_eq.weaken (by dsimp only [p0Stop, cut]; split_ifs <;> omega),
      fun _ => ⟨hpc3, hDrop0 rfl⟩, fun h => Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
    obtain ⟨hEq0_B, hEq0_C, hEq0_S⟩ := hNoDrop0 rfl
    have hEqStartP0 : Hex.GramSchmidt.Int.gramDet bP0 fr.base (by omega) = Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) ∧
        Hex.GramSchmidt.Int.gramDet bP0 cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) ∧
        Hex.GramSchmidt.Int.gramDet bP0 fr.stop hstop = Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop :=
      ⟨hEq0_B.1, hEq0_C.1, hEq0_S.1⟩
    -- Step 4: `blk44_phase0_at` → Phase 1 (if `b1 < s - 1`) OR Phase 2 directly (if `s - 1 ≤ b1`)!
    obtain ⟨s4, bs4, w3W4, hc4, hbs4, hpc4, hreal4, h4_oth, h4_p1, h4_p2, hctrl4, h4_29, h4_30⟩ :=
      blk44_phase0_at { fr with phase := 0 } hs.cfg_valid hs.w3_on hsp1 hsp2 rfl hmode hb1_2 hb1_lt
        (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) hwf2.2.1 hFr2 (hs.w3Access hkp hp) s3 hpc3 core3.reg29 core3.realizes
    have hne_45 : ∀ w : W3Word, (w.kind = .w3Persist → w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 4 ∧
        w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 5) → w3W4 w = w3W2 w := fun w hw =>
      h4_oth w (fun h => by rw [h] at hw; exact (hw rfl).1 rfl) (fun h => by rw [h] at hw; exact (hw rfl).2 rfl)
    have hwp24 : W3FrameWordsPres sp w3W2 w3W4 :=
      ⟨hne_45 _ (fun _ => by dsimp only; unfold W3P_OUTER_TOUR W3P_FRAME_BASE; omega),
       (hne_45 _ (by intro _; dsimp only; unfold W3P_SP W3P_FRAME_BASE; omega)).trans hwf2.2.1,
       fun slot hsl f hf => hne_45 _ (fun _ => by dsimp only; unfold W3P_FRAME_BASE; omega)⟩
    have h4_pos : w3W4 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
      (hne_45 _ (fun _ => by dsimp only; unfold W3P_OUTER_POS W3P_FRAME_BASE; omega)).trans h2_pos
    have h4_och : w3W4 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if ochP0 then 1 else 0) :=
      (hne_45 _ (fun _ => by dsimp only; unfold W3P_OUTER_CHANGED W3P_FRAME_BASE; omega)).trans h2_och
    have core4 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bP0 s4
        live2 w3Live2 cells3 w3C2 words2 w3W4 :=
      ⟨h4_29, h4_30.trans core3.reg30, (hctrl4 1 (by decide)).trans core3.slotDest,
       (hctrl4 2 (by decide)).trans core3.slotDim, hreal4, core3.consts, core3.constOne,
       core3.nativeState, core3.memLattice, core3.fullDet⟩
    have hP0_inv1 : W3Phase1Inv bP0 fr.mode fr.base fr.stop fr.b1 (fr.stop - fr.base - 1) hstop := by
      have hcl := hrelP0.clean_of_rep rfl
      rcases hmode with h0 | h1
      · simp only [W3Phase1Inv, h0, ↓reduceIte]
        simp only [h0, p0Mode, p0Base, p0Stop, cut, Nat.zero_ne_one, ↓reduceIte, decide_false, Bool.false_eq_true] at hcl
        exact ⟨hcl, fun i hi1 hi2 => by omega⟩
      · simp only [W3Phase1Inv, h1, Nat.one_ne_zero, ↓reduceIte]
        simp only [h1, p0Mode, p0Base, p0Stop, cut, ↓reduceIte, decide_true] at hcl
        exact ⟨hcl, fun i hi1 hi2 => by omega⟩
    -- Unified Phase-1 step (runs `w3_frame_phase1_loop_at` if `fr.b1 < s - 1`, else 0 steps)!
    have hAfterP1 : ∃ (rst1 : Bool) (bP1 : Hex.Matrix Int k k) (ochP1 : Bool) (s5 : State) (stP1 cyP1 : Nat)
        (live5 : BkzCell → Prop) (w3Live5 : W3Cell → Prop)
        (cells5 : AnyCell → Int) (w3C5 : W3Cell → Int)
        (words5 : BkzWord → Word) (w3W5 : W3Word → Word) (fr5 : W3Frame),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s4 s5 stP1 cyP1 ∧
        stP1 ≤ (fr.stop - fr.base - fr.b1 - 1) * (dT + (95 * L + 800)) ∧
        cyP1 ≤ (fr.stop - fr.base - fr.b1 - 1) * (dT + (95 * L + 800)) ∧
        W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bP1 s5
          live5 w3Live5 cells5 w3C5 words5 w3W5 ∧
        W3FrameWordsPres sp w3W4 w3W5 ∧
        W3SubCellsFrame sp w3Live2 w3Live5 w3C2 w3C5 ∧
        w3W5 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        w3W5 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if ochP1 then 1 else 0) ∧
        W3FrameSameCfg fr fr5 ∧ HasW3Frame w3W5 (sp - 1) fr5 ∧
        (ochP0 = true → ochP1 = true) ∧
        (ochP1 = false → bP1 = bP0 ∧ ochP0 = false) ∧
        (∀ r (hr : r ≤ k), (r ≤ fr.base ∨ fr.stop ≤ r) → SpanOrDrop99 bP0 bP1 r hr) ∧
        SpanOrDrop99 bP0 bP1 tgt (by dsimp only [tgt]; split_ifs <;> omega) ∧
        PrefixEqOfCutEq fr.base (by omega) bP0 bP1 ∧
        SuffixEqOfCutEq fr.stop hstop bP0 bP1 ∧
        (rst1 = true →
          s5.pc = pcAt IDX_W3_FRAME_START ∧
          100 * (Hex.GramSchmidt.Int.gramDet bP1 fr.base (by omega) *
                 Hex.GramSchmidt.Int.gramDet bP1 cut (by dsimp only [cut]; split_ifs <;> omega) *
                 Hex.GramSchmidt.Int.gramDet bP1 fr.stop hstop) <
            99 * (Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) *
                  Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) *
                  Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop)) ∧
        (rst1 = false →
          s5.pc = pcAt IDX_W3_LAUNCH_SUB ∧
          HasW3Frame w3W5 (sp - 1) { fr with phase := 2, k := fr.b1 } ∧
          s5.getReg .x21 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + 1 else fr.stop - 1 - fr.b1) ∧
          s5.getReg .x22 = BitVec.ofNat 64 (if fr.mode = 0 then fr.base + fr.b1 + 1 else fr.stop - 1) ∧
          s5.getReg .x23 = BitVec.ofNat 64 (if fr.mode = 0 then 1 else 0) ∧
          s5.getReg .x24 = BitVec.ofNat 64 1 ∧
          (Hex.GramSchmidt.Int.gramDet bP1 fr.base (by omega) = Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) ∧
            Hex.GramSchmidt.Int.gramDet bP1 cut (by dsimp only [cut]; split_ifs <;> omega) = Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) ∧
            Hex.GramSchmidt.Int.gramDet bP1 fr.stop hstop = Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop) ∧
          W3Phase2Inv bP1 fr.mode fr.base fr.stop fr.b1 fr.b1 hstop) := by
      by_cases hp1 : fr.b1 < fr.stop - fr.base - 1
      · obtain ⟨hFr4, h4_21, h4_22, h4_23, h4_24⟩ := h4_p1 hp1
        obtain ⟨rst1, bP1, ochP1, s5, stP1, cyP1, live5, w3Live5, cells5, w3C5, words5, w3W5,
            hcP1, hstP1, hcyP1, core5, hwp5, hcf5, h5_pos, h5_och, h5_om, h5_un, h5_out, h5_tgt, h5_pref, h5_suf, h5_rst, h5_done⟩ :=
          w3_frame_phase1_loop_at fr hs hk1 hkp hp hsp1 hsp2 hop hmode hb1_2 hb1_lt hstop hP1_le hP1_b1
            basis hinput child b0 hStartInd hStartL (fr.stop - fr.base - 1 - fr.b1)
            (fr.stop - fr.base - 1) (by omega) (by omega) (by omega) ochP0 bP0 s4 live2 w3Live2 cells3 w3C2 words2 w3W4
            core4 hpc4 h4_21 h4_22 h4_23 h4_24 hwp24.2.1 h4_pos h4_och hFr4 hLiveSd2 hSd2_0 hSd2_1 hSd2_2 hEqStartP0 hP0_inv1
        have hrem_eq : fr.stop - fr.base - 1 - fr.b1 = fr.stop - fr.base - fr.b1 - 1 := by omega
        rw [hrem_eq] at hstP1 hcyP1
        cases rst1 with
        | true =>
          obtain ⟨hpc5, ⟨ph, k', hFr5⟩, hdrop5⟩ := h5_rst rfl
          exact ⟨true, bP1, ochP1, s5, stP1, cyP1, live5, w3Live5, cells5, w3C5, words5, w3W5,
            { fr with phase := ph, k := k' }, hcP1, hstP1, hcyP1, core5, hwp5, hcf5, h5_pos, h5_och,
            ⟨rfl, rfl, rfl, rfl, rfl⟩, hFr5, h5_om, h5_un, h5_out, h5_tgt, h5_pref, h5_suf,
            fun _ => ⟨hpc5, hdrop5⟩, fun h => Bool.noConfusion h⟩
        | false =>
          obtain ⟨hpc5, hFr5, h5_21, h5_22, h5_23, h5_24, h5_eqs, h5_inv2⟩ := h5_done rfl
          exact ⟨false, bP1, ochP1, s5, stP1, cyP1, live5, w3Live5, cells5, w3C5, words5, w3W5,
            { fr with phase := 2, k := fr.b1 }, hcP1, hstP1, hcyP1, core5, hwp5, hcf5, h5_pos, h5_och,
            ⟨rfl, rfl, rfl, rfl, rfl⟩, hFr5, h5_om, h5_un, h5_out, h5_tgt, h5_pref, h5_suf,
            fun h => Bool.noConfusion h, fun _ => ⟨hpc5, hFr5, h5_21, h5_22, h5_23, h5_24, h5_eqs, h5_inv2⟩⟩
      · obtain ⟨hFr4, h4_21, h4_22, h4_23, h4_24⟩ := h4_p2 (by dsimp only; omega)
        have hP0_inv2 : W3Phase2Inv bP0 fr.mode fr.base fr.stop fr.b1 fr.b1 hstop := by
          refine ⟨by simpa only [show fr.stop - fr.base - 1 = fr.b1 by omega] using hP0_inv1, ?_⟩
          split_ifs
          · intro i hi1 hi2 _; omega
          · intro i hi1 hi2; omega
        exact ⟨false, bP0, ochP0, s4, 0, 0, live2, w3Live2, cells3, w3C2, words2, w3W4,
          { fr with phase := 2, k := fr.b1 }, Cps.refl _ _ _, Nat.zero_le _, Nat.zero_le _,
          core4, W3FrameWordsPres.refl sp w3W4 hwp24.2.1, W3SubCellsFrame.refl sp w3Live2 w3C2,
          h4_pos, h4_och, ⟨rfl, rfl, rfl, rfl, rfl⟩, hFr4, id, fun h => ⟨rfl, h⟩,
          fun r hr _ => SpanOrDrop99.refl bP0 r hr, SpanOrDrop99.refl bP0 tgt (by dsimp only [tgt]; split_ifs <;> omega),
          PrefixEqOfCutEq.refl fr.base (by omega) bP0,
          SuffixEqOfCutEq.refl fr.stop hstop bP0,
          fun h => Bool.noConfusion h, fun _ => ⟨hpc4, hFr4, h4_21, h4_22, h4_23, h4_24, hEqStartP0, hP0_inv2⟩⟩
    obtain ⟨rst1, bP1, ochP1, s5, stP1, cyP1, live5, w3Live5, cells5, w3C5, words5, w3W5, fr5,
        hcP1, hstP1, hcyP1, core5, hwp45, hcf25, h5_pos, h5_och, h5_cfg, hFr5, h5_om, h5_un, h5_out, h5_tgt, h5_pref, h5_suf, h5_rst, h5_done⟩ := hAfterP1
    have hwp05 : W3FrameWordsPres sp w3Words w3W5 := (hwp02.trans hwp24).trans hwp45
    have hcf05 : W3SubCellsFrame (sp - 1) w3Live w3Live5 w3Cells w3C5 := hcf02.trans (hcf25.weaken (by omega))
    have hc_05 := (((hc1.trans hcP0).trans hcB0).trans hc4).trans hcP1
    have hOut_05 : ∀ r (hr : r ≤ k), (r ≤ fr.base ∨ fr.stop ≤ r) → SpanOrDrop99 b0 bP1 r hr :=
      fun r hr hout => (hOutP0 r hr hout).trans (h5_out r hr hout)
    have hTgt_05 : SpanOrDrop99 b0 bP1 tgt (by dsimp only [tgt]; split_ifs <;> omega) := hSodP0_T.trans h5_tgt
    have hPref_05 : PrefixEqOfCutEq fr.base (by omega) b0 bP1 :=
      (hrelP0.prefix_eq_of_cut_eq.weaken (by dsimp only [p0Base, cut]; split_ifs <;> omega)).trans
        (fun r hr hle => (hOutP0 r hr (Or.inl hle)).le)
        (fun r hr hle => (h5_out r hr (Or.inl hle)).le) h5_pref
    have hSuf_05 : SuffixEqOfCutEq fr.stop hstop b0 bP1 :=
      (hrelP0.suffix_eq_of_cut_eq.weaken (by dsimp only [p0Stop, cut]; split_ifs <;> omega)).trans
        (fun r hr hge => (hOutP0 r hr (Or.inr hge)).le)
        (fun r hr hge => (h5_out r hr (Or.inr hge)).le) h5_suf
    have hOm_05 : och0 = true → ochP1 = true := fun h => h5_om (hrelP0.och_mono h)
    have hUn_05 : ochP1 = false → bP1 = b0 ∧ och0 = false := fun h => by
      have ⟨h1, h2⟩ := h5_un h; have ⟨h3, h4⟩ := hrelP0.unchanged_eq h2; exact ⟨h1.trans h3, h4⟩
    have hP1_budget : cB1 + (fr.stop - fr.base - fr.b1 - 1) * (dT + (95 * L + 800)) + 2 * (95 * L + 800) ≤
        w3FrameInnerStepCap cfg maxDim fr.b1 sMax ch0.nodeUB childFrameTrueCap := by
      rw [w3FrameInnerStepCap_eq]; exact w3_inner_cap_p1 hsMax
    cases rst1 with
    | true =>
      obtain ⟨hpc5, hdrop5⟩ := h5_rst rfl
      refine ⟨true, bP1, ochP1, s5, bs1 + stP0 + stB0 + bs4 + stP1, bc1 + cyP0 + cyB0 + bs4 + cyP1,
        live5, w3Live5, cells5, w3C5, words5, w3W5, fr5, hc_05, by omega, by omega, core5,
        hwp05, hcf05, h5_pos, h5_och, h5_cfg, hFr5, hOm_05, hUn_05, hOut_05, hTgt_05, hPref_05, hSuf_05,
        fun _ => ⟨hpc5, hdrop5⟩, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨hpc5, hFr5', h5_21, h5_22, h5_23, h5_24, hEqStartP1, hInv2⟩ := h5_done rfl
      have hLiveSd5 : ∀ j < 3, w3Live5 ⟨.w3SavedDet, 3 * (sp - 1) + j⟩ := fun j hj => hcf25.1 _ (hLiveSd2 j hj)
      have hSd5_0 : w3C5 ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) : Int) :=
        (hcf25.2 (sp - 1) (by omega) 0 (by decide)).trans hSd2_0
      have hSd5_1 : w3C5 ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) : Int) :=
        (hcf25.2 (sp - 1) (by omega) 1 (by decide)).trans hSd2_1
      have hSd5_2 : w3C5 ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop : Int) :=
        (hcf25.2 (sp - 1) (by omega) 2 (by decide)).trans hSd2_2
      -- Step 5: Phase 2 loop (`kCur = fr.b1` down to `2`)!
      obtain ⟨rst2, bP2, ochP2, s6, stP2, cyP2, live6, w3Live6, cells6, w3C6, words6, w3W6,
          hcP2, hstP2, hcyP2, core6, hwp56, hcf56, h6_pos, h6_och, h6_om, h6_un, h6_out, h6_tgt, h6_pref, h6_suf, h6_rst, h6_done⟩ :=
        w3_frame_phase2_loop_at fr hs hk1 hkp hp hsp1 hsp2 hop hmode hb1_2 hb1_lt hstop
          basis hinput child b0 hStartInd hStartL (fr.b1 - 1)
          fr.b1 (by omega) (by omega) le_rfl ochP1 bP1 s5 live5 w3Live5 cells5 w3C5 words5 w3W5
          core5 hpc5 h5_21 h5_22 h5_23 h5_24 hwp05.2.1 h5_pos h5_och hFr5' hLiveSd5 hSd5_0 hSd5_1 hSd5_2 hEqStartP1 hInv2
      have hwp06 : W3FrameWordsPres sp w3Words w3W6 := hwp05.trans hwp56
      have hcf06 : W3SubCellsFrame (sp - 1) w3Live w3Live6 w3Cells w3C6 := hcf05.trans (hcf56.weaken (by omega))
      have hc_06 := hc_05.trans hcP2
      have hOut_06 : ∀ r (hr : r ≤ k), (r ≤ fr.base ∨ fr.stop ≤ r) → SpanOrDrop99 b0 bP2 r hr :=
        fun r hr hout => (hOut_05 r hr hout).trans (h6_out r hr hout)
      have hTgt_06 : SpanOrDrop99 b0 bP2 tgt (by dsimp only [tgt]; split_ifs <;> omega) := hTgt_05.trans h6_tgt
      have hPref_06 : PrefixEqOfCutEq fr.base (by omega) b0 bP2 :=
        hPref_05.trans (fun r hr hle => (hOut_05 r hr (Or.inl hle)).le)
          (fun r hr hle => (h6_out r hr (Or.inl hle)).le) h6_pref
      have hSuf_06 : SuffixEqOfCutEq fr.stop hstop b0 bP2 :=
        hSuf_05.trans (fun r hr hge => (hOut_05 r hr (Or.inr hge)).le)
          (fun r hr hge => (h6_out r hr (Or.inr hge)).le) h6_suf
      have hOm_06 : och0 = true → ochP2 = true := fun h => h6_om (hOm_05 h)
      have hUn_06 : ochP2 = false → bP2 = b0 ∧ och0 = false := fun h => by
        have ⟨h1, h2⟩ := h6_un h; have ⟨h3, h4⟩ := hUn_05 h2; exact ⟨h1.trans h3, h4⟩
      have hP2_budget : cB1 + (fr.stop - fr.base - fr.b1 - 1) * (dT + (95 * L + 800)) +
          ((fr.b1 - cfg.betaLvl1) * childFrameTrueCap + (min fr.b1 cfg.betaLvl1 - 1) * dT + (fr.b1 - 1) * (95 * L + 800)) +
          dF + 3 * (95 * L + 800) ≤
          w3FrameInnerStepCap cfg maxDim fr.b1 sMax ch0.nodeUB childFrameTrueCap := by
        rw [w3FrameInnerStepCap_eq]; exact w3_inner_cap_p2 hb1_2 hb1_lt hsMax
      change stP2 ≤ (fr.b1 - cfg.betaLvl1) * childFrameTrueCap + (min fr.b1 cfg.betaLvl1 - 1) * dT + (fr.b1 - 1) * (95 * L + 800) at hstP2
      change cyP2 ≤ (fr.b1 - cfg.betaLvl1) * childFrameTrueCap + (min fr.b1 cfg.betaLvl1 - 1) * dT + (fr.b1 - 1) * (95 * L + 800) at hcyP2
      cases rst2 with
      | true =>
        obtain ⟨hpc6, ⟨ph, k', hFr6⟩, hdrop6⟩ := h6_rst rfl
        refine ⟨true, bP2, ochP2, s6, (bs1 + stP0 + stB0 + bs4 + stP1) + stP2, (bc1 + cyP0 + cyB0 + bs4 + cyP1) + cyP2,
          live6, w3Live6, cells6, w3C6, words6, w3W6, { fr with phase := ph, k := k' },
          hc_06, by omega, by omega, core6, hwp06, hcf06, h6_pos, h6_och, ⟨rfl, rfl, rfl, rfl, rfl⟩, hFr6,
          hOm_06, hUn_06, hOut_06, hTgt_06, hPref_06, hSuf_06, fun _ => ⟨hpc6, hdrop6⟩, fun h => Bool.noConfusion h⟩
      | false =>
        obtain ⟨hpc6, hFr6, h6_21, h6_22, h6_23, h6_24, hEqStartP2, hInv2_done⟩ := h6_done rfl
        have hLiveSd6 : ∀ j < 3, w3Live6 ⟨.w3SavedDet, 3 * (sp - 1) + j⟩ := fun j hj => hcf56.1 _ (hLiveSd5 j hj)
        have hSd6_0 : w3C6 ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) : Int) :=
          (hcf56.2 (sp - 1) (by omega) 0 (by decide)).trans hSd5_0
        have hSd6_1 : w3C6 ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) : Int) :=
          (hcf56.2 (sp - 1) (by omega) 1 (by decide)).trans hSd5_1
        have hSd6_2 : w3C6 ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop : Int) :=
          (hcf56.2 (sp - 1) (by omega) 2 (by decide)).trans hSd5_2
        -- Step 6: Phase 3 — ALWAYS Level-0 Direct with `rep = false`!
        let len := min (2 * fr.b1 - 1) (fr.stop - fr.base)
        let p3Base := if fr.mode = 0 then fr.base + fr.b1 - 1 else fr.stop - len
        let p3Stop := if fr.mode = 0 then fr.base + len else fr.stop - fr.b1 + 1
        let p3Mode : Bool := decide (fr.mode = 1)
        have hp3_size : p3Stop - p3Base = min fr.b1 (fr.stop - fr.base - fr.b1 + 1) := by
          dsimp only [p3Base, p3Stop, len]; split_ifs <;> omega
        have hp3_pos : p3Base + 2 ≤ p3Stop := by omega
        have hp3_stop : p3Stop ≤ k := by dsimp only [p3Stop, len]; split_ifs <;> omega
        have hp3_L1 : p3Stop - p3Base ≤ cfg.betaLvl1 := by omega
        have h6_23' : s6.getReg .x23 = BitVec.ofNat 64 (if p3Mode then 1 else 0) := by
          rw [h6_23]; dsimp only [p3Mode]; rcases hmode with h | h <;> simp [h]
        obtain ⟨bP3, ochP3, lastCh3, s7, stP3, cyP3, live7, w3Live7, cells7, w3C7, words7, w3W7,
            hcP3, hstP3, hcyP3, hpc7, core7, hwf7, hcf7, h7_och, h7_lc, _, h7_pos_fn, hP3_eq, hrelP3⟩ :=
          w3_direct_launch_at (mode := p3Mode) (rep := false) (och0 := ochP2) hs hb1_64 hb1_lt33 ch0
            hk1 hkp hp hp3_pos hp3_stop hp3_L1 (by omega) (by omega) hsp2 hop basis hinput bP2 s6 core6
            hpc6 h6_21 h6_22 h6_23' h6_24 (fun h0 _ => by omega) hwp06.2.1 h6_pos h6_och
        rw [ite_eq_right (by omega : sp ≠ 0)] at hpc7
        have h7_pos : w3W7 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos := h7_pos_fn (by omega)
        have hFr7 : HasW3Frame w3W7 (sp - 1) { fr with phase := 3, k := 1 } := hasW3Frame_of_subWordsFrame hsp1 hFr6 hwf7
        have hLiveSd7 : ∀ j < 3, w3Live7 ⟨.w3SavedDet, 3 * (sp - 1) + j⟩ := fun j hj => hcf7.1 _ (hLiveSd6 j hj)
        have hSd7_0 : w3C7 ⟨.w3SavedDet, 3 * (sp - 1) + 0⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.base (by omega) : Int) :=
          (hcf7.2 (sp - 1) (by omega) 0 (by decide)).trans hSd6_0
        have hSd7_1 : w3C7 ⟨.w3SavedDet, 3 * (sp - 1) + 1⟩ = (Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) : Int) :=
          (hcf7.2 (sp - 1) (by omega) 1 (by decide)).trans hSd6_1
        have hSd7_2 : w3C7 ⟨.w3SavedDet, 3 * (sp - 1) + 2⟩ = (Hex.GramSchmidt.Int.gramDet b0 fr.stop hstop : Int) :=
          (hcf7.2 (sp - 1) (by omega) 2 (by decide)).trans hSd6_2
        have hOutP3 : ∀ r (hr : r ≤ k), (r ≤ fr.base ∨ fr.stop ≤ r) → SpanOrDrop99 bP2 bP3 r hr :=
          fun r hr hout => hrelP3.outside r hr (by dsimp only [p3Base, p3Stop, len]; split_ifs <;> omega)
        have hSodP3_B : SpanOrDrop99 bP2 bP3 fr.base (by omega) := hOutP3 fr.base (by omega) (Or.inl le_rfl)
        have hSodP3_S : SpanOrDrop99 bP2 bP3 fr.stop hstop := hOutP3 fr.stop hstop (Or.inr le_rfl)
        have hSodP3_T : SpanOrDrop99 bP2 bP3 tgt (by dsimp only [tgt]; split_ifs <;> omega) :=
          hrelP3.outside tgt (by dsimp only [tgt]; split_ifs <;> omega) (by dsimp only [tgt, p3Base, p3Stop, len]; rcases hmode with h | h <;> simp [h] <;> omega)
        have hcut_p3 : cut = (if p3Mode then p3Stop - 1 else p3Base + 1) := by
          dsimp only [cut, p3Mode, p3Base, p3Stop, len]; rcases hmode with h | h <;> simp [h] <;> omega
        have hSodP3_C : SpanOrDrop99 bP2 bP3 cut (by dsimp only [cut]; split_ifs <;> omega) := by
          have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → SpanOrDrop99 bP2 bP3 r₁ h1 → SpanOrDrop99 bP2 bP3 r₂ h2 := by
            intro r₁ r₂ _ _ h h'; subst h; exact h'
          exact hgen _ _ _ _ hcut_p3.symm hrelP3.target_sod
        -- Step 7: Phase-3 boundary check + `blk44_phase3_at`!
        obtain ⟨drop3, s8, stB3, cyB3, cells8, hcB3, hstB3, hcyB3, hpc8, core8, hDrop3, hNoDrop3⟩ :=
          w3_frame_boundary_check_at { fr with phase := 3, k := 1 } hs hk1 hkp hp hsp1 hsp2 (by dsimp only; omega)
            hmode hb1_lt hstop basis hinput b0 bP2 bP3 s7 core7 hpc7 hwf7.2.1 hFr7 hLiveSd7
            hStartInd hStartL hSd7_0 hSd7_1 hSd7_2 hEqStartP2 hSodP3_B hSodP3_C hSodP3_S
        change stP3 ≤ dF at hstP3
        change cyP3 ≤ dF at hcyP3
        change stB3 ≤ 95 * L + 600 at hstB3
        change cyB3 ≤ 95 * L + 600 at hcyB3
        have hwp07 : W3FrameWordsPres sp w3Words w3W7 := hwp06.trans (W3FrameWordsPres.of_subWordsFrame hwf7)
        have hcf07 : W3SubCellsFrame (sp - 1) w3Live w3Live7 w3Cells w3C7 := hcf06.trans (hcf7.weaken (by omega))
        have hc_08 := (hc_06.trans hcP3).trans hcB3
        have hOut_07 : ∀ r (hr : r ≤ k), (r ≤ fr.base ∨ fr.stop ≤ r) → SpanOrDrop99 b0 bP3 r hr :=
          fun r hr hout => (hOut_06 r hr hout).trans (hOutP3 r hr hout)
        have hTgt_07 : SpanOrDrop99 b0 bP3 tgt (by dsimp only [tgt]; split_ifs <;> omega) := hTgt_06.trans hSodP3_T
        have hPref_07 : PrefixEqOfCutEq fr.base (by omega) b0 bP3 :=
          hPref_06.trans (fun r hr hle => (hOut_06 r hr (Or.inl hle)).le)
            (fun r hr hle => (hOutP3 r hr (Or.inl hle)).le)
            (hrelP3.prefix_eq_of_cut_eq.weaken (by dsimp only [p3Base, len]; split_ifs <;> omega))
        have hSuf_07 : SuffixEqOfCutEq fr.stop hstop b0 bP3 :=
          hSuf_06.trans (fun r hr hge => (hOut_06 r hr (Or.inr hge)).le)
            (fun r hr hge => (hOutP3 r hr (Or.inr hge)).le)
            (hrelP3.suffix_eq_of_cut_eq.weaken (by dsimp only [p3Stop, len]; split_ifs <;> omega))
        have hOm_07 : och0 = true → ochP3 = true := fun h => hrelP3.och_mono (hOm_06 h)
        have hUn_07 : ochP3 = false → bP3 = b0 ∧ och0 = false := fun h => by
          have ⟨h1, h2⟩ := hrelP3.unchanged_eq h; have ⟨h3, h4⟩ := hUn_06 h2; exact ⟨h1.trans h3, h4⟩
        cases drop3 with
        | true =>
          simp only [↓reduceIte] at hpc8
          refine ⟨true, bP3, ochP3, s8, _, _, live7, w3Live7, cells8, w3C7, words7, w3W7,
            { fr with phase := 3, k := 1 }, hc_08, by omega, by omega, core8, hwp07, hcf07,
            h7_pos, h7_och, ⟨rfl, rfl, rfl, rfl, rfl⟩, hFr7, hOm_07, hUn_07, hOut_07, hTgt_07, hPref_07, hSuf_07,
            fun _ => ⟨hpc8, hDrop3 rfl⟩, fun h => Bool.noConfusion h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hpc8
          obtain ⟨s9, bs9, hc9, hbs9, hpc9, hm9, h9_29, h9_30⟩ :=
            blk44_phase3_at { fr with phase := 3, k := 1 } hs.cfg_valid hs.w3_on hsp1 hsp2 rfl
              hwf7.2.1 h7_lc hFr7 (hs.w3Access hkp hp) s8 hpc8 core8.reg29 core8.realizes
          have core9 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bP3 s9
              live7 w3Live7 cells8 w3C7 words7 w3W7 :=
            ⟨h9_29, h9_30.trans core8.reg30, (getMem_of_mem_eq hm9 _).trans core8.slotDest,
             (getMem_of_mem_eq hm9 _).trans core8.slotDim, core8.realizes.of_mem_eq hm9,
             core8.consts, core8.constOne, core8.nativeState, core8.memLattice, core8.fullDet⟩
          cases lastCh3 with
          | true =>
            simp only [↓reduceIte] at hpc9
            have ⟨hEq2_B, hEq2_C, hEq2_S⟩ := hEqStartP2
            have hdrop_cut : 100 * Hex.GramSchmidt.Int.gramDet bP3 cut (by dsimp only [cut]; split_ifs <;> omega) <
                99 * Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) := by
              have h1 := hrelP3.target_drop_of_lastCh rfl
              rw [Hex.GramSchmidt.Int.gramDet_subst_val bP3 _ cut (by split_ifs <;> omega) (by dsimp only [cut]; split_ifs <;> omega) hcut_p3.symm,
                  Hex.GramSchmidt.Int.gramDet_subst_val bP2 _ cut (by split_ifs <;> omega) (by dsimp only [cut]; split_ifs <;> omega) hcut_p3.symm,
                  hEq2_C] at h1
              exact h1
            have hdrop_tri := reset_fuel_drop_triple (gramDet_pos_all b0 hStartInd fr.base (by omega))
              (gramDet_pos_all b0 hStartInd cut (by dsimp only [cut]; split_ifs <;> omega)) (gramDet_pos_all b0 hStartInd fr.stop hstop)
              (hSodP3_B.le.trans_eq hEq2_B) (hSodP3_C.le.trans_eq hEq2_C) (hSodP3_S.le.trans_eq hEq2_S)
              (Or.inr (Or.inl hdrop_cut))
            refine ⟨true, bP3, ochP3, s9, _, _, live7, w3Live7, cells8, w3C7, words7, w3W7,
              { fr with phase := 3, k := 1 }, hc_08.trans hc9, by omega, by omega, core9, hwp07, hcf07,
              h7_pos, h7_och, ⟨rfl, rfl, rfl, rfl, rfl⟩, hFr7, hOm_07, hUn_07, hOut_07, hTgt_07, hPref_07, hSuf_07,
              fun _ => ⟨hpc9, hdrop_tri⟩, fun h => Bool.noConfusion h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hpc9
            have hb32 : bP3 = bP2 := hP3_eq rfl rfl
            have hclean_all : W3FrameClean bP3 fr.mode fr.base fr.stop fr.b1 (by omega) hstop := by
              have hcl3 := hrelP3.clean_of_not_lastCh rfl
              rcases hmode with h0 | h1
              · simp only [W3FrameClean, h0, ↓reduceIte]
                simp only [W3Phase2Inv, W3Phase1Inv, h0, ↓reduceIte] at hInv2_done
                simp only [h0, p3Mode, p3Base, p3Stop, len, Nat.zero_ne_one, ↓reduceIte, decide_false, Bool.false_eq_true] at hcl3
                rw [hb32]
                refine ⟨hInv2_done.1.1, hb32 ▸ hcl3, fun i hi2 his => ?_⟩
                by_cases hib : i ≤ fr.b1
                · rw [ite_eq_left hib]; exact hInv2_done.2 i (by omega) hib his
                · rw [ite_eq_right hib]; exact hInv2_done.1.2 i (by omega) his
              · simp only [W3FrameClean, h1, Nat.one_ne_zero, ↓reduceIte]
                simp only [W3Phase2Inv, W3Phase1Inv, h1, Nat.one_ne_zero, ↓reduceIte] at hInv2_done
                simp only [h1, p3Mode, p3Base, p3Stop, len, ↓reduceIte, decide_true] at hcl3
                rw [hb32]
                refine ⟨hInv2_done.1.1, fun _ => hb32 ▸ hcl3, fun u hu2 hus => ?_⟩
                by_cases hub : u ≤ fr.b1
                · rw [ite_eq_left hub]; exact hInv2_done.2 u (by omega) hub
                · rw [ite_eq_right hub]; exact hInv2_done.1.2 u (by omega) hus
            refine ⟨false, bP3, ochP3, s9, _, _, live7, w3Live7, cells8, w3C7, words7, w3W7,
              { fr with phase := 3, k := 1 }, hc_08.trans hc9, by omega, by omega, core9, hwp07, hcf07,
              h7_pos, h7_och, ⟨rfl, rfl, rfl, rfl, rfl⟩, hFr7, hOm_07, hUn_07, hOut_07, hTgt_07, hPref_07, hSuf_07,
              fun h => Bool.noConfusion h, fun _ => ⟨hpc9, hclean_all⟩⟩

/-- **Frame Inner Loop** (Phases 0–3 repeating on boundary/Phase-3 drops, at most `hlResetFuel3 maxDim`
iterations on `D[base] * D[cut] * D[stop]`): always exits cleanly to `IDX_W3_PH_4_TRIM` with `W3FrameClean`! -/
private theorem w3_frame_inner_loop_at {maxDim S a b p k sp outerPos sMax childFrameTrueCap : Nat}
    {cfg : BkzConfig} (fr0 : W3Frame)
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_64 : cfg.betaLvl1 ≤ 64) (hb1_lt33 : cfg.betaLvl1 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (hmode : fr0.mode = 0 ∨ fr0.mode = 1) (hb1_2 : 2 ≤ fr0.b1) (hb1_lt : fr0.b1 < fr0.stop - fr0.base)
    (hstop : fr0.stop ≤ k) (hsMax : fr0.stop - fr0.base ≤ sMax)
    (hsB : fr0.stop - fr0.base ≤ cfg.beta) (hsD : fr0.stop - fr0.base ≤ dualNuDim cfg)
    (hP1_le : fr0.stop - fr0.base - fr0.b1 ≤ cfg.betaLvl1)
    (hP1_b1 : fr0.stop - fr0.base - fr0.b1 ≤ fr0.b1)
    (hP3_le : min fr0.b1 (fr0.stop - fr0.base - fr0.b1 + 1) ≤ cfg.betaLvl1)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (child : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis sp fr0.b1 ch0.nodeUB childFrameTrueCap)
    (fuel : Nat) :
    let cut := if fr0.mode = 1 then fr0.stop - fr0.b1 else fr0.base + fr0.b1
    let tgt := if fr0.mode = 1 then fr0.stop - 1 else fr0.base + 1
    ∀ (fr : W3Frame) (hSame : W3FrameSameCfg fr0 fr)
      (och0 : Bool) (b0 : Hex.Matrix Int k k) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word),
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
        live w3Live cells w3Cells words w3Words →
      s0.pc = pcAt IDX_W3_FRAME_START →
      w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp →
      w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos →
      w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) →
      HasW3Frame w3Words (sp - 1) fr →
      99 ^ fuel * (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) *
                   Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) *
                   Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop) < 100 ^ fuel →
      ∃ (b1 : Hex.Matrix Int k k) (och1 : Bool) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word) (fr' : W3Frame),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ fuel * w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap ∧
        cycles ≤ fuel * w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap ∧
        t.pc = pcAt IDX_W3_PH_4_TRIM ∧
        W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
          live' w3Live' cells' w3Cells' words' w3Words' ∧
        W3FrameWordsPres sp w3Words w3Words' ∧
        W3SubCellsFrame (sp - 1) w3Live w3Live' w3Cells w3Cells' ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
        W3FrameSameCfg fr0 fr' ∧ HasW3Frame w3Words' (sp - 1) fr' ∧
        (och0 = true → och1 = true) ∧
        (och1 = false → b1 = b0 ∧ och0 = false) ∧
        (∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 b1 r hr) ∧
        SpanOrDrop99 b0 b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) ∧
        PrefixEqOfCutEq fr0.base (by omega) b0 b1 ∧
      SuffixEqOfCutEq fr0.stop hstop b0 b1 ∧
        W3FrameClean b1 fr0.mode fr0.base fr0.stop fr0.b1 (by omega) hstop := by
  intro cut tgt
  induction fuel with
  | zero =>
    intro fr _ _ b0 _ _ _ _ _ _ _ core0 _ _ _ _ _ hfuel
    obtain ⟨sSt, hb0, hB, _, _⟩ := core0.nativeState
    have hind := hb0 ▸ hB.independent
    have h1 := gramDet_pos_all b0 hind fr0.base (by omega)
    have h2 := gramDet_pos_all b0 hind cut (by dsimp only [cut]; split_ifs <;> omega)
    have h3 := gramDet_pos_all b0 hind fr0.stop hstop
    have hprod : 0 < Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) *
        Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) * Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop :=
      Nat.mul_pos (Nat.mul_pos h1 h2) h3
    simp at hfuel; omega
  | succ f ih =>
    intro fr hSame och0 b0 s0 live w3Live cells w3Cells words w3Words core0 hpc0 hWSp hWPos hWOCh hFr hfuel
    obtain ⟨hm_eq, hb_eq, hs_eq, hb1_eq, hr_eq⟩ := hSame
    have hchild' : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis sp fr.b1 ch0.nodeUB childFrameTrueCap := by
      rw [hb1_eq]; exact child
    obtain ⟨rst, b1, och1, s1, st1, cy1, live1, w3Live1, cells1, w3C1, words1, w3W1, fr1,
        hc1, hst1, hcy1, core1, hwp1, hcf1, h1_pos, h1_och, h1_same, hFr1, h1_om, h1_un, h1_out, h1_tgt, h1_pref, h1_suf, h1_rst, h1_done⟩ :=
      w3_frame_inner_step_at (sMax := sMax) fr hs hb1_64 hb1_lt33 ch0 hk1 hkp hp hsp1 hsp2 hop
        (hm_eq ▸ hmode) (hb1_eq ▸ hb1_2)
        (by rw [hb_eq, hs_eq, hb1_eq]; exact hb1_lt)
        (by rw [hs_eq]; exact hstop)
        (by rw [hb_eq, hs_eq]; exact hsMax)
        (by rw [hb_eq, hs_eq]; exact hsB)
        (by rw [hb_eq, hs_eq]; exact hsD)
        (by rw [hb_eq, hs_eq, hb1_eq]; exact hP1_le)
        (by rw [hb_eq, hs_eq, hb1_eq]; exact hP1_b1)
        (by rw [hb_eq, hs_eq, hb1_eq]; exact hP3_le)
        basis hinput hchild' och0 b0 s0 core0 hpc0 hWSp hWPos hWOCh hFr
    rw [hb1_eq] at hst1 hcy1
    have hSame1 : W3FrameSameCfg fr0 fr1 :=
      ⟨h1_same.1.trans hm_eq, h1_same.2.1.trans hb_eq, h1_same.2.2.1.trans hs_eq,
       h1_same.2.2.2.1.trans hb1_eq, h1_same.2.2.2.2.trans hr_eq⟩
    have hOut1 : ∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 b1 r hr :=
      fun r hr hout => h1_out r hr (by omega)
    have hPref1 : PrefixEqOfCutEq fr0.base (by omega) b0 b1 := h1_pref.weaken (by omega)
    have hSuf1 : SuffixEqOfCutEq fr0.stop hstop b0 b1 := h1_suf.weaken (by omega)
    have hTgt1 : SpanOrDrop99 b0 b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) := by
      have heq : tgt = (if fr.mode = 1 then fr.stop - 1 else fr.base + 1) := by dsimp only [tgt]; rw [hm_eq, hb_eq, hs_eq]
      have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → SpanOrDrop99 b0 b1 r₁ h1 → SpanOrDrop99 b0 b1 r₂ h2 := by
        intro r₁ r₂ _ _ h h'; subst h; exact h'
      exact hgen _ _ _ _ heq.symm h1_tgt
    cases rst with
    | false =>
      obtain ⟨hpc1, hcl1⟩ := h1_done rfl
      have hmul_le : w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap ≤
          (f + 1) * w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
      have hcl0 : W3FrameClean b1 fr0.mode fr0.base fr0.stop fr0.b1 (by omega) hstop := by
        have hgen : ∀ m₁ m₂ ba₁ ba₂ st₁ st₂ b₁ b₂ (hb1' : 1 ≤ b₁) (hb2' : 1 ≤ b₂) (h1 : st₁ ≤ k) (h2 : st₂ ≤ k),
            m₁ = m₂ → ba₁ = ba₂ → st₁ = st₂ → b₁ = b₂ → W3FrameClean b1 m₁ ba₁ st₁ b₁ hb1' h1 → W3FrameClean b1 m₂ ba₂ st₂ b₂ hb2' h2 := by
          intro m₁ m₂ ba₁ ba₂ st₁ st₂ b₁ b₂ _ _ _ _ e1 e2 e3 e4 h; subst e1; subst e2; subst e3; subst e4; exact h
        exact hgen _ _ _ _ _ _ _ _ _ _ _ _ hm_eq hb_eq hs_eq hb1_eq hcl1
      exact ⟨b1, och1, s1, st1, cy1, live1, w3Live1, cells1, w3C1, words1, w3W1, fr1,
        hc1, hst1.trans hmul_le, hcy1.trans hmul_le, hpc1, core1, hwp1, hcf1, h1_pos, h1_och,
        hSame1, hFr1, h1_om, h1_un, hOut1, hTgt1, hPref1, hSuf1, hcl0⟩
    | true =>
      obtain ⟨hpc1, hdrop1⟩ := h1_rst rfl
      have hdrop0 : 100 * (Hex.GramSchmidt.Int.gramDet b1 fr0.base (by omega) *
            Hex.GramSchmidt.Int.gramDet b1 cut (by dsimp only [cut]; split_ifs <;> omega) * Hex.GramSchmidt.Int.gramDet b1 fr0.stop hstop) <
          99 * (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) *
            Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) * Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop) := by
        have hcut_eq : (if fr.mode = 1 then fr.stop - fr.b1 else fr.base + fr.b1) = cut := by
          dsimp only [cut]; rw [hm_eq, hb_eq, hs_eq, hb1_eq]
        rw [Hex.GramSchmidt.Int.gramDet_subst_val b1 fr.base fr0.base _ _ hb_eq,
            Hex.GramSchmidt.Int.gramDet_subst_val b0 fr.base fr0.base _ _ hb_eq,
            Hex.GramSchmidt.Int.gramDet_subst_val b1 _ cut _ _ hcut_eq,
            Hex.GramSchmidt.Int.gramDet_subst_val b0 _ cut _ _ hcut_eq,
            Hex.GramSchmidt.Int.gramDet_subst_val b1 fr.stop fr0.stop _ _ hs_eq,
            Hex.GramSchmidt.Int.gramDet_subst_val b0 fr.stop fr0.stop _ _ hs_eq] at hdrop1
        exact hdrop1
      have hfuel1 := w3_fuel_drop_step hfuel hdrop0
      obtain ⟨b2, och2, s2, stR, cyR, live2, w3Live2, cells2, w3C2, words2, w3W2, fr2,
          hcR, hstR, hcyR, hpc2, core2, hwpR, hcfR, h2_pos, h2_och, hSame2, hFr2, h2_om, h2_un, h2_out, h2_tgt, h2_pref, h2_suf, hcl2⟩ :=
        ih fr1 hSame1 och1 b1 s1 live1 w3Live1 cells1 w3C1 words1 w3W1 core1 hpc1 hwp1.2.1 h1_pos h1_och hFr1 hfuel1
      have hmul : w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap +
          f * w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap =
          (f + 1) * w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap := by ring
      exact ⟨b2, och2, s2, st1 + stR, cy1 + cyR, live2, w3Live2, cells2, w3C2, words2, w3W2, fr2,
        hc1.trans hcR, by omega, by omega, hpc2, core2, hwp1.trans hwpR, hcf1.trans hcfR, h2_pos, h2_och,
        hSame2, hFr2, fun h => h2_om (h1_om h),
        fun h => by have ⟨a1, a2⟩ := h2_un h; have ⟨a3, a4⟩ := h1_un a2; exact ⟨a1.trans a3, a4⟩,
        fun r hr hout => (hOut1 r hr hout).trans (h2_out r hr hout), hTgt1.trans h2_tgt,
        hPref1.trans (fun r hr hle => (hOut1 r hr (Or.inl hle)).le)
          (fun r hr hle => (h2_out r hr (Or.inl hle)).le) h2_pref,
        hSuf1.trans (fun r hr hge => (hOut1 r hr (Or.inr hge)).le)
          (fun r hr hge => (h2_out r hr (Or.inr hge)).le) h2_suf, hcl2⟩

/-- **Single Frame Outer Pass** (`IDX_W3_FRAME_START` → inner loop → trim loop → optional Phase-4 final
direct → `blk44_frameStep_phase4_at` + `blk44_afterFinal_at`): either loops back to `IDX_W3_FRAME_START`
(when `fr0.rep = 1` AND `D[tgt]` dropped by `< 99/100`), OR arrives cleanly at `IDX_W3_FRAME_POP`! -/
private theorem w3_frame_pass_at {maxDim S a b p k sp outerPos sMax childFrameTrueCap nodeFinal : Nat}
    {cfg : BkzConfig} (fr0 : W3Frame)
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_64 : cfg.betaLvl1 ≤ 64) (hb1_lt33 : cfg.betaLvl1 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (hmode : fr0.mode = 0 ∨ fr0.mode = 1) (hrep : fr0.rep = 0 ∨ fr0.rep = 1)
    (hb1_2 : 2 ≤ fr0.b1) (hb1_96 : fr0.b1 ≤ 96) (hb1_lt : fr0.b1 < fr0.stop - fr0.base)
    (hstop : fr0.stop ≤ k) (hsMax : fr0.stop - fr0.base ≤ sMax) (hs_2b1 : fr0.stop - fr0.base ≤ 2 * fr0.b1)
    (hsMax96 : sMax ≤ 96) (hPrimal90 : fr0.mode = 0 → sMax ≤ 90)
    (hsB : fr0.stop - fr0.base ≤ cfg.beta) (hsD : fr0.stop - fr0.base ≤ dualNuDim cfg)
    (hP1_le : fr0.stop - fr0.base - fr0.b1 ≤ cfg.betaLvl1)
    (hP1_b1 : fr0.stop - fr0.base - fr0.b1 ≤ fr0.b1)
    (hP3_le : min fr0.b1 (fr0.stop - fr0.base - fr0.b1 + 1) ≤ cfg.betaLvl1)
    (hCert : SlideDualCertProvider fr0.b1 sMax nodeFinal)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (child : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis sp fr0.b1 ch0.nodeUB childFrameTrueCap)
    (fr : W3Frame) (hSame : W3FrameSameCfg fr0 fr)
    (och0 : Bool) (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_FRAME_START)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0))
    (hFr : HasW3Frame w3Words (sp - 1) fr) :
    let modeB : Bool := decide (fr0.mode = 1)
    let tgt := if modeB then fr0.stop - 1 else fr0.base + 1
    ∃ (loopBack lastCh : Bool) (b1 : Hex.Matrix Int k k) (och1 : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word) (fr' : W3Frame),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal ∧
      cycles ≤ w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal ∧
      t.pc = pcAt (if loopBack then IDX_W3_FRAME_START else IDX_W3_FRAME_POP) ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3FrameWordsPres sp w3Words w3Words' ∧
      W3SubCellsFrame (sp - 1) w3Live w3Live' w3Cells w3Cells' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
      W3FrameSameCfg fr0 fr' ∧ HasW3Frame w3Words' (sp - 1) fr' ∧
      (loopBack = true ↔ lastCh = true ∧ fr0.rep = 1) ∧
      (och0 = true → och1 = true) ∧
      (och1 = false → b1 = b0 ∧ och0 = false) ∧
      (∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 b1 r hr) ∧
      SpanOrDrop99 b0 b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) ∧
      (lastCh = true →
        100 * Hex.GramSchmidt.Int.gramDet b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) <
          99 * Hex.GramSchmidt.Int.gramDet b0 tgt (by dsimp only [tgt]; split_ifs <;> omega)) ∧
      (lastCh = false →
        if modeB then DualClean99 b1 fr0.base fr0.stop hstop else PrimalClean99 b1 fr0.base fr0.stop) ∧
      (fr0.mode = 0 →
        (Hex.GramSchmidt.Int.gramDet b1 (fr0.base + 1) (by omega) : ℝ) ^ (fr0.stop - fr0.base) ≤
          (gammaBarRatCE96_99 (fr0.stop - fr0.base) : ℝ) ^ (fr0.stop - fr0.base) *
            (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) : ℝ) ^ (fr0.stop - fr0.base - 1) *
            (Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop : ℝ)) ∧
      PrefixEqOfCutEq fr0.base (by omega) b0 b1 ∧
      SuffixEqOfCutEq fr0.stop hstop b0 b1 ∧
      (lastCh = false → W3FrameClean b1 fr0.mode fr0.base fr0.stop fr0.b1 (by omega) hstop) := by
  intro modeB tgt
  let cut := if fr0.mode = 1 then fr0.stop - fr0.b1 else fr0.base + fr0.b1
  let L := hlLimbsAt maxDim maxDim
  have hm1 : 1 ≤ maxDim := by omega
  have hLpos : 0 < L := hlLimbsAt_pos maxDim maxDim
  have hLle : L ≤ detLimbBound cfg :=
    le_trans (Nat.le_add_right _ 2) (hlLimbsAt_add_two_le_det hm1 hs.maxDim_le le_rfl hs.dim_le_cfg)
  obtain ⟨sSt0, hb0s, hB0, hR0, _⟩ := core0.nativeState
  have hfuel0 : 99 ^ hlResetFuel3 maxDim *
      (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) *
       Hex.GramSchmidt.Int.gramDet b0 cut (by dsimp only [cut]; split_ifs <;> omega) *
       Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop) < 100 ^ hlResetFuel3 maxDim := by
    rw [← hb0s]
    exact hl_det3_init_reset_fuel hk1 hkp hp (by omega) (by dsimp only [cut]; split_ifs <;> omega) hstop basis hinput sSt0 hB0 (hb0s ▸ hR0) (hb0s ▸ core0.fullDet)
  -- Step 1: Inner loop (Phases 0–3) → `IDX_W3_PH_4_TRIM` with `W3FrameClean`!
  obtain ⟨bT, ochT, s1, stIn, cyIn, live1, w3Live1, cells1, w3C1, words1, w3W1, fr1,
      hc1, hstIn, hcyIn, hpc1, core1, hwp01, hcf01, h1_pos, h1_och, hSame1, hFr1,
      h1_om, h1_un, h1_out, h1_tgt, h1_pref, h1_suf, hCleanT⟩ :=
    w3_frame_inner_loop_at fr0 hs hb1_64 hb1_lt33 ch0 hk1 hkp hp hsp1 hsp2 hop
      hmode hb1_2 hb1_lt hstop hsMax hsB hsD hP1_le hP1_b1 hP3_le basis hinput child
      (hlResetFuel3 maxDim) fr hSame och0 b0 s0 live w3Live cells w3Cells words w3Words
      core0 hpc0 hWSp hWPos hWOCh hFr hfuel0
  have hIn_le : hlResetFuel3 maxDim * w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap ≤
      (hlResetFuel3 maxDim + 1) * w3FrameInnerStepCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨sStT, hbTs, hBT, hRT, hVT⟩ := core1.nativeState
  have hindT : bT.independent := hbTs ▸ hBT.independent
  have hnatT := hasNativeBase_of_nativeView hVT core1.constOne
  have hdetT_eq : ∀ r (hr : r ≤ k), cells1 (.base ⟨.determinant, r⟩) = (Hex.GramSchmidt.Int.gramDet bT r hr : Int) := fun r hr => by
    rw [hnatT.det_eq r hr, hBT.valid.d_eq r (Nat.lt_succ_of_le hr), hbTs]
  have hdetT_lt : ∀ j, fr1.base ≤ j → j ≤ fr1.stop → (cells1 (.base ⟨.determinant, j⟩)).natAbs < 2 ^ (32 * L) := fun j _ hj => by
    rw [hnatT.det_eq j (by have := hSame1.2.2.1; omega)]
    have h1 := det_natAbs_lt_hlLimbs hk1 hkp hp le_rfl basis hinput sStT hBT (hbTs ▸ hRT) (hbTs ▸ core1.fullDet)
      ⟨j, by have := hSame1.2.2.1; omega⟩ (by have := hSame1.2.2.1; omega)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 (w3_hlLimbsAt_mono (hkp.trans hp) le_rfl)))
  -- Step 2: Trim Loop (`blk44_trimLoop_slide_at` for `mode = 0` or `blk44_trimLoop_dual_at` for `mode = 1`)!
  have hstep_direct_le : w3DirectStepCap cfg maxDim maxDim nodeFinal = w3DirectStepCap cfg maxDim maxDim nodeFinal := rfl
  rcases hmode with hm0 | hm1'
  · -- Case `fr0.mode = 0` (`SlideDual`, right-trim `[base, stop)` → `[base, trimEnd)`)
    have hmB : modeB = false := by dsimp only [modeB]; simp [hm0]
    have htgt_eq : tgt = fr0.base + 1 := by dsimp only [tgt]; simp [hmB]
    obtain ⟨s2, stTr, cyTr, trimEnd, cells2, w3W2, hcTr, hstTr, hcyTr, htr_lo, htr_hi, htr_ineq,
        hreal2, hbnw2, _, hFr2, hW2_oth, hTr_pop, hTr_dir, hctrl2, h2_29, h2_30⟩ :=
      blk44_trimLoop_slide_at fr1 hs.cfg_valid hs.w3_on hLpos hLle hsp1 hsp2 (hSame1.1.trans hm0)
        (hSame1.2.2.2.1 ▸ hb1_2) (by have := hSame1.2.1; have := hSame1.2.2.1; have := hSame1.2.2.2.1; omega)
        (by have := hSame1.2.2.1; exact (by omega : fr1.stop ≤ k).trans ((hkp.trans hp).trans hs.maxDim_le))
        hwp01.2.1 hFr1 hdetT_lt (hs.w3Access hkp hp) s1 hpc1 core1.reg29 core1.realizes
    have hfr1_b : fr1.base = fr0.base := hSame1.2.1
    have hfr1_s : fr1.stop = fr0.stop := hSame1.2.2.1
    have hfr1_b1 : fr1.b1 = fr0.b1 := hSame1.2.2.2.1
    simp only [hfr1_b, hfr1_s, hfr1_b1] at hstTr hcyTr htr_lo htr_hi htr_ineq hTr_pop hTr_dir
    have hTr_le : (fr0.stop - fr0.base) * (28 * L * L + 130 * L + 380) + 100 ≤
        sMax * (28 * L * L + 130 * L + 380) + 100 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hsMax) 100
    have hne_tr : ∀ w : W3Word, (w.kind = .w3Persist → w.index ≠ W3P_RET_FLAG ∧
        w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 4 ∧ w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 6) →
        w3W2 w = w3W1 w := fun w hw =>
      hW2_oth w (fun h => by rw [h] at hw; exact (hw rfl).1 rfl)
        (fun h => by rw [h] at hw; exact (hw rfl).2.1 rfl) (fun h => by rw [h] at hw; exact (hw rfl).2.2 rfl)
    have hwp12 : W3FrameWordsPres sp w3W1 w3W2 :=
      ⟨hne_tr _ (fun _ => by dsimp only; unfold W3P_OUTER_TOUR W3P_RET_FLAG W3P_FRAME_BASE; omega),
       (hne_tr _ (fun _ => by dsimp only; unfold W3P_SP W3P_RET_FLAG W3P_FRAME_BASE; omega)).trans hwp01.2.1,
       fun slot hsl f hf => hne_tr _ (fun _ => by dsimp only; unfold W3P_RET_FLAG W3P_FRAME_BASE; omega)⟩
    have h2_pos : w3W2 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
      (hne_tr _ (fun _ => by dsimp only; unfold W3P_OUTER_POS W3P_RET_FLAG W3P_FRAME_BASE; omega)).trans h1_pos
    have h2_och : w3W2 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if ochT then 1 else 0) :=
      (hne_tr _ (fun _ => by dsimp only; unfold W3P_OUTER_CHANGED W3P_RET_FLAG W3P_FRAME_BASE; omega)).trans h1_och
    have core2 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bT s2
        live1 w3Live1 cells2 w3C1 words1 w3W2 :=
      ⟨h2_29, h2_30.trans core1.reg30, (hctrl2 1 (by decide)).trans core1.slotDest,
       (hctrl2 2 (by decide)).trans core1.slotDim, hreal2,
       ⟨(hbnw2 _ (by decide)).trans core1.consts.1, (hbnw2 _ (by decide)).trans core1.consts.2⟩,
       (hbnw2 constantOne (by decide)).trans core1.constOne,
       ⟨sStT, hbTs, hBT, hRT, nativeView_of_baseNonWideEq hbnw2 hVT⟩, core1.memLattice, core1.fullDet⟩
    have hSame2 : W3FrameSameCfg fr0 { fr1 with phase := 4, trim := trimEnd } := hSame1
    have htr_det : ∀ j, (hj1 : trimEnd ≤ j) → (hj2 : j < fr0.stop) →
        Hex.GramSchmidt.Int.gramDet bT j (by omega) * Hex.GramSchmidt.Int.gramDet bT (fr0.base + 1) (by omega) <
        Hex.GramSchmidt.Int.gramDet bT (j + 1) (by omega) * Hex.GramSchmidt.Int.gramDet bT fr0.base (by omega) := fun j hj1 hj2 => by
      have h1 := htr_ineq j hj1 hj2
      rw [hdetT_eq j (by omega), hdetT_eq (fr0.base + 1) (by omega), hdetT_eq (j + 1) (by omega), hdetT_eq fr0.base (by omega)] at h1
      exact_mod_cast h1
    by_cases hcut_eq : trimEnd = fr0.base + fr0.b1
    · -- Branch A: Trimmed all the way to `base + b1` → directly at `IDX_W3_FRAME_POP`!
      obtain ⟨hpc2, h2_lc⟩ := hTr_pop hcut_eq
      have hP0_T : PrimalClean99 bT fr0.base (fr0.base + fr0.b1) := by
        simp only [W3FrameClean, hm0, ↓reduceIte] at hCleanT; exact hCleanT.1
      have hCl_full : PrimalClean99 bT fr0.base fr0.stop :=
        primalClean99_extend_of_trim bT hindT fr0.base (fr0.base + fr0.b1) fr0.stop (by omega) (by omega) hstop
          hP0_T (by simpa only [hcut_eq] using htr_det)
      have hsvp_full : (Hex.GramSchmidt.Int.gramDet bT (fr0.base + 1) (by omega) : ℝ) ^ (fr0.stop - fr0.base) ≤
          (gammaBarRatCE96_99 (fr0.stop - fr0.base) : ℝ) ^ (fr0.stop - fr0.base) *
            (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) : ℝ) ^ (fr0.stop - fr0.base - 1) *
            (Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop : ℝ) := by
        have h1 := primalClean99_gramDet_pow_le_ce96 bT hindT fr0.base fr0.stop (by omega) hstop (by omega) hCl_full
        dsimp only at h1
        have hgb : (100 / 99 : ℝ) * (gammaBarRatCE96 (fr0.stop - fr0.base) : ℝ) = (gammaBarRatCE96_99 (fr0.stop - fr0.base) : ℝ) := by
          unfold gammaBarRatCE96_99; push_cast; rfl
        have hDb_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bT fr0.base (by omega) : ℝ) := by
          exact_mod_cast gramDet_pos_all bT hindT fr0.base (by omega)
        rw [hgb, div_pow, div_le_iff₀ (pow_pos hDb_pos _)] at h1
        have hpow : (Hex.GramSchmidt.Int.gramDet bT fr0.base (by omega) : ℝ) ^ (fr0.stop - fr0.base) =
            (Hex.GramSchmidt.Int.gramDet bT fr0.base (by omega) : ℝ) ^ (fr0.stop - fr0.base - 1) *
            (Hex.GramSchmidt.Int.gramDet bT fr0.base (by omega) : ℝ) := by
          conv_lhs => rw [show fr0.stop - fr0.base = (fr0.stop - fr0.base - 1) + 1 by omega, pow_succ]
        rw [hpow] at h1
        have h2 : (Hex.GramSchmidt.Int.gramDet bT (fr0.base + 1) (by omega) : ℝ) ^ (fr0.stop - fr0.base) ≤
            (gammaBarRatCE96_99 (fr0.stop - fr0.base) : ℝ) ^ (fr0.stop - fr0.base) *
              (Hex.GramSchmidt.Int.gramDet bT fr0.base (by omega) : ℝ) ^ (fr0.stop - fr0.base - 1) *
              (Hex.GramSchmidt.Int.gramDet bT fr0.stop hstop : ℝ) := by
          calc _ ≤ _ := h1
            _ = _ := by field_simp [hDb_pos.ne']
        have hDb_le : (Hex.GramSchmidt.Int.gramDet bT fr0.base (by omega) : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) : ℝ) := by
          exact_mod_cast (h1_out fr0.base (by omega) (Or.inl le_rfl)).le
        have hDs_le : (Hex.GramSchmidt.Int.gramDet bT fr0.stop hstop : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop : ℝ) := by
          exact_mod_cast (h1_out fr0.stop hstop (Or.inr le_rfl)).le
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE96_99 (fr0.stop - fr0.base) : ℝ) ^ (fr0.stop - fr0.base) :=
          pow_nonneg (gammaBarRatCE96_99_pos_real (by omega) (by omega)).le _
        exact h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hDb_le _) hgb_nn) hDs_le (Nat.cast_nonneg _) (by positivity))
      refine ⟨false, false, bT, ochT, s2, stIn + stTr, cyIn + cyTr, live1, w3Live1, cells2, w3C1, words1, w3W2,
        { fr1 with phase := 4, trim := trimEnd }, hc1.trans hcTr,
        by rw [w3FramePassCap_eq]; dsimp only [L] at *; omega,
        by rw [w3FramePassCap_eq]; dsimp only [L] at *; omega,
        by simp only [Bool.false_eq_true, ↓reduceIte]; exact hpc2, core2, hwp01.trans hwp12, hcf01,
        h2_pos, h2_och, by simpa using h2_lc, hSame2, hFr2, by simp,
        h1_om, h1_un, h1_out, by dsimp only [tgt]; simp only [hmB, Bool.false_eq_true, ↓reduceIte]; simpa only [hm0, Nat.zero_ne_one, ↓reduceIte] using h1_tgt,
        fun h => Bool.noConfusion h, fun _ => by simp only [hmB, Bool.false_eq_true, ↓reduceIte]; exact hCl_full,
        fun _ => hsvp_full, h1_pref, h1_suf, fun _ => hCleanT⟩
    · -- Branch B: `fr0.base + fr0.b1 < trimEnd` → Phase-4 Final Direct on `[fr0.base, trimEnd)`!
      obtain ⟨hpc2, htr_stop, h2_21, h2_22, h2_23, h2_24⟩ := hTr_dir (by omega)
      have htr_stop_nat : Hex.GramSchmidt.Int.gramDet bT trimEnd (by omega) * Hex.GramSchmidt.Int.gramDet bT fr0.base (by omega) ≤
          Hex.GramSchmidt.Int.gramDet bT (trimEnd - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bT (fr0.base + 1) (by omega) := by
        rw [hdetT_eq trimEnd (by omega), hdetT_eq fr0.base (by omega), hdetT_eq (trimEnd - 1) (by omega), hdetT_eq (fr0.base + 1) (by omega)] at htr_stop
        exact_mod_cast htr_stop
      obtain ⟨bF, passed, s3, stDir, cyDir, live3, w3Live3, cells3, w3C3, words3, w3W3,
          hcDir, hstDir, hcyDir, hpc3, core3, hwf3, hcf3, h3_och, h3_lc, _, h3_pos_fn, _,
          hDir_eq, hDir_cl, hDir_drop, hDir_out, hDir_tgt, hDir_svp, hDir_pref, hDir_suf⟩ :=
        w3_direct_step_at (mode := false) (rep := false) (och0 := ochT) false hs (fun h => Bool.noConfusion h)
          hk1 hkp hp (by omega) (by omega) (by omega) (by omega) (by omega) hsp2 hop basis hinput bT s2 core2
          hpc2 h2_21 h2_22 h2_23 h2_24 (fun h0 _ => by omega) hwp12.2.1 h2_pos h2_och nodeFinal
          (fun sSt hb hB hR hctx =>
            w3_phase4_model_provider_primal (S := S) (trimEnd := trimEnd) hb1_2 hb1_96 hstop hsMax hs_2b1
              (hPrimal90 hm0) hCert bT (by simpa only [hm0] using hCleanT) ⟨by omega, htr_hi⟩
              htr_stop_nat sSt hb hB hR hctx)
      simp only [Bool.false_eq_true, and_false, ↓reduceIte, ite_eq_right (by omega : sp ≠ 0)] at hpc3
      have hDir_cap : w3DirectStepCap cfg maxDim trimEnd nodeFinal ≤ w3DirectStepCap cfg maxDim maxDim nodeFinal :=
        w3DirectStepCap_mono (by omega) le_rfl le_rfl
      have hFr3 : HasW3Frame w3W3 (sp - 1) { fr1 with phase := 4, trim := trimEnd } :=
        hasW3Frame_of_subWordsFrame hsp1 hFr2 hwf3
      -- `blk44_frameStep_phase4_at` → `blk44_afterFinal_at`
      obtain ⟨s4, bs4, hc4, hbs4, hpc4, hm4, h4_29, h4_30⟩ :=
        blk44_frameStep_phase4_at { fr1 with phase := 4, trim := trimEnd } hs.cfg_valid hs.w3_on hsp1 hsp2 rfl
          hwf3.2.1 hFr3 (hs.w3Access hkp hp) s3 hpc3 core3.reg29 core3.realizes
      obtain ⟨s5, bs5, hc5, hbs5, hpc5, hm5, h5_29, h5_30⟩ :=
        blk44_afterFinal_at { fr1 with phase := 4, trim := trimEnd } hs.cfg_valid hs.w3_on hsp1 hsp2
          (hSame1.2.2.2.2 ▸ hrep) hwf3.2.1 h3_lc hFr3 (hs.w3Access hkp hp) s4 hpc4 h4_29 (core3.realizes.of_mem_eq hm4)
      have hm35 : s5.mem = s3.mem := hm5.trans hm4
      have core5 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bF s5
          live3 w3Live3 cells3 w3C3 words3 w3W3 :=
        ⟨h5_29, h5_30.trans (h4_30.trans core3.reg30), (getMem_of_mem_eq hm35 _).trans core3.slotDest,
         (getMem_of_mem_eq hm35 _).trans core3.slotDim, core3.realizes.of_mem_eq hm35,
         core3.consts, core3.constOne, core3.nativeState, core3.memLattice, core3.fullDet⟩
      have hOut_all : ∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 bF r hr := fun r hr hout =>
        (h1_out r hr hout).trans (hDir_out r hr (by rcases hout with h | h; exact Or.inl h; exact Or.inr (by omega)))
      have hTgt_all : SpanOrDrop99 b0 bF tgt (by dsimp only [tgt]; split_ifs <;> omega) := by
        dsimp only [tgt]; simp only [hmB, Bool.false_eq_true, ↓reduceIte]
        have h1t : SpanOrDrop99 b0 bT (fr0.base + 1) (by omega) := by simpa only [hm0, Nat.zero_ne_one, ↓reduceIte] using h1_tgt
        have hdt : SpanOrDrop99 bT bF (fr0.base + 1) (by omega) := by simpa only [Bool.false_eq_true, ↓reduceIte] using hDir_tgt
        exact h1t.trans hdt
      have hfr1_rep : fr1.rep = fr0.rep := hSame1.2.2.2.2
      simp only [hfr1_rep] at hpc5
      have hsvp_all : (Hex.GramSchmidt.Int.gramDet bF (fr0.base + 1) (by omega) : ℝ) ^ (fr0.stop - fr0.base) ≤
          (gammaBarRatCE96_99 (fr0.stop - fr0.base) : ℝ) ^ (fr0.stop - fr0.base) *
            (Hex.GramSchmidt.Int.gramDet b0 fr0.base (by omega) : ℝ) ^ (fr0.stop - fr0.base - 1) *
            (Hex.GramSchmidt.Int.gramDet b0 fr0.stop hstop : ℝ) := by
        obtain ⟨sStF, hbFs, hBF, _, _⟩ := core3.nativeState
        have hstep := genBkzStepRelW3_of_trim_and_svp (k := k) (β := fr0.stop - fr0.base) (pos := fr0.base)
          (trimEnd := trimEnd) (hk := hk1) (hβ := by omega) (by omega) (hpos := by omega)
          (hb0s ▸ hB0.independent) hindT (hbFs ▸ hBF.independent)
          (fun v => (core1.memLattice v).trans (core0.memLattice v).symm)
          (fun v => (core3.memLattice v).trans (core1.memLattice v).symm)
          (core1.fullDet.trans core0.fullDet.symm) (core3.fullDet.trans core1.fullDet.symm)
          (by omega) (by rw [Nat.min_eq_left (by omega)]; omega)
          (fun r hr hout => (h1_out r hr (by rw [Nat.min_eq_left (by omega)] at hout; rcases hout with h | h; exact Or.inl h; exact Or.inr (by omega))).le)
          (fun r hr hout => (hDir_out r hr hout).le) hDir_tgt.le
          (fun j hj1 hj2 => htr_det j hj1 (by rw [Nat.min_eq_left (by omega)] at hj2; omega))
          (hDir_svp rfl)
        have hdet_le := hstep.det_pos1_pow_le
        dsimp only at hdet_le
        have hmin_eq : min (fr0.base + (fr0.stop - fr0.base)) k = fr0.stop := by
          rw [Nat.add_sub_of_le (by omega)]; exact Nat.min_eq_left hstop
        simpa only [hmin_eq] using hdet_le
      refine ⟨passed && decide (fr0.rep = 1), passed, bF, ochT || passed, s5, _, _,
        live3, w3Live3, cells3, w3C3, words3, w3W3, { fr1 with phase := 4, trim := trimEnd },
        (((hc1.trans hcTr).trans hcDir).trans hc4).trans hc5,
        by rw [w3FramePassCap_eq]; dsimp only [L] at *; omega,
        by rw [w3FramePassCap_eq]; dsimp only [L] at *; omega,
        by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hpc5, core5,
        (hwp01.trans hwp12).trans (W3FrameWordsPres.of_subWordsFrame hwf3),
        hcf01.trans (hcf3.weaken (by omega)), h3_pos_fn (by omega), h3_och, h3_lc, hSame2, hFr3,
        by simp, fun h => by simp [h1_om h],
        fun h => by
          have hpF : passed = false := by cases passed with | false => rfl | true => simp only [Bool.or_true] at h; exact Bool.noConfusion h
          have hoF : ochT = false := by cases ochT with | false => rfl | true => simp only [Bool.true_or] at h; exact Bool.noConfusion h
          have ⟨h1, h2⟩ := h1_un hoF
          exact ⟨(hDir_eq hpF).trans h1, h2⟩,
        hOut_all, hTgt_all,
        fun hpT => by
          dsimp only [tgt]; simp only [hmB, Bool.false_eq_true, ↓reduceIte]
          have h1 := hDir_drop hpT
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          have h1t : SpanOrDrop99 b0 bT (fr0.base + 1) (by omega) := by simpa only [hm0, Nat.zero_ne_one, ↓reduceIte] using h1_tgt
          have h2 := h1t.le
          omega,
        fun hpF => by
          simp only [hmB, Bool.false_eq_true, ↓reduceIte]
          have hcl_sub : PrimalClean99 bF fr0.base trimEnd := hDir_cl hpF
          have hbf_eq : bF = bT := hDir_eq hpF
          rw [hbf_eq] at hcl_sub ⊢
          exact primalClean99_extend_of_trim bT hindT fr0.base trimEnd fr0.stop (by omega) htr_hi hstop hcl_sub htr_det,
        fun _ => hsvp_all,
        h1_pref.trans (fun r hr hle => (h1_out r hr (Or.inl hle)).le)
          (fun r hr hle => (hDir_out r hr (Or.inl hle)).le) hDir_pref,
        h1_suf.trans (fun r hr hge => (h1_out r hr (Or.inr hge)).le)
          (fun r hr hge => (hDir_out r hr (Or.inr (by omega))).le) (hDir_suf.weaken (by omega)),
        fun hpF => hDir_eq hpF ▸ hCleanT⟩
  · -- Case `fr0.mode = 1` (`DualSlide`, left-trim `[base, stop)` → `[trimEnd, stop)`)
    have hmB : modeB = true := by dsimp only [modeB]; simp [hm1']
    have htgt_eq : tgt = fr0.stop - 1 := by dsimp only [tgt]; simp [hmB]
    obtain ⟨s2, stTr, cyTr, trimEnd, cells2, w3W2, hcTr, hstTr, hcyTr, htr_lo, htr_hi, htr_ineq,
        hreal2, hbnw2, _, hFr2, hW2_oth, hTr_pop, hTr_dir, hctrl2, h2_29, h2_30⟩ :=
      blk44_trimLoop_dual_at fr1 hs.cfg_valid hs.w3_on hLpos hLle hsp1 hsp2 (hSame1.1.trans hm1')
        (hSame1.2.2.2.1 ▸ hb1_2) (by have := hSame1.2.1; have := hSame1.2.2.1; have := hSame1.2.2.2.1; omega)
        (by have := hSame1.2.2.1; exact (by omega : fr1.stop ≤ k).trans ((hkp.trans hp).trans hs.maxDim_le))
        hwp01.2.1 hFr1 hdetT_lt (hs.w3Access hkp hp) s1 hpc1 core1.reg29 core1.realizes
    have hfr1_b : fr1.base = fr0.base := hSame1.2.1
    have hfr1_s : fr1.stop = fr0.stop := hSame1.2.2.1
    have hfr1_b1 : fr1.b1 = fr0.b1 := hSame1.2.2.2.1
    simp only [hfr1_b, hfr1_s, hfr1_b1] at hstTr hcyTr htr_lo htr_hi htr_ineq hTr_pop hTr_dir
    have hTr_le : (fr0.stop - fr0.base) * (28 * L * L + 130 * L + 380) + 100 ≤
        sMax * (28 * L * L + 130 * L + 380) + 100 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hsMax) 100
    have hne_tr : ∀ w : W3Word, (w.kind = .w3Persist → w.index ≠ W3P_RET_FLAG ∧
        w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 4 ∧ w.index ≠ W3P_FRAME_BASE + 8 * (sp - 1) + 6) →
        w3W2 w = w3W1 w := fun w hw =>
      hW2_oth w (fun h => by rw [h] at hw; exact (hw rfl).1 rfl)
        (fun h => by rw [h] at hw; exact (hw rfl).2.1 rfl) (fun h => by rw [h] at hw; exact (hw rfl).2.2 rfl)
    have hwp12 : W3FrameWordsPres sp w3W1 w3W2 :=
      ⟨hne_tr _ (fun _ => by dsimp only; unfold W3P_OUTER_TOUR W3P_RET_FLAG W3P_FRAME_BASE; omega),
       (hne_tr _ (fun _ => by dsimp only; unfold W3P_SP W3P_RET_FLAG W3P_FRAME_BASE; omega)).trans hwp01.2.1,
       fun slot hsl f hf => hne_tr _ (fun _ => by dsimp only; unfold W3P_RET_FLAG W3P_FRAME_BASE; omega)⟩
    have h2_pos : w3W2 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
      (hne_tr _ (fun _ => by dsimp only; unfold W3P_OUTER_POS W3P_RET_FLAG W3P_FRAME_BASE; omega)).trans h1_pos
    have h2_och : w3W2 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if ochT then 1 else 0) :=
      (hne_tr _ (fun _ => by dsimp only; unfold W3P_OUTER_CHANGED W3P_RET_FLAG W3P_FRAME_BASE; omega)).trans h1_och
    have core2 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bT s2
        live1 w3Live1 cells2 w3C1 words1 w3W2 :=
      ⟨h2_29, h2_30.trans core1.reg30, (hctrl2 1 (by decide)).trans core1.slotDest,
       (hctrl2 2 (by decide)).trans core1.slotDim, hreal2,
       ⟨(hbnw2 _ (by decide)).trans core1.consts.1, (hbnw2 _ (by decide)).trans core1.consts.2⟩,
       (hbnw2 constantOne (by decide)).trans core1.constOne,
       ⟨sStT, hbTs, hBT, hRT, nativeView_of_baseNonWideEq hbnw2 hVT⟩, core1.memLattice, core1.fullDet⟩
    have hSame2 : W3FrameSameCfg fr0 { fr1 with phase := 4, trim := trimEnd } := hSame1
    have htr_det : ∀ j, (hj1 : fr0.base ≤ j) → (hj2 : j < trimEnd) →
        Hex.GramSchmidt.Int.gramDet bT (fr0.stop - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bT (j + 1) (by omega) <
        Hex.GramSchmidt.Int.gramDet bT fr0.stop hstop * Hex.GramSchmidt.Int.gramDet bT j (by omega) := fun j hj1 hj2 => by
      have h1 := htr_ineq j hj1 hj2
      rw [hdetT_eq (fr0.stop - 1) (by omega), hdetT_eq (j + 1) (by omega), hdetT_eq fr0.stop hstop, hdetT_eq j (by omega)] at h1
      exact_mod_cast h1
    by_cases hcut_eq : trimEnd = fr0.stop - fr0.b1
    · -- Branch A: Trimmed all the way to `stop - b1` → directly at `IDX_W3_FRAME_POP`!
      obtain ⟨hpc2, h2_lc⟩ := hTr_pop hcut_eq
      have hD0_T : DualClean99 bT (fr0.stop - fr0.b1) fr0.stop hstop := by
        simp only [W3FrameClean, hm1', Nat.one_ne_zero, ↓reduceIte] at hCleanT; exact hCleanT.1
      have hCl_full : DualClean99 bT fr0.base fr0.stop hstop :=
        dualClean99_extend_of_trim bT hindT fr0.base (fr0.stop - fr0.b1) fr0.stop (by omega) (by omega) hstop
          hD0_T (by simpa only [hcut_eq] using htr_det)
      refine ⟨false, false, bT, ochT, s2, stIn + stTr, cyIn + cyTr, live1, w3Live1, cells2, w3C1, words1, w3W2,
        { fr1 with phase := 4, trim := trimEnd }, hc1.trans hcTr,
        by rw [w3FramePassCap_eq]; dsimp only [L] at *; omega,
        by rw [w3FramePassCap_eq]; dsimp only [L] at *; omega,
        by simp only [Bool.false_eq_true, ↓reduceIte]; exact hpc2, core2, hwp01.trans hwp12, hcf01,
        h2_pos, h2_och, by simpa using h2_lc, hSame2, hFr2, by simp,
        h1_om, h1_un, h1_out, by dsimp only [tgt]; simp only [hmB, ↓reduceIte]; simpa only [hm1', ↓reduceIte] using h1_tgt,
        fun h => Bool.noConfusion h, fun _ => by simp only [hmB, ↓reduceIte]; exact hCl_full,
        fun h => by omega, h1_pref, h1_suf, fun _ => hCleanT⟩
    · -- Branch B: `trimEnd < fr0.stop - fr0.b1` → Phase-4 Final Direct Dual on `[trimEnd, fr0.stop)`!
      obtain ⟨hpc2, htr_stop, h2_21, h2_22, h2_23, h2_24⟩ := hTr_dir (by omega)
      have htr_stop_nat : Hex.GramSchmidt.Int.gramDet bT fr0.stop hstop * Hex.GramSchmidt.Int.gramDet bT trimEnd (by omega) ≤
          Hex.GramSchmidt.Int.gramDet bT (fr0.stop - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bT (trimEnd + 1) (by omega) := by
        rw [hdetT_eq fr0.stop hstop, hdetT_eq trimEnd (by omega), hdetT_eq (fr0.stop - 1) (by omega), hdetT_eq (trimEnd + 1) (by omega)] at htr_stop
        exact_mod_cast htr_stop
      obtain ⟨bF, passed, s3, stDir, cyDir, live3, w3Live3, cells3, w3C3, words3, w3W3,
          hcDir, hstDir, hcyDir, hpc3, core3, hwf3, hcf3, h3_och, h3_lc, _, h3_pos_fn, _,
          hDir_eq, hDir_cl, hDir_drop, hDir_out, hDir_tgt, _, hDir_pref, hDir_suf⟩ :=
        w3_direct_step_at (mode := true) (rep := false) (och0 := ochT) false hs (fun h => Bool.noConfusion h)
          hk1 hkp hp (by omega) hstop (by omega) (by omega) (by omega) hsp2 hop basis hinput bT s2 core2
          hpc2 h2_21 h2_22 h2_23 h2_24 (fun h0 _ => by omega) hwp12.2.1 h2_pos h2_och nodeFinal
          (fun sSt hb hB hR hctx =>
            w3_phase4_model_provider_dual (S := S) (trimEnd := trimEnd) hb1_2 hb1_96 hstop hsMax hs_2b1
              hsMax96 hCert bT (by simpa only [hm1'] using hCleanT) ⟨htr_lo, by omega⟩
              htr_stop_nat sSt hb hB hR hctx)
      simp only [Bool.false_eq_true, and_false, ↓reduceIte, ite_eq_right (by omega : sp ≠ 0)] at hpc3
      have hDir_cap : w3DirectStepCap cfg maxDim fr0.stop nodeFinal ≤ w3DirectStepCap cfg maxDim maxDim nodeFinal :=
        w3DirectStepCap_mono (hstop.trans (hkp.trans hp)) le_rfl le_rfl
      have hFr3 : HasW3Frame w3W3 (sp - 1) { fr1 with phase := 4, trim := trimEnd } :=
        hasW3Frame_of_subWordsFrame hsp1 hFr2 hwf3
      obtain ⟨s4, bs4, hc4, hbs4, hpc4, hm4, h4_29, h4_30⟩ :=
        blk44_frameStep_phase4_at { fr1 with phase := 4, trim := trimEnd } hs.cfg_valid hs.w3_on hsp1 hsp2 rfl
          hwf3.2.1 hFr3 (hs.w3Access hkp hp) s3 hpc3 core3.reg29 core3.realizes
      obtain ⟨s5, bs5, hc5, hbs5, hpc5, hm5, h5_29, h5_30⟩ :=
        blk44_afterFinal_at { fr1 with phase := 4, trim := trimEnd } hs.cfg_valid hs.w3_on hsp1 hsp2
          (hSame1.2.2.2.2 ▸ hrep) hwf3.2.1 h3_lc hFr3 (hs.w3Access hkp hp) s4 hpc4 h4_29 (core3.realizes.of_mem_eq hm4)
      have hm35 : s5.mem = s3.mem := hm5.trans hm4
      have core5 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bF s5
          live3 w3Live3 cells3 w3C3 words3 w3W3 :=
        ⟨h5_29, h5_30.trans (h4_30.trans core3.reg30), (getMem_of_mem_eq hm35 _).trans core3.slotDest,
         (getMem_of_mem_eq hm35 _).trans core3.slotDim, core3.realizes.of_mem_eq hm35,
         core3.consts, core3.constOne, core3.nativeState, core3.memLattice, core3.fullDet⟩
      have hOut_all : ∀ r (hr : r ≤ k), (r ≤ fr0.base ∨ fr0.stop ≤ r) → SpanOrDrop99 b0 bF r hr := fun r hr hout =>
        (h1_out r hr hout).trans (hDir_out r hr (by rcases hout with h | h; exact Or.inl (by omega); exact Or.inr h))
      have hTgt_all : SpanOrDrop99 b0 bF tgt (by dsimp only [tgt]; split_ifs <;> omega) := by
        dsimp only [tgt]; simp only [hmB, ↓reduceIte]
        have h1t : SpanOrDrop99 b0 bT (fr0.stop - 1) (by omega) := by simpa only [hm1', ↓reduceIte] using h1_tgt
        have hdt : SpanOrDrop99 bT bF (fr0.stop - 1) (by omega) := by simpa only [↓reduceIte] using hDir_tgt
        exact h1t.trans hdt
      have hfr1_rep : fr1.rep = fr0.rep := hSame1.2.2.2.2
      simp only [hfr1_rep] at hpc5
      refine ⟨passed && decide (fr0.rep = 1), passed, bF, ochT || passed, s5, _, _,
        live3, w3Live3, cells3, w3C3, words3, w3W3, { fr1 with phase := 4, trim := trimEnd },
        (((hc1.trans hcTr).trans hcDir).trans hc4).trans hc5,
        by rw [w3FramePassCap_eq]; dsimp only [L] at *; omega,
        by rw [w3FramePassCap_eq]; dsimp only [L] at *; omega,
        by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hpc5, core5,
        (hwp01.trans hwp12).trans (W3FrameWordsPres.of_subWordsFrame hwf3),
        hcf01.trans (hcf3.weaken (by omega)), h3_pos_fn (by omega), h3_och, h3_lc, hSame2, hFr3,
        by simp, fun h => by simp [h1_om h],
        fun h => by
          have hpF : passed = false := by cases passed with | false => rfl | true => simp only [Bool.or_true] at h; exact Bool.noConfusion h
          have hoF : ochT = false := by cases ochT with | false => rfl | true => simp only [Bool.true_or] at h; exact Bool.noConfusion h
          have ⟨h1, h2⟩ := h1_un hoF
          exact ⟨(hDir_eq hpF).trans h1, h2⟩,
        hOut_all, hTgt_all,
        fun hpT => by
          dsimp only [tgt]; simp only [hmB, ↓reduceIte]
          have h1 := hDir_drop hpT
          simp only [↓reduceIte] at h1
          have h1t : SpanOrDrop99 b0 bT (fr0.stop - 1) (by omega) := by simpa only [hm1', ↓reduceIte] using h1_tgt
          have h2 := h1t.le
          omega,
        fun hpF => by
          simp only [hmB, ↓reduceIte]
          have hcl_sub : DualClean99 bF trimEnd fr0.stop hstop := hDir_cl hpF
          have hbf_eq : bF = bT := hDir_eq hpF
          rw [hbf_eq] at hcl_sub ⊢
          exact dualClean99_extend_of_trim bT hindT fr0.base trimEnd fr0.stop htr_lo (by omega) hstop hcl_sub htr_det,
        fun h => by omega,
        h1_pref.trans (fun r hr hle => (h1_out r hr (Or.inl hle)).le)
          (fun r hr hle => (hDir_out r hr (Or.inl (by omega))).le) (hDir_pref.weaken (by omega)),
        h1_suf.trans (fun r hr hge => (h1_out r hr (Or.inr hge)).le)
          (fun r hr hge => (hDir_out r hr (Or.inr hge)).le) hDir_suf,
        fun hpF => hDir_eq hpF ▸ hCleanT⟩

/-- **Complete Frame Execution (`w3_frame_run_at`)**: runs the outer `rep = 0/1` loop (at most
`hlResetFuel1 maxDim` outer restarts on `D[tgt]` when `rep = 1`) and pops via `blk44_framePop_at`
returning cleanly to `if sp = 1 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP` with `W3SubRel`! -/
private theorem w3_frame_run_at {maxDim S a b p k sp outerPos sMax childFrameTrueCap nodeFinal : Nat}
    {cfg : BkzConfig} (fr0 : W3Frame)
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_64 : cfg.betaLvl1 ≤ 64) (hb1_lt33 : cfg.betaLvl1 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsp1 : 1 ≤ sp) (hsp2 : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (hmode : fr0.mode = 0 ∨ fr0.mode = 1) (hrep : fr0.rep = 0 ∨ fr0.rep = 1)
    (hb1_2 : 2 ≤ fr0.b1) (hb1_96 : fr0.b1 ≤ 96) (hb1_lt : fr0.b1 < fr0.stop - fr0.base)
    (hstop : fr0.stop ≤ k) (hsMax : fr0.stop - fr0.base ≤ sMax) (hs_2b1 : fr0.stop - fr0.base ≤ 2 * fr0.b1)
    (hsMax96 : sMax ≤ 96) (hPrimal90 : fr0.mode = 0 → sMax ≤ 90)
    (hsB : fr0.stop - fr0.base ≤ cfg.beta) (hsD : fr0.stop - fr0.base ≤ dualNuDim cfg)
    (hP1_le : fr0.stop - fr0.base - fr0.b1 ≤ cfg.betaLvl1)
    (hP1_b1 : fr0.stop - fr0.base - fr0.b1 ≤ fr0.b1)
    (hP3_le : min fr0.b1 (fr0.stop - fr0.base - fr0.b1 + 1) ≤ cfg.betaLvl1)
    (hCert : SlideDualCertProvider fr0.b1 sMax nodeFinal)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (child : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis sp fr0.b1 ch0.nodeUB childFrameTrueCap)
    (och0 : Bool) (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_FRAME_START)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0))
    (hFr : HasW3Frame w3Words (sp - 1) fr0) :
    let modeB : Bool := decide (fr0.mode = 1)
    let repB : Bool := decide (fr0.rep = 1)
    ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ (if repB then hlResetFuel1 maxDim + 1 else 1) *
        w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal + 24 ∧
      cycles ≤ (if repB then hlResetFuel1 maxDim + 1 else 1) *
        w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal + 24 ∧
      t.pc = pcAt (if sp = 1 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3SubWordsFrame (sp - 1) w3Words w3Words' ∧
      W3SubCellsFrame (sp - 1) w3Live w3Live' w3Cells w3Cells' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
      (sp = 1 → w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (outerPos + 1)) ∧
      (sp ≠ 1 → w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos) ∧
      W3SubRel fr0.base fr0.stop (by omega) hstop modeB repB och0 och1 lastCh b0 b1 ∧
      (lastCh = false → W3FrameClean b1 fr0.mode fr0.base fr0.stop fr0.b1 (by omega) hstop) := by
  intro modeB repB
  let tgt := if modeB then fr0.stop - 1 else fr0.base + 1
  -- Outer loop helper (lands at `IDX_W3_FRAME_POP`!)
  have hReachPop : ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (sP : State) (stP cyP : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 sP stP cyP ∧
      stP ≤ (if repB then hlResetFuel1 maxDim + 1 else 1) *
        w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal ∧
      cyP ≤ (if repB then hlResetFuel1 maxDim + 1 else 1) *
        w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal ∧
      sP.pc = pcAt IDX_W3_FRAME_POP ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 sP
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3FrameWordsPres sp w3Words w3Words' ∧
      W3SubCellsFrame (sp - 1) w3Live w3Live' w3Cells w3Cells' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
      W3SubRel fr0.base fr0.stop (by omega) hstop modeB repB och0 och1 lastCh b0 b1 ∧
      (lastCh = false → W3FrameClean b1 fr0.mode fr0.base fr0.stop fr0.b1 (by omega) hstop) := by
    rcases hrep with hrep0 | hrep1
    · have hrepB : repB = false := by dsimp only [repB]; simp [hrep0]
      obtain ⟨lb, lastCh, b1, och1, s1, st1, cy1, live1, w3Live1, cells1, w3C1, words1, w3W1, _,
          hc1, hst1, hcy1, hpc1, core1, hwp1, hcf1, h1_pos, h1_och, h1_lc, _, _, hlb,
          h1_om, h1_un, h1_out, h1_tgt, h1_drop, h1_cl, h1_svp, h1_pref, h1_suf, h1_fcl⟩ :=
        w3_frame_pass_at fr0 hs hb1_64 hb1_lt33 ch0 hk1 hkp hp hsp1 hsp2 hop hmode (Or.inl hrep0)
          hb1_2 hb1_96 hb1_lt hstop hsMax hs_2b1 hsMax96 hPrimal90 hsB hsD hP1_le hP1_b1 hP3_le hCert
          basis hinput child fr0 ⟨rfl, rfl, rfl, rfl, rfl⟩ och0 b0 s0 core0 hpc0 hWSp hWPos hWOCh hFr
      have hlbF : lb = false := by cases lb with | false => rfl | true => have := (hlb.mp rfl).2; omega
      simp only [hlbF, Bool.false_eq_true, ↓reduceIte] at hpc1
      obtain ⟨sSt1, hb1s, hB1, _, _⟩ := core1.nativeState
      refine ⟨b1, och1, lastCh, s1, st1, cy1, live1, w3Live1, cells1, w3C1, words1, w3W1,
        hc1, by simp only [hrepB, Bool.false_eq_true, ↓reduceIte, one_mul]; exact hst1,
        by simp only [hrepB, Bool.false_eq_true, ↓reduceIte, one_mul]; exact hcy1,
        hpc1, core1, hwp1, hcf1, h1_pos, h1_och, h1_lc,
        ⟨hb1s ▸ hB1.independent, h1_om, h1_un, h1_out, h1_tgt, h1_drop, h1_cl,
         fun hr => by rw [hrepB] at hr; exact Bool.noConfusion hr,
         fun hmF => h1_svp (by dsimp only [modeB] at hmF; rcases hmode with h | h; exact h; rw [h] at hmF; exact Bool.noConfusion hmF),
         h1_pref, h1_suf⟩, h1_fcl⟩
    · have hrepB : repB = true := by dsimp only [repB]; simp [hrep1]
      -- Induction on `fuel = hlResetFuel1 maxDim`!
      have hLoop : ∀ (fuel : Nat) (fr : W3Frame) (hSame : W3FrameSameCfg fr0 fr)
          (ochC : Bool) (bC : Hex.Matrix Int k k) (sC : State)
          (liveC : BkzCell → Prop) (w3LiveC : W3Cell → Prop)
          (cellsC : AnyCell → Int) (w3CC : W3Cell → Int)
          (wordsC : BkzWord → Word) (w3WC : W3Word → Word),
          W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bC sC
            liveC w3LiveC cellsC w3CC wordsC w3WC →
          sC.pc = pcAt IDX_W3_FRAME_START →
          w3WC ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp →
          w3WC ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos →
          w3WC ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if ochC then 1 else 0) →
          HasW3Frame w3WC (sp - 1) fr →
          99 ^ fuel * Hex.GramSchmidt.Int.gramDet bC tgt (by dsimp only [tgt]; split_ifs <;> omega) < 100 ^ fuel →
          ∃ (b1 : Hex.Matrix Int k k) (och1 : Bool) (sP : State) (stP cyP : Nat)
            (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
            (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
            (words' : BkzWord → Word) (w3Words' : W3Word → Word),
            Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) sC sP stP cyP ∧
            stP ≤ fuel * w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal ∧
            cyP ≤ fuel * w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal ∧
            sP.pc = pcAt IDX_W3_FRAME_POP ∧
            W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 sP
              live' w3Live' cells' w3Cells' words' w3Words' ∧
            W3FrameWordsPres sp w3WC w3Words' ∧
            W3SubCellsFrame (sp - 1) w3LiveC w3Live' w3CC w3Cells' ∧
            w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
            w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
            w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = 0#64 ∧
            W3SubRel fr0.base fr0.stop (by omega) hstop modeB true ochC och1 false bC b1 ∧
            W3FrameClean b1 fr0.mode fr0.base fr0.stop fr0.b1 (by omega) hstop := by
        intro fuel
        induction fuel with
        | zero =>
          intro _ _ _ bC _ _ _ _ _ _ _ coreC _ _ _ _ _ hf
          obtain ⟨sSt, hbCs, hBC, _, _⟩ := coreC.nativeState
          have hposD := gramDet_pos_all bC (hbCs ▸ hBC.independent) tgt (by dsimp only [tgt]; split_ifs <;> omega)
          simp at hf; omega
        | succ f ih =>
          intro fr hSame ochC bC sC liveC w3LiveC cellsC w3CC wordsC w3WC coreC hpcC hWSpC hWPosC hWOChC hFrC hf
          obtain ⟨lb, lastCh, b1, och1, s1, st1, cy1, live1, w3Live1, cells1, w3C1, words1, w3W1, fr1,
              hc1, hst1, hcy1, hpc1, core1, hwp1, hcf1, h1_pos, h1_och, h1_lc, hSame1, hFr1, hlb,
              h1_om, h1_un, h1_out, h1_tgt, h1_drop, h1_cl, h1_svp, h1_pref, h1_suf, h1_fcl⟩ :=
            w3_frame_pass_at fr0 hs hb1_64 hb1_lt33 ch0 hk1 hkp hp hsp1 hsp2 hop hmode (Or.inr hrep1)
              hb1_2 hb1_96 hb1_lt hstop hsMax hs_2b1 hsMax96 hPrimal90 hsB hsD hP1_le hP1_b1 hP3_le hCert
              basis hinput child fr hSame ochC bC sC coreC hpcC hWSpC hWPosC hWOChC hFrC
          cases lastCh with
          | false =>
            have hlbF : lb = false := by cases lb with | false => rfl | true => exact Bool.noConfusion (hlb.mp rfl).1
            simp only [hlbF, Bool.false_eq_true, ↓reduceIte] at hpc1
            obtain ⟨sSt1, hb1s, hB1, _, _⟩ := core1.nativeState
            have hmul_le : w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal ≤
                (f + 1) * w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
            refine ⟨b1, och1, s1, st1, cy1, live1, w3Live1, cells1, w3C1, words1, w3W1,
              hc1, hst1.trans hmul_le, hcy1.trans hmul_le, hpc1, core1, hwp1, hcf1, h1_pos, h1_och,
              by simpa using h1_lc,
              ⟨hb1s ▸ hB1.independent, h1_om, h1_un, h1_out, h1_tgt, fun h => Bool.noConfusion h,
               fun _ => h1_cl rfl, fun _ => h1_cl rfl,
               fun hmF => h1_svp (by dsimp only [modeB] at hmF; rcases hmode with h | h; exact h; rw [h] at hmF; exact Bool.noConfusion hmF),
               h1_pref, h1_suf⟩, h1_fcl rfl⟩
          | true =>
            have hlbT : lb = true := hlb.mpr ⟨rfl, hrep1⟩
            rw [hlbT, ite_eq_left rfl] at hpc1
            have hf1 : 99 ^ f * Hex.GramSchmidt.Int.gramDet b1 tgt (by dsimp only [tgt]; split_ifs <;> omega) < 100 ^ f :=
              w3_fuel_drop_step hf (h1_drop rfl)
            obtain ⟨b2, och2, s2, stR, cyR, live2, w3Live2, cells2, w3C2, words2, w3W2,
                hcR, hstR, hcyR, hpc2, core2, hwpR, hcfR, h2_pos, h2_och, h2_lc, hrelR, hfclR⟩ :=
              ih fr1 hSame1 och1 b1 s1 live1 w3Live1 cells1 w3C1 words1 w3W1 core1 hpc1 hwp1.2.1 h1_pos h1_och hFr1 hf1
            have hmul : w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal +
                f * w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal =
                (f + 1) * w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal := by ring
            have hsvp_all : modeB = false →
                (Hex.GramSchmidt.Int.gramDet b2 (fr0.base + 1) (by omega) : ℝ) ^ (fr0.stop - fr0.base) ≤
                  (gammaBarRatCE96_99 (fr0.stop - fr0.base) : ℝ) ^ (fr0.stop - fr0.base) *
                    (Hex.GramSchmidt.Int.gramDet bC fr0.base (by omega) : ℝ) ^ (fr0.stop - fr0.base - 1) *
                    (Hex.GramSchmidt.Int.gramDet bC fr0.stop hstop : ℝ) := fun hmF => by
              have h1 := hrelR.primal_svp hmF
              have hDb : (Hex.GramSchmidt.Int.gramDet b1 fr0.base (by omega) : ℝ) ≤
                  (Hex.GramSchmidt.Int.gramDet bC fr0.base (by omega) : ℝ) := by
                exact_mod_cast (h1_out fr0.base (by omega) (Or.inl le_rfl)).le
              have hDs : (Hex.GramSchmidt.Int.gramDet b1 fr0.stop hstop : ℝ) ≤
                  (Hex.GramSchmidt.Int.gramDet bC fr0.stop hstop : ℝ) := by
                exact_mod_cast (h1_out fr0.stop hstop (Or.inr le_rfl)).le
              have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE96_99 (fr0.stop - fr0.base) : ℝ) ^ (fr0.stop - fr0.base) :=
                pow_nonneg (gammaBarRatCE96_99_pos_real (by omega) (by omega)).le _
              exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hDb _) hgb_nn) hDs (Nat.cast_nonneg _) (by positivity))
            refine ⟨b2, och2, s2, st1 + stR, cy1 + cyR, live2, w3Live2, cells2, w3C2, words2, w3W2,
              hc1.trans hcR, by omega, by omega, hpc2, core2, hwp1.trans hwpR, hcf1.trans hcfR,
              h2_pos, h2_och, h2_lc,
              ⟨hrelR.ind, fun h => hrelR.och_mono (h1_om h),
               fun h => by have ⟨a1, a2⟩ := hrelR.unchanged_eq h; have ⟨a3, a4⟩ := h1_un a2; exact ⟨a1.trans a3, a4⟩,
               fun r hr hout => (h1_out r hr hout).trans (hrelR.outside r hr hout),
               h1_tgt.trans hrelR.target_sod, fun h => Bool.noConfusion h,
               fun _ => hrelR.clean_of_rep rfl, fun _ => hrelR.clean_of_rep rfl, hsvp_all,
               h1_pref.trans (fun r hr hle => (h1_out r hr (Or.inl hle)).le)
                 (fun r hr hle => (hrelR.outside r hr (Or.inl hle)).le) hrelR.prefix_eq_of_cut_eq,
               h1_suf.trans (fun r hr hge => (h1_out r hr (Or.inr hge)).le)
                 (fun r hr hge => (hrelR.outside r hr (Or.inr hge)).le) hrelR.suffix_eq_of_cut_eq⟩, hfclR⟩
      obtain ⟨sSt0, hb0s, hB0, hR0, _⟩ := core0.nativeState
      have hfuel0 : 99 ^ hlResetFuel1 maxDim * Hex.GramSchmidt.Int.gramDet b0 tgt (by dsimp only [tgt]; split_ifs <;> omega) < 100 ^ hlResetFuel1 maxDim := by
        rw [← hb0s]
        exact hl_det1_init_reset_fuel hk1 hkp hp (by dsimp only [tgt]; split_ifs <;> omega) basis hinput sSt0 hB0 (hb0s ▸ hR0) (hb0s ▸ core0.fullDet)
      obtain ⟨b1, och1, sP, stP, cyP, live', w3Live', cells', w3C', words', w3W',
          hcP, hstP, hcyP, hpcP, coreP, hwpP, hcfP, hP_pos, hP_och, hP_lc, hrelP, hfclP⟩ :=
        hLoop (hlResetFuel1 maxDim) fr0 ⟨rfl, rfl, rfl, rfl, rfl⟩ och0 b0 s0 live w3Live cells w3Cells words w3Words
          core0 hpc0 hWSp hWPos hWOCh hFr hfuel0
      have hle_plus : hlResetFuel1 maxDim * w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal ≤
          (hlResetFuel1 maxDim + 1) * w3FramePassCap cfg maxDim fr0.b1 sMax ch0.nodeUB childFrameTrueCap nodeFinal :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      refine ⟨b1, och1, false, sP, stP, cyP, live', w3Live', cells', w3C', words', w3W',
        hcP, by simp only [hrepB, ↓reduceIte]; exact hstP.trans hle_plus,
        by simp only [hrepB, ↓reduceIte]; exact hcyP.trans hle_plus,
        hpcP, coreP, hwpP, hcfP, hP_pos, hP_och, by simpa using hP_lc, by rw [hrepB]; exact hrelP, fun _ => hfclP⟩
  -- Final step: `blk44_framePop_at` (`IDX_W3_FRAME_POP` → `IDX_W3_OUTER_LOOP` or `IDX_W3_FRAME_STEP`)!
  obtain ⟨b1, och1, lastCh, sP, stP, cyP, liveP, w3LiveP, cellsP, w3CP, wordsP, w3WP,
      hcP, hstP, hcyP, hpcP, coreP, hwpP, hcfP, hP_pos, hP_och, hP_lc, hrelP, hfclP⟩ := hReachPop
  obtain ⟨sEnd, bsEnd, w3WEnd, hcEnd, hbsEnd, hpcEnd, hrealEnd, hEnd_sp, hEnd_sp1, hEnd_spne, hctrlEnd, hEnd_29, hEnd_30⟩ :=
    blk44_framePop_at hs.cfg_valid hs.w3_on hsp1 hsp2 hop hwpP.2.1 hP_pos (hs.w3Access hkp hp) sP hpcP coreP.reg29 coreP.realizes
  have hEnd_oth : ∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_SP⟩ → w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ →
      w ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ → w3WEnd w = w3WP w := fun w h1 h2 h3 => by
    by_cases hsp : sp = 1
    · exact (hEnd_sp1 hsp).2.2 w h1 h2 h3
    · exact hEnd_spne hsp w h1
  have hwfEnd : W3SubWordsFrame (sp - 1) w3Words w3WEnd :=
    ⟨(hEnd_oth _ (by decide) (by decide) (by decide)).trans hwpP.1, hEnd_sp,
     fun slot hsl f hf =>
       (hEnd_oth _ (by intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_SP at hi; omega)
         (by intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_ACTIVE at hi; omega)
         (by intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_OUTER_POS at hi; omega)).trans (hwpP.2.2 slot hsl f hf)⟩
  have coreEnd : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 sEnd
      liveP w3LiveP cellsP w3CP wordsP w3WEnd :=
    ⟨hEnd_29, hEnd_30.trans coreP.reg30, (hctrlEnd 1 (by decide)).trans coreP.slotDest,
     (hctrlEnd 2 (by decide)).trans coreP.slotDim, hrealEnd, coreP.consts, coreP.constOne,
     coreP.nativeState, coreP.memLattice, coreP.fullDet⟩
  refine ⟨b1, och1, lastCh, sEnd, stP + bsEnd, cyP + bsEnd, liveP, w3LiveP, cellsP, w3CP, wordsP, w3WEnd,
    hcP.trans hcEnd, by omega, by omega, hpcEnd, coreEnd, hwfEnd, hcfP,
    (hEnd_oth _ (by decide) (by decide) (by decide)).trans hP_och,
    (hEnd_oth _ (by decide) (by decide) (by decide)).trans hP_lc,
    fun h1 => ⟨(hEnd_sp1 h1).1, (hEnd_sp1 h1).2.1⟩,
    fun hne => (hEnd_spne hne _ (by decide)).trans hP_pos, hrelP, hfclP⟩

/-- **Level-1 `SlideDual` / `DualSlide` Solver (`cfg.betaLvl1 < s ≤ min (2 * cfg.betaLvl1) s1Max`, `sp < 2`)**:
pushes a Level-1 frame (`b1 = cfg.betaLvl1`) at `IDX_W3_LAUNCH_SUB` and runs `w3_frame_run_at` with
Level-0 Direct children (`w3_direct_launch_at`)! -/
theorem w3_level1_solve_at {maxDim S a b p k base stop sp outerPos s1Max node1 : Nat} {cfg : BkzConfig}
    {mode rep och0 : Bool}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hCert1 : SlideDualCertProvider cfg.betaLvl1 s1Max node1)
    (hs1_96 : s1Max ≤ 96) (hs1_90 : mode = false → s1Max ≤ 90)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hgt : cfg.betaLvl1 < stop - base) (hle_2b1 : stop - base ≤ 2 * cfg.betaLvl1)
    (hle_s1 : stop - base ≤ s1Max) (hstop : stop ≤ k)
    (hsB : stop - base ≤ cfg.beta) (hsD : stop - base ≤ dualNuDim cfg)
    (hsp : sp < 2) (hop : outerPos < 2 ^ 63)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_LAUNCH_SUB)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (h24 : s0.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0))
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0)) :
    let cap1 := w3FrameRunCap cfg maxDim cfg.betaLvl1 s1Max ch0.nodeUB (w3DirectRunCap cfg maxDim ch0.nodeUB true) node1 rep
    ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ cap1 ∧ cycles ≤ cap1 ∧
      t.pc = pcAt (if sp = 0 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3SubWordsFrame sp w3Words w3Words' ∧
      W3SubCellsFrame sp w3Live w3Live' w3Cells w3Cells' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
      (sp = 0 → w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (outerPos + 1)) ∧
      (sp ≠ 0 → w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos) ∧
      W3SubRel base stop (by omega) hstop mode rep och0 och1 lastCh b0 b1 := by
  intro cap1
  obtain ⟨s1, bs1, w3W1, hc1, hbs1, hpc1, hreal1, _, h1_sp, hFr1, h1_oth, hsl01, h1_29, h1_30⟩ :=
    blk42_w3LaunchSub_push_at hs.cfg_valid hs.w3_on (by omega)
      (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) hsp hgt hb1_lt32 hb2_lt33 hWSp
      (hs.w3Access hkp hp) s0 hpc0 h21 h22 h23 h24 core0.reg29 core0.realizes
  have hnot2 : ¬ (2 * cfg.betaLvl1 < stop - base) := by omega
  rw [ite_eq_right hnot2] at hFr1
  let fr0 : W3Frame := ⟨if mode then 1 else 0, base, stop, cfg.betaLvl1, 0, 0, 0, if rep then 1 else 0⟩
  have hne_p : ∀ idx < 10, idx ≠ W3P_ACTIVE → idx ≠ W3P_SP →
      w3W1 ⟨.w3Persist, idx⟩ = w3Words ⟨.w3Persist, idx⟩ := fun idx hlt h1 h2 =>
    h1_oth _ (fun h => h1 (by injection h)) (fun h => h2 (by injection h)) (fun _ => by dsimp only; unfold W3P_FRAME_BASE; omega)
  have h1_pos : w3W1 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
    (hne_p _ (by unfold W3P_OUTER_POS; decide) (by decide) (by decide)).trans hWPos
  have h1_och : w3W1 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) :=
    (hne_p _ (by unfold W3P_OUTER_CHANGED; decide) (by decide) (by decide)).trans hWOCh
  have core1 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s1
      live w3Live cells w3Cells words w3W1 :=
    ⟨h1_29, h1_30.trans core0.reg30, (hsl01 1 (by decide)).trans core0.slotDest,
     (hsl01 2 (by decide)).trans core0.slotDim, hreal1, core0.consts, core0.constOne,
     core0.nativeState, core0.memLattice, core0.fullDet⟩
  have hChild0 : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis (sp + 1)
      cfg.betaLvl1 ch0.nodeUB (w3DirectRunCap cfg maxDim ch0.nodeUB true) := ⟨fun subB subS oPos subM ochC hpos' hstop' hle' hop'
      bC sC lC w3lC cC w3cC wC w3wC coreC hpcC h21C h22C h23C h24C hSpC hPosC hOChC => by
    obtain ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc, hst, hcy, hpc, core', hwf, hcf,
        hoch, hlc, _, hpos_fn, _, hrel⟩ :=
      w3_direct_launch_at (mode := subM) (rep := true) (och0 := ochC) hs hb1_64 (by omega) ch0
        hk1 hkp hp hpos' hstop' hle' (by omega) (by omega) (by omega) hop' basis hinput bC sC coreC
        hpcC h21C h22C h23C h24C (fun h0 _ => by omega) hSpC hPosC hOChC
    rw [ite_eq_right (by omega : sp + 1 ≠ 0)] at hpc
    exact ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc,
      by rw [ite_eq_left hle']; exact hst, by rw [ite_eq_left hle']; exact hcy,
      hpc, core', hwf, hcf, hoch, hlc, hpos_fn (by omega), hrel⟩⟩
  obtain ⟨b1, och1, lastCh, t, stR, cyR, live', w3Live', cells', w3C', words', w3W',
      hcR, hstR, hcyR, hpcR, core', hwfR, hcfR, hoch', hlc', hsp1_fn, hspne_fn, hrelR, _⟩ :=
    w3_frame_run_at (sp := sp + 1) fr0 hs hb1_64 (by omega) ch0 hk1 hkp hp (by omega) (by omega) hop
      (by dsimp only [fr0]; cases mode with | false => exact Or.inl rfl | true => exact Or.inr rfl)
      (by dsimp only [fr0]; cases rep with | false => exact Or.inl rfl | true => exact Or.inr rfl)
      hb1_2 (by dsimp only [fr0]; omega) hgt hstop hle_s1 hle_2b1 hs1_96
      (fun h0 => hs1_90 (by dsimp only [fr0] at h0; cases mode with | false => rfl | true => exact absurd h0 (by decide)))
      hsB hsD (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) hCert1
      basis hinput hChild0 och0 b0 s1 core1 hpc1 h1_sp h1_pos h1_och (by simpa only [Nat.add_sub_cancel] using hFr1)
  have hmodeB : decide (fr0.mode = 1) = mode := by dsimp only [fr0]; cases mode <;> rfl
  have hrepB : decide (fr0.rep = 1) = rep := by dsimp only [fr0]; cases rep <;> rfl
  rw [hrepB] at hstR hcyR
  rw [hmodeB, hrepB] at hrelR
  have hwf0 : W3SubWordsFrame sp w3Words w3W' :=
    ⟨hwfR.1.trans (hne_p _ (by unfold W3P_OUTER_TOUR; decide) (by decide) (by decide)),
     by simpa only [Nat.add_sub_cancel] using hwfR.2.1,
     fun slot hsl f hf =>
       (hwfR.2.2 slot (by omega) f hf).trans
         (h1_oth _ (by intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_ACTIVE at hi; omega)
           (by intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_SP at hi; omega)
           (fun _ => by dsimp only; unfold W3P_FRAME_BASE; omega))⟩
  have hpc' : t.pc = pcAt (if sp = 0 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) := by
    by_cases h0 : sp = 0 <;> simp [h0] at hpcR ⊢ <;> exact hpcR
  refine ⟨b1, och1, lastCh, t, bs1 + stR, bs1 + cyR, live', w3Live', cells', w3C', words', w3W',
    hc1.trans hcR, by dsimp only [cap1]; rw [w3FrameRunCap_eq]; dsimp only [fr0] at hstR; omega,
    by dsimp only [cap1]; rw [w3FrameRunCap_eq]; dsimp only [fr0] at hcyR; omega,
    hpc', core', hwf0, by simpa only [Nat.add_sub_cancel] using hcfR, hoch', hlc',
    fun h0 => hsp1_fn (by omega), fun hne => hspne_fn (by omega), hrelR⟩

/-- **Level-2 Nested `SlideDual` Solver (`2 * cfg.betaLvl1 < s ≤ s2Max`, `sp = 0`, `mode = false`, `rep = false`)**:
pushes a Level-2 frame (`b1 = cfg.betaLvl2`) at `sp = 0 → 1` and runs `w3_frame_run_at` with
hybrid Level-0 Direct / Level-1 `SlideDual`/`DualSlide` children! -/
theorem w3_level2_solve_at {maxDim S a b p k base stop outerPos node1 node2 : Nat} {cfg : BkzConfig}
    {och0 : Bool}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (hb12 : cfg.betaLvl1 < cfg.betaLvl2) (hb2_2b1 : cfg.betaLvl2 ≤ 2 * cfg.betaLvl1) (hb2_90 : cfg.betaLvl2 ≤ 90)
    (hbeta_le : cfg.beta ≤ cfg.betaLvl2 + cfg.betaLvl1 - 1) (hbeta_90 : cfg.beta ≤ 90)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hCert1 : SlideDualCertProvider cfg.betaLvl1 cfg.betaLvl2 node1)
    (hCert2 : SlideDualCertProvider cfg.betaLvl2 cfg.beta node2)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hgt2 : 2 * cfg.betaLvl1 < stop - base) (hstop : stop ≤ k)
    (hsB : stop - base ≤ cfg.beta) (hsD : stop - base ≤ dualNuDim cfg)
    (hop : outerPos < 2 ^ 63)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_LAUNCH_SUB)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = 0#64)
    (h24 : s0.getReg .x24 = 0#64)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = 0#64)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0)) :
    let lvl1TrueCap := w3FrameRunCap cfg maxDim cfg.betaLvl1 cfg.betaLvl2 ch0.nodeUB (w3DirectRunCap cfg maxDim ch0.nodeUB true) node1 true
    let cap2 := w3FrameRunCap cfg maxDim cfg.betaLvl2 cfg.beta ch0.nodeUB lvl1TrueCap node2 false
    ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ cap2 ∧ cycles ≤ cap2 ∧
      t.pc = pcAt IDX_W3_OUTER_LOOP ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3SubWordsFrame 0 w3Words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (outerPos + 1) ∧
      W3SubRel base stop (by omega) hstop false false och0 och1 lastCh b0 b1 := by
  intro lvl1TrueCap cap2
  obtain ⟨s1, bs1, w3W1, hc1, hbs1, hpc1, hreal1, _, h1_sp, hFr1, h1_oth, hsl01, h1_29, h1_30⟩ :=
    blk42_w3LaunchSub_push_at (sp := 0) (mode := false) (rep := false) hs.cfg_valid hs.w3_on (by omega)
      (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) (by decide) (by omega) hb1_lt32 hb2_lt33 hWSp
      (hs.w3Access hkp hp) s0 hpc0 h21 h22 h23 h24 core0.reg29 core0.realizes
  rw [ite_eq_left hgt2] at hFr1
  let fr0 : W3Frame := ⟨0, base, stop, cfg.betaLvl2, 0, 0, 0, 0⟩
  have hne_p : ∀ idx < 10, idx ≠ W3P_ACTIVE → idx ≠ W3P_SP →
      w3W1 ⟨.w3Persist, idx⟩ = w3Words ⟨.w3Persist, idx⟩ := fun idx hlt h1 h2 =>
    h1_oth _ (fun h => h1 (by injection h)) (fun h => h2 (by injection h)) (fun _ => by dsimp only; unfold W3P_FRAME_BASE; omega)
  have h1_pos : w3W1 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
    (hne_p _ (by unfold W3P_OUTER_POS; decide) (by decide) (by decide)).trans hWPos
  have h1_och : w3W1 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) :=
    (hne_p _ (by unfold W3P_OUTER_CHANGED; decide) (by decide) (by decide)).trans hWOCh
  have core1 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s1
      live w3Live cells w3Cells words w3W1 :=
    ⟨h1_29, h1_30.trans core0.reg30, (hsl01 1 (by decide)).trans core0.slotDest,
     (hsl01 2 (by decide)).trans core0.slotDim, hreal1, core0.consts, core0.constOne,
     core0.nativeState, core0.memLattice, core0.fullDet⟩
  have hChild1 : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis 1
      cfg.betaLvl2 ch0.nodeUB lvl1TrueCap := ⟨fun subB subS oPos subM ochC hpos' hstop' hle' hop'
      bC sC lC w3lC cC w3cC wC w3wC coreC hpcC h21C h22C h23C h24C hSpC hPosC hOChC => by
    by_cases hleL1 : subS - subB ≤ cfg.betaLvl1
    · obtain ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc, hst, hcy, hpc, core', hwf, hcf,
          hoch, hlc, _, hpos_fn, _, hrel⟩ :=
        w3_direct_launch_at (mode := subM) (rep := true) (och0 := ochC) hs hb1_64 (by omega) ch0
          hk1 hkp hp hpos' hstop' hleL1 (by omega) (by omega) (by decide) hop' basis hinput bC sC coreC
          hpcC h21C h22C h23C h24C (fun h0 _ => by omega) hSpC hPosC hOChC
      exact ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc,
        by rw [ite_eq_left hleL1]; exact hst, by rw [ite_eq_left hleL1]; exact hcy,
        by simpa using hpc, core', hwf, hcf, hoch, hlc, hpos_fn (by decide), hrel⟩
    · obtain ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc, hst, hcy, hpc, core', hwf, hcf,
          hoch, hlc, _, hpos_fn, hrel⟩ :=
        w3_level1_solve_at (mode := subM) (rep := true) (och0 := ochC) hs hb1_2 hb1_64 hb1_lt32 hb2_lt33 ch0
          hCert1 (by omega) (fun _ => hb2_90) hk1 hkp hp (by omega) (by omega) hle' hstop'
          (by omega) (by omega) (by decide) hop' basis hinput bC sC coreC
          hpcC h21C h22C h23C h24C hSpC hPosC hOChC
      exact ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc,
        by rw [ite_eq_right hleL1]; exact hst, by rw [ite_eq_right hleL1]; exact hcy,
        by simpa using hpc, core', hwf, hcf, hoch, hlc, hpos_fn (by decide), hrel⟩⟩
  obtain ⟨b1, och1, lastCh, t, stR, cyR, live', w3Live', cells', w3C', words', w3W',
      hcR, hstR, hcyR, hpcR, core', hwfR, _, hoch', hlc', hsp1_fn, _, hrelR, _⟩ :=
    w3_frame_run_at (sp := 1) fr0 hs hb1_64 (by omega) ch0 hk1 hkp hp le_rfl (by decide) hop
      (Or.inl rfl) (Or.inl rfl) (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega)
      hstop hsB (by dsimp only [fr0]; omega) (by omega) (fun _ => hbeta_90) hsB hsD
      (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) hCert2
      basis hinput hChild1 och0 b0 s1 core1 hpc1 h1_sp h1_pos h1_och hFr1
  have hwf0 : W3SubWordsFrame 0 w3Words w3W' :=
    ⟨hwfR.1.trans (hne_p _ (by unfold W3P_OUTER_TOUR; decide) (by decide) (by decide)),
     hwfR.2.1, fun slot hsl => by omega⟩
  obtain ⟨hAct', hPos'⟩ := hsp1_fn rfl
  refine ⟨b1, och1, lastCh, t, bs1 + stR, bs1 + cyR, live', w3Live', cells', w3C', words', w3W',
    hc1.trans hcR, by dsimp only [cap2]; rw [w3FrameRunCap_eq]; dsimp only [fr0] at hstR; simp at hstR ⊢; omega,
    by dsimp only [cap2]; rw [w3FrameRunCap_eq]; dsimp only [fr0] at hcyR; simp at hcyR ⊢; omega,
    by simpa using hpcR, core', hwf0, hoch', hlc', hAct', hPos', by simpa [fr0] using hrelR⟩



/-- **Wave-4 Level-1 `SlideDual`/`DualSlide` Solver (`rep = false`, `sp = 0`)**:
identical to `w3_level1_solve_at` at `sp = 0, rep = false`, additionally returning
`lastCh = false → W3FrameClean b1 (if mode then 1 else 0) base stop cfg.betaLvl1`! -/
theorem w3_level1_solve_at_w4 {maxDim S a b p k base stop outerPos s1Max node1 : Nat} {cfg : BkzConfig}
    {mode och0 : Bool}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hCert1 : SlideDualCertProvider cfg.betaLvl1 s1Max node1)
    (hs1_96 : s1Max ≤ 96) (hs1_90 : mode = false → s1Max ≤ 90)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hgt1 : cfg.betaLvl1 < stop - base) (hle2 : stop - base ≤ 2 * cfg.betaLvl1)
    (hsMax : stop - base ≤ s1Max) (hstop : stop ≤ k)
    (hsB : stop - base ≤ cfg.beta) (hsD : stop - base ≤ dualNuDim cfg)
    (hop : outerPos < 2 ^ 63)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_LAUNCH_SUB)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (h24 : s0.getReg .x24 = BitVec.ofNat 64 0)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = 0#64)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0)) :
    let cap1 := w3FrameRunCap cfg maxDim cfg.betaLvl1 s1Max ch0.nodeUB (w3DirectRunCap cfg maxDim ch0.nodeUB true) node1 false
    ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ cap1 ∧ cycles ≤ cap1 ∧
      t.pc = pcAt IDX_W3_OUTER_LOOP ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3SubWordsFrame 0 w3Words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (outerPos + 1) ∧
      W3SubRel base stop (by omega) hstop mode false och0 och1 lastCh b0 b1 ∧
      (lastCh = false → W3FrameClean b1 (if mode then 1 else 0) base stop cfg.betaLvl1 (by omega) hstop) := by
  intro cap1
  obtain ⟨s1, bs1, w3W1, hc1, hbs1, hpc1, hreal1, _, h1_sp, hFr1, h1_oth, hsl01, h1_29, h1_30⟩ :=
    blk42_w3LaunchSub_push_at (sp := 0) (mode := mode) (rep := false) hs.cfg_valid hs.w3_on (by omega)
      (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) (by decide) (by omega) hb1_lt32 hb2_lt33 hWSp
      (hs.w3Access hkp hp) s0 hpc0 h21 h22 h23 h24 core0.reg29 core0.realizes
  rw [ite_eq_right (by omega : ¬ 2 * cfg.betaLvl1 < stop - base)] at hFr1
  let fr0 : W3Frame := ⟨if mode then 1 else 0, base, stop, cfg.betaLvl1, 0, 0, 0, 0⟩
  have hne_p : ∀ idx < 10, idx ≠ W3P_ACTIVE → idx ≠ W3P_SP →
      w3W1 ⟨.w3Persist, idx⟩ = w3Words ⟨.w3Persist, idx⟩ := fun idx hlt h1 h2 =>
    h1_oth _ (fun h => h1 (by injection h)) (fun h => h2 (by injection h)) (fun _ => by dsimp only; unfold W3P_FRAME_BASE; omega)
  have h1_pos : w3W1 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
    (hne_p _ (by unfold W3P_OUTER_POS; decide) (by decide) (by decide)).trans hWPos
  have h1_och : w3W1 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) :=
    (hne_p _ (by unfold W3P_OUTER_CHANGED; decide) (by decide) (by decide)).trans hWOCh
  have core1 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s1
      live w3Live cells w3Cells words w3W1 :=
    ⟨h1_29, h1_30.trans core0.reg30, (hsl01 1 (by decide)).trans core0.slotDest,
     (hsl01 2 (by decide)).trans core0.slotDim, hreal1, core0.consts, core0.constOne,
     core0.nativeState, core0.memLattice, core0.fullDet⟩
  have hChild0 : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis 1
      cfg.betaLvl1 ch0.nodeUB (w3DirectRunCap cfg maxDim ch0.nodeUB true) := ⟨fun subB subS oPos subM ochC hpos' hstop' hle' hop'
      bC sC lC w3lC cC w3cC wC w3wC coreC hpcC h21C h22C h23C h24C hSpC hPosC hOChC => by
    obtain ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc, hst, hcy, hpc, core', hwf, hcf,
        hoch, hlc, _, hpos_fn, _, hrel⟩ :=
      w3_direct_launch_at (mode := subM) (rep := true) (och0 := ochC) hs hb1_64 (by omega) ch0
        hk1 hkp hp hpos' hstop' hle' (by omega) (by omega) (by decide) hop' basis hinput bC sC coreC
        hpcC h21C h22C h23C h24C (fun h0 _ => by omega) hSpC hPosC hOChC
    exact ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc, by rw [ite_eq_left hle']; exact hst,
      by rw [ite_eq_left hle']; exact hcy, by simpa using hpc, core', hwf, hcf, hoch, hlc, hpos_fn (by decide), hrel⟩⟩
  have hfr_mode : fr0.mode = 0 ∨ fr0.mode = 1 := by cases mode <;> simp [fr0]
  have hfr_mB : decide (fr0.mode = 1) = mode := by cases mode <;> simp [fr0]
  obtain ⟨b1, och1, lastCh, t, stR, cyR, live', w3Live', cells', w3C', words', w3W',
      hcR, hstR, hcyR, hpcR, core', hwfR, _, hoch', hlc', hsp1_fn, _, hrelR, hfclR⟩ :=
    w3_frame_run_at (sp := 1) fr0 hs hb1_64 (by omega) ch0 hk1 hkp hp le_rfl (by decide) hop
      hfr_mode (Or.inl rfl) hb1_2 (by dsimp only [fr0]; omega) hgt1 hstop hsMax
      (by dsimp only [fr0]; omega) hs1_96
      (fun hm0 => hs1_90 (by cases mode with | false => rfl | true => simp [fr0] at hm0))
      hsB hsD (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) hCert1
      basis hinput hChild0 och0 b0 s1 core1 hpc1 h1_sp h1_pos h1_och hFr1
  have hwf0 : W3SubWordsFrame 0 w3Words w3W' :=
    ⟨hwfR.1.trans (hne_p _ (by unfold W3P_OUTER_TOUR; decide) (by decide) (by decide)),
     hwfR.2.1, fun slot hsl => by omega⟩
  obtain ⟨hAct', hPos'⟩ := hsp1_fn rfl
  refine ⟨b1, och1, lastCh, t, bs1 + stR, bs1 + cyR, live', w3Live', cells', w3C', words', w3W',
    hc1.trans hcR, by dsimp only [cap1]; rw [w3FrameRunCap_eq]; dsimp only [fr0] at hstR; simp at hstR ⊢; omega,
    by dsimp only [cap1]; rw [w3FrameRunCap_eq]; dsimp only [fr0] at hcyR; simp at hcyR ⊢; omega,
    by simpa using hpcR, core', hwf0, hoch', hlc', hAct', hPos',
    by simpa only [fr0, hfr_mB, show decide (0 = 1) = false by rfl] using hrelR, fun hlc => by simpa only [fr0] using hfclR hlc⟩

/-- **Wave-4 Level-2 Nested `SlideDual`/`DualSlide` Solver (`mode : Bool`, `rep = false`, `sp = 0`)**:
identical to `w3_level2_solve_at` generalized to ANY `mode ∈ {false, true}`, additionally returning
`lastCh = false → W3FrameClean b1 (if mode then 1 else 0) base stop cfg.betaLvl2`! -/
theorem w3_level2_solve_at_w4 {maxDim S a b p k base stop outerPos node1 node2 : Nat} {cfg : BkzConfig}
    {mode och0 : Bool}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (hb1_lt_b2 : cfg.betaLvl1 < cfg.betaLvl2) (hb2_le : cfg.betaLvl2 ≤ 2 * cfg.betaLvl1)
    (hb2_90 : cfg.betaLvl2 ≤ 90)
    (hbeta_le : cfg.beta ≤ cfg.betaLvl2 + cfg.betaLvl1 - 1) (hbeta_90 : cfg.beta ≤ 90)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hCert1 : SlideDualCertProvider cfg.betaLvl1 cfg.betaLvl2 node1)
    (hCert2 : SlideDualCertProvider cfg.betaLvl2 cfg.beta node2)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hgt2 : 2 * cfg.betaLvl1 < stop - base) (hstop : stop ≤ k)
    (hsB : stop - base ≤ cfg.beta) (hsD : stop - base ≤ dualNuDim cfg)
    (hop : outerPos < 2 ^ 63)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_LAUNCH_SUB)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (h24 : s0.getReg .x24 = BitVec.ofNat 64 0)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = 0#64)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0)) :
    let lvl1TrueCap := w3FrameRunCap cfg maxDim cfg.betaLvl1 cfg.betaLvl2 ch0.nodeUB (w3DirectRunCap cfg maxDim ch0.nodeUB true) node1 true
    let cap2 := w3FrameRunCap cfg maxDim cfg.betaLvl2 cfg.beta ch0.nodeUB lvl1TrueCap node2 false
    ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ cap2 ∧ cycles ≤ cap2 ∧
      t.pc = pcAt IDX_W3_OUTER_LOOP ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3SubWordsFrame 0 w3Words w3Words' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (outerPos + 1) ∧
      W3SubRel base stop (by omega) hstop mode false och0 och1 lastCh b0 b1 ∧
      (lastCh = false → W3FrameClean b1 (if mode then 1 else 0) base stop cfg.betaLvl2 (by omega) hstop) := by
  intro lvl1TrueCap cap2
  obtain ⟨s1, bs1, w3W1, hc1, hbs1, hpc1, hreal1, _, h1_sp, hFr1, h1_oth, hsl01, h1_29, h1_30⟩ :=
    blk42_w3LaunchSub_push_at (sp := 0) (mode := mode) (rep := false) hs.cfg_valid hs.w3_on (by omega)
      (hstop.trans ((hkp.trans hp).trans hs.maxDim_le)) (by decide) (by omega) hb1_lt32 hb2_lt33 hWSp
      (hs.w3Access hkp hp) s0 hpc0 h21 h22 h23 h24 core0.reg29 core0.realizes
  rw [ite_eq_left hgt2] at hFr1
  let fr0 : W3Frame := ⟨if mode then 1 else 0, base, stop, cfg.betaLvl2, 0, 0, 0, 0⟩
  have hne_p : ∀ idx < 10, idx ≠ W3P_ACTIVE → idx ≠ W3P_SP →
      w3W1 ⟨.w3Persist, idx⟩ = w3Words ⟨.w3Persist, idx⟩ := fun idx hlt h1 h2 =>
    h1_oth _ (fun h => h1 (by injection h)) (fun h => h2 (by injection h)) (fun _ => by dsimp only; unfold W3P_FRAME_BASE; omega)
  have h1_pos : w3W1 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
    (hne_p _ (by unfold W3P_OUTER_POS; decide) (by decide) (by decide)).trans hWPos
  have h1_och : w3W1 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) :=
    (hne_p _ (by unfold W3P_OUTER_CHANGED; decide) (by decide) (by decide)).trans hWOCh
  have core1 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s1
      live w3Live cells w3Cells words w3W1 :=
    ⟨h1_29, h1_30.trans core0.reg30, (hsl01 1 (by decide)).trans core0.slotDest,
     (hsl01 2 (by decide)).trans core0.slotDim, hreal1, core0.consts, core0.constOne,
     core0.nativeState, core0.memLattice, core0.fullDet⟩
  have hChild1 : W3ChildRunner (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis 1
      cfg.betaLvl2 ch0.nodeUB lvl1TrueCap := ⟨fun subB subS oPos subM ochC hpos' hstop' hle' hop'
      bC sC lC w3lC cC w3cC wC w3wC coreC hpcC h21C h22C h23C h24C hSpC hPosC hOChC => by
    by_cases hleL1 : subS - subB ≤ cfg.betaLvl1
    · obtain ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc, hst, hcy, hpc, core', hwf, hcf,
          hoch, hlc, _, hpos_fn, _, hrel⟩ :=
        w3_direct_launch_at (mode := subM) (rep := true) (och0 := ochC) hs hb1_64 (by omega) ch0
          hk1 hkp hp hpos' hstop' hleL1 (by omega) (by omega) (by decide) hop' basis hinput bC sC coreC
          hpcC h21C h22C h23C h24C (fun h0 _ => by omega) hSpC hPosC hOChC
      exact ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc,
        by rw [ite_eq_left hleL1]; exact hst, by rw [ite_eq_left hleL1]; exact hcy,
        by simpa using hpc, core', hwf, hcf, hoch, hlc, hpos_fn (by decide), hrel⟩
    · obtain ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc, hst, hcy, hpc, core', hwf, hcf,
          hoch, hlc, _, hpos_fn, hrel⟩ :=
        w3_level1_solve_at (mode := subM) (rep := true) (och0 := ochC) hs hb1_2 hb1_64 hb1_lt32 hb2_lt33 ch0
          hCert1 (by omega) (fun _ => hb2_90) hk1 hkp hp (by omega) (by omega) hle' hstop'
          (by omega) (by omega) (by decide) hop' basis hinput bC sC coreC
          hpcC h21C h22C h23C h24C hSpC hPosC hOChC
      exact ⟨b1, och1, lc1, t, st, cy, l', w3l', c', w3c', w', w3w', hc,
        by rw [ite_eq_right hleL1]; exact hst, by rw [ite_eq_right hleL1]; exact hcy,
        by simpa using hpc, core', hwf, hcf, hoch, hlc, hpos_fn (by decide), hrel⟩⟩
  have hfr_mode : fr0.mode = 0 ∨ fr0.mode = 1 := by cases mode <;> simp [fr0]
  have hfr_mB : decide (fr0.mode = 1) = mode := by cases mode <;> simp [fr0]
  obtain ⟨b1, och1, lastCh, t, stR, cyR, live', w3Live', cells', w3C', words', w3W',
      hcR, hstR, hcyR, hpcR, core', hwfR, _, hoch', hlc', hsp1_fn, _, hrelR, hfclR⟩ :=
    w3_frame_run_at (sp := 1) fr0 hs hb1_64 (by omega) ch0 hk1 hkp hp le_rfl (by decide) hop
      hfr_mode (Or.inl rfl) (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega)
      hstop hsB (by dsimp only [fr0]; omega) (by omega) (fun _ => hbeta_90) hsB hsD
      (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) (by dsimp only [fr0]; omega) hCert2
      basis hinput hChild1 och0 b0 s1 core1 hpc1 h1_sp h1_pos h1_och hFr1
  have hwf0 : W3SubWordsFrame 0 w3Words w3W' :=
    ⟨hwfR.1.trans (hne_p _ (by unfold W3P_OUTER_TOUR; decide) (by decide) (by decide)),
     hwfR.2.1, fun slot hsl => by omega⟩
  obtain ⟨hAct', hPos'⟩ := hsp1_fn rfl
  refine ⟨b1, och1, lastCh, t, bs1 + stR, bs1 + cyR, live', w3Live', cells', w3C', words', w3W',
    hc1.trans hcR, by dsimp only [cap2]; rw [w3FrameRunCap_eq]; dsimp only [fr0] at hstR; simp at hstR ⊢; omega,
    by dsimp only [cap2]; rw [w3FrameRunCap_eq]; dsimp only [fr0] at hcyR; simp at hcyR ⊢; omega,
    by simpa using hpcR, core', hwf0, hoch', hlc', hAct', hPos',
    by simpa only [fr0, hfr_mB, show decide (0 = 1) = false by rfl] using hrelR, fun hlc => by simpa only [fr0] using hfclR hlc⟩

end HermiteSVP.Bkz.W3Coroutine
