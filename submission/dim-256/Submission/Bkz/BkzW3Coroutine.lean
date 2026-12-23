import Submission.Bkz.BkzW3CoroutineFrame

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

attribute [local irreducible] w3DirectStepCap w3DirectRunCap w3FrameInnerStepCap w3FramePassCap w3FrameRunCap

/-! ## Section 4: Progressive Outer Loop (`0 ≤ cfg.tours1 < cfg.tours`), `w3_execute_at`, & `w3_prefix_certificate` -/

/-- Exact outer-loop state invariant at `IDX_W3_OUTER_LOOP`. -/
structure W3OuterInv {maxDim S a b p k : Nat} (cfg : BkzConfig) (basis : Basis k)
    (outerTour outerPos : Nat) (och : Bool) (bCur : Hex.Matrix Int k k) (s : State)
    (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
    (words : BkzWord → Word) (w3Words : W3Word → Word) : Prop where
  pc : s.pc = pcAt IDX_W3_OUTER_LOOP
  core : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bCur s
    live w3Live cells w3Cells words w3Words
  wActive : w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1
  wTour : w3Words ⟨.w3Persist, W3P_OUTER_TOUR⟩ = BitVec.ofNat 64 outerTour
  wPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos
  wOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och then 1 else 0)
  wSp : w3Words ⟨.w3Persist, W3P_SP⟩ = 0#64

/-- Stage-A & Stage-B outer tour cycle caps and total Wave-3 cycle cap. -/
def w3StageAStepCap (cfg : BkzConfig) (maxDim ch0Node : Nat) : Nat :=
  w3DirectRunCap cfg maxDim ch0Node false + 60

def w3StageATourCap (cfg : BkzConfig) (maxDim ch0Node : Nat) : Nat :=
  maxDim * w3StageAStepCap cfg maxDim ch0Node + 80

def w3StageBStepCap (cfg : BkzConfig) (maxDim ch0Node node1Top node1Inner node2 : Nat) : Nat :=
  let dF := w3DirectRunCap cfg maxDim ch0Node false
  let dT := w3DirectRunCap cfg maxDim ch0Node true
  let capL1 := if cfg.betaLvl1 < cfg.beta then
      w3FrameRunCap cfg maxDim cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) ch0Node dT node1Top false
    else 0
  let capL2 := if 2 * cfg.betaLvl1 < cfg.beta then
      let lvl1TrueCap := w3FrameRunCap cfg maxDim cfg.betaLvl1 cfg.betaLvl2 ch0Node dT node1Inner true
      w3FrameRunCap cfg maxDim cfg.betaLvl2 cfg.beta ch0Node lvl1TrueCap node2 false
    else 0
  max dF (max capL1 capL2) + 60

def w3StageBTourCap (cfg : BkzConfig) (maxDim ch0Node node1Top node1Inner node2 : Nat) : Nat :=
  maxDim * w3StageBStepCap cfg maxDim ch0Node node1Top node1Inner node2 + 80

def w3TotalCyclesCap (cfg : BkzConfig) (maxDim ch0Node node1Top node1Inner node2 : Nat) : Nat :=
  CellRiscv64.coreBudget + 300500 +
  cfg.tours1 * w3StageATourCap cfg maxDim ch0Node +
  (cfg.tours - cfg.tours1) * w3StageBTourCap cfg maxDim ch0Node node1Top node1Inner node2

private theorem genBkzToursFromRelW3_trans {k β T₁ T₂ : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b0 b1 b2 : Hex.Matrix Int k k}
    (h1 : GenBkzToursFromRelW3 hk hβ b0 b1 T₁)
    (h2 : GenBkzToursFromRelW3 hk hβ b1 b2 T₂) :
    GenBkzToursFromRelW3 hk hβ b0 b2 (T₁ + T₂) := by
  induction h2 with
  | zero _ => simpa using h1
  | step _ htour ih => exact GenBkzToursFromRelW3.step (ih h1) htour

/-- Convert a top-level primal `W3SubRel` into `GenBkzStepRelW3`. -/
private theorem genBkzStepRelW3_of_w3SubRel {k β pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hpos : pos + 1 < k} {och0 och1 lastCh : Bool} {b0 b1 : Hex.Matrix Int k k}
    (hrel : W3SubRel pos (min (pos + β) k) (by omega) (Nat.min_le_right _ _) false false och0 och1 lastCh b0 b1)
    (hlat : ∀ v, Hex.Matrix.memLattice b1 v ↔ Hex.Matrix.memLattice b0 v)
    (hfull : Hex.GramSchmidt.Int.gramDet b1 k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl) :
    GenBkzStepRelW3 hk hβ pos hpos b0 b1 where
  ind := hrel.ind
  lattice := hlat
  fullDet := hfull
  det_outside_le := fun r hr hout => (hrel.outside r hr hout).le
  det_pos1_pow_le := hrel.primal_svp rfl

/-- One full Stage-A tour (`outerTour < cfg.tours1`, `bEff = cfg.betaLvl1`, Level-0 Direct `rep = false`). -/
private theorem w3_stageA_tour_at {maxDim S a b p k outerTour : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64) (hb1_le : cfg.betaLvl1 ≤ cfg.beta)
    (hb1_lt33 : cfg.betaLvl1 < 2 ^ 33) (htA : outerTour < cfg.tours1) (ht1_lt : cfg.tours1 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (inv0 : W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour 0 false b0 s0
      live w3Live cells w3Cells words w3Words) :
    ∃ (bEnd : Hex.Matrix Int k k) (och : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ (k - 1) * w3StageAStepCap cfg maxDim ch0.nodeUB ∧
      cycles ≤ (k - 1) * w3StageAStepCap cfg maxDim ch0.nodeUB ∧
      W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour (k - 1) och bEnd t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      GenBkzTourRelW3 (by omega : 1 ≤ k) hb1_2 b0 bEnd ∧
      (och = false → bEnd = b0) := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hLoop : ∀ (m : Nat) (hm : m ≤ k - 1),
      ∃ (bm : Hex.Matrix Int k k) (och : Bool) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ m * w3StageAStepCap cfg maxDim ch0.nodeUB ∧
        cycles ≤ m * w3StageAStepCap cfg maxDim ch0.nodeUB ∧
        W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour m och bm t
          live' w3Live' cells' w3Cells' words' w3Words' ∧
        GenBkzTourPrefixRelW3 (by omega : 1 ≤ k) hb1_2 m hm b0 bm ∧
        (och = false → bm = b0) := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨b0, false, s0, 0, 0, live, w3Live, cells, w3Cells, words, w3Words,
        Cps.refl _ _ _, by simp, by simp, inv0, GenBkzTourPrefixRelW3.zero b0, fun _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨bm, ochm, s1, st1, cy1, l1, w3l1, c1, w3c1, w1, w3w1, hc1, hst1, hcy1, inv1, hpref, heq1⟩ := ih (by omega)
      obtain ⟨s2, bs2, hc2, hbs2, hpc2, hm2, h2_21, h2_22, h2_23, h2_24, h2_29, h2_30⟩ :=
        blk41_w3OuterLoop_step_at hs.cfg_valid hs.w3_on (by omega) hk1024 (by omega) (by omega) ht1_lt hb1_lt33
          inv1.wTour inv1.wPos (hs.w3Access hkp hp) s1 inv1.pc inv1.core.reg29 inv1.core.reg30 inv1.core.realizes
      rw [ite_eq_left htA] at h2_22
      have core2 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bm s2
          l1 w3l1 c1 w3c1 w1 w3w1 :=
        ⟨h2_29, h2_30, (getMem_of_mem_eq hm2 _).trans inv1.core.slotDest, (getMem_of_mem_eq hm2 _).trans inv1.core.slotDim,
         inv1.core.realizes.of_mem_eq hm2, inv1.core.consts, inv1.core.constOne,
         inv1.core.nativeState, inv1.core.memLattice, inv1.core.fullDet⟩
      let stop := min (m + cfg.betaLvl1) k
      have hsL1 : stop - m ≤ cfg.betaLvl1 := by dsimp only [stop]; omega
      have hsD : stop - m ≤ dualNuDim cfg := by unfold dualNuDim; exact le_min (le_trans hsL1 hb1_le) (by omega)
      obtain ⟨bNext, ochNext, _, s3, st3, cy3, l3, w3l3, c3, w3c3, w3, w3w3,
          hc3, hst3, hcy3, hpc3, core3, hwf3, _, h3_och, _, h3_sp0, _, _, hrel3⟩ :=
        w3_direct_launch_at (sp := 0) (mode := false) (rep := false) (och0 := ochm) hs hb1_64 hb1_lt33 ch0
          (by omega) hkp hp (by omega) (Nat.min_le_right _ _) hsL1 (by omega) hsD
          (by decide) (by omega) basis hinput bm s2 core2 hpc2 h2_21 h2_22 h2_23 h2_24
          (fun _ _ => inv1.wActive) inv1.wSp inv1.wPos inv1.wOCh
      have hstep := genBkzStepRelW3_of_w3SubRel (hk := by omega) (hβ := hb1_2) (hpos := by omega) hrel3
        (fun v => (core3.memLattice v).trans (inv1.core.memLattice v).symm)
        (core3.fullDet.trans inv1.core.fullDet.symm)
      obtain ⟨h3_act, h3_pos⟩ := h3_sp0 rfl
      have inv3 : W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour (m + 1) ochNext bNext s3
          l3 w3l3 c3 w3c3 w3 w3w3 :=
        ⟨by simpa using hpc3, core3, h3_act, hwf3.1.trans inv1.wTour, h3_pos, h3_och, hwf3.2.1⟩
      have hmul : m * w3StageAStepCap cfg maxDim ch0.nodeUB + w3StageAStepCap cfg maxDim ch0.nodeUB =
          (m + 1) * w3StageAStepCap cfg maxDim ch0.nodeUB := by ring
      refine ⟨bNext, ochNext, s3, st1 + bs2 + st3, cy1 + bs2 + cy3, l3, w3l3, c3, w3c3, w3, w3w3,
        (hc1.trans hc2).trans hc3, by unfold w3StageAStepCap at *; omega, by unfold w3StageAStepCap at *; omega,
        inv3, GenBkzTourPrefixRelW3.succ hm hpref hstep,
        fun hF => by have ⟨h1, h2⟩ := hrel3.unchanged_eq hF; exact h1.trans (heq1 h2)⟩
  exact hLoop (k - 1) le_rfl

/-- One full Stage-B tour (`cfg.tours1 ≤ outerTour`, `bEff = cfg.beta`, automatically dispatching
Level-0 Direct / Level-1 `SlideDual` / Level-2 Nested `SlideDual` per block size!). -/
private theorem w3_stageB_tour_at {maxDim S a b p k outerTour node1Top node1Inner node2 : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (hβ2 : 2 ≤ cfg.beta) (hβ90 : cfg.beta ≤ 90)
    (htB : cfg.tours1 ≤ outerTour) (ht_lt : outerTour < 2 ^ 33) (ht1_lt : cfg.tours1 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hCert1Top : cfg.betaLvl1 < cfg.beta →
      SlideDualCertProvider cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) node1Top)
    (hLvl2 : 2 * cfg.betaLvl1 < cfg.beta →
      cfg.betaLvl1 < cfg.betaLvl2 ∧ cfg.betaLvl2 ≤ 2 * cfg.betaLvl1 ∧ cfg.betaLvl2 ≤ 90 ∧
      cfg.beta ≤ cfg.betaLvl2 + cfg.betaLvl1 - 1 ∧
      SlideDualCertProvider cfg.betaLvl1 cfg.betaLvl2 node1Inner ∧
      SlideDualCertProvider cfg.betaLvl2 cfg.beta node2)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (inv0 : W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour 0 false b0 s0
      live w3Live cells w3Cells words w3Words) :
    ∃ (bEnd : Hex.Matrix Int k k) (och : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ (k - 1) * w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
      cycles ≤ (k - 1) * w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
      W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour (k - 1) och bEnd t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      GenBkzTourRelW3 (by omega : 1 ≤ k) hβ2 b0 bEnd ∧
      (och = false → bEnd = b0) := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hLoop : ∀ (m : Nat) (hm : m ≤ k - 1),
      ∃ (bm : Hex.Matrix Int k k) (och : Bool) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ m * w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
        cycles ≤ m * w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
        W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour m och bm t
          live' w3Live' cells' w3Cells' words' w3Words' ∧
        GenBkzTourPrefixRelW3 (by omega : 1 ≤ k) hβ2 m hm b0 bm ∧
        (och = false → bm = b0) := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨b0, false, s0, 0, 0, live, w3Live, cells, w3Cells, words, w3Words,
        Cps.refl _ _ _, by simp, by simp, inv0, GenBkzTourPrefixRelW3.zero b0, fun _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨bm, ochm, s1, st1, cy1, l1, w3l1, c1, w3c1, w1, w3w1, hc1, hst1, hcy1, inv1, hpref, heq1⟩ := ih (by omega)
      obtain ⟨s2, bs2, hc2, hbs2, hpc2, hm2, h2_21, h2_22, h2_23, h2_24, h2_29, h2_30⟩ :=
        blk41_w3OuterLoop_step_at hs.cfg_valid hs.w3_on (by omega) hk1024 (by omega) ht_lt ht1_lt (by omega)
          inv1.wTour inv1.wPos (hs.w3Access hkp hp) s1 inv1.pc inv1.core.reg29 inv1.core.reg30 inv1.core.realizes
      rw [ite_eq_right (by omega : ¬ outerTour < cfg.tours1)] at h2_22
      have core2 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bm s2
          l1 w3l1 c1 w3c1 w1 w3w1 :=
        ⟨h2_29, h2_30, (getMem_of_mem_eq hm2 _).trans inv1.core.slotDest, (getMem_of_mem_eq hm2 _).trans inv1.core.slotDim,
         inv1.core.realizes.of_mem_eq hm2, inv1.core.consts, inv1.core.constOne,
         inv1.core.nativeState, inv1.core.memLattice, inv1.core.fullDet⟩
      let stop := min (m + cfg.beta) k
      have hsB : stop - m ≤ cfg.beta := by dsimp only [stop]; omega
      have hsD : stop - m ≤ dualNuDim cfg := le_trans hsB (by unfold dualNuDim; exact le_min le_rfl (by omega))
      -- Dispatch on `stop - m ≤ betaLvl1` vs `≤ 2 * betaLvl1` vs `> 2 * betaLvl1`!
      have hSub : ∃ (bNext : Hex.Matrix Int k k) (ochNext lastCh : Bool) (s3 : State) (st3 cy3 : Nat)
          (l3 : BkzCell → Prop) (w3l3 : W3Cell → Prop)
          (c3 : AnyCell → Int) (w3c3 : W3Cell → Int)
          (w3 : BkzWord → Word) (w3w3 : W3Word → Word),
          Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s2 s3 st3 cy3 ∧
          st3 + bs2 ≤ w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
          cy3 + bs2 ≤ w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
          s3.pc = pcAt IDX_W3_OUTER_LOOP ∧
          W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bNext s3
            l3 w3l3 c3 w3c3 w3 w3w3 ∧
          W3SubWordsFrame 0 w3w1 w3w3 ∧
          w3w3 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if ochNext then 1 else 0) ∧
          w3w3 ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
          w3w3 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (m + 1) ∧
          W3SubRel m stop (by dsimp only [stop]; omega) (Nat.min_le_right _ _) false false ochm ochNext lastCh bm bNext := by
        by_cases hL0 : stop - m ≤ cfg.betaLvl1
        · obtain ⟨bN, ochN, lcN, s3, st3, cy3, l3, w3l3, c3, w3c3, w3, w3w3,
              hc3, hst3, hcy3, hpc3, core3, hwf3, _, h3_och, _, h3_sp0, _, _, hrel3⟩ :=
            w3_direct_launch_at (sp := 0) (mode := false) (rep := false) (och0 := ochm) hs hb1_64 (by omega) ch0
              (by omega) hkp hp (by omega) (Nat.min_le_right _ _) hL0 hsB hsD
              (by decide) (by omega) basis hinput bm s2 core2 hpc2 h2_21 h2_22 h2_23 h2_24
              (fun _ _ => inv1.wActive) inv1.wSp inv1.wPos inv1.wOCh
          have hle_cap : w3DirectRunCap cfg maxDim ch0.nodeUB false + 60 ≤
              w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 := by
            unfold w3StageBStepCap; exact Nat.add_le_add_right (le_max_left _ _) 60
          obtain ⟨h3_act, h3_pos⟩ := h3_sp0 rfl
          exact ⟨bN, ochN, lcN, s3, st3, cy3, l3, w3l3, c3, w3c3, w3, w3w3, hc3, by omega, by omega,
            by simpa using hpc3, core3, hwf3, h3_och, h3_act, h3_pos, hrel3⟩
        · by_cases hL1 : stop - m ≤ 2 * cfg.betaLvl1
          · have hgtB : cfg.betaLvl1 < cfg.beta := by omega
            obtain ⟨bN, ochN, lcN, s3, st3, cy3, l3, w3l3, c3, w3c3, w3, w3w3,
                hc3, hst3, hcy3, hpc3, core3, hwf3, _, h3_och, _, h3_sp0, _, hrel3⟩ :=
              w3_level1_solve_at (sp := 0) (mode := false) (rep := false) (och0 := ochm) hs hb1_2 hb1_64
                hb1_lt32 hb2_lt33 ch0 (hCert1Top hgtB) (by omega) (fun _ => by omega)
                (by omega) hkp hp (by omega) hL1 (by omega) (Nat.min_le_right _ _) hsB hsD
                (by decide) (by omega) basis hinput bm s2 core2 hpc2 h2_21 h2_22 h2_23 h2_24
                inv1.wSp inv1.wPos inv1.wOCh
            have hle_cap : w3FrameRunCap cfg maxDim cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) ch0.nodeUB
                (w3DirectRunCap cfg maxDim ch0.nodeUB true) node1Top false + 60 ≤
                w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 := by
              unfold w3StageBStepCap; dsimp only; rw [ite_eq_left hgtB]
              exact Nat.add_le_add_right ((le_max_left _ _).trans (le_max_right _ _)) 60
            obtain ⟨h3_act, h3_pos⟩ := h3_sp0 rfl
            exact ⟨bN, ochN, lcN, s3, st3, cy3, l3, w3l3, c3, w3c3, w3, w3w3, hc3, by omega, by omega,
              by simpa using hpc3, core3, hwf3, h3_och, h3_act, h3_pos, hrel3⟩
          · have hgt2B : 2 * cfg.betaLvl1 < cfg.beta := by omega
            obtain ⟨hb12, hb2_2b1, hb2_90, hbeta_le, hCert1In, hCert2⟩ := hLvl2 hgt2B
            obtain ⟨bN, ochN, lcN, s3, st3, cy3, l3, w3l3, c3, w3c3, w3, w3w3,
                hc3, hst3, hcy3, hpc3, core3, hwf3, h3_och, _, h3_act, h3_pos, hrel3⟩ :=
              w3_level2_solve_at (och0 := ochm) hs hb1_2 hb1_64 hb1_lt32 hb2_lt33 hb12 hb2_2b1 hb2_90
                hbeta_le hβ90 ch0 hCert1In hCert2 (by omega) hkp hp (by omega) (Nat.min_le_right _ _)
                hsB hsD (by omega) basis hinput bm s2 core2 hpc2 h2_21 h2_22 h2_23 h2_24
                inv1.wSp inv1.wPos inv1.wOCh
            have hle_cap : w3FrameRunCap cfg maxDim cfg.betaLvl2 cfg.beta ch0.nodeUB
                (w3FrameRunCap cfg maxDim cfg.betaLvl1 cfg.betaLvl2 ch0.nodeUB
                  (w3DirectRunCap cfg maxDim ch0.nodeUB true) node1Inner true) node2 false + 60 ≤
                w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 := by
              unfold w3StageBStepCap; dsimp only; rw [ite_eq_left hgt2B]
              exact Nat.add_le_add_right ((le_max_right _ _).trans (le_max_right _ _)) 60
            exact ⟨bN, ochN, lcN, s3, st3, cy3, l3, w3l3, c3, w3c3, w3, w3w3, hc3, by omega, by omega,
              hpc3, core3, hwf3, h3_och, h3_act, h3_pos, hrel3⟩
      obtain ⟨bNext, ochNext, _, s3, st3, cy3, l3, w3l3, c3, w3c3, w3, w3w3,
          hc3, hst3, hcy3, hpc3, core3, hwf3, h3_och, h3_act, h3_pos, hrel3⟩ := hSub
      have hstep := genBkzStepRelW3_of_w3SubRel (hk := by omega) (hβ := hβ2) (hpos := by omega) hrel3
        (fun v => (core3.memLattice v).trans (inv1.core.memLattice v).symm)
        (core3.fullDet.trans inv1.core.fullDet.symm)
      have inv3 : W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour (m + 1) ochNext bNext s3
          l3 w3l3 c3 w3c3 w3 w3w3 :=
        ⟨hpc3, core3, h3_act, hwf3.1.trans inv1.wTour, h3_pos, h3_och, hwf3.2.1⟩
      have hmul : m * w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 +
          w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 =
          (m + 1) * w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 := by ring
      refine ⟨bNext, ochNext, s3, st1 + bs2 + st3, cy1 + bs2 + cy3, l3, w3l3, c3, w3c3, w3, w3w3,
        (hc1.trans hc2).trans hc3, by omega, by omega,
        inv3, GenBkzTourPrefixRelW3.succ hm hpref hstep,
        fun hF => by have ⟨h1, h2⟩ := hrel3.unchanged_eq hF; exact h1.trans (heq1 h2)⟩
  exact hLoop (k - 1) le_rfl

/-- Stage-A multi-tour loop (`outerTour = cfg.tours1 - rem → cfg.tours1`), supporting BOTH `tours1 = 0`
(Exact SVP) AND `tours1 > 0` (Global BKZ with early fast-forward on unchanged tour!). -/
theorem w3_stageA_tours_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64) (hb1_le : cfg.betaLvl1 ≤ cfg.beta)
    (hb1_lt33 : cfg.betaLvl1 < 2 ^ 33) (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 32)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (rem : Nat) :
    ∀ (outerTour : Nat) (hsum : outerTour + rem = cfg.tours1)
      (bCur : Hex.Matrix Int k k) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word),
      W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour 0 false bCur s0
        live w3Live cells w3Cells words w3Words →
      ∃ (bMid : Hex.Matrix Int k k) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ rem * w3StageATourCap cfg maxDim ch0.nodeUB ∧
        cycles ≤ rem * w3StageATourCap cfg maxDim ch0.nodeUB ∧
        GenBkzToursFromRelW3 (by omega : 1 ≤ k) hb1_2 bCur bMid rem ∧
        W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis cfg.tours1 0 false bMid t
          live' w3Live' cells' w3Cells' words' w3Words' := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_m : k - 1 ≤ maxDim := by omega
  induction rem with
  | zero =>
    intro outerTour hsum bCur s0 live w3Live cells w3Cells words w3Words inv0
    have heq : outerTour = cfg.tours1 := by omega
    subst heq
    exact ⟨bCur, s0, 0, 0, live, w3Live, cells, w3Cells, words, w3Words,
      Cps.refl _ _ _, by simp, by simp, GenBkzToursFromRelW3.zero bCur, inv0⟩
  | succ rem' ih =>
    intro outerTour hsum bCur s0 live w3Live cells w3Cells words w3Words inv0
    obtain ⟨bMid, och, s1, st1, cy1, l1, w3l1, c1, w3c1, w1, w3w1, hc1, hst1, hcy1, inv1, hTour1, heq1⟩ :=
      w3_stageA_tour_at hs hb1_2 hb1_64 hb1_le hb1_lt33 (by omega) (by omega) ch0 hk2 hkp hp basis hinput bCur s0 inv0
    obtain ⟨s2, bs2, w3w2, hc2, hbs2, hpc2, hreal2, h2_cont, hctrl2, h2_29, h2_30⟩ :=
      blk41_w3OuterLoop_end_at (changed := och) hs.cfg_valid hs.w3_on (by omega) hk1024 le_rfl (by omega)
        (by omega) (by omega) (by omega) inv1.wTour inv1.wPos inv1.wOCh (hs.w3Access hkp hp)
        s1 inv1.pc inv1.core.reg29 inv1.core.reg30 inv1.core.realizes
    have hcont : ((och || decide (outerTour + 1 < cfg.tours1 + 1)) &&
        decide ((if och then outerTour + 1 else cfg.tours1) < cfg.tours)) = true := by
      cases och <;> simp <;> omega
    rw [hcont, if_pos rfl] at hpc2
    obtain ⟨h2_tour, h2_pos, h2_och, h2_oth⟩ := h2_cont hcont
    have core2 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bMid s2
        l1 w3l1 c1 w3c1 w1 w3w2 :=
      ⟨h2_29, h2_30, (hctrl2 1 (by decide)).trans inv1.core.slotDest, (hctrl2 2 (by decide)).trans inv1.core.slotDim,
       hreal2, inv1.core.consts, inv1.core.constOne, inv1.core.nativeState, inv1.core.memLattice, inv1.core.fullDet⟩
    have h2_act : w3w2 ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 :=
      (h2_oth _ (by decide) (by decide) (by decide)).trans inv1.wActive
    have h2_sp : w3w2 ⟨.w3Persist, W3P_SP⟩ = 0#64 :=
      (h2_oth _ (by decide) (by decide) (by decide)).trans inv1.wSp
    have h1_st : st1 + bs2 ≤ w3StageATourCap cfg maxDim ch0.nodeUB := by
      unfold w3StageATourCap; have := Nat.mul_le_mul_right (w3StageAStepCap cfg maxDim ch0.nodeUB) hk_m; omega
    have h1_cy : cy1 + bs2 ≤ w3StageATourCap cfg maxDim ch0.nodeUB := by
      unfold w3StageATourCap; have := Nat.mul_le_mul_right (w3StageAStepCap cfg maxDim ch0.nodeUB) hk_m; omega
    cases och with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2_tour
      have hbm : bMid = bCur := heq1 rfl
      rw [hbm] at hTour1
      have hRel := genBkzToursFromRelW3_repeat_fix hTour1 (rem' + 1)
      have h1_le : w3StageATourCap cfg maxDim ch0.nodeUB ≤ (rem' + 1) * w3StageATourCap cfg maxDim ch0.nodeUB :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos rem')
      exact ⟨bCur, s2, st1 + bs2, cy1 + bs2, l1, w3l1, c1, w3c1, w1, w3w2, hc1.trans hc2,
        h1_st.trans h1_le, h1_cy.trans h1_le, hRel,
        ⟨hpc2, hbm ▸ core2, h2_act, h2_tour, h2_pos, by simpa using h2_och, h2_sp⟩⟩
    | true =>
      simp only [↓reduceIte] at h2_tour
      have inv2 : W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis (outerTour + 1) 0 false bMid s2
          l1 w3l1 c1 w3c1 w1 w3w2 :=
        ⟨hpc2, core2, h2_act, h2_tour, h2_pos, by simpa using h2_och, h2_sp⟩
      obtain ⟨bEnd, sEnd, stR, cyR, lE, w3lE, cE, w3cE, wE, w3wE, hcR, hstR, hcyR, hRelR, invEnd⟩ :=
        ih (outerTour + 1) (by omega) bMid s2 l1 w3l1 c1 w3c1 w1 w3w2 inv2
      have hRel : GenBkzToursFromRelW3 (by omega : 1 ≤ k) hb1_2 bCur bEnd (rem' + 1) := by
        have h := genBkzToursFromRelW3_trans (GenBkzToursFromRelW3.step (GenBkzToursFromRelW3.zero bCur) hTour1) hRelR
        rwa [Nat.add_comm] at h
      have hmul : w3StageATourCap cfg maxDim ch0.nodeUB + rem' * w3StageATourCap cfg maxDim ch0.nodeUB =
          (rem' + 1) * w3StageATourCap cfg maxDim ch0.nodeUB := by ring
      exact ⟨bEnd, sEnd, (st1 + bs2) + stR, (cy1 + bs2) + cyR, lE, w3lE, cE, w3cE, wE, w3wE,
        (hc1.trans hc2).trans hcR, by omega, by omega, hRel, invEnd⟩

/-- Stage-B multi-tour loop (`outerTour = cfg.tours - rem → IDX_EXIT`), supporting early exit on
unchanged tour via `genBkzToursFromRelW3_repeat_fix`! -/
theorem w3_stageB_tours_at {maxDim S a b p k node1Top node1Inner node2 : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (hβ2 : 2 ≤ cfg.beta) (hβ90 : cfg.beta ≤ 90)
    (ht_lt : cfg.tours < 2 ^ 32)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hCert1Top : cfg.betaLvl1 < cfg.beta →
      SlideDualCertProvider cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) node1Top)
    (hLvl2 : 2 * cfg.betaLvl1 < cfg.beta →
      cfg.betaLvl1 < cfg.betaLvl2 ∧ cfg.betaLvl2 ≤ 2 * cfg.betaLvl1 ∧ cfg.betaLvl2 ≤ 90 ∧
      cfg.beta ≤ cfg.betaLvl2 + cfg.betaLvl1 - 1 ∧
      SlideDualCertProvider cfg.betaLvl1 cfg.betaLvl2 node1Inner ∧
      SlideDualCertProvider cfg.betaLvl2 cfg.beta node2)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (rem : Nat) :
    ∀ (outerTour : Nat) (hgeA : cfg.tours1 ≤ outerTour) (hrem1 : 1 ≤ rem) (hsum : outerTour + rem = cfg.tours)
      (bCur : Hex.Matrix Int k k) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word),
      W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour 0 false bCur s0
        live w3Live cells w3Cells words w3Words →
      ∃ (bOut : Hex.Matrix Int k k) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ rem * w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
        cycles ≤ rem * w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
        t.pc = pcAt IDX_EXIT ∧
        W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOut t
          live' w3Live' cells' w3Cells' words' w3Words' ∧
        GenBkzToursFromRelW3 (by omega : 1 ≤ k) hβ2 bCur bOut rem := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_m : k - 1 ≤ maxDim := by omega
  induction rem with
  | zero => intro _ _ hrem1; omega
  | succ rem' ih =>
    intro outerTour hgeA _ hsum bCur s0 live w3Live cells w3Cells words w3Words inv0
    obtain ⟨bMid, och, s1, st1, cy1, l1, w3l1, c1, w3c1, w1, w3w1, hc1, hst1, hcy1, inv1, hTour1, heq1⟩ :=
      w3_stageB_tour_at hs hb1_2 hb1_64 hb1_lt32 hb2_lt33 hβ2 hβ90 hgeA (by omega) (by omega)
        ch0 hCert1Top hLvl2 hk2 hkp hp basis hinput bCur s0 inv0
    obtain ⟨s2, bs2, w3w2, hc2, hbs2, hpc2, hreal2, h2_cont, hctrl2, h2_29, h2_30⟩ :=
      blk41_w3OuterLoop_end_at (changed := och) hs.cfg_valid hs.w3_on (by omega) hk1024 le_rfl (by omega)
        (by omega) (by omega) (by omega) inv1.wTour inv1.wPos inv1.wOCh (hs.w3Access hkp hp)
        s1 inv1.pc inv1.core.reg29 inv1.core.reg30 inv1.core.realizes
    have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hctrl2 1 (by decide)).trans inv1.core.slotDest
    have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hctrl2 2 (by decide)).trans inv1.core.slotDim
    have h1_st : st1 + bs2 ≤ w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 := by
      unfold w3StageBTourCap
      have := Nat.mul_le_mul_right (w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2) hk_m; omega
    have h1_cy : cy1 + bs2 ≤ w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 := by
      unfold w3StageBTourCap
      have := Nat.mul_le_mul_right (w3StageBStepCap cfg maxDim ch0.nodeUB node1Top node1Inner node2) hk_m; omega
    by_cases hcont : och = true ∧ outerTour + 1 < cfg.tours
    · obtain ⟨hochT, hltT⟩ := hcont
      subst hochT
      have hcond : ((true || decide (outerTour + 1 < cfg.tours1 + 1)) &&
          decide ((if true then outerTour + 1 else cfg.tours1) < cfg.tours)) = true := by simp [hltT]
      rw [hcond, if_pos rfl] at hpc2
      obtain ⟨h2_tour, h2_pos, h2_och, h2_oth⟩ := h2_cont hcond
      simp only [↓reduceIte] at h2_tour
      have core2 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bMid s2
          l1 w3l1 c1 w3c1 w1 w3w2 :=
        ⟨h2_29, h2_30, h2_dest, h2_dim, hreal2, inv1.core.consts, inv1.core.constOne,
         inv1.core.nativeState, inv1.core.memLattice, inv1.core.fullDet⟩
      have inv2 : W3OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis (outerTour + 1) 0 false bMid s2
          l1 w3l1 c1 w3c1 w1 w3w2 :=
        ⟨hpc2, core2, (h2_oth _ (by decide) (by decide) (by decide)).trans inv1.wActive,
         h2_tour, h2_pos, by simpa using h2_och, (h2_oth _ (by decide) (by decide) (by decide)).trans inv1.wSp⟩
      obtain ⟨bOut, sEnd, stR, cyR, lE, w3lE, cE, w3cE, wE, w3wE, hcR, hstR, hcyR, hpcE, coreE, hToursR⟩ :=
        ih (outerTour + 1) (by omega) (by omega) (by omega) bMid s2 l1 w3l1 c1 w3c1 w1 w3w2 inv2
      have hRel : GenBkzToursFromRelW3 (by omega : 1 ≤ k) hβ2 bCur bOut (rem' + 1) := by
        have h := genBkzToursFromRelW3_trans (GenBkzToursFromRelW3.step (GenBkzToursFromRelW3.zero bCur) hTour1) hToursR
        rwa [Nat.add_comm] at h
      have hmul : w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 +
          rem' * w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 =
          (rem' + 1) * w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 := by ring
      exact ⟨bOut, sEnd, (st1 + bs2) + stR, (cy1 + bs2) + cyR, lE, w3lE, cE, w3cE, wE, w3wE,
        (hc1.trans hc2).trans hcR, by omega, by omega, hpcE, coreE, hRel⟩
    · have hcond : ((och || decide (outerTour + 1 < cfg.tours1 + 1)) &&
          decide ((if och then outerTour + 1 else cfg.tours1) < cfg.tours)) = false := by
        cases och
        · simp [show ¬ outerTour + 1 < cfg.tours1 + 1 by omega]
        · simp at hcont ⊢; omega
      rw [hcond, if_neg Bool.false_ne_true] at hpc2
      have hRel : GenBkzToursFromRelW3 (by omega : 1 ≤ k) hβ2 bCur bMid (rem' + 1) := by
        cases och with
        | false =>
          have hbm : bMid = bCur := heq1 rfl
          rw [hbm] at hTour1 ⊢
          exact genBkzToursFromRelW3_repeat_fix hTour1 (rem' + 1)
        | true =>
          have hr0 : rem' = 0 := by simp at hcont; omega
          subst hr0
          exact GenBkzToursFromRelW3.step (GenBkzToursFromRelW3.zero bCur) hTour1
      have core2 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bMid s2
          l1 w3l1 c1 w3c1 w1 w3w2 :=
        ⟨h2_29, h2_30, h2_dest, h2_dim, hreal2, inv1.core.consts, inv1.core.constOne,
         inv1.core.nativeState, inv1.core.memLattice, inv1.core.fullDet⟩
      have h1_le : w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ≤
          (rem' + 1) * w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos rem')
      exact ⟨bMid, s2, st1 + bs2, cy1 + bs2, l1, w3l1, c1, w3c1, w1, w3w2, hc1.trans hc2,
        h1_st.trans h1_le, h1_cy.trans h1_le, hpc2, core2, hRel⟩

/-- **Wave-3 Reach-Exit-With-Core Hook** (`bkzImage cfg`, `w3Mode = true`):
executes Wave 3 from `riscvDimensionInitial` up to `IDX_EXIT` (`5381`) returning the FULL
`W3CoreInv` (live basis, determinants, Gram–Schmidt `mu`, native LLL state, control slots) AND
`ProgGenBkzRunRelW3` — directly liftable into Wave 4 via `W4Transport.transport_w3_to_w4`! -/
theorem w3_reach_exit_with_core {maxDim S gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S gammaNum gammaDen)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_le : cfg.betaLvl1 ≤ cfg.beta)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (hβ2 : 2 ≤ cfg.beta) (hβ90 : cfg.beta ≤ 90)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 32)
    (ch0 : ChernoffSpec cfg.betaLvl1) (node1Top node1Inner node2 : Nat)
    (hCert1Top : cfg.betaLvl1 < cfg.beta →
      SlideDualCertProvider cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) node1Top)
    (hLvl2 : 2 * cfg.betaLvl1 < cfg.beta →
      cfg.betaLvl1 < cfg.betaLvl2 ∧ cfg.betaLvl2 ≤ 2 * cfg.betaLvl1 ∧ cfg.betaLvl2 ≤ 90 ∧
      cfg.beta ≤ cfg.betaLvl2 + cfg.betaLvl1 - 1 ∧
      SlideDualCertProvider cfg.betaLvl1 cfg.betaLvl2 node1Inner ∧
      SlideDualCertProvider cfg.betaLvl2 cfg.beta node2)
    {k : Nat} (p : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    let sInit := riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen
    ∃ (bOut : Hex.Matrix Int k k) (sEx : State) (stEx cyEx : Nat)
      (liveEx : BkzCell → Prop) (w3LiveEx : W3Cell → Prop)
      (cellsEx : AnyCell → Int) (w3CellsEx : W3Cell → Int)
      (wordsEx : BkzWord → Word) (w3WordsEx : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S gammaNum gammaDen)) sInit sEx stEx cyEx ∧
      stEx ≤ CellRiscv64.coreBudget + 200 +
        cfg.tours1 * w3StageATourCap cfg maxDim ch0.nodeUB +
        (cfg.tours - cfg.tours1) * w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
      cyEx ≤ CellRiscv64.coreBudget + 200 +
        cfg.tours1 * w3StageATourCap cfg maxDim ch0.nodeUB +
        (cfg.tours - cfg.tours1) * w3StageBTourCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ∧
      sEx.pc = pcAt IDX_EXIT ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p) cfg basis bOut sEx
        liveEx w3LiveEx cellsEx w3CellsEx wordsEx w3WordsEx ∧
      ProgGenBkzRunRelW3 hk0 hb1_2 hβ2
        (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hsub := hs.toBkz.tightRegions_sub hkp hp
  have hf := hs.toBkz.layout_facts hkp hp
  have hw3f := hs.w3_layout_facts hkp hp
  let sInit := riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen
  have hStart := CellStartup64.input_at (hs.toBkz.input_data basis hk0 hkp hp)
  have hStartNotTrap : ¬ OutputTrap (CellStartup64.inputState k (inputLimbs p) sInit) := by
    intro ht; have hpc := hStart.pc
    rcases ht with ⟨i, hi1, hi2, hpi⟩ | ⟨i, hi1, hi2, hpi, _⟩
    · rw [hpc] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [hpc] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨hcStart, hFrameStart⟩ := transport_core (bkzImage_patched cfg) hsub hStart.execution hStartNotTrap
  have hStartW3Words : ∀ w : W3Word, w.placed cfg →
      (CellStartup64.inputState k (inputLimbs p) sInit).getMem (w.address cfg (bkzHeap p k gammaNum gammaDen)) = 0#64 :=
    fun w hw => (hFrameStart _ (w3Word_outside_tightRegions cfg w hw hw3f.2)).trans (w3_initial_w3Words_zero hs basis hkp hp w hw)
  have hStartRealW3 : W3Realizes cfg (CellStartup64.inputState k (inputLimbs p) sInit) (bkzHeap p k gammaNum gammaDen)
      (fun _ => False) (fun _ => False)
      (fun | .base c => CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p) c | .bkz _ => 0)
      (fun _ => 0)
      (fun w => (CellStartup64.inputState k (inputLimbs p) sInit).getMem (w.address cfg (bkzHeap p k gammaNum gammaDen)))
      (fun _ => 0#64) :=
    (W3Realizes.of_base cfg hStart.realizes).congr (fun _ _ _ => rfl) (fun _ _ h => False.elim h)
      (fun _ _ => rfl) (fun w hw => hStartW3Words w hw)
  have hStartConst : CellLovasz64.Constants (CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p)) :=
    ⟨CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨3, by decide⟩,
     CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨2, by decide⟩⟩
  have hStartC1 : CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p) constantOne = 1 :=
    CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨1, by decide⟩
  have hStartBnd := CellRiscv64.startup_bounds k (inputLimbs p) (CellAbi64.widths p hp1024).2.1 hk1024
  have hInitBound : TargetBounds.EntryBound (bkzFromBasis basis) :=
    TargetBounds.fromBasis_entries hp1024 basis hinput
  have hInitInd : (bkzFromBasis basis).independent := bkzFromBasis_independent basis hinput.1
  -- Initial LLL → `IDX_W3_ENTRY`
  obtain ⟨s2, st2, cy2, c2, sState2, hc2, hst2, hcy2, hpc2, hReal2, h2_29, h2_30, h2_dest, h2_dim,
      hConst2, hC1_2, h2_b, h2_bound, h2_red, h2_view⟩ :=
    w3_reenter_lll_at hs hk0 hkp hp (bkzFromBasis basis) hInitBound hInitInd
      (bkz_loaded_stores hs.toBkz basis hkp hp hinput) hStartConst hStartC1
      (CellStartup64.inputState k (inputLimbs p) sInit) hStart.pc hStart.global hStart.dimension
      hStart.destination hStart.size hStartRealW3
  have hlat2 : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState2.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
    rw [h2_b]; exact Hex.lllNative_memLattice_iff _ (99 / 100) (by norm_num) (by norm_num) hk0
  have hfull2 : Hex.GramSchmidt.Int.gramDet sState2.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl := by
    rw [h2_b]; exact lllNative_fullDet _ (99 / 100) (by norm_num) (by norm_num) hk0 hInitInd
  -- `blk40_w3Entry_first_at`: `IDX_W3_ENTRY` → `IDX_W3_OUTER_LOOP` (`2 ≤ k`) or `IDX_EXIT` (`k = 1`)
  obtain ⟨s3, bs3, w3W3, hc3, hbs3, hpc3, hReal3, h3_run, hctrl3, h3_29, h3_30⟩ :=
    blk40_w3Entry_first_at hs.cfg_valid hs.w3_on hk1024 (by omega) rfl (hs.w3Access hkp hp)
      s2 hpc2 h2_29 h2_30 hReal2
  have h3_dest : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hctrl3 1 (by decide)).trans h2_dest
  have h3_dim : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k :=
    (hctrl3 2 (by decide)).trans h2_dim
  have hcb := init_add_native_le_coreBudget
  have hcore_eq : CellRiscv64.coreBudget = CapacityBudget.initCap + CellOuter64.nativeBudget + 1000000000 := rfl
  have hstS := hStartBnd.1
  have hcyS := hStartBnd.2
  by_cases hk1 : k = 1
  · have hrunF : decide (1 < k ∧ 1 < cfg.beta ∧ 0 < cfg.tours) = false := by simp [hk1]
    rw [hrunF, if_neg Bool.false_ne_true] at hpc3
    have hfixA : GenBkzTourRelW3 hk0 hb1_2 sState2.b sState2.b := by
      unfold GenBkzTourRelW3
      have hgen : ∀ (m : Nat) (hm : m = 0) (hle : m ≤ k - 1),
          GenBkzTourPrefixRelW3 hk0 hb1_2 m hle sState2.b sState2.b := by
        intro m hm _; subst hm; exact GenBkzTourPrefixRelW3.zero sState2.b
      exact hgen (k - 1) (by omega) le_rfl
    have hfixB : GenBkzTourRelW3 hk0 hβ2 sState2.b sState2.b := by
      unfold GenBkzTourRelW3
      have hgen : ∀ (m : Nat) (hm : m = 0) (hle : m ≤ k - 1),
          GenBkzTourPrefixRelW3 hk0 hβ2 m hle sState2.b sState2.b := by
        intro m hm _; subst hm; exact GenBkzTourPrefixRelW3.zero sState2.b
      exact hgen (k - 1) (by omega) le_rfl
    have core3 : W3CoreInv (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p)
        cfg basis sState2.b s3 (fun _ => False) (fun _ => False) c2 (fun _ => 0) _ w3W3 :=
      ⟨h3_29, h3_30, h3_dest, h3_dim, hReal3, hConst2, hC1_2, ⟨sState2, rfl, h2_bound, h2_red, h2_view⟩,
       hlat2, hfull2⟩
    refine ⟨sState2.b, s3, _, _, (fun _ => False), (fun _ => False), c2, (fun _ => 0), _, w3W3,
      (hcStart.trans hc2).trans hc3, by omega, by omega, hpc3, core3,
      ⟨sState2.b, sState2.b, h2_b, genBkzToursFromRelW3_repeat_fix hfixA cfg.tours1,
        genBkzToursFromRelW3_repeat_fix hfixB (cfg.tours - cfg.tours1)⟩⟩
  · have hrunT : decide (1 < k ∧ 1 < cfg.beta ∧ 0 < cfg.tours) = true := by simp; omega
    rw [hrunT, if_pos rfl] at hpc3
    obtain ⟨h3_act, h3_tour, h3_pos, h3_och, h3_sp, _, _, _⟩ := h3_run hrunT
    have inv3 : W3OuterInv (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p)
        cfg basis 0 0 false sState2.b s3 (fun _ => False) (fun _ => False) c2 (fun _ => 0) _ w3W3 :=
      ⟨hpc3, ⟨h3_29, h3_30, h3_dest, h3_dim, hReal3, hConst2, hC1_2, ⟨sState2, rfl, h2_bound, h2_red, h2_view⟩,
        hlat2, hfull2⟩, h3_act, h3_tour, h3_pos, by simpa using h3_och, h3_sp⟩
    obtain ⟨bMid, s4, stA, cyA, l4, w3l4, c4, w3c4, w4, w3w4, hcA, hstA, hcyA, hRelA, inv4⟩ :=
      w3_stageA_tours_at hs hb1_2 hb1_64 hb1_le (by omega) ht1_lt ht_lt ch0 (by omega) hkp hp basis hinput
        cfg.tours1 0 (Nat.zero_add _) sState2.b s3 (fun _ => False) (fun _ => False) c2 (fun _ => 0) _ w3W3 inv3
    obtain ⟨bOut, sEx, stB, cyB, lE, w3lE, cE, w3cE, wE, w3wE, hcB, hstB, hcyB, hpcE, coreE, hRelB⟩ :=
      w3_stageB_tours_at hs hb1_2 hb1_64 hb1_lt32 hb2_lt33 hβ2 hβ90 ht_lt ch0 hCert1Top hLvl2
        (by omega) hkp hp basis hinput (cfg.tours - cfg.tours1) cfg.tours1 le_rfl (by omega) (by omega)
        bMid s4 l4 w3l4 c4 w3c4 w4 w3w4 inv4
    refine ⟨bOut, sEx, _, _, lE, w3lE, cE, w3cE, wE, w3wE,
      (((hcStart.trans hc2).trans hc3).trans hcA).trans hcB,
      by omega, by omega, hpcE, coreE,
      ⟨sState2.b, bMid, h2_b, hRelA, hRelB⟩⟩

/-- **Wave-3 Master Execution Theorem** (`bkzImage cfg`, `w3Mode = true`):
supports Level-0 Direct, Level-1 `SlideDual`/`DualSlide`, AND Level-2 Nested `SlideDual`/`DualSlide`,
for BOTH Progressive Global BKZ (`0 < cfg.tours1 < cfg.tours`) AND Exact SVP (`cfg.tours1 = 0, cfg.tours = 1`)! -/
theorem w3_execute_at {maxDim S gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S gammaNum gammaDen)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_le : cfg.betaLvl1 ≤ cfg.beta)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (hβ2 : 2 ≤ cfg.beta) (hβ90 : cfg.beta ≤ 90)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 32)
    (hgammaDen : 0 < gammaDen)
    (ch0 : ChernoffSpec cfg.betaLvl1) (node1Top node1Inner node2 : Nat)
    (hCert1Top : cfg.betaLvl1 < cfg.beta →
      SlideDualCertProvider cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) node1Top)
    (hLvl2 : 2 * cfg.betaLvl1 < cfg.beta →
      cfg.betaLvl1 < cfg.betaLvl2 ∧ cfg.betaLvl2 ≤ 2 * cfg.betaLvl1 ∧ cfg.betaLvl2 ≤ 90 ∧
      cfg.beta ≤ cfg.betaLvl2 + cfg.betaLvl1 - 1 ∧
      SlideDualCertProvider cfg.betaLvl1 cfg.betaLvl2 node1Inner ∧
      SlideDualCertProvider cfg.betaLvl2 cfg.beta node2)
    (hQual : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgGenBkzRunRelW3 hk0 hb1_2 hβ2
        (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    (budget : Nat) (hbudget : w3TotalCyclesCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ≤ budget)
    {k : Nat} (p : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    let result := execute (bkzImage cfg) budget
      (riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen)
      (some (bkzExtRegs cfg p k S gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen result.state) ∧
    result.cycles ≤ budget := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hsub := hs.toBkz.tightRegions_sub hkp hp
  let sInit := riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen
  obtain ⟨bOut, sEx, stEx, cyEx, lEx, w3lEx, cEx, w3cEx, wEx, w3wEx, hcEx, hstEx, hcyEx, hpcEx, coreEx, hProg⟩ :=
    w3_reach_exit_with_core hs hb1_2 hb1_64 hb1_le hb1_lt32 hb2_lt33 hβ2 hβ90 ht1_lt ht_lt
      ch0 node1Top node1Inner node2 hCert1Top hLvl2 p basis hk0 hkp hp hinput
  obtain ⟨sStEx, hbEx, _, _, hVEx⟩ := coreEx.nativeState
  let bcEx : Cell → Int := fun c => cEx (.base c)
  have hRealEx : CellHeap64.Realizes sEx (bkzHeap p k gammaNum gammaDen) bcEx := coreEx.realizes.bkz.toBase
  have hEx29 := coreEx.reg29
  have hEx30 := coreEx.reg30
  have hExDest := coreEx.slotDest
  have hExDim := coreEx.slotDim
  have hExBas : ∀ i : Fin k, bcEx (CellStaging64.basis 0 i.val) = (bOut.row ⟨0, hk0⟩)[i] :=
    fun i => hbEx ▸ hVEx.basis ⟨0, hk0⟩ i
  obtain ⟨s2990, hc22, hpc2990, hm22, hx21_0, h2990_29, h2990_30⟩ :=
    blk22_exit_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S gammaNum gammaDen)) sEx hpcEx
  have hOutData := hs.toBkz.output_data hkp hp (s2990.setPC (pcAt 2989))
    (h2990_29.trans hEx29) (h2990_30.trans hEx30)
    ((congrFun hm22 _).trans hExDest) ((congrFun hm22 _).trans hExDim)
  have hReal2989 : CellHeap64.Realizes (s2990.setPC (pcAt 2989)) (bkzHeap p k gammaNum gammaDen) bcEx :=
    CellHeap64.realizes_of_memory hRealEx hm22
  obtain ⟨sLast, stOut, cyOut, hRunOut, hWritten, hstOut, hcyOut⟩ :=
    CellOuter64.output_success_at hOutData bcEx hReal2989 rfl
  obtain ⟨hstOut1, hcyOut1, hRunExt⟩ := transport_output (bkzImage_patched cfg) hsub hpc2990 hx21_0 hRunOut
  have hout_le : outputLimbs p gammaNum gammaDen ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hstOut_le : stOut ≤ 300000 := by
    have := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_le) 41); omega
  have hcyOut_le : cyOut ≤ 300000 := by
    have := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_le) 46); omega
  have hQuality : HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]) :=
    hQual hk0 (hkp.trans hp) basis hinput.1 bOut hProg
  have hOutEq : riscvDimensionOutput p k gammaNum gammaDen sLast = fun i => (bOut.row ⟨0, hk0⟩)[i] := by
    funext i
    have hrt := hermite_output_roundTrip hk0 hkp hp1024 hgammaDen hinput hQuality.2.2 i
    refine Eq.trans ?_ hrt
    apply CellIo64.decode_congr
    intro j hj
    rw [← hExBas i]
    exact hWritten i ⟨j, hj⟩
  have htot_st : stEx + 2 + (stOut - 1) ≤ budget := by unfold w3TotalCyclesCap at hbudget; omega
  have htot_cy : cyEx + 2 + (cyOut - 1) ≤ budget := by unfold w3TotalCyclesCap at hbudget; omega
  let extra := budget - (stEx + 2 + (stOut - 1))
  have hfuel : budget = (stEx + 2) + ((stOut - 1) + extra) := by omega
  have hexec : execute (bkzImage cfg) budget sInit (some (bkzExtRegs cfg p k S gammaNum gammaDen)) =
      { exit := .success, state := sLast, cycles := (cyEx + 2) + (cyOut - 1) } := by
    rw [hfuel, hcEx.trans hc22, hRunExt extra]; rfl
  dsimp only; rw [hexec]; refine ⟨rfl, ?_, by omega⟩; rw [hOutEq]; exact hQuality

/-- **Wave-3 Master `RiscvPrefixCertificate` Constructor** (`bkzImage cfg`, `w3Mode = true`):
produces a kernel-verified `RiscvPrefixCertificate` for ANY `SupportedDimension maxDim` (`dim-64..1024`),
for BOTH Progressive Global BKZ (`BKZ-80/88/90`) AND Exact SVP (`dim-64..90`)! -/
theorem w3_prefix_certificate {maxDim cycleBound spaceBound gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : W3SpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hb1_2 : 2 ≤ cfg.betaLvl1) (hb1_64 : cfg.betaLvl1 ≤ 64)
    (hb1_le : cfg.betaLvl1 ≤ cfg.beta)
    (hb1_lt32 : cfg.betaLvl1 < 2 ^ 32) (hb2_lt33 : cfg.betaLvl2 < 2 ^ 33)
    (hβ2 : 2 ≤ cfg.beta) (hβ90 : cfg.beta ≤ 90)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 32)
    (ch0 : ChernoffSpec cfg.betaLvl1) (node1Top node1Inner node2 : Nat)
    (hCert1Top : cfg.betaLvl1 < cfg.beta →
      SlideDualCertProvider cfg.betaLvl1 (min (2 * cfg.betaLvl1) cfg.beta) node1Top)
    (hLvl2 : 2 * cfg.betaLvl1 < cfg.beta →
      cfg.betaLvl1 < cfg.betaLvl2 ∧ cfg.betaLvl2 ≤ 2 * cfg.betaLvl1 ∧ cfg.betaLvl2 ≤ 90 ∧
      cfg.beta ≤ cfg.betaLvl2 + cfg.betaLvl1 - 1 ∧
      SlideDualCertProvider cfg.betaLvl1 cfg.betaLvl2 node1Inner ∧
      SlideDualCertProvider cfg.betaLvl2 cfg.beta node2)
    (hQual : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgGenBkzRunRelW3 hk0 hb1_2 hβ2
        (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    (hbudget : w3TotalCyclesCap cfg maxDim ch0.nodeUB node1Top node1Inner node2 ≤ cycleBound) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen := by
  refine ⟨hdim, by rw [bkzImage_length_eq]; cases cfg.w3Mode <;> decide, hcyc, hmult, ?_⟩
  intro p k hk0 hkp hp
  refine ⟨hs.toBkz.dimensionLayoutValid hkp hp, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  exact w3_execute_at hs hb1_2 hb1_64 hb1_le hb1_lt32 hb2_lt33 hβ2 hβ90 ht1_lt ht_lt hmult.2
    ch0 node1Top node1Inner node2 hCert1Top hLvl2 hQual cycleBound hbudget p basis hk0 hkp hp hinput

#print axioms w3_direct_launch_at
#print axioms w3_level1_solve_at
#print axioms w3_level2_solve_at
#print axioms w3_execute_at
#print axioms w3_prefix_certificate

end HermiteSVP.Bkz.W3Coroutine
