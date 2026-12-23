import Submission.W4.W4ExecutionSlideCall
import Submission.W4.W4Leaves
import Submission.W4.W4SlideMath

/-!
# Wave-4 Slide Reduction Loop Execution (`Submission/W4/W4ExecutionSlide.lean`)

Verified RV64IM execution of the complete Wave-4 Slide cleanup phase
(`IDX_W4_SLIDE_INIT → IDX_W4_SLIDE_DISPATCH ↔ IDX_W4_SLIDE_CALL → IDX_W4_SLIDE_AFTER_CALL`):
1. `blkW4_slide_init_at`: computes `Q_P, Q_D`, initializes `dirtyP = 2^Q_P - 1`, `needD = 2^Q_D - 1`,
   `fuel = w4.w4SlideFuel`, and snapshots all `Q_P + Q_D` boundary determinants into `w4SavedDet[0..31]`.
2. `blkW4_slide_dispatch_at`: finds the least set dirty Primal block `P_q` (or Dual block `D_q` when
   `dirtyP = 0`), updates bitmasks with strict potential drop `Ψ_mid + 1 ≤ Ψ`, and jumps either to
   `IDX_W4_SLIDE_CALL` or (when `dirtyP = 0 ∧ needD = 0`) straight to `IDX_W4_PREP` with `HasW4SlideCleanD`!
3. `blkW4_slide_after_call_at`: scans all `Q_P` primal cuts (`-5` fuel) and `Q_D` dual cuts (`-7` fuel)
   via `CELL_EQ_SUB` + `LEAF_COPY`, re-dirtying affected neighbors via `w4_slide_preserve_after_primal` /
   `w4_slide_preserve_after_dual`, returning either to `IDX_W4_SLIDE_DISPATCH` (`Ψ' ≤ Ψ_mid < Ψ`) or
   branching early to `IDX_W4_ESCAPE` with `5 * ∑ dropP + 7 * ∑ dropD > w4.w4SlideFuel`!
4. `w4_slide_loop_at`: strong induction on `Ψ ≤ 64 + w4.w4SlideFuel` terminating at EITHER
   `IDX_W4_PREP` (`HasW4SlideCleanD`) OR `IDX_W4_ESCAPE` (fuel exhausted + `W3P_ACTIVE = 1#64`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionSlide

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout
  HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
  HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3ControlBlocks
  HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.SlideDualBridge
  HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.SlideMath
  HermiteSVP.W4.CleanD

/-! ## Section 1: Parameters, Invariants, BitVec Helpers, & Determinant Info -/

/-- Unified Wave-4 Slide + Escape parameter & mathematical certificate bundle. -/
structure W4SlideParams (w4 : W4Config) (esc : W4EscParams) (gammaNum gammaDen : Nat) : Prop where
  hβ_64        : 64 ≤ w4.w4SlideBeta
  hβ_le_cfg    : w4.w4SlideBeta ≤ w4.bkzCfg.beta
  hβ_le_dual   : w4.w4SlideBeta ≤ dualNuDim w4.bkzCfg
  hβ_cfg_dual  : w4.bkzCfg.beta ≤ dualNuDim w4.bkzCfg
  hβ_gt_b1     : w4.bkzCfg.betaLvl1 < w4.w4SlideBeta
  hβ_le_min    : w4.w4SlideBeta ≤ w4.w4MinDim
  hmin_lt      : w4.w4MinDim < 2 ^ 33
  hfuel_lt     : w4.w4SlideFuel < 2 ^ 60
  hescA_lt     : esc.escA < 2 ^ 30
  hescB_lt     : esc.escB < 2 ^ 20
  hescT_lt     : esc.escT2Log2 < 2 ^ 30
  hescT1_le    : esc.escTours1 ≤ esc.escTours
  hescT2_pos   : 1 ≤ esc.escTours - esc.escTours1
  hescTours_lt : esc.escTours < 2 ^ 32
  hmu_anti     : muBeta gammaBarRatCE96_99 w4.bkzCfg.beta ≤ muBeta gammaBarRatCE96_99 w4.bkzCfg.betaLvl1
  hgammaDen    : 0 < gammaDen
  hgammaNum    : 0 < gammaNum
  hEscFuel     : ∀ k, w4.w4MinDim ≤ k → k ≤ w4.bkzCfg.maxDim →
    5 * (∑ q ∈ Finset.range (w4QP k w4.w4SlideBeta),
      w4EscCutCap k w4.bkzCfg.betaLvl1 w4.bkzCfg.tours1 w4.bkzCfg.beta (w4.bkzCfg.tours - w4.bkzCfg.tours1)
        esc.escA esc.escB esc.escT2Log2 (q * w4.w4SlideBeta + 1)) +
    7 * (∑ q ∈ Finset.range (w4QD k w4.w4SlideBeta),
      w4EscCutCap k w4.bkzCfg.betaLvl1 w4.bkzCfg.tours1 w4.bkzCfg.beta (w4.bkzCfg.tours - w4.bkzCfg.tours1)
        esc.escA esc.escB esc.escT2Log2 ((q + 1) * w4.w4SlideBeta)) ≤
    (w4.w4SlideFuel : ℝ) * Real.log ((100 : ℝ) / 99)
  hEscLin      : ∀ rStar, 1 ≤ rStar → rStar < w4.bkzCfg.maxDim →
    2 * Real.log (progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) rStar
      w4.bkzCfg.betaLvl1 esc.escTours1 w4.bkzCfg.beta (esc.escTours - esc.escTours1)) ≤
    (((esc.escA + esc.escB * rStar : Nat) : ℝ) - 2) / (65536 : ℝ) * Real.log 2
  hEscT        : ((esc.escT2Log2 : ℝ) / (65536 : ℝ)) * Real.log 2 ≤
    2 * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ))

/-- Pure memory invariant of the Wave-4 Slide loop (`w4Persist` words + `w4SavedDet[0..31]`). -/
structure W4SlideMemInv (w4 : W4Config) (k : Nat) (bMat : Hex.Matrix Int k k)
    (dirtyP needD fuel : Nat)
    (w4Live : W4Cell → Prop) (w4Cells : W4Cell → Int) (w4Words : W4Word → Word) : Prop where
  hk2         : 2 ≤ k
  hβ1         : 1 ≤ w4.w4SlideBeta
  state1      : w4Words ⟨.w4Persist, 0⟩ = 1#64
  fuel_eq     : w4Words ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel
  dirtyP_eq   : w4Words ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP
  needD_eq    : w4Words ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD
  qp_eq       : w4Words ⟨.w4Persist, 15⟩ = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta)
  qd_eq       : w4Words ⟨.w4Persist, 29⟩ = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta)
  savedP_live : ∀ q, q < w4QP k w4.w4SlideBeta → w4Live ⟨.w4SavedDet, q⟩
  savedP_val  : ∀ q (hq : q < w4QP k w4.w4SlideBeta),
    w4Cells ⟨.w4SavedDet, q⟩ = Hex.GramSchmidt.Int.gramDet bMat (q * w4.w4SlideBeta + 1)
      (by have := (lt_w4QP_iff hk2 hβ1).mp hq; omega)
  savedD_live : ∀ q, q < w4QD k w4.w4SlideBeta → w4Live ⟨.w4SavedDet, 16 + q⟩
  savedD_val  : ∀ q (hq : q < w4QD k w4.w4SlideBeta),
    w4Cells ⟨.w4SavedDet, 16 + q⟩ = Hex.GramSchmidt.Int.gramDet bMat ((q + 1) * w4.w4SlideBeta)
      (by have := (lt_w4QD_iff (by omega) hβ1).mp hq; omega)

/-- Amortized Slide termination potential `Ψ = 3 * |dirtyP| + |needD| + fuel`. -/
def w4SlidePsi (k β dirtyP needD fuel : Nat) : Nat :=
  3 * maskCard (w4QP k β) dirtyP + maskCard (w4QD k β) needD + fuel

/-- Per-iteration overhead outside `w4_slide_call_at` (dispatch + after-call scans). -/
def w4SlideStepOverhead (w4 : W4Config) : Nat :=
  600 + 32 * (260 + 18 * w4.bkzCfg.capC)

/-- Total Slide loop cycle cap (init + at most `64 + w4SlideFuel` iterations). -/
def w4SlideLoopCap (w4 : W4Config) (maxDim ch0Node node1Top node1In node2 : Nat) : Nat :=
  (64 + w4.w4SlideFuel) * (w4SlideCallCap w4 maxDim ch0Node node1Top node1In node2 + w4SlideStepOverhead w4) +
    32 * (120 + 6 * w4.bkzCfg.capC) + 300

/-! ### Compact Arithmetic, Sum, & `W4CoreInv` Determinant Helpers -/

private theorem bv_sub_imm {n m : Nat} (hle : m ≤ n) (hn : n < 2 ^ 64) (hm : m < 2048) :
    BitVec.ofNat 64 n + signExtend12 (-(BitVec.ofNat 12 m)) = BitVec.ofNat 64 (n - m) := by
  have hneg : signExtend12 (-(BitVec.ofNat 12 m)) = -(BitVec.ofNat 64 m) := by
    apply BitVec.eq_of_toInt_eq
    unfold signExtend12
    rw [BitVec.toInt_signExtend_of_le (by decide)]
    rw [BitVec.toInt_neg_of_ne_intMin (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, BitVec.toNat_intMin] at this; omega)]
    rw [BitVec.toInt_neg_of_ne_intMin (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, BitVec.toNat_intMin] at this; omega)]
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat]
    split_ifs <;> omega
  rw [hneg, ← BitVec.sub_eq_add_neg]
  exact (BitVec.eq_sub_iff_add_eq.mpr (by rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle])).symm

private theorem bv_add_one {n : Nat} :
    BitVec.ofNat 64 n + signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (n + 1) := by
  rw [show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, ← BitVec.ofNat_add]

private theorem bv_shl_one {q : Nat} (hq : q < 64) :
    (1#64 : Word) <<< ((BitVec.ofNat 64 q).toNat % 64) = BitVec.ofNat 64 (1 <<< q) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, one_mul]
  rw [Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt hq]; simp

private theorem bv_srl_and_one {m q : Nat} (hm : m < 2 ^ 64) (hq : q < 64) :
    ((BitVec.ofNat 64 m) >>> ((BitVec.ofNat 64 q).toNat % 64)) &&& 1#64 =
      (if m.testBit q then 1#64 else 0#64) := by
  apply BitVec.eq_of_toNat_eq
  have hq64 : (BitVec.ofNat 64 q).toNat % 64 = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt hq]
  rw [hq64]
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : (m / 2 ^ q) % 2 = 0 ∨ (m / 2 ^ q) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem bv_xor_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)]

private theorem bv_or_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

private theorem bv_mul_ofNat {a b : Nat} :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul a b).symm

private theorem bv_sub_ofNat {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  (BitVec.eq_sub_iff_add_eq.mpr (by rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle])).symm

private theorem sum_range_inc_at {N j : Nat} (hj : j < N) (f : Nat → Nat) :
    (∑ i ∈ Finset.range N, if i = j then f i + 1 else f i) = (∑ i ∈ Finset.range N, f i) + 1 := by
  have hmem : j ∈ Finset.range N := Finset.mem_range.mpr hj
  have h1 := (Finset.add_sum_erase (Finset.range N) (fun i => if i = j then f i + 1 else f i) hmem).symm
  have h2 := (Finset.add_sum_erase (Finset.range N) f hmem).symm
  have heq : ∑ i ∈ (Finset.range N).erase j, (if i = j then f i + 1 else f i) =
      ∑ i ∈ (Finset.range N).erase j, f i :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  rw [h1, h2, heq, ite_eq_left rfl]; omega

private theorem testBit_or_eq_false {a b i : Nat} (h : (a ||| b).testBit i = false) :
    a.testBit i = false ∧ b.testBit i = false := by
  rw [Nat.testBit_or] at h
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at h
  exact ⟨rfl, rfl⟩

private theorem w4Persist_placed {w4 : W4Config} (idx : Nat) (hi : idx < 32) :
    (⟨.w4Persist, idx⟩ : W4Word).placed w4 := by
  change idx < 32; exact hi

private theorem w4ZRaw0_placed {w4 : W4Config} (hcfg : w4.bkzCfg.valid) :
    (⟨.w4ZRaw, 0⟩ : W4Word).placed w4 := by
  change 0 < w4.bkzCfg.maxDim; have := hcfg.1; omega

private theorem w4SavedDet_placed {w4 : W4Config} (idx : Nat) (hi : idx < 32) :
    (W4AnyCell.ofW4 ⟨.w4SavedDet, idx⟩).placed w4 := by
  change idx < 32; exact hi

private theorem detCell_placed {w4 : W4Config} (r : Nat) (hr : r ≤ 1024) :
    (W4AnyCell.ofBase ⟨.determinant, r⟩).placed w4 := by
  unfold W4AnyCell.ofBase W4AnyCell.placed W3AnyCell.placed AnyCell.placed Cell.placed Kind.count
  dsimp only; omega

private theorem det_ptr_eq (w4 : W4Config) (heap r : Nat) :
    BitVec.ofNat 64 (heap + (Kind.determinant.base + Kind.determinant.stride * r) + 16) =
      (W4AnyCell.ofBase ⟨.determinant, r⟩).pointer w4 heap := by
  unfold W4AnyCell.ofBase W4AnyCell.pointer W3AnyCell.pointer AnyCell.pointer Cell.pointer Cell.offset
  dsimp only

private theorem savedDet_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (W4Region.w4SavedDet.base w4 + W4Region.w4SavedDet.stride w4 * idx) + 16) =
      (W4AnyCell.ofW4 ⟨.w4SavedDet, idx⟩).pointer w4 heap :=
  congrArg (BitVec.ofNat 64) (by
    change heap + (W4Region.w4SavedDet.base w4 + W4Region.w4SavedDet.stride w4 * idx) + 16 =
      heap + (W4Region.w4SavedDet.base w4 + idx * W4Region.w4SavedDet.stride w4) + 16
    rw [Nat.mul_comm])

/-- Helper extracting `gramDet`, positivity, independence, LLL, and `usedLength ≤ capC` for any
determinant cell `r ≤ k` from `W4CoreInv`. -/
theorem _root_.HermiteSVP.W4.ExecutionSlideCall.W4CoreInv.det_info {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis)
    {bMat : Hex.Matrix Int k k} {s : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words) :
    bMat.independent ∧ Hex.isLLLReduced bMat (99 / 100) (1 / 2) ∧
    (∀ r (hr : r ≤ k),
      cells (.base ⟨.determinant, r⟩) = (Hex.GramSchmidt.Int.gramDet bMat r hr : Int) ∧
      0 < cells (.base ⟨.determinant, r⟩) ∧
      Digit32Cell.usedLength s ((W4AnyCell.ofBase ⟨.determinant, r⟩).pointer w4 (bkzHeap p k a b)) ≤ w4.bkzCfg.capC) := by
  obtain ⟨sState, hb0, hBound, hRed, hView⟩ := core.w3.nativeState
  have hind : bMat.independent := hb0 ▸ hBound.independent
  have hnat := hasNativeBase_of_nativeView hView core.w3.constOne
  have hm1 : 1 ≤ maxDim := by omega
  have hL_le : hlLimbsAt maxDim k + 2 ≤ HermiteSVP.Bkz.EnumWeights.detLimbBound w4.bkzCfg :=
    hlLimbsAt_add_two_le_det hm1 hs.maxDim_le (hkp.trans hp) hs.dim_le_cfg
  have hL_capC : hlLimbsAt maxDim k ≤ w4.bkzCfg.capC := by
    have hdb1 := HermiteSVP.Bkz.EnumWeights.detLimbBound_le_detLimbs hs.cfg_valid.2.1
    have hdb2 := HermiteSVP.Bkz.EnumWeights.detLimbBound_le_35137 hs.cfg_valid.2.1
    unfold BkzConfig.capC; omega
  refine ⟨hind, hRed, fun r hr => ?_⟩
  have hval : cells (.base ⟨.determinant, r⟩) = (Hex.GramSchmidt.Int.gramDet bMat r hr : Int) := by
    rw [hnat.det_eq r hr, hBound.valid.d_eq r (by omega), hb0]
  have hpos : 0 < cells (.base ⟨.determinant, r⟩) := by
    rw [hval]; exact_mod_cast gramDet_pos_all bMat hind r hr
  have hlt_nat : (cells (.base ⟨.determinant, r⟩)).natAbs < 2 ^ (32 * hlLimbsAt maxDim k) := by
    have h1 := det_natAbs_lt_hlLimbs hk1 hkp hp le_rfl basis hinput sState hBound (hb0 ▸ hRed) (hb0 ▸ core.w3.fullDet) ⟨r, by omega⟩ hr
    rw [hnat.det_eq r hr]; exact h1
  have huse : Digit32Cell.usedLength s ((W4AnyCell.ofBase ⟨.determinant, r⟩).pointer w4 (bkzHeap p k a b)) ≤ hlLimbsAt maxDim k :=
    core.w3.realizes.bkz.usedLength_le (ac := .base ⟨.determinant, r⟩)
      (by unfold AnyCell.placed Cell.placed Kind.count; dsimp only; have := hs.maxDim_le; omega)
      trivial (hlLimbsAt_pos maxDim k) hlt_nat
  exact ⟨hval, hpos, huse.trans hL_capC⟩

/-! ## Section 2: `SLIDE_INIT` Execution (`blkW4_slide_init_at`) -/

private theorem slide_init_hdr_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_SLIDE_INIT)
    (hSt1 : w4Words ⟨.w4Persist, 0⟩ = 1#64) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∃ s1 w4Words1,
      Cps (w4Image w4 esc) regs4 s0 s1 81 87 ∧
      s1.pc = pcAt IDX_W4_SLIDE_SNAP_P_LOOP ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s1
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words1 ∧
      w4Words1 ⟨.w4Persist, 0⟩ = 1#64 ∧
      w4Words1 ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 w4.w4SlideFuel ∧
      w4Words1 ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 (2 ^ w4QP k w4.w4SlideBeta - 1) ∧
      w4Words1 ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 (2 ^ w4QD k w4.w4SlideBeta - 1) ∧
      w4Words1 ⟨.w4Persist, 15⟩ = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta) ∧
      w4Words1 ⟨.w4Persist, 29⟩ = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) ∧
      w4Words1 ⟨.w4ZRaw, 0⟩ = 0#64 := by
  intro regs4
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 : w4QP k w4.w4SlideBeta ≤ 16 := w4QP_le_16 hk1024 sp.hβ_64
  have hqd16 : w4QD k w4.w4SlideBeta ≤ 16 := w4QD_le_16 hk1024 sp.hβ_64
  have hβ_lt : w4.w4SlideBeta < 2 ^ 33 := by
    have := sp.hβ_le_cfg; have := hs.cfg_valid.2.2.2.1; have := hs.cfg_valid.2.1; omega
  have hvP : ∀ i < 32, W4WordKind.w4Persist.toRegion.base w4 + 8 * i < 2 ^ 44 := fun i hi =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) i (w4Persist_placed i hi)
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  have hseg := (w4Segs_SLIDE_INIT w4 esc hw3).seg_SLIDE_INIT
  unfold segW4_SLIDE_INIT at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c17, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c18, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadConst5, len_loadConst11, len_w4SdConst, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18
  obtain ⟨s1, k1, pc1, m1, r1_8, r1⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x8 (by decide) w4.w4SlideBeta hβ_lt c0 s0 hpc0
  obtain ⟨s2, k2, pc2, m2, r2_9, r2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x9 .x30 (by decide) (-2) (codeSlice_head c1) s1 pc1
  have h2_8 : s2.getReg .x8 = BitVec.ofNat 64 w4.w4SlideBeta := (r2 .x8 (by decide)).trans r1_8
  have h2_8_ne : s2.getReg .x8 ≠ 0 := by
    rw [h2_8]; intro h; have := congrArg BitVec.toNat h
    change (BitVec.ofNat 64 w4.w4SlideBeta).toNat = 0 at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have := sp.hβ_64; omega
  have h2_9 : s2.getReg .x9 = BitVec.ofNat 64 (k - 2) := by
    rw [r2_9, r1 .x30 (by decide), core0.w3.reg30]; exact bv_sub_imm hk2 (by omega) (by decide)
  obtain ⟨s3, k3, pc3, m3, r3_9, r3⟩ := ex_divu (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x9 .x9 .x8 (by decide) (codeSlice_head c2) s2 pc2 h2_8_ne
  obtain ⟨s4, k4, pc4, m4, r4_9, r4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x9 .x9 (by decide) 1 (codeSlice_head c3) s3 pc3
  have h4_9 : s4.getReg .x9 = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta) := by
    rw [r4_9, r3_9, h2_9, h2_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), bv_add_one]; rfl
  have hm4 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)))
  have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k :=
    (r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans core0.w3.reg30)))
  have h4_8 : s4.getReg .x8 = BitVec.ofNat 64 w4.w4SlideBeta := (r4 .x8 (by decide)).trans ((r3 .x8 (by decide)).trans h2_8)
  obtain ⟨s5, k5, pc5, hr5, cf5, r5⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x9 (by decide)
    .w4Persist 15 (w4Persist_placed 15 (by decide)) (hvP 15 (by decide)) (by simpa only [W4WordKind.toRegion] using c4)
    s4 pc4 h4_29 (core0.realizes.of_mem_eq hm4) hacc
  obtain ⟨s6, k6, pc6, m6, r6_10, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 .x0 (by decide) 1 (codeSlice_head c5) s5 pc5
  obtain ⟨s7, k7, pc7, m7, r7_10, r7⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 .x10 .x9 (by decide) (codeSlice_head c6) s6 pc6
  obtain ⟨s8, k8, pc8, m8, r8_10, r8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 .x10 (by decide) (-1) (codeSlice_head c7) s7 pc7
  have h8_10 : s8.getReg .x10 = BitVec.ofNat 64 (2 ^ w4QP k w4.w4SlideBeta - 1) := by
    rw [r8_10, r7_10, r6_10, MachineState.getReg_x0, show (0#64 : Word) + signExtend12 1 = 1#64 by decide,
      r6 .x9 (by decide), r5 .x9 (by decide), h4_9, bv_shl_one (by omega),
      show (1 <<< w4QP k w4.w4SlideBeta) = 2 ^ w4QP k w4.w4SlideBeta by rw [Nat.shiftLeft_eq, one_mul]]
    exact bv_sub_imm (Nat.pow_pos (by decide)) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hqp16) (by decide)) (by decide)
  have hm85 : s8.mem = s5.mem := m8.trans (m7.trans m6)
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans h4_29)))
  have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k :=
    (r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans h4_30)))
  have h8_8 : s8.getReg .x8 = BitVec.ofNat 64 w4.w4SlideBeta :=
    (r8 .x8 (by decide)).trans ((r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans h4_8)))
  obtain ⟨s9, k9, pc9, hr9, cf9, r9⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 (by decide)
    .w4Persist 13 (w4Persist_placed 13 (by decide)) (hvP 13 (by decide)) (by simpa only [W4WordKind.toRegion] using c8)
    s8 pc8 h8_29 (hr5.of_mem_eq hm85) hacc
  obtain ⟨s10, k10, pc10, m10, r10_9, r10⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x9 .x30 (by decide) (-1) (codeSlice_head c9) s9 pc9
  have h10_8 : s10.getReg .x8 = BitVec.ofNat 64 w4.w4SlideBeta := (r10 .x8 (by decide)).trans ((r9 .x8 (by decide)).trans h8_8)
  have h10_8_ne : s10.getReg .x8 ≠ 0 := by rw [h10_8, ← h2_8]; exact h2_8_ne
  have h10_9 : s10.getReg .x9 = BitVec.ofNat 64 (k - 1) := by
    rw [r10_9, r9 .x30 (by decide), h8_30]; exact bv_sub_imm (m := 1) (by omega) (by omega) (by decide)
  obtain ⟨s11, k11, pc11, m11, r11_9, r11⟩ := ex_divu (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x9 .x9 .x8 (by decide) (codeSlice_head c10) s10 pc10 h10_8_ne
  have h11_9 : s11.getReg .x9 = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) := by
    rw [r11_9, h10_9, h10_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  have hm119 : s11.mem = s9.mem := m11.trans m10
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans h8_29))
  have h11_30 : s11.getReg .x30 = BitVec.ofNat 64 k :=
    (r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans h8_30))
  obtain ⟨s12, k12, pc12, hr12, cf12, r12⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x9 (by decide)
    .w4Persist 29 (w4Persist_placed 29 (by decide)) (hvP 29 (by decide)) (by simpa only [W4WordKind.toRegion] using c11)
    s11 pc11 h11_29 (hr9.of_mem_eq hm119) hacc
  obtain ⟨s13, k13, pc13, m13, r13_10, r13⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 .x0 (by decide) 1 (codeSlice_head c12) s12 pc12
  obtain ⟨s14, k14, pc14, m14, r14_10, r14⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 .x10 .x9 (by decide) (codeSlice_head c13) s13 pc13
  obtain ⟨s15, k15, pc15, m15, r15_10, r15⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 .x10 (by decide) (-1) (codeSlice_head c14) s14 pc14
  have h15_10 : s15.getReg .x10 = BitVec.ofNat 64 (2 ^ w4QD k w4.w4SlideBeta - 1) := by
    rw [r15_10, r14_10, r13_10, MachineState.getReg_x0, show (0#64 : Word) + signExtend12 1 = 1#64 by decide,
      r13 .x9 (by decide), r12 .x9 (by decide), h11_9, bv_shl_one (by omega),
      show (1 <<< w4QD k w4.w4SlideBeta) = 2 ^ w4QD k w4.w4SlideBeta by rw [Nat.shiftLeft_eq, one_mul]]
    exact bv_sub_imm (Nat.pow_pos (by decide)) (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hqd16) (by decide)) (by decide)
  have hm1512 : s15.mem = s12.mem := m15.trans (m14.trans m13)
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans h11_29)))
  have h15_30 : s15.getReg .x30 = BitVec.ofNat 64 k :=
    (r15 .x30 (by decide)).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans h11_30)))
  obtain ⟨s16, k16, pc16, hr16, cf16, r16⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 (by decide)
    .w4Persist 14 (w4Persist_placed 14 (by decide)) (hvP 14 (by decide)) (by simpa only [W4WordKind.toRegion] using c15)
    s15 pc15 h15_29 (hr12.of_mem_eq hm1512) hacc
  obtain ⟨s17, k17, pc17, m17, r17_10, r17⟩ := ex_loadConst11 (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 (by decide)
    w4.w4SlideFuel (by have := sp.hfuel_lt; omega) c16 s16 pc16
  have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r17 .x29 (by decide)).trans ((r16 .x29 (by decide)).trans h15_29)
  have h17_30 : s17.getReg .x30 = BitVec.ofNat 64 k := (r17 .x30 (by decide)).trans ((r16 .x30 (by decide)).trans h15_30)
  obtain ⟨s18, k18, pc18, hr18, cf18, r18⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x10 (by decide)
    .w4Persist 4 (w4Persist_placed 4 (by decide)) (hvP 4 (by decide)) (by simpa only [W4WordKind.toRegion] using c17)
    s17 pc17 h17_29 (hr16.of_mem_eq m17) hacc
  obtain ⟨s19, k19, pc19, hr19, cf19, r19⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_INIT; omega) .x0 (by decide)
    .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using c18)
    s18 pc18 ((r18 .x29 (by decide)).trans h17_29) hr18 hacc
  have hcf19 : ControlFrame s0 s19 (bkzHeap p k a b) := fun slot hsl =>
    (cf19 slot hsl).trans ((cf18 slot hsl).trans ((congrFun m17 _).trans ((cf16 slot hsl).trans
      ((congrFun hm1512 _).trans ((cf12 slot hsl).trans ((congrFun hm119 _).trans
        ((cf9 slot hsl).trans ((congrFun hm85 _).trans ((cf5 slot hsl).trans (congrFun hm4 _))))))))))
  have hcAll := (((((((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans
    k10).trans k11).trans k12).trans k13).trans k14).trans k15).trans k16).trans k17).trans k18).trans k19
  refine ⟨s19, _, hcAll, by simpa only [IDX_W4_SLIDE_INIT, IDX_W4_SLIDE_SNAP_P_LOOP] using pc19,
    core0.of_w4_step ((r19 .x29 (by decide)).trans ((r18 .x29 (by decide)).trans h17_29))
      ((r19 .x30 (by decide)).trans ((r18 .x30 (by decide)).trans h17_30)) hcf19 hr19,
    by simp [hSt1], by simp [r17_10], by simp [h8_10], by simp [h15_10], by simp [h4_9], by simp [h11_9],
    by simp [MachineState.getReg_x0]⟩

private theorem slide_snap_p_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bMat : Hex.Matrix Int k k} :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem q : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : q + rem = w4QP k w4.w4SlideBeta) →
      s.pc = pcAt IDX_W4_SLIDE_SNAP_P_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 q →
      w4Words ⟨.w4Persist, 15⟩ = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta) →
      (∀ i, i < q → w4Live ⟨.w4SavedDet, i⟩) →
      (∀ i (hi : i < q), w4Cells ⟨.w4SavedDet, i⟩ =
        Hex.GramSchmidt.Int.gramDet bMat (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff (β := w4.w4SlideBeta) (q := i) hk2 (by have := sp.hβ_64; omega)).mp (by omega); omega)) →
      ∃ t st cy w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (90 + 6 * w4.bkzCfg.capC) + 24 ∧ cy ≤ rem * (94 + 6 * w4.bkzCfg.capC) + 24 ∧
        t.pc = pcAt IDX_W4_SLIDE_SNAP_D_INIT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 0⟩ → w4Words' w = w4Words w) ∧
        (∀ i, i < w4QP k w4.w4SlideBeta → w4Live' ⟨.w4SavedDet, i⟩) ∧
        (∀ i (hi : i < w4QP k w4.w4SlideBeta), w4Cells' ⟨.w4SavedDet, i⟩ =
          Hex.GramSchmidt.Int.gramDet bMat (i * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 : w4QP k w4.w4SlideBeta ≤ 16 := w4QP_le_16 hk1024 sp.hβ_64
  have hβ_lt : w4.w4SlideBeta < 2 ^ 33 := by
    have := sp.hβ_le_cfg; have := hs.cfg_valid.2.2.2.1; have := hs.cfg_valid.2.1; omega
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  have hvP15 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 15 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 15 (w4Persist_placed 15 (by decide))
  have hSDb := hs.w4SavedDet_base16_lt_44
  have hseg := (w4Segs_SLIDE_INIT w4 esc hw3).seg_SLIDE_SNAP_P_LOOP
  unfold segW4_SLIDE_SNAP_P_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst5,
    len_loadCellPtrReg, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  induction rem with
  | zero =>
    intro q s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ hQP hL hV
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using c0)
      s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      .x6 (by decide) .w4Persist 15 (w4Persist_placed 15 (by decide)) hvP15 (by simpa only [W4WordKind.toRegion] using c1)
      s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      (by unfold IDX_W4_SLIDE_SNAP_D_INIT; omega) .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ, r2_6, hQP, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    exact ⟨s3, 9 + 9 + bs3, 9 + 9 + bs3, w4Live, w4Cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3),
      fun _ _ => rfl, fun i hi => hL i (by omega), fun i hi => hV i (by omega)⟩
  | succ rem' ih =>
    intro q s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ hQP hL hV
    have hq_lt : q < w4QP k w4.w4SlideBeta := by omega
    have hq_k : q * w4.w4SlideBeta + 1 < k := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hq_lt
    obtain ⟨_, _, hDetAll⟩ := core.det_info hs (by omega) hkp hp hinput
    obtain ⟨hDetVal, _, hDetUse⟩ := hDetAll (q * w4.w4SlideBeta + 1) (by omega)
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using c0)
      s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      .x6 (by decide) .w4Persist 15 (w4Persist_placed 15 (by decide)) hvP15 (by simpa only [W4WordKind.toRegion] using c1)
      s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      (by unfold IDX_W4_SLIDE_SNAP_D_INIT; omega) .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ, r2_6, hQP, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left hlt] at pc3
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 q := (r3 .x5).trans ((r2 .x5 (by decide) (by decide)).trans (r1_5.trans hZ))
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega) .x7 (by decide) w4.w4SlideBeta hβ_lt c3 s3 pc3
    obtain ⟨s5, k5, pc5, m5, r5_7, r5⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega) .x7 .x5 .x7 (by decide) (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_7, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega) .x7 .x7 (by decide) 1 (codeSlice_head c5) s5 pc5
    have h6_7 : s6.getReg .x7 = BitVec.ofNat 64 (q * w4.w4SlideBeta + 1) := by
      rw [r6_7, r5_7, r4 .x5 (by decide), h3_5, r4_7, bv_mul_ofNat, bv_add_one]
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29))
    have h6_5 : s6.getReg .x5 = BitVec.ofNat 64 q :=
      (r6 .x5 (by decide)).trans ((r5 .x5 (by decide)).trans ((r4 .x5 (by decide)).trans h3_5))
    obtain ⟨s7, k7, pc7, m7, r7_18, r7⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      .x18 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride
      (by decide) (by decide) c6 s6 pc6 h6_29 h6_7
    obtain ⟨s8, k8, pc8, m8, r8_20, r8⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      .x20 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4)
      hSDb.1 hSDb.2 c7 s7 pc7 ((r7 .x29 (by decide) (by decide)).trans h6_29) ((r7 .x5 (by decide) (by decide)).trans h6_5)
    have hm80 : s8.mem = s.mem := m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))))
    let srcC : W4AnyCell := W4AnyCell.ofBase ⟨.determinant, q * w4.w4SlideBeta + 1⟩
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4SavedDet, q⟩
    have h8_18 : s8.getReg .x18 = srcC.pointer w4 (bkzHeap p k a b) := (r8 .x18 (by decide) (by decide)).trans (r7_18.trans (det_ptr_eq w4 _ _))
    have h8_20 : s8.getReg .x20 = dstC.pointer w4 (bkzHeap p k a b) := r8_20.trans (savedDet_ptr_eq w4 _ _)
    set cnt := Digit32Cell.usedLength s8 (srcC.pointer w4 (bkzHeap p k a b))
    have hcnt_le : cnt ≤ w4.bkzCfg.capC := by simpa only [cnt, Digit32Cell.usedLength, MachineState.getMem, hm80] using hDetUse
    obtain ⟨s9, cr9, _⟩ := w4_call_copy (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
      (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega) (codeSlice_head c8) s8 pc8 (core.realizes.of_mem_eq hm80) hacc
      srcC dstC (detCell_placed _ (by omega)) trivial (w4SavedDet_placed q (by omega))
      (by intro h; dsimp only [dstC, srcC, W4AnyCell.ofW4, W4AnyCell.ofBase] at h; cases h)
      h8_18 h8_20 cnt rfl hcnt_le
    have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr9.registers .x29 (by decide)).trans ((r8 .x29 (by decide) (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h6_29))
    have h9_30 : s9.getReg .x30 = BitVec.ofNat 64 k :=
      (cr9.registers .x30 (by decide)).trans ((r8 .x30 (by decide) (by decide)).trans ((r7 .x30 (by decide) (by decide)).trans
        ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30)))))
    have hc9' := c9
    simp only [show W4Region.w4ZRaw.base w4 + 0 = W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 by simp [W4WordKind.toRegion]] at hc9'
    obtain ⟨s10, k10, pc10, m10, r10_5, r10⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 hc9'
      s9 (by rw [cr9.pc]; exact congrArg pcAt (by omega)) h9_29 cr9.realizes hacc
    obtain ⟨s11, k11, pc11, m11, r11_5, r11⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega) .x5 .x5 (by decide) 1 (codeSlice_head c10) s10 pc10
    have h11_5 : s11.getReg .x5 = BitVec.ofNat 64 (q + 1) := by rw [r11_5, r10_5, hZ, bv_add_one]
    have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r11 .x29 (by decide)).trans ((r10 .x29 (by decide) (by decide)).trans h9_29)
    have h11_30 : s11.getReg .x30 = BitVec.ofNat 64 k := (r11 .x30 (by decide)).trans ((r10 .x30 (by decide) (by decide)).trans h9_30)
    obtain ⟨s12, k12, pc12, hr12, cf12, r12⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using c11)
      s11 pc11 h11_29 (cr9.realizes.of_mem_eq (m11.trans m10)) hacc
    obtain ⟨s13, k13, pc13, m13, r13⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega)
      (by unfold IDX_W4_SLIDE_SNAP_P_LOOP; omega) (codeSlice_head c12) s12 pc12
    have hcf13 : ControlFrame s s13 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun m13 _).trans ((cf12 slot hsl).trans ((congrFun (m11.trans m10) _).trans ((cr9.controls slot hsl).trans (congrFun hm80 _))))
    have core13 := core.of_w4_step ((r13 .x29).trans ((r12 .x29 (by decide)).trans h11_29))
      ((r13 .x30).trans ((r12 .x30 (by decide)).trans h11_30)) hcf13 (hr12.of_mem_eq m13)
    obtain ⟨t, stR, cyR, w4L', w4C', w4W', cR, hstR, hcyR, pcR, coreR, hWothR, hLR, hVR⟩ :=
      ih (q + 1) s13 live w3Live _ cells w3Cells _ words w3Words _ (by omega) pc13 core13
        (by simp [h11_5]) (by simp [hQP])
        (fun i hi => by
          by_cases heq : i = q
          · subst heq; exact Or.inl rfl
          · exact Or.inr (hL i (by omega)))
        (fun i hi => by
          by_cases heq : i = q
          · subst heq; simp [updateW4Cells, dstC, srcC, W4AnyCell.ofW4, W4AnyCell.ofBase, w4CellVal, w3CellVal, hDetVal]
          · simp [updateW4Cells, dstC, W4AnyCell.ofW4, heq]; exact hV i (by omega))
    have hcStep := ((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans cr9.execution).trans k10).trans k11).trans k12 |>.trans k13
    refine ⟨t, _, _, w4L', w4C', w4W', hcStep.trans cR, ?_, ?_, pcR, coreR, fun w hw => (hWothR w hw).trans (by simp [hw]), hLR, hVR⟩
    · have : (rem' + 1) * (90 + 6 * w4.bkzCfg.capC) = rem' * (90 + 6 * w4.bkzCfg.capC) + (90 + 6 * w4.bkzCfg.capC) := by ring
      omega
    · have : (rem' + 1) * (94 + 6 * w4.bkzCfg.capC) = rem' * (94 + 6 * w4.bkzCfg.capC) + (94 + 6 * w4.bkzCfg.capC) := by ring
      omega

private theorem slide_snap_d_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bMat : Hex.Matrix Int k k} :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem q : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : q + rem = w4QD k w4.w4SlideBeta) →
      s.pc = pcAt IDX_W4_SLIDE_SNAP_D_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 q →
      w4Words ⟨.w4Persist, 29⟩ = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) →
      (∀ i, i < q → w4Live ⟨.w4SavedDet, 16 + i⟩) →
      (∀ i (hi : i < q), w4Cells ⟨.w4SavedDet, 16 + i⟩ =
        Hex.GramSchmidt.Int.gramDet bMat ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (k := k) (β := w4.w4SlideBeta) (q := i) (by omega) (by have := sp.hβ_64; omega)).mp (by omega); omega)) →
      ∃ t st cy w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (92 + 6 * w4.bkzCfg.capC) + 24 ∧ cy ≤ rem * (96 + 6 * w4.bkzCfg.capC) + 24 ∧
        t.pc = pcAt IDX_W4_SLIDE_DISPATCH ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 0⟩ → w4Words' w = w4Words w) ∧
        (∀ c : W4Cell, (∀ i, c ≠ ⟨.w4SavedDet, 16 + i⟩) → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
        (∀ i, i < w4QD k w4.w4SlideBeta → w4Live' ⟨.w4SavedDet, 16 + i⟩) ∧
        (∀ i (hi : i < w4QD k w4.w4SlideBeta), w4Cells' ⟨.w4SavedDet, 16 + i⟩ =
          Hex.GramSchmidt.Int.gramDet bMat ((i + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqd16 : w4QD k w4.w4SlideBeta ≤ 16 := w4QD_le_16 hk1024 sp.hβ_64
  have hβ_lt : w4.w4SlideBeta < 2 ^ 33 := by
    have := sp.hβ_le_cfg; have := hs.cfg_valid.2.2.2.1; have := hs.cfg_valid.2.1; omega
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  have hvP29 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 29 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 29 (w4Persist_placed 29 (by decide))
  have hSDb := hs.w4SavedDet_base16_lt_44
  have hseg := (w4Segs_SLIDE_INIT w4 esc hw3).seg_SLIDE_SNAP_D_LOOP
  unfold segW4_SLIDE_SNAP_D_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c13, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst5,
    len_loadCellPtrReg, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  induction rem with
  | zero =>
    intro q s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ hQD hL hV
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using c0)
      s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      .x6 (by decide) .w4Persist 29 (w4Persist_placed 29 (by decide)) hvP29 (by simpa only [W4WordKind.toRegion] using c1)
      s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      (by unfold IDX_W4_SLIDE_DISPATCH; omega) .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ, r2_6, hQD, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    exact ⟨s3, 9 + 9 + bs3, 9 + 9 + bs3, w4Live, w4Cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3),
      fun _ _ => rfl, fun _ _ => ⟨id, rfl⟩, fun i hi => hL i (by omega), fun i hi => hV i (by omega)⟩
  | succ rem' ih =>
    intro q s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ hQD hL hV
    have hq_lt : q < w4QD k w4.w4SlideBeta := by omega
    have hq_k : (q + 1) * w4.w4SlideBeta + 1 ≤ k := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hq_lt
    obtain ⟨_, _, hDetAll⟩ := core.det_info hs (by omega) hkp hp hinput
    obtain ⟨hDetVal, _, hDetUse⟩ := hDetAll ((q + 1) * w4.w4SlideBeta) (by omega)
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using c0)
      s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      .x6 (by decide) .w4Persist 29 (w4Persist_placed 29 (by decide)) hvP29 (by simpa only [W4WordKind.toRegion] using c1)
      s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      (by unfold IDX_W4_SLIDE_DISPATCH; omega) .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ, r2_6, hQD, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left hlt] at pc3
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 q := (r3 .x5).trans ((r2 .x5 (by decide) (by decide)).trans (r1_5.trans hZ))
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega) .x7 (by decide) w4.w4SlideBeta hβ_lt c3 s3 pc3
    obtain ⟨s5, k5, pc5, m5, r5_8, r5⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega) .x8 .x5 (by decide) 1 (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_7, r6⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega) .x7 .x8 .x7 (by decide) (codeSlice_head c5) s5 pc5
    have h6_7 : s6.getReg .x7 = BitVec.ofNat 64 ((q + 1) * w4.w4SlideBeta) := by
      rw [r6_7, r5_8, r4 .x5 (by decide), h3_5, bv_add_one, r5 .x7 (by decide), r4_7, bv_mul_ofNat]
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29))
    have h6_5 : s6.getReg .x5 = BitVec.ofNat 64 q :=
      (r6 .x5 (by decide)).trans ((r5 .x5 (by decide)).trans ((r4 .x5 (by decide)).trans h3_5))
    obtain ⟨s7, k7, pc7, m7, r7_18, r7⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      .x18 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride
      (by decide) (by decide) c6 s6 pc6 h6_29 h6_7
    obtain ⟨s8, k8, pc8, m8, r8_8, r8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega) .x8 .x5 (by decide) 16 (codeSlice_head c7) s7 pc7
    have h8_8 : s8.getReg .x8 = BitVec.ofNat 64 (16 + q) := by
      rw [r8_8, r7 .x5 (by decide) (by decide), h6_5, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (Nat.add_comm q 16)
    obtain ⟨s9, k9, pc9, m9, r9_20, r9⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      .x20 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4)
      hSDb.1 hSDb.2 c8 s8 pc8 ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h6_29)) h8_8
    have hm90 : s9.mem = s.mem := m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))))
    let srcC : W4AnyCell := W4AnyCell.ofBase ⟨.determinant, (q + 1) * w4.w4SlideBeta⟩
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4SavedDet, 16 + q⟩
    have h9_18 : s9.getReg .x18 = srcC.pointer w4 (bkzHeap p k a b) :=
      (r9 .x18 (by decide) (by decide)).trans ((r8 .x18 (by decide)).trans (r7_18.trans (det_ptr_eq w4 _ _)))
    have h9_20 : s9.getReg .x20 = dstC.pointer w4 (bkzHeap p k a b) := r9_20.trans (savedDet_ptr_eq w4 _ _)
    set cnt := Digit32Cell.usedLength s9 (srcC.pointer w4 (bkzHeap p k a b))
    have hcnt_le : cnt ≤ w4.bkzCfg.capC := by simpa only [cnt, Digit32Cell.usedLength, MachineState.getMem, hm90] using hDetUse
    obtain ⟨s10, cr10, _⟩ := w4_call_copy (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
      (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega) (codeSlice_head c9) s9 pc9 (core.realizes.of_mem_eq hm90) hacc
      srcC dstC (detCell_placed _ (by omega)) trivial (w4SavedDet_placed (16 + q) (by omega))
      (by intro h; dsimp only [dstC, srcC, W4AnyCell.ofW4, W4AnyCell.ofBase] at h; cases h)
      h9_18 h9_20 cnt rfl hcnt_le
    have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr10.registers .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h6_29)))
    have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k :=
      (cr10.registers .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide) (by decide)).trans
        ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30))))))
    have hc10' := c10
    simp only [show W4Region.w4ZRaw.base w4 + 0 = W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 by simp [W4WordKind.toRegion]] at hc10'
    obtain ⟨s11, k11, pc11, m11, r11_5, r11⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 hc10'
      s10 (by rw [cr10.pc]; exact congrArg pcAt (by omega)) h10_29 cr10.realizes hacc
    obtain ⟨s12, k12, pc12, m12, r12_5, r12⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega) .x5 .x5 (by decide) 1 (codeSlice_head c11) s11 pc11
    have h12_5 : s12.getReg .x5 = BitVec.ofNat 64 (q + 1) := by rw [r12_5, r11_5, hZ, bv_add_one]
    have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r12 .x29 (by decide)).trans ((r11 .x29 (by decide) (by decide)).trans h10_29)
    have h12_30 : s12.getReg .x30 = BitVec.ofNat 64 k := (r12 .x30 (by decide)).trans ((r11 .x30 (by decide) (by decide)).trans h10_30)
    obtain ⟨s13, k13, pc13, hr13, cf13, r13⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using c12)
      s12 pc12 h12_29 (cr10.realizes.of_mem_eq (m12.trans m11)) hacc
    obtain ⟨s14, k14, pc14, m14, r14⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega)
      (by unfold IDX_W4_SLIDE_SNAP_D_LOOP; omega) (codeSlice_head c13) s13 pc13
    have hcf14 : ControlFrame s s14 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun m14 _).trans ((cf13 slot hsl).trans ((congrFun (m12.trans m11) _).trans ((cr10.controls slot hsl).trans (congrFun hm90 _))))
    have core14 := core.of_w4_step ((r14 .x29).trans ((r13 .x29 (by decide)).trans h12_29))
      ((r14 .x30).trans ((r13 .x30 (by decide)).trans h12_30)) hcf14 (hr13.of_mem_eq m14)
    obtain ⟨t, stR, cyR, w4L', w4C', w4W', cR, hstR, hcyR, pcR, coreR, hWothR, hCothR, hLR, hVR⟩ :=
      ih (q + 1) s14 live w3Live _ cells w3Cells _ words w3Words _ (by omega) pc14 core14
        (by simp [h12_5]) (by simp [hQD])
        (fun i hi => by
          by_cases heq : i = q
          · subst heq; exact Or.inl rfl
          · exact Or.inr (hL i (by omega)))
        (fun i hi => by
          by_cases heq : i = q
          · subst heq; simp [updateW4Cells, dstC, srcC, W4AnyCell.ofW4, W4AnyCell.ofBase, w4CellVal, w3CellVal, hDetVal]
          · have hne : (⟨.w4SavedDet, 16 + i⟩ : W4Cell) ≠ ⟨.w4SavedDet, 16 + q⟩ := by
              intro h; have := congrArg W4Cell.index h; dsimp at this; omega
            simp [updateW4Cells, dstC, W4AnyCell.ofW4, hne]; exact hV i (by omega))
    have hcStep := (((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans cr10.execution).trans k11).trans k12).trans k13 |>.trans k14
    refine ⟨t, _, _, w4L', w4C', w4W', hcStep.trans cR, ?_, ?_, pcR, coreR,
      fun w hw => (hWothR w hw).trans (by simp [hw]),
      fun c hc => ⟨fun hl => (hCothR c hc).1 (Or.inr hl), (hCothR c hc).2.trans (by simp [updateW4Cells, dstC, W4AnyCell.ofW4, hc q])⟩,
      hLR, hVR⟩
    · have : (rem' + 1) * (92 + 6 * w4.bkzCfg.capC) = rem' * (92 + 6 * w4.bkzCfg.capC) + (92 + 6 * w4.bkzCfg.capC) := by ring
      omega
    · have : (rem' + 1) * (96 + 6 * w4.bkzCfg.capC) = rem' * (96 + 6 * w4.bkzCfg.capC) + (96 + 6 * w4.bkzCfg.capC) := by ring
      omega

/-- Master `SLIDE_INIT` theorem (`IDX_W4_SLIDE_INIT → IDX_W4_SLIDE_DISPATCH`):
establishes `W4SlideMathInv`, `W4SlideMemInv`, and `(2^Q_P - 1).testBit 0 = true`! -/
theorem blkW4_slide_init_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (certs : W4SubSolverCerts w4)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bInit : Hex.Matrix Int k k} {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bInit s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_SLIDE_INIT)
    (hSt1 : w4Words ⟨.w4Persist, 0⟩ = 1#64) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let b1 := w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta
    ∃ t st cy w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ 32 * (120 + 6 * w4.bkzCfg.capC) + 200 ∧
      cy ≤ 32 * (120 + 6 * w4.bkzCfg.capC) + 200 ∧
      t.pc = pcAt IDX_W4_SLIDE_DISPATCH ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bInit t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      W4SlideMathInv w4.w4SlideBeta b1 bInit bInit
        (2 ^ w4QP k w4.w4SlideBeta - 1) (2 ^ w4QD k w4.w4SlideBeta - 1)
        w4.w4SlideFuel w4.w4SlideFuel (fun _ => 0) (fun _ => 0) ∧
      W4SlideMemInv w4 k bInit (2 ^ w4QP k w4.w4SlideBeta - 1) (2 ^ w4QD k w4.w4SlideBeta - 1)
        w4.w4SlideFuel w4Live' w4Cells' w4Words' ∧
      (2 ^ w4QP k w4.w4SlideBeta - 1).testBit 0 = true := by
  intro regs4 b1
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 := w4QP_le_16 hk1024 sp.hβ_64
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  have hacc := hs.w4Access hkp hp
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  obtain ⟨hind, hlll, _⟩ := core0.det_info hs (by omega) hkp hp hinput
  obtain ⟨s1, w4W1, c1, pc1, core1, h1_0, h1_4, h1_13, h1_14, h1_15, h1_29, h1_z0⟩ :=
    slide_init_hdr_at hs sp hk2 hkp hp core0 hpc0 hSt1
  obtain ⟨s2, st2, cy2, w4L2, w4C2, w4W2, c2, hst2, hcy2, pc2, core2, hW2_oth, hL2, hV2⟩ :=
    slide_snap_p_loop_at hs sp hk2 hkp hp hinput (w4QP k w4.w4SlideBeta) 0 s1
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4W1 (Nat.zero_add _) pc1 core1
      h1_z0 h1_15 (fun _ h => by omega) (fun _ h => by omega)
  have hsegD := (w4Segs_SLIDE_INIT w4 esc hs.w3_on).seg_SLIDE_SNAP_D_INIT
  unfold segW4_SLIDE_SNAP_D_INIT at hsegD
  obtain ⟨d0, _⟩ := codeSlice_w4Seq_cons hsegD
  obtain ⟨s3, c3, pc3, hr3, cf3, r3⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SNAP_D_INIT; omega)
    .x0 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using d0)
    s2 pc2 core2.w3.reg29 core2.realizes hacc
  have core3 := core2.of_w4_step ((r3 .x29 (by decide)).trans core2.w3.reg29)
    ((r3 .x30 (by decide)).trans core2.w3.reg30) cf3 hr3
  obtain ⟨s4, st4, cy4, w4L4, w4C4, w4W4, c4, hst4, hcy4, pc4, core4, hW4_oth, hC4_oth, hL4, hV4⟩ :=
    slide_snap_d_loop_at hs sp hk2 hkp hp hinput (w4QD k w4.w4SlideBeta) 0 s3
      live w3Live w4L2 cells w3Cells w4C2 words w3Words _ (Nat.zero_add _)
      (by simpa only [IDX_W4_SLIDE_SNAP_D_INIT, IDX_W4_SLIDE_SNAP_D_LOOP] using pc3) core3
      (by simp [MachineState.getReg_x0]) (by simp [hW2_oth ⟨.w4Persist, 29⟩ (by decide), h1_29])
      (fun _ h => by omega) (fun _ h => by omega)
  have hb1_pos : 1 ≤ b1 := by
    dsimp only [b1]; unfold w4SlideB1Eff; split_ifs with h2
    · have := (certs.hLvl2 (by have := sp.hβ_le_cfg; omega)).1; have := certs.hb1_2; omega
    · have := certs.hb1_2; omega
  have hW4_p : ∀ i, w4W4 ⟨.w4Persist, i⟩ = w4W1 ⟨.w4Persist, i⟩ := fun i => by
    rw [hW4_oth ⟨.w4Persist, i⟩ (fun h => by cases h)]; simp [hW2_oth ⟨.w4Persist, i⟩ (fun h => by cases h)]
  have hP_ne : ∀ q, q < w4QP k w4.w4SlideBeta → ∀ i, (⟨.w4SavedDet, q⟩ : W4Cell) ≠ ⟨.w4SavedDet, 16 + i⟩ := by
    intro q hq i h; have := congrArg W4Cell.index h; dsimp at this; omega
  refine ⟨s4, _, _, w4L4, w4C4, w4W4, ((c1.trans c2).trans c3).trans c4, ?_, ?_, pc4, core4,
    w4SlideMathInv_init hk2 (by have := sp.hβ_64; omega) (by have := sp.hβ_le_cfg; have := certs.hβ90; omega) hb1_pos hind hlll,
    ⟨hk2, by have := sp.hβ_64; omega, (hW4_p 0).trans h1_0, (hW4_p 4).trans h1_4, (hW4_p 13).trans h1_13,
      (hW4_p 14).trans h1_14, (hW4_p 15).trans h1_15, (hW4_p 29).trans h1_29,
      fun q hq => (hC4_oth _ (hP_ne q hq)).1 (hL2 q hq),
      fun q hq => (hC4_oth _ (hP_ne q hq)).2.trans (hV2 q hq), hL4, hV4⟩,
    by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (Nat.succ_pos _)⟩
  · have h1 : w4QP k w4.w4SlideBeta * (90 + 6 * w4.bkzCfg.capC) ≤ 16 * (90 + 6 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqp16
    have h2 : w4QD k w4.w4SlideBeta * (92 + 6 * w4.bkzCfg.capC) ≤ 16 * (92 + 6 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqd16
    omega
  · have h1 : w4QP k w4.w4SlideBeta * (94 + 6 * w4.bkzCfg.capC) ≤ 16 * (94 + 6 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqp16
    have h2 : w4QD k w4.w4SlideBeta * (96 + 6 * w4.bkzCfg.capC) ≤ 16 * (96 + 6 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqd16
    omega

/-! ## Section 3: `SLIDE_DISPATCH` Execution (`blkW4_slide_dispatch_at`) -/

private theorem slide_find_bit_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    {findIdx gotIdx : Nat} (hfind_lt : findIdx + 6 < 2 ^ 18) (hgot_lt : gotIdx < 2 ^ 18)
    (hseg : CodeSlice (w4Image w4 esc) findIdx (w4Seq [
      [.SRL .x8 .x5 .x6], [.AND .x8 .x8 .x7],
      [.BEQ .x8 .x0 8, .JAL .x0 (jalOff (findIdx + 3) gotIdx)],
      [.ADDI .x6 .x6 1], [.JAL .x0 (jalOff (findIdx + 5) findIdx)]])) :
    ∀ (rem q m : Nat) (s : State),
      m < 2 ^ 16 → q + rem ≤ 16 → (∃ i, q ≤ i ∧ i < q + rem ∧ m.testBit i = true) →
      (∀ i, i < q → m.testBit i = false) →
      s.pc = pcAt findIdx →
      s.getReg .x5 = BitVec.ofNat 64 m →
      s.getReg .x6 = BitVec.ofNat 64 q →
      s.getReg .x7 = 1#64 →
      ∃ t st qFound, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ 6 * rem + 4 ∧
        q ≤ qFound ∧ qFound < q + rem ∧ m.testBit qFound = true ∧
        (∀ i, i < qFound → m.testBit i = false) ∧
        t.pc = pcAt gotIdx ∧ t.mem = s.mem ∧
        t.getReg .x6 = BitVec.ofNat 64 qFound ∧
        (∀ r, r ≠ .x6 → r ≠ .x8 → t.getReg r = s.getReg r) := by
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4
  intro rem
  induction rem with
  | zero => intro q m _ _ _ ⟨i, h1, h2, _⟩; omega
  | succ rem' ih =>
    intro q m s hm hqr hex hprev hpc h5 h6 h7
    obtain ⟨s1, k1, pc1, m1, r1_8, r1⟩ := ex_srl (regions := regions) (by omega) .x8 .x5 .x6 (by decide) (codeSlice_head c0) s hpc
    obtain ⟨s2, k2, pc2, m2, r2_8, r2⟩ := ex_and (regions := regions) (by omega) .x8 .x8 .x7 (by decide) (codeSlice_head c1) s1 pc1
    have h2_8 : s2.getReg .x8 = (if m.testBit q then 1#64 else 0#64) := by
      rw [r2_8, r1_8, h5, h6, r1 .x7 (by decide), h7]; exact bv_srl_and_one (by omega) (by omega)
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_beq_jal (regions := regions) (by omega) hgot_lt .x8 .x0
      (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    cases hbit : m.testBit q with
    | true =>
      have hne0 : s2.getReg .x8 ≠ s2.getReg .x0 := by rw [h2_8, hbit, MachineState.getReg_x0]; decide
      rw [ite_eq_right hne0] at pc3
      exact ⟨s3, 1 + 1 + bs3, q, (k1.trans k2).trans k3, by omega, le_rfl, by omega, hbit, hprev, pc3, hm3,
        (r3 .x6).trans ((r2 .x6 (by decide)).trans ((r1 .x6 (by decide)).trans h6)),
        fun r _ h8 => (r3 r).trans ((r2 r h8).trans (r1 r h8))⟩
    | false =>
      have heq0 : s2.getReg .x8 = s2.getReg .x0 := by rw [h2_8, hbit, MachineState.getReg_x0]; rfl
      rw [ite_eq_left heq0] at pc3
      obtain ⟨s4, k4, pc4, m4, r4_6, r4⟩ := ex_addi (regions := regions) (by omega) .x6 .x6 (by decide) 1 (codeSlice_head c3) s3 pc3
      obtain ⟨s5, k5, pc5, m5, r5⟩ := ex_jal_x0 (regions := regions) (by omega) (by omega) (codeSlice_head c4) s4 pc4
      have h5_6 : s5.getReg .x6 = BitVec.ofNat 64 (q + 1) := by
        rw [r5 .x6, r4_6, r3 .x6, r2 .x6 (by decide), r1 .x6 (by decide), h6, bv_add_one]
      have hpres5 : ∀ r, r ≠ .x6 → r ≠ .x8 → s5.getReg r = s.getReg r := fun r h6n h8n =>
        (r5 r).trans ((r4 r h6n).trans ((r3 r).trans ((r2 r h8n).trans (r1 r h8n))))
      have hex' : ∃ i, q + 1 ≤ i ∧ i < q + 1 + rem' ∧ m.testBit i = true := by
        obtain ⟨i, hi1, hi2, hit⟩ := hex
        have hne : i ≠ q := fun heq => by subst heq; rw [hbit] at hit; cases hit
        exact ⟨i, by omega, by omega, hit⟩
      have hprev' : ∀ i, i < q + 1 → m.testBit i = false := fun i hi => by
        by_cases heq : i = q
        · subst heq; exact hbit
        · exact hprev i (by omega)
      obtain ⟨t, stR, qF, cR, hstR, hq1, hq2, hbitF, hprevF, pcR, mR, r6R, rothR⟩ :=
        ih (q + 1) m s5 hm (by omega) hex' hprev' pc5
          ((hpres5 .x5 (by decide) (by decide)).trans h5) h5_6 ((hpres5 .x7 (by decide) (by decide)).trans h7)
      exact ⟨t, _, qF, ((((k1.trans k2).trans k3).trans k4).trans k5).trans cR, by omega, by omega, by omega,
        hbitF, hprevF, pcR, mR.trans (m5.trans (m4.trans hm3)), r6R,
        fun r h6n h8n => (rothR r h6n h8n).trans (hpres5 r h6n h8n)⟩

private theorem nonzero_has_testBit {N m : Nat} (hm : m < 2 ^ N) (hne : m ≠ 0) :
    ∃ i, i < N ∧ m.testBit i = true := by
  by_contra h; push Not at h; apply hne; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
  by_cases hi : i < N
  · exact Bool.eq_false_iff.mpr (h i hi)
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem slide_got_p_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_SLIDE_GOT_P)
    {dirtyP needD q : Nat} (hdp_lt : dirtyP < 2 ^ w4QP k w4.w4SlideBeta) (hnd_lt : needD < 2 ^ w4QD k w4.w4SlideBeta)
    (hq : q < w4QP k w4.w4SlideBeta)
    (h5 : s0.getReg .x5 = BitVec.ofNat 64 dirtyP) (h6 : s0.getReg .x6 = BitVec.ofNat 64 q) (h7 : s0.getReg .x7 = 1#64)
    (hW14 : w4Words ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD)
    (hW29 : w4Words ⟨.w4Persist, 29⟩ = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let dirtyP' := dirtyP ^^^ (1 <<< q)
    let needD1 := if q = 0 then needD else needD ||| (1 <<< (q - 1))
    let needD' := if q < w4QD k w4.w4SlideBeta then needD1 ||| (1 <<< q) else needD1
    ∃ t st cy w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧ st ≤ 66 ∧ cy ≤ 68 ∧
      t.pc = pcAt IDX_W4_SLIDE_CALL ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
      w4Words' ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP' ∧
      w4Words' ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD' ∧
      (∀ w : W4Word, w ≠ ⟨.w4Persist, 13⟩ → w ≠ ⟨.w4Persist, 14⟩ → w4Words' w = w4Words w) ∧
      t.getReg .x21 = BitVec.ofNat 64 (q * w4.w4SlideBeta) ∧
      t.getReg .x22 = BitVec.ofNat 64 (min ((q + 1) * w4.w4SlideBeta) k) ∧
      t.getReg .x23 = 0#64 := by
  intro regs4 dirtyP' needD1 needD'
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 := w4QP_le_16 hk1024 sp.hβ_64
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  have hβ_lt : w4.w4SlideBeta < 2 ^ 33 := by
    have := sp.hβ_le_cfg; have := hs.cfg_valid.2.2.2.1; have := hs.cfg_valid.2.1; omega
  have hvP : ∀ i < 32, W4WordKind.w4Persist.toRegion.base w4 + 8 * i < 2 ^ 44 := fun i hi =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) i (w4Persist_placed i hi)
  have sl := w4Segs_SLIDE_DISPATCH w4 esc hw3
  have hgP := sl.seg_SLIDE_GOT_P; unfold segW4_SLIDE_GOT_P at hgP
  obtain ⟨g0, h⟩ := codeSlice_w4Seq_cons hgP; obtain ⟨g1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨g2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨g3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨g4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨g5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨g6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨g7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨g8, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at g1 g2 g3 g4 g5 g6 g7 g8
  have hnp := sl.seg_SLIDE_P_NO_PREV; unfold segW4_SLIDE_P_NO_PREV at hnp
  obtain ⟨p0, h⟩ := codeSlice_w4Seq_cons hnp; obtain ⟨p1, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p2, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at p1 p2
  have hnc := sl.seg_SLIDE_P_NO_CUR; unfold segW4_SLIDE_P_NO_CUR at hnc
  obtain ⟨u0, h⟩ := codeSlice_w4Seq_cons hnc; obtain ⟨u1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨u2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨u3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨u4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨u5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4SdConst, len_loadConst5, Nat.add_assoc] at u1 u2 u3 u4 u5
  have hok := sl.seg_SLIDE_P_STOP_OK; unfold segW4_SLIDE_P_STOP_OK at hok
  obtain ⟨ok0, h⟩ := codeSlice_w4Seq_cons hok; obtain ⟨ok1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at ok1
  have hdp64 : dirtyP < 2 ^ 64 := lt_of_lt_of_le hdp_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hnd64 : needD < 2 ^ 64 := lt_of_lt_of_le hnd_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hshq64 : 1 <<< q < 2 ^ 64 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨s1, k1, pc1, m1, r1_8, r1⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega) .x8 .x7 .x6 (by decide) (codeSlice_head g0) s0 hpc0
  obtain ⟨s2, k2, pc2, m2, r2_5, r2⟩ := ex_xor (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega) .x5 .x5 .x8 (by decide) (codeSlice_head g1) s1 pc1
  have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 dirtyP' := by
    rw [r2_5, r1 .x5 (by decide), h5, r1_8, h7, h6, bv_shl_one (by omega), bv_xor_ofNat hdp64 hshq64]
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans core0.w3.reg30)
  obtain ⟨s3, k3, pc3, hr3, cf3, r3⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega) .x5 (by decide)
    .w4Persist 13 (w4Persist_placed 13 (by decide)) (hvP 13 (by decide)) (by simpa only [W4WordKind.toRegion] using g2)
    s2 pc2 h2_29 (core0.realizes.of_mem_eq (m2.trans m1)) hacc
  obtain ⟨s4, k4, pc4, m4, r4_9, r4⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega) .x9 (by decide)
    .w4Persist 14 (w4Persist_placed 14 (by decide)) (hvP 14 (by decide)) (by simpa only [W4WordKind.toRegion] using g3)
    s3 pc3 ((r3 .x29 (by decide)).trans h2_29) hr3 hacc
  obtain ⟨s5, k5, pc5, m5, r5_10, r5⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega) .x10 (by decide)
    .w4Persist 29 (w4Persist_placed 29 (by decide)) (hvP 29 (by decide)) (by simpa only [W4WordKind.toRegion] using g4)
    s4 pc4 ((r4 .x29 (by decide) (by decide)).trans ((r3 .x29 (by decide)).trans h2_29)) (hr3.of_mem_eq m4) hacc
  obtain ⟨s6, bs6, k6, hbs6, pc6, m6, r6⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega)
    (by unfold IDX_W4_SLIDE_P_NO_PREV; omega) .x6 .x0 (codeSlice_head g5) (codeSlice_head (codeSlice_tail g5)) s5 pc5
  have h5_6 : s5.getReg .x6 = BitVec.ofNat 64 q :=
    (r5 .x6 (by decide) (by decide)).trans ((r4 .x6 (by decide) (by decide)).trans ((r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans ((r1 .x6 (by decide)).trans h6))))
  have h5_7 : s5.getReg .x7 = 1#64 :=
    (r5 .x7 (by decide) (by decide)).trans ((r4 .x7 (by decide) (by decide)).trans ((r3 .x7 (by decide)).trans ((r2 .x7 (by decide)).trans ((r1 .x7 (by decide)).trans h7))))
  have h5_9 : s5.getReg .x9 = BitVec.ofNat 64 needD := (r5 .x9 (by decide) (by decide)).trans (r4_9.trans (by simp [hW14]))
  have h5_10 : s5.getReg .x10 = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) := r5_10.trans (by simp [hW29])
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r5 .x29 (by decide) (by decide)).trans ((r4 .x29 (by decide) (by decide)).trans ((r3 .x29 (by decide)).trans h2_29))
  have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k :=
    (r5 .x30 (by decide) (by decide)).trans ((r4 .x30 (by decide) (by decide)).trans ((r3 .x30 (by decide)).trans h2_30))
  have hToNP : ∃ sA stA, Cps (w4Image w4 esc) regs4 s6 sA stA stA ∧ stA ≤ 3 ∧
      sA.pc = pcAt IDX_W4_SLIDE_P_NO_PREV ∧ sA.mem = s6.mem ∧
      sA.getReg .x9 = BitVec.ofNat 64 needD1 ∧
      sA.getReg .x6 = BitVec.ofNat 64 q ∧ sA.getReg .x7 = 1#64 ∧
      sA.getReg .x10 = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) ∧
      sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
    by_cases hq0 : q = 0
    · have heq0 : s5.getReg .x6 = s5.getReg .x0 := by rw [h5_6, hq0, MachineState.getReg_x0]
      rw [ite_eq_right (not_not.mpr heq0)] at pc6
      exact ⟨s6, 0, Cps.refl _ _ _, by decide, pc6, rfl,
        (r6 .x9).trans (by rw [h5_9]; simp [needD1, hq0]), (r6 .x6).trans h5_6, (r6 .x7).trans h5_7,
        (r6 .x10).trans h5_10, (r6 .x29).trans h5_29, (r6 .x30).trans h5_30⟩
    · have hne0 : s5.getReg .x6 ≠ s5.getReg .x0 := by
        rw [h5_6, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)] at this; omega
      rw [ite_eq_left hne0] at pc6
      obtain ⟨a1, ka1, pca1, ma1, ra1_11, ra1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega) .x11 .x6 (by decide) (-1) (codeSlice_head g6) s6 pc6
      obtain ⟨a2, ka2, pca2, ma2, ra2_11, ra2⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega) .x11 .x7 .x11 (by decide) (codeSlice_head g7) a1 pca1
      obtain ⟨a3, ka3, pca3, ma3, ra3_9, ra3⟩ := ex_or (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_P; omega) .x9 .x9 .x11 (by decide) (codeSlice_head g8) a2 pca2
      have ha1_11 : a1.getReg .x11 = BitVec.ofNat 64 (q - 1) := by
        rw [ra1_11, r6 .x6, h5_6]; exact bv_sub_imm (m := 1) (by omega) (by omega) (by decide)
      have hsh1_64 : 1 <<< (q - 1) < 2 ^ 64 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
      have ha3_9 : a3.getReg .x9 = BitVec.ofNat 64 needD1 := by
        rw [ra3_9, ra2 .x9 (by decide), ra1 .x9 (by decide), r6 .x9, h5_9,
          ra2_11, ra1 .x7 (by decide), r6 .x7, h5_7, ha1_11, bv_shl_one (by omega), bv_or_ofNat hnd64 hsh1_64]
        simp [needD1, hq0]
      exact ⟨a3, 3, (ka1.trans ka2).trans ka3, le_rfl,
        by simpa only [IDX_W4_SLIDE_GOT_P, IDX_W4_SLIDE_P_NO_PREV] using pca3, ma3.trans (ma2.trans ma1),
        ha3_9, (ra3 .x6 (by decide)).trans ((ra2 .x6 (by decide)).trans ((ra1 .x6 (by decide)).trans ((r6 .x6).trans h5_6))),
        (ra3 .x7 (by decide)).trans ((ra2 .x7 (by decide)).trans ((ra1 .x7 (by decide)).trans ((r6 .x7).trans h5_7))),
        (ra3 .x10 (by decide)).trans ((ra2 .x10 (by decide)).trans ((ra1 .x10 (by decide)).trans ((r6 .x10).trans h5_10))),
        (ra3 .x29 (by decide)).trans ((ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans ((r6 .x29).trans h5_29))),
        (ra3 .x30 (by decide)).trans ((ra2 .x30 (by decide)).trans ((ra1 .x30 (by decide)).trans ((r6 .x30).trans h5_30)))⟩
  obtain ⟨sA, stA, kA, hstA, pcA, mA, hA_9, hA_6, hA_7, hA_10, hA_29, hA_30⟩ := hToNP
  have hnd1_64 : needD1 < 2 ^ 64 := by
    dsimp only [needD1]; split_ifs
    · exact hnd64
    · exact Nat.or_lt_two_pow hnd64 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨sB, bsB, kB, hbsB, pcB, mB, rB⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_PREV; omega)
    (by unfold IDX_W4_SLIDE_P_NO_CUR; omega) .x6 .x10 (codeSlice_head p0) (codeSlice_head (codeSlice_tail p0)) sA pcA
  have hToNC : ∃ sC stC, Cps (w4Image w4 esc) regs4 sB sC stC stC ∧ stC ≤ 2 ∧
      sC.pc = pcAt IDX_W4_SLIDE_P_NO_CUR ∧ sC.mem = sB.mem ∧
      sC.getReg .x9 = BitVec.ofNat 64 needD' ∧
      sC.getReg .x6 = BitVec.ofNat 64 q ∧
      sC.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sC.getReg .x30 = BitVec.ofNat 64 k := by
    by_cases hqd : q < w4QD k w4.w4SlideBeta
    · have hlt : (sA.getReg .x6).toNat < (sA.getReg .x10).toNat := by
        rw [hA_6, hA_10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hqd
      rw [ite_eq_left hlt] at pcB
      obtain ⟨b1, kb1, pcb1, mb1, rb1_11, rb1⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_PREV; omega) .x11 .x7 .x6 (by decide) (codeSlice_head p1) sB pcB
      obtain ⟨b2, kb2, pcb2, mb2, rb2_9, rb2⟩ := ex_or (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_PREV; omega) .x9 .x9 .x11 (by decide) (codeSlice_head p2) b1 pcb1
      have hb2_9 : b2.getReg .x9 = BitVec.ofNat 64 needD' := by
        rw [rb2_9, rb1 .x9 (by decide), rB .x9, hA_9, rb1_11, rB .x7, hA_7, rB .x6, hA_6, bv_shl_one (by omega), bv_or_ofNat hnd1_64 hshq64]
        simp [needD', hqd]
      exact ⟨b2, 2, kb1.trans kb2, le_rfl, by simpa only [IDX_W4_SLIDE_P_NO_PREV, IDX_W4_SLIDE_P_NO_CUR] using pcb2,
        mb2.trans mb1, hb2_9, (rb2 .x6 (by decide)).trans ((rb1 .x6 (by decide)).trans ((rB .x6).trans hA_6)),
        (rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans ((rB .x29).trans hA_29)),
        (rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans ((rB .x30).trans hA_30))⟩
    · have hnotlt : ¬ (sA.getReg .x6).toNat < (sA.getReg .x10).toNat := by
        rw [hA_6, hA_10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hqd
      rw [ite_eq_right hnotlt] at pcB
      exact ⟨sB, 0, Cps.refl _ _ _, by decide, pcB, rfl, (rB .x9).trans (by rw [hA_9]; simp [needD', hqd]),
        (rB .x6).trans hA_6, (rB .x29).trans hA_29, (rB .x30).trans hA_30⟩
  obtain ⟨sC, stC, kC, hstC, pcC, mC, hC_9, hC_6, hC_29, hC_30⟩ := hToNC
  have hmC3 : sC.mem = s3.mem := mC.trans (mB.trans (mA.trans (m6.trans (m5.trans m4))))
  obtain ⟨uS1, ku1, pcu1, hru1, cfu1, ru1⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_CUR; omega) .x9 (by decide)
    .w4Persist 14 (w4Persist_placed 14 (by decide)) (hvP 14 (by decide)) (by simpa only [W4WordKind.toRegion] using u0)
    sC pcC hC_29 (hr3.of_mem_eq hmC3) hacc
  obtain ⟨uS2, ku2, pcu2, mu2, ru2_8, ru2⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_CUR; omega) .x8 (by decide) w4.w4SlideBeta hβ_lt u1 uS1 pcu1
  obtain ⟨uS3, ku3, pcu3, mu3, ru3_21, ru3⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_CUR; omega) .x21 .x6 .x8 (by decide) (codeSlice_head u2) uS2 pcu2
  obtain ⟨uS4, ku4, pcu4, mu4, ru4_22, ru4⟩ := ex_add (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_CUR; omega) .x22 .x21 .x8 (by decide) (codeSlice_head u3) uS3 pcu3
  have hu4_21 : uS4.getReg .x21 = BitVec.ofNat 64 (q * w4.w4SlideBeta) := by
    rw [ru4 .x21 (by decide), ru3_21, ru2 .x6 (by decide), ru1 .x6 (by decide), hC_6, ru2_8, bv_mul_ofNat]
  have hu4_22 : uS4.getReg .x22 = BitVec.ofNat 64 ((q + 1) * w4.w4SlideBeta) := by
    rw [ru4_22, ru3_21, ru2 .x6 (by decide), ru1 .x6 (by decide), hC_6, ru3 .x8 (by decide), ru2_8, bv_mul_ofNat, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  have hu4_30 : uS4.getReg .x30 = BitVec.ofNat 64 k :=
    (ru4 .x30 (by decide)).trans ((ru3 .x30 (by decide)).trans ((ru2 .x30 (by decide)).trans ((ru1 .x30 (by decide)).trans hC_30)))
  have hu4_29 : uS4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (ru4 .x29 (by decide)).trans ((ru3 .x29 (by decide)).trans ((ru2 .x29 (by decide)).trans ((ru1 .x29 (by decide)).trans hC_29)))
  obtain ⟨uS5, bsu5, ku5, hbsu5, pcu5, mu5, ru5⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_CUR; omega)
    (by unfold IDX_W4_SLIDE_P_STOP_OK; omega) .x22 .x30 (codeSlice_head u4) (codeSlice_head (codeSlice_tail u4))
    (codeSlice_head (codeSlice_tail (codeSlice_tail u4))) uS4 pcu4
  have hToOK : ∃ sD stD, Cps (w4Image w4 esc) regs4 uS5 sD stD stD ∧ stD ≤ 1 ∧
      sD.pc = pcAt IDX_W4_SLIDE_P_STOP_OK ∧ sD.mem = uS5.mem ∧
      sD.getReg .x21 = BitVec.ofNat 64 (q * w4.w4SlideBeta) ∧
      sD.getReg .x22 = BitVec.ofNat 64 (min ((q + 1) * w4.w4SlideBeta) k) ∧
      sD.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sD.getReg .x30 = BitVec.ofNat 64 k := by
    have hq1b_lt : (q + 1) * w4.w4SlideBeta < 2 ^ 64 := by
      have : (q + 1) * w4.w4SlideBeta ≤ 16 * 2 ^ 33 := Nat.mul_le_mul (by omega) (by omega); omega
    by_cases hlt : (q + 1) * w4.w4SlideBeta < k
    · have hlt_r : (uS4.getReg .x22).toNat < (uS4.getReg .x30).toNat := by
        rw [hu4_22, hu4_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq1b_lt, Nat.mod_eq_of_lt (by omega)]; exact hlt
      rw [ite_eq_left hlt_r] at pcu5
      exact ⟨uS5, 0, Cps.refl _ _ _, by decide, pcu5, rfl, (ru5 .x21 (by decide)).trans hu4_21,
        (ru5 .x22 (by decide)).trans (by rw [hu4_22, Nat.min_eq_left (by omega)]),
        (ru5 .x29 (by decide)).trans hu4_29, (ru5 .x30 (by decide)).trans hu4_30⟩
    · have hnot_r : ¬ (uS4.getReg .x22).toNat < (uS4.getReg .x30).toNat := by
        rw [hu4_22, hu4_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq1b_lt, Nat.mod_eq_of_lt (by omega)]; exact hlt
      rw [ite_eq_right hnot_r] at pcu5
      obtain ⟨d1, kd1, pcd1, md1, rd1_22, rd1⟩ := ex_add (regions := regs4) (by unfold IDX_W4_SLIDE_P_NO_CUR; omega) .x22 .x30 .x0 (by decide) (codeSlice_head u5) uS5 pcu5
      exact ⟨d1, 1, kd1, le_rfl, by simpa only [IDX_W4_SLIDE_P_NO_CUR, IDX_W4_SLIDE_P_STOP_OK] using pcd1, md1,
        (rd1 .x21 (by decide)).trans ((ru5 .x21 (by decide)).trans hu4_21),
        by rw [rd1_22, ru5 .x30 (by decide), hu4_30, MachineState.getReg_x0, BitVec.add_zero, Nat.min_eq_right (by omega)],
        (rd1 .x29 (by decide)).trans ((ru5 .x29 (by decide)).trans hu4_29),
        (rd1 .x30 (by decide)).trans ((ru5 .x30 (by decide)).trans hu4_30)⟩
  obtain ⟨sD, stD, kD, hstD, pcD, mD, hD_21, hD_22, hD_29, hD_30⟩ := hToOK
  obtain ⟨sE, kE, pcE, mE, rE_23, rE⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_P_STOP_OK; omega) .x23 .x0 (by decide) 0 (codeSlice_head ok0) sD pcD
  obtain ⟨sF, kF, pcF, mF, rF⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_SLIDE_P_STOP_OK; omega)
    (by unfold IDX_W4_SLIDE_CALL; omega) (codeSlice_head ok1) sE pcE
  have hmFu1 : sF.mem = uS1.mem := mF.trans (mE.trans (mD.trans (mu5.trans (mu4.trans (mu3.trans mu2)))))
  have hcfF : ControlFrame s0 sF (bkzHeap p k a b) := fun slot hsl =>
    (congrFun hmFu1 _).trans ((cfu1 slot hsl).trans ((congrFun hmC3 _).trans ((cf3 slot hsl).trans (congrFun (m2.trans m1) _))))
  have hcAll := (((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans kA).trans kB).trans kC).trans
    ku1).trans ku2).trans ku3).trans ku4).trans ku5).trans kD |>.trans kE |>.trans kF
  exact ⟨sF, _, _, _, hcAll, by omega, by omega, pcF,
    core0.of_w4_step ((rF .x29).trans ((rE .x29 (by decide)).trans hD_29))
      ((rF .x30).trans ((rE .x30 (by decide)).trans hD_30)) hcfF (hru1.of_mem_eq hmFu1),
    by simp [h2_5], by simp [hC_9], fun w h13 h14 => by simp [h13, h14],
    (rF .x21).trans ((rE .x21 (by decide)).trans hD_21),
    (rF .x22).trans ((rE .x22 (by decide)).trans hD_22),
    by rw [rF .x23, rE_23, MachineState.getReg_x0]; decide⟩

private theorem slide_got_d_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_SLIDE_GOT_D)
    {needD q : Nat} (hnd_lt : needD < 2 ^ w4QD k w4.w4SlideBeta) (hq : q < w4QD k w4.w4SlideBeta)
    (h5 : s0.getReg .x5 = BitVec.ofNat 64 needD) (h6 : s0.getReg .x6 = BitVec.ofNat 64 q) (h7 : s0.getReg .x7 = 1#64) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let needD' := needD ^^^ (1 <<< q)
    ∃ t st cy w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧ st ≤ 24 ∧ cy ≤ 26 ∧
      t.pc = pcAt IDX_W4_SLIDE_CALL ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
      w4Words' ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD' ∧
      (∀ w : W4Word, w ≠ ⟨.w4Persist, 14⟩ → w4Words' w = w4Words w) ∧
      t.getReg .x21 = BitVec.ofNat 64 (q * w4.w4SlideBeta + 1) ∧
      t.getReg .x22 = BitVec.ofNat 64 ((q + 1) * w4.w4SlideBeta + 1) ∧
      t.getReg .x23 = 1#64 := by
  intro regs4 needD'
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  have hβ_lt : w4.w4SlideBeta < 2 ^ 33 := by
    have := sp.hβ_le_cfg; have := hs.cfg_valid.2.2.2.1; have := hs.cfg_valid.2.1; omega
  have hv14 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 14 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 14 (w4Persist_placed 14 (by decide))
  have hseg := (w4Segs_SLIDE_DISPATCH w4 esc hw3).seg_SLIDE_GOT_D
  unfold segW4_SLIDE_GOT_D at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4SdConst, len_loadConst5, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8
  have hnd64 : needD < 2 ^ 64 := lt_of_lt_of_le hnd_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hshq64 : 1 <<< q < 2 ^ 64 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨s1, k1, pc1, m1, r1_8, r1⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) .x8 .x7 .x6 (by decide) (codeSlice_head c0) s0 hpc0
  obtain ⟨s2, k2, pc2, m2, r2_5, r2⟩ := ex_xor (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) .x5 .x5 .x8 (by decide) (codeSlice_head c1) s1 pc1
  have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 needD' := by
    rw [r2_5, r1 .x5 (by decide), h5, r1_8, h7, h6, bv_shl_one (by omega), bv_xor_ofNat hnd64 hshq64]
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans core0.w3.reg30)
  have h2_6 : s2.getReg .x6 = BitVec.ofNat 64 q := (r2 .x6 (by decide)).trans ((r1 .x6 (by decide)).trans h6)
  obtain ⟨s3, k3, pc3, hr3, cf3, r3⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) .x5 (by decide)
    .w4Persist 14 (w4Persist_placed 14 (by decide)) hv14 (by simpa only [W4WordKind.toRegion] using c2)
    s2 pc2 h2_29 (core0.realizes.of_mem_eq (m2.trans m1)) hacc
  obtain ⟨s4, k4, pc4, m4, r4_8, r4⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) .x8 (by decide) w4.w4SlideBeta hβ_lt c3 s3 pc3
  obtain ⟨s5, k5, pc5, m5, r5_21, r5⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) .x21 .x6 .x8 (by decide) (codeSlice_head c4) s4 pc4
  obtain ⟨s6, k6, pc6, m6, r6_21, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) .x21 .x21 (by decide) 1 (codeSlice_head c5) s5 pc5
  obtain ⟨s7, k7, pc7, m7, r7_22, r7⟩ := ex_add (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) .x22 .x21 .x8 (by decide) (codeSlice_head c6) s6 pc6
  obtain ⟨s8, k8, pc8, m8, r8_23, r8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) .x23 .x0 (by decide) 1 (codeSlice_head c7) s7 pc7
  obtain ⟨s9, k9, pc9, m9, r9⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_SLIDE_GOT_D; omega) (by unfold IDX_W4_SLIDE_CALL; omega) (codeSlice_head c8) s8 pc8
  have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 (q * w4.w4SlideBeta + 1) := by
    rw [r6_21, r5_21, r4 .x6 (by decide), r3 .x6 (by decide), h2_6, r4_8, bv_mul_ofNat, bv_add_one]
  have h7_22 : s7.getReg .x22 = BitVec.ofNat 64 ((q + 1) * w4.w4SlideBeta + 1) := by
    rw [r7_22, h6_21, r6 .x8 (by decide), r5 .x8 (by decide), r4_8, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  have hm93 : s9.mem = s3.mem := m9.trans (m8.trans (m7.trans (m6.trans (m5.trans m4))))
  have hcf9 : ControlFrame s0 s9 (bkzHeap p k a b) := fun slot hsl =>
    (congrFun hm93 _).trans ((cf3 slot hsl).trans (congrFun (m2.trans m1) _))
  exact ⟨s9, _, _, _, (((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9,
    by omega, by omega, pc9,
    core0.of_w4_step ((r9 .x29).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans
        ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans h2_29)))))))
      ((r9 .x30).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans
        ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans h2_30)))))))
      hcf9 (hr3.of_mem_eq hm93),
    by simp [h2_5], fun w hw => by simp [hw],
    (r9 .x21).trans ((r8 .x21 (by decide)).trans ((r7 .x21 (by decide)).trans h6_21)),
    (r9 .x22).trans ((r8 .x22 (by decide)).trans h7_22),
    by rw [r9 .x23, r8_23, MachineState.getReg_x0]; decide⟩

/-- Master `SLIDE_DISPATCH` theorem (`IDX_W4_SLIDE_DISPATCH`). -/
theorem blkW4_slide_dispatch_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bInit bCur : Hex.Matrix Int k k} {s0 : State}
    {dirtyP needD fuel : Nat} {dropP dropD : Nat → Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bCur s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_SLIDE_DISPATCH)
    (mInv : W4SlideMathInv w4.w4SlideBeta (w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta)
      bInit bCur dirtyP needD fuel w4.w4SlideFuel dropP dropD)
    (memInv : W4SlideMemInv w4 k bCur dirtyP needD fuel w4Live w4Cells w4Words) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    (dirtyP = 0 ∧ needD = 0 →
      ∃ t bs, Cps (w4Image w4 esc) regs4 s0 t bs bs ∧ bs ≤ 30 ∧
        t.pc = pcAt IDX_W4_PREP ∧ t.mem = s0.mem ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bCur t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words ∧
        HasW4SlideCleanD bCur w4.w4SlideBeta (w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta)) ∧
    (dirtyP ≠ 0 →
      ∃ q t st cy dirtyP' needD' w4Words',
        q < w4QP k w4.w4SlideBeta ∧ dirtyP.testBit q = true ∧
        (dirtyP.testBit 0 = true → q = 0) ∧
        Cps (w4Image w4 esc) regs4 s0 t st cy ∧ st ≤ 200 ∧ cy ≤ 210 ∧
        t.pc = pcAt IDX_W4_SLIDE_CALL ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bCur t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        dirtyP' = dirtyP ^^^ (1 <<< q) ∧
        dirtyP' < 2 ^ w4QP k w4.w4SlideBeta ∧
        needD' < 2 ^ w4QD k w4.w4SlideBeta ∧
        (∀ j, j < w4QD k w4.w4SlideBeta → needD'.testBit j = false →
          needD.testBit j = false ∧ j ≠ q ∧ j + 1 ≠ q) ∧
        w4SlidePsi k w4.w4SlideBeta dirtyP' needD' fuel + 1 ≤ w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel ∧
        W4SlideMemInv w4 k bCur dirtyP' needD' fuel w4Live w4Cells w4Words' ∧
        t.getReg .x21 = BitVec.ofNat 64 (q * w4.w4SlideBeta) ∧
        t.getReg .x22 = BitVec.ofNat 64 (min ((q + 1) * w4.w4SlideBeta) k) ∧
        t.getReg .x23 = 0#64) ∧
    (dirtyP = 0 → needD ≠ 0 →
      ∃ q t st cy needD' w4Words',
        q < w4QD k w4.w4SlideBeta ∧ needD.testBit q = true ∧
        Cps (w4Image w4 esc) regs4 s0 t st cy ∧ st ≤ 180 ∧ cy ≤ 190 ∧
        t.pc = pcAt IDX_W4_SLIDE_CALL ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bCur t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        needD' = needD ^^^ (1 <<< q) ∧
        needD' < 2 ^ w4QD k w4.w4SlideBeta ∧
        w4SlidePsi k w4.w4SlideBeta 0 needD' fuel + 1 ≤ w4SlidePsi k w4.w4SlideBeta 0 needD fuel ∧
        W4SlideMemInv w4 k bCur 0 needD' fuel w4Live w4Cells w4Words' ∧
        t.getReg .x21 = BitVec.ofNat 64 (q * w4.w4SlideBeta + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((q + 1) * w4.w4SlideBeta + 1) ∧
        t.getReg .x23 = 1#64) := by
  intro regs4
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 := w4QP_le_16 hk1024 sp.hβ_64
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  have hv13 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 13 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 13 (w4Persist_placed 13 (by decide))
  have hv14 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 14 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 14 (w4Persist_placed 14 (by decide))
  have sl := w4Segs_SLIDE_DISPATCH w4 esc hw3
  have hd0 := sl.seg_SLIDE_DISPATCH; unfold segW4_SLIDE_DISPATCH at hd0
  obtain ⟨a0, h⟩ := codeSlice_w4Seq_cons hd0; obtain ⟨a1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, Nat.add_assoc] at a1 a2 a3
  have hcd := sl.seg_SLIDE_CHK_D; unfold segW4_SLIDE_CHK_D at hcd
  obtain ⟨d0, h⟩ := codeSlice_w4Seq_cons hcd; obtain ⟨d1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, Nat.add_assoc] at d1 d2 d3
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_DISPATCH; omega)
    .x5 (by decide) .w4Persist 13 (w4Persist_placed 13 (by decide)) hv13 (by simpa only [W4WordKind.toRegion] using a0)
    s0 hpc0 core0.w3.reg29 core0.realizes hacc
  obtain ⟨s2, bs2, k2, hbs2, pc2, m2, r2⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_SLIDE_DISPATCH; omega)
    (by unfold IDX_W4_SLIDE_CHK_D; omega) .x5 .x0 (codeSlice_head a1) (codeSlice_head (codeSlice_tail a1)) s1 pc1
  have h1_5 : s1.getReg .x5 = BitVec.ofNat 64 dirtyP := r1_5.trans memInv.dirtyP_eq
  have hm2 : s2.mem = s0.mem := m2.trans m1
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r2 .x29).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29)
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (r2 .x30).trans ((r1 .x30 (by decide) (by decide)).trans core0.w3.reg30)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hdp0, hnd0⟩
    have heq0 : s1.getReg .x5 = s1.getReg .x0 := by rw [h1_5, hdp0, MachineState.getReg_x0]
    rw [ite_eq_right (not_not.mpr heq0)] at pc2
    obtain ⟨s3, k3, pc3, m3, r3_5, r3⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_CHK_D; omega)
      .x5 (by decide) .w4Persist 14 (w4Persist_placed 14 (by decide)) hv14 (by simpa only [W4WordKind.toRegion] using d0)
      s2 pc2 h2_29 (core0.realizes.of_mem_eq hm2) hacc
    obtain ⟨s4, bs4, k4, hbs4, pc4, m4, r4⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_SLIDE_CHK_D; omega)
      (by unfold IDX_W4_SLIDE_CHK_TAIL; omega) .x5 .x0 (codeSlice_head d1) (codeSlice_head (codeSlice_tail d1)) s3 pc3
    have heqD0 : s3.getReg .x5 = s3.getReg .x0 := by rw [r3_5, memInv.needD_eq, hnd0, MachineState.getReg_x0]
    rw [ite_eq_right (not_not.mpr heqD0)] at pc4
    have hct := sl.seg_SLIDE_CHK_TAIL; unfold segW4_SLIDE_CHK_TAIL at hct
    obtain ⟨s5, k5, pc5, m5, r5⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_SLIDE_CHK_TAIL; omega)
      (by unfold IDX_W4_PREP; omega) (codeSlice_head hct) s4 pc4
    have hm5 : s5.mem = s0.mem := m5.trans (m4.trans (m3.trans hm2))
    subst hdp0; subst hnd0
    exact ⟨s5, _, (((k1.trans k2).trans k3).trans k4).trans k5, by omega, pc5, hm5,
      core0.of_w4_step ((r5 .x29).trans ((r4 .x29).trans ((r3 .x29 (by decide) (by decide)).trans h2_29)))
        ((r5 .x30).trans ((r4 .x30).trans ((r3 .x30 (by decide) (by decide)).trans h2_30)))
        (CellControl64.of_memory hm5) (core0.realizes.of_mem_eq hm5),
      w4SlideMathInv_to_hasW4SlideCleanD mInv⟩
  · intro hdp_ne
    have hdp_lt16 : dirtyP < 2 ^ 16 := lt_of_lt_of_le mInv.dirtyP_lt (Nat.pow_le_pow_right (by decide) hqp16)
    have hne0 : s1.getReg .x5 ≠ s1.getReg .x0 := by
      rw [h1_5, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : dirtyP < 2 ^ 64)] at this; exact hdp_ne this
    rw [ite_eq_left hne0] at pc2
    obtain ⟨s3, k3, pc3, m3, r3_6, r3⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_DISPATCH; omega) .x6 .x0 (by decide) 0 (codeSlice_head a2) s2 pc2
    obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_DISPATCH; omega) .x7 .x0 (by decide) 1 (codeSlice_head a3) s3 pc3
    have hex : ∃ i, 0 ≤ i ∧ i < 0 + 16 ∧ dirtyP.testBit i = true := by
      obtain ⟨i, hi, ht⟩ := nonzero_has_testBit mInv.dirtyP_lt hdp_ne; exact ⟨i, Nat.zero_le _, by omega, ht⟩
    have hfp_seg := sl.seg_SLIDE_FIND_P; unfold segW4_SLIDE_FIND_P at hfp_seg
    obtain ⟨s5, st5, q, k5, hst5, _, _, hqbit, hqmin, pc5, m5, r5_6, r5⟩ :=
      slide_find_bit_at (regions := regs4) (findIdx := IDX_W4_SLIDE_FIND_P) (gotIdx := IDX_W4_SLIDE_GOT_P)
        (by unfold IDX_W4_SLIDE_FIND_P; decide) (by unfold IDX_W4_SLIDE_GOT_P; decide)
        (by simpa only [IDX_W4_SLIDE_FIND_P] using hfp_seg) 16 0 dirtyP s4 hdp_lt16 le_rfl hex
        (fun _ h => by omega) (by simpa only [IDX_W4_SLIDE_DISPATCH, IDX_W4_SLIDE_FIND_P] using pc4)
        ((r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans ((r2 .x5).trans h1_5)))
        ((r4 .x6 (by decide)).trans (by rw [r3_6, MachineState.getReg_x0]; decide))
        (by rw [r4_7, MachineState.getReg_x0]; decide)
    have hq_lt : q < w4QP k w4.w4SlideBeta := testBit_lt_of_lt_pow mInv.dirtyP_lt hqbit
    have hm5 : s5.mem = s0.mem := m5.trans (m4.trans (m3.trans hm2))
    have core5 := core0.of_w4_step
      ((r5 .x29 (by decide) (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans h2_29)))
      ((r5 .x30 (by decide) (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans h2_30)))
      (CellControl64.of_memory hm5) (core0.realizes.of_mem_eq hm5)
    obtain ⟨s6, st6, cy6, w4W6, k6, hst6, hcy6, pc6, core6, h6_13, h6_14, h6_oth, h6_21, h6_22, h6_23⟩ :=
      slide_got_p_at hs sp hk2 hkp hp core5 pc5 mInv.dirtyP_lt mInv.needD_lt hq_lt
        ((r5 .x5 (by decide) (by decide)).trans ((r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans ((r2 .x5).trans h1_5))))
        r5_6 ((r5 .x7 (by decide) (by decide)).trans (by rw [r4_7, MachineState.getReg_x0]; decide))
        memInv.needD_eq memInv.qd_eq
    set dirtyP' := dirtyP ^^^ (1 <<< q)
    set needD1 := if q = 0 then needD else needD ||| (1 <<< (q - 1))
    set needD' := if q < w4QD k w4.w4SlideBeta then needD1 ||| (1 <<< q) else needD1
    have hq_sub_lt : q ≠ 0 → q - 1 < w4QD k w4.w4SlideBeta := fun hq0 => by
      have h1 := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hq_lt
      rw [lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega), show q - 1 + 1 = q by omega]; omega
    have hnd1_lt : needD1 < 2 ^ w4QD k w4.w4SlideBeta := by
      dsimp only [needD1]; split_ifs with hq0
      · exact mInv.needD_lt
      · exact nat_or_pow2_lt mInv.needD_lt (hq_sub_lt hq0)
    have hnd'_lt : needD' < 2 ^ w4QD k w4.w4SlideBeta := by
      dsimp only [needD']; split_ifs with hqd
      · exact nat_or_pow2_lt hnd1_lt hqd
      · exact hnd1_lt
    have hpsi : w4SlidePsi k w4.w4SlideBeta dirtyP' needD' fuel + 1 ≤ w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel := by
      unfold w4SlidePsi
      have hcP := maskCard_clearBit hq_lt hqbit
      have hcD1 : maskCard (w4QD k w4.w4SlideBeta) needD1 ≤ maskCard (w4QD k w4.w4SlideBeta) needD + 1 := by
        dsimp only [needD1]; split_ifs with hq0
        · omega
        · exact maskCard_setBit_le (hq_sub_lt hq0)
      have hcD2 : maskCard (w4QD k w4.w4SlideBeta) needD' ≤ maskCard (w4QD k w4.w4SlideBeta) needD1 + 1 := by
        dsimp only [needD']; split_ifs with hqd
        · exact maskCard_setBit_le hqd
        · omega
      dsimp only [dirtyP']; omega
    have hnd'_false : ∀ j, j < w4QD k w4.w4SlideBeta → needD'.testBit j = false →
        needD.testBit j = false ∧ j ≠ q ∧ j + 1 ≠ q := by
      intro j hj hbf
      have h1 : needD1.testBit j = false ∧ j ≠ q := by
        dsimp only [needD'] at hbf; split_ifs at hbf with hqd
        · have ⟨ha, hb⟩ := testBit_or_eq_false hbf
          rw [testBit_one_shiftLeft] at hb
          exact ⟨ha, of_decide_eq_false hb⟩
        · exact ⟨hbf, by omega⟩
      refine ⟨?_, h1.2, ?_⟩
      · dsimp only [needD1] at h1; split_ifs at h1 with hq0
        · exact h1.1
        · exact (testBit_or_eq_false h1.1).1
      · intro heq; have hq0 : q ≠ 0 := by omega
        have h11 := h1.1; dsimp only [needD1] at h11; rw [ite_eq_right hq0] at h11
        have hb := (testBit_or_eq_false h11).2; rw [testBit_one_shiftLeft] at hb
        have : j = q - 1 := by omega
        simp [this] at hb
    refine ⟨q, s6, _, _, dirtyP', needD', w4W6, hq_lt, hqbit,
      (fun h0 => by by_contra hne; have := hqmin 0 (by omega); rw [h0] at this; cases this),
      ((((k1.trans k2).trans k3).trans k4).trans k5).trans k6, by omega, by omega, pc6, core6,
      rfl, nat_xor_pow2_lt mInv.dirtyP_lt hq_lt, hnd'_lt, hnd'_false, hpsi,
      ⟨hk2, memInv.hβ1, (h6_oth _ (by decide) (by decide)).trans memInv.state1,
        (h6_oth _ (by decide) (by decide)).trans memInv.fuel_eq, h6_13, h6_14,
        (h6_oth _ (by decide) (by decide)).trans memInv.qp_eq,
        (h6_oth _ (by decide) (by decide)).trans memInv.qd_eq,
        memInv.savedP_live, memInv.savedP_val, memInv.savedD_live, memInv.savedD_val⟩,
      h6_21, h6_22, h6_23⟩
  · intro hdp0 hnd_ne
    have hnd_lt16 : needD < 2 ^ 16 := lt_of_lt_of_le mInv.needD_lt (Nat.pow_le_pow_right (by decide) hqd16)
    have heq0 : s1.getReg .x5 = s1.getReg .x0 := by rw [h1_5, hdp0, MachineState.getReg_x0]
    rw [ite_eq_right (not_not.mpr heq0)] at pc2
    obtain ⟨s3, k3, pc3, m3, r3_5, r3⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_CHK_D; omega)
      .x5 (by decide) .w4Persist 14 (w4Persist_placed 14 (by decide)) hv14 (by simpa only [W4WordKind.toRegion] using d0)
      s2 pc2 h2_29 (core0.realizes.of_mem_eq hm2) hacc
    obtain ⟨s4, bs4, k4, hbs4, pc4, m4, r4⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_SLIDE_CHK_D; omega)
      (by unfold IDX_W4_SLIDE_CHK_TAIL; omega) .x5 .x0 (codeSlice_head d1) (codeSlice_head (codeSlice_tail d1)) s3 pc3
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 needD := r3_5.trans memInv.needD_eq
    have hneD : s3.getReg .x5 ≠ s3.getReg .x0 := by
      rw [h3_5, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : needD < 2 ^ 64)] at this; exact hnd_ne this
    rw [ite_eq_left hneD] at pc4
    obtain ⟨s5, k5, pc5, m5, r5_6, r5⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_CHK_D; omega) .x6 .x0 (by decide) 0 (codeSlice_head d2) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_7, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_CHK_D; omega) .x7 .x0 (by decide) 1 (codeSlice_head d3) s5 pc5
    have hex : ∃ i, 0 ≤ i ∧ i < 0 + 16 ∧ needD.testBit i = true := by
      obtain ⟨i, hi, ht⟩ := nonzero_has_testBit mInv.needD_lt hnd_ne; exact ⟨i, Nat.zero_le _, by omega, ht⟩
    have hfd_seg := sl.seg_SLIDE_FIND_D; unfold segW4_SLIDE_FIND_D at hfd_seg
    obtain ⟨s7, st7, q, k7, hst7, _, _, hqbit, _, pc7, m7, r7_6, r7⟩ :=
      slide_find_bit_at (regions := regs4) (findIdx := IDX_W4_SLIDE_FIND_D) (gotIdx := IDX_W4_SLIDE_GOT_D)
        (by unfold IDX_W4_SLIDE_FIND_D; decide) (by unfold IDX_W4_SLIDE_GOT_D; decide)
        (by simpa only [IDX_W4_SLIDE_FIND_D] using hfd_seg) 16 0 needD s6 hnd_lt16 le_rfl hex
        (fun _ h => by omega) (by simpa only [IDX_W4_SLIDE_CHK_D, IDX_W4_SLIDE_FIND_D] using pc6)
        ((r6 .x5 (by decide)).trans ((r5 .x5 (by decide)).trans ((r4 .x5).trans h3_5)))
        ((r6 .x6 (by decide)).trans (by rw [r5_6, MachineState.getReg_x0]; decide))
        (by rw [r6_7, MachineState.getReg_x0]; decide)
    have hq_lt : q < w4QD k w4.w4SlideBeta := testBit_lt_of_lt_pow mInv.needD_lt hqbit
    have hm7 : s7.mem = s0.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans hm2))))
    have core7 := core0.of_w4_step
      ((r7 .x29 (by decide) (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29).trans ((r3 .x29 (by decide) (by decide)).trans h2_29)))))
      ((r7 .x30 (by decide) (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30).trans ((r3 .x30 (by decide) (by decide)).trans h2_30)))))
      (CellControl64.of_memory hm7) (core0.realizes.of_mem_eq hm7)
    obtain ⟨s8, st8, cy8, w4W8, k8, hst8, hcy8, pc8, core8, h8_14, h8_oth, h8_21, h8_22, h8_23⟩ :=
      slide_got_d_at hs sp hk2 hkp hp core7 pc7 mInv.needD_lt hq_lt
        ((r7 .x5 (by decide) (by decide)).trans ((r6 .x5 (by decide)).trans ((r5 .x5 (by decide)).trans ((r4 .x5).trans h3_5))))
        r7_6 ((r7 .x7 (by decide) (by decide)).trans (by rw [r6_7, MachineState.getReg_x0]; decide))
    set needD' := needD ^^^ (1 <<< q)
    have hpsi : w4SlidePsi k w4.w4SlideBeta 0 needD' fuel + 1 ≤ w4SlidePsi k w4.w4SlideBeta 0 needD fuel := by
      unfold w4SlidePsi; dsimp only [needD']; have := maskCard_clearBit hq_lt hqbit; omega
    subst hdp0
    refine ⟨q, s8, _, _, needD', w4W8, hq_lt, hqbit,
      ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8, by omega, by omega, pc8, core8,
      rfl, nat_xor_pow2_lt mInv.needD_lt hq_lt, hpsi,
      ⟨hk2, memInv.hβ1, (h8_oth _ (by decide)).trans memInv.state1,
        (h8_oth _ (by decide)).trans memInv.fuel_eq, (h8_oth _ (by decide)).trans memInv.dirtyP_eq,
        h8_14, (h8_oth _ (by decide)).trans memInv.qp_eq, (h8_oth _ (by decide)).trans memInv.qd_eq,
        memInv.savedP_live, memInv.savedP_val, memInv.savedD_live, memInv.savedD_val⟩,
      h8_21, h8_22, h8_23⟩

/-! ## Section 4: `SLIDE_AFTER_CALL` Scan Execution (`blkW4_slide_after_call_at`) -/

private theorem slide_scan_p_body_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bInit b0 b1 : Hex.Matrix Int k k}
    (hsodP : ∀ j (hj : j < w4QP k w4.w4SlideBeta),
      SpanOrDrop99 b0 b1 (j * w4.w4SlideBeta + 1) (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega))
    (j dirtyP needD fuel : Nat) (hj : j < w4QP k w4.w4SlideBeta)
    (hdp_lt : dirtyP < 2 ^ w4QP k w4.w4SlideBeta) (hnd_lt : needD < 2 ^ w4QD k w4.w4SlideBeta)
    (hfuel_lt : fuel ≤ w4.w4SlideFuel)
    (dropP dropD : Nat → Nat)
    (hdropP_det : ∀ i (hi : i < w4QP k w4.w4SlideBeta),
      100 ^ dropP i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
      99 ^ dropP i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega))
    (hdropP0_j : 100 ^ dropP j * Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega) ≤
      99 ^ dropP j * Hex.GramSchmidt.Int.gramDet bInit (j * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega))
    (hfuel_eq : fuel + 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) +
      7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i) = w4.w4SlideFuel)
    {s : State} {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 s
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc : s.pc = pcAt IDX_W4_SLIDE_SCAN_P)
    (hZ : w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 j)
    (hW4 : w4Words ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel)
    (hW13 : w4Words ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP)
    (hW14 : w4Words ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD)
    (hW15 : w4Words ⟨.w4Persist, 15⟩ = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta))
    (hW29 : w4Words ⟨.w4Persist, 29⟩ = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta))
    (hSavedLive : w4Live ⟨.w4SavedDet, j⟩)
    (hSavedVal : w4Cells ⟨.w4SavedDet, j⟩ = Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1)
      (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega))
    (hposB0 : 0 < Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1)
      (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    (∃ t st cy dirtyP' needD' fuel', ∃ (dropP' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s t st cy ∧
      st ≤ 230 + 18 * w4.bkzCfg.capC ∧ cy ≤ 240 + 18 * w4.bkzCfg.capC ∧
      t.pc = pcAt IDX_W4_SLIDE_SCAN_P ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      dirtyP' < 2 ^ w4QP k w4.w4SlideBeta ∧ needD' < 2 ^ w4QD k w4.w4SlideBeta ∧ fuel' ≤ fuel ∧
      w4SlidePsi k w4.w4SlideBeta dirtyP' needD' fuel' ≤ w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel ∧
      w4Words' ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 (j + 1) ∧
      w4Words' ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel' ∧
      w4Words' ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP' ∧
      w4Words' ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD' ∧
      (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 0⟩ → w ≠ ⟨.w4Persist, 4⟩ → w ≠ ⟨.w4Persist, 13⟩ → w ≠ ⟨.w4Persist, 14⟩ → w4Words' w = w4Words w) ∧
      w4Live' ⟨.w4SavedDet, j⟩ ∧
      w4Cells' ⟨.w4SavedDet, j⟩ = Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega) ∧
      (∀ c : W4Cell, c ≠ ⟨.w4SavedDet, j⟩ → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
      (∀ i, i < w4QP k w4.w4SlideBeta → dirtyP'.testBit i = false →
        dirtyP.testBit i = false ∧ (i = j → Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega) =
          Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega))) ∧
      (∀ i, i < w4QD k w4.w4SlideBeta → needD'.testBit i = false →
        needD.testBit i = false ∧ ((i = j ∨ i + 1 = j) → Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega) =
          Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega))) ∧
      (∀ i, i ≠ j → dropP' i = dropP i) ∧
      (∀ i (hi : i < w4QP k w4.w4SlideBeta),
        100 ^ dropP' i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropP' i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
      fuel' + 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP' i) +
        7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i) = w4.w4SlideFuel) ∨
    (∃ t st cy, ∃ (dropP' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s t st cy ∧
      st ≤ 230 + 18 * w4.bkzCfg.capC ∧ cy ≤ 240 + 18 * w4.bkzCfg.capC ∧
      t.pc = pcAt IDX_W4_ESCAPE ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      (∀ i (hi : i < w4QP k w4.w4SlideBeta),
        100 ^ dropP' i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropP' i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
      w4.w4SlideFuel < 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP' i) +
        7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i)) := by
  intro regs4
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 := w4QP_le_16 hk1024 sp.hβ_64
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  have hβ_lt : w4.w4SlideBeta < 2 ^ 33 := by
    have := sp.hβ_le_cfg; have := hs.cfg_valid.2.2.2.1; have := hs.cfg_valid.2.1; omega
  have hj_k : j * w4.w4SlideBeta + 1 < k := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  have hvP : ∀ i < 32, W4WordKind.w4Persist.toRegion.base w4 + 8 * i < 2 ^ 44 := fun i hi =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) i (w4Persist_placed i hi)
  have hSDb := hs.w4SavedDet_base16_lt_44
  obtain ⟨_, _, hDetAll⟩ := core.det_info hs (by omega) hkp hp hinput
  obtain ⟨hDetVal, hDetPos, hDetUse⟩ := hDetAll (j * w4.w4SlideBeta + 1) (by omega)
  have sl := w4Segs_SLIDE_DISPATCH w4 esc hw3
  have hsp := sl.seg_SLIDE_SCAN_P; unfold segW4_SLIDE_SCAN_P at hsp
  obtain ⟨p0, h⟩ := codeSlice_w4Seq_cons hsp; obtain ⟨p1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p17, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p18, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p19, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p20, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p21, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨p22, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p23, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst5,
    len_loadCellPtrReg, Nat.add_assoc] at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23
  have hnp := sl.seg_SLIDE_SP_NO_PREV; unfold segW4_SLIDE_SP_NO_PREV at hnp
  obtain ⟨np0, h⟩ := codeSlice_w4Seq_cons hnp; obtain ⟨np1, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨np2, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at np1 np2
  have hnc := sl.seg_SLIDE_SP_NO_CUR; unfold segW4_SLIDE_SP_NO_CUR at hnc
  obtain ⟨nc0, h⟩ := codeSlice_w4Seq_cons hnc; obtain ⟨nc1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nc2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nc3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nc4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nc5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at nc1 nc2 nc3 nc4 nc5
  have hnx := sl.seg_SLIDE_SCAN_P_NEXT; unfold segW4_SLIDE_SCAN_P_NEXT at hnx
  obtain ⟨nx0, h⟩ := codeSlice_w4Seq_cons hnx; obtain ⟨nx1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nx2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nx3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at nx1 nx2 nx3
  -- Helper for `SLIDE_SCAN_P_NEXT` (20 cycles):
  have hNext : ∀ (sN : State) (w4LN : W4Cell → Prop) (w4CN : W4Cell → Int) (w4WN : W4Word → Word),
      sN.pc = pcAt IDX_W4_SLIDE_SCAN_P_NEXT →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 sN
        live w3Live w4LN cells w3Cells w4CN words w3Words w4WN →
      w4WN ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 j →
      ∃ t, Cps (w4Image w4 esc) regs4 sN t 20 20 ∧ t.pc = pcAt IDX_W4_SLIDE_SCAN_P ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
          live w3Live w4LN cells w3Cells w4CN words w3Words
          (fun x => if x = ⟨.w4ZRaw, 0⟩ then BitVec.ofNat 64 (j + 1) else w4WN x) := by
    intro sN w4LN w4CN w4WN pcN coreN hZN
    obtain ⟨n1, kn1, pcn1, mn1, rn1_5, rn1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P_NEXT; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using nx0)
      sN pcN coreN.w3.reg29 coreN.realizes hacc
    obtain ⟨n2, kn2, pcn2, mn2, rn2_5, rn2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P_NEXT; omega) .x5 .x5 (by decide) 1 (codeSlice_head nx1) n1 pcn1
    have hn2_5 : n2.getReg .x5 = BitVec.ofNat 64 (j + 1) := by rw [rn2_5, rn1_5, hZN, bv_add_one]
    have hn2_29 : n2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (rn2 .x29 (by decide)).trans ((rn1 .x29 (by decide) (by decide)).trans coreN.w3.reg29)
    have hn2_30 : n2.getReg .x30 = BitVec.ofNat 64 k := (rn2 .x30 (by decide)).trans ((rn1 .x30 (by decide) (by decide)).trans coreN.w3.reg30)
    obtain ⟨n3, kn3, pcn3, hrn3, cfn3, rn3⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P_NEXT; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using nx2)
      n2 pcn2 hn2_29 (coreN.realizes.of_mem_eq (mn2.trans mn1)) hacc
    rw [hn2_5] at hrn3
    obtain ⟨n4, kn4, pcn4, mn4, rn4⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P_NEXT; omega)
      (by unfold IDX_W4_SLIDE_SCAN_P; omega) (codeSlice_head nx3) n3 pcn3
    have hcf4 : ControlFrame sN n4 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun mn4 _).trans ((cfn3 slot hsl).trans (congrFun (mn2.trans mn1) _))
    exact ⟨n4, ((kn1.trans kn2).trans kn3).trans kn4, pcn4,
      coreN.of_w4_step ((rn4 .x29).trans ((rn3 .x29 (by decide)).trans hn2_29))
        ((rn4 .x30).trans ((rn3 .x30 (by decide)).trans hn2_30)) hcf4 (hrn3.of_mem_eq mn4)⟩
  -- Execute `p0..p9` (load `j`, `Q_P`, pointers, call `CELL_EQ_SUB`, branch on `x10`):
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
    .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using p0)
    s hpc core.w3.reg29 core.realizes hacc
  obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
    .x6 (by decide) .w4Persist 15 (w4Persist_placed 15 (by decide)) (hvP 15 (by decide)) (by simpa only [W4WordKind.toRegion] using p1)
    s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
  obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
    (by unfold IDX_W4_SLIDE_SCAN_D_INIT; omega) .x5 .x6 (codeSlice_head p2) (codeSlice_head (codeSlice_tail p2)) s2 pc2
  have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
    rw [r2 .x5 (by decide) (by decide), r1_5, hZ, r2_6, hW15, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hj
  rw [ite_eq_left hlt] at pc3
  have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 j := (r3 .x5).trans ((r2 .x5 (by decide) (by decide)).trans (r1_5.trans hZ))
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
    (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
  obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x7 (by decide) w4.w4SlideBeta hβ_lt p3 s3 pc3
  obtain ⟨s5, k5, pc5, m5, r5_7, r5⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x7 .x5 .x7 (by decide) (codeSlice_head p4) s4 pc4
  obtain ⟨s6, k6, pc6, m6, r6_7, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x7 .x7 (by decide) 1 (codeSlice_head p5) s5 pc5
  have h6_7 : s6.getReg .x7 = BitVec.ofNat 64 (j * w4.w4SlideBeta + 1) := by
    rw [r6_7, r5_7, r4 .x5 (by decide), h3_5, r4_7, bv_mul_ofNat, bv_add_one]
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29))
  have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30))
  have h6_5 : s6.getReg .x5 = BitVec.ofNat 64 j := (r6 .x5 (by decide)).trans ((r5 .x5 (by decide)).trans ((r4 .x5 (by decide)).trans h3_5))
  obtain ⟨s7, k7, pc7, m7, r7_18, r7⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
    .x18 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride
    (by decide) (by decide) p6 s6 pc6 h6_29 h6_7
  obtain ⟨s8, k8, pc8, m8, r8_19, r8⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
    .x19 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4)
    hSDb.1 hSDb.2 p7 s7 pc7 ((r7 .x29 (by decide) (by decide)).trans h6_29) ((r7 .x5 (by decide) (by decide)).trans h6_5)
  obtain ⟨s9, k9, pc9, m9, r9_1, r9⟩ := ex_jal_x1 (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
    (by unfold IDX_W4_CELL_EQ_SUB; omega) (codeSlice_head p8) s8 pc8
  have hm90 : s9.mem = s.mem := m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))))
  let srcC : W4AnyCell := W4AnyCell.ofBase ⟨.determinant, j * w4.w4SlideBeta + 1⟩
  let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4SavedDet, j⟩
  have h9_18 : s9.getReg .x18 = srcC.pointer w4 (bkzHeap p k a b) :=
    (r9 .x18 (by decide)).trans ((r8 .x18 (by decide) (by decide)).trans (r7_18.trans (det_ptr_eq w4 _ _)))
  have h9_19 : s9.getReg .x19 = dstC.pointer w4 (bkzHeap p k a b) := (r9 .x19 (by decide)).trans (r8_19.trans (savedDet_ptr_eq w4 _ _))
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r9 .x29 (by decide)).trans ((r8 .x29 (by decide) (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h6_29))
  have h9_30 : s9.getReg .x30 = BitVec.ofNat 64 k :=
    (r9 .x30 (by decide)).trans ((r8 .x30 (by decide) (by decide)).trans ((r7 .x30 (by decide) (by decide)).trans h6_30))
  obtain ⟨s10, st10, k10, hst10, pc10, m10, r10_10, r10⟩ := sub_cell_eq_at (regions := regs4) hw3 (by unfold IDX_W4_SLIDE_SCAN_P; omega)
    s9 pc9 r9_1 (core.realizes.of_mem_eq hm90) hacc srcC dstC (detCell_placed _ (by omega)) trivial
    (w4SavedDet_placed j (by omega)) hSavedLive hDetPos (by change 0 < w4Cells ⟨.w4SavedDet, j⟩; rw [hSavedVal]; exact_mod_cast hposB0)
    (by change Kind.determinant.capacity < 2 ^ 60; decide) h9_18 h9_19
  have huse9 : Digit32Cell.usedLength s9 (srcC.pointer w4 (bkzHeap p k a b)) ≤ w4.bkzCfg.capC := by
    simpa only [Digit32Cell.usedLength, MachineState.getMem, hm90] using hDetUse
  obtain ⟨s11, bs11, k11, hbs11, pc11, m11, r11⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
    (by unfold IDX_W4_SLIDE_SCAN_P_NEXT; omega) .x10 .x0 (codeSlice_head p9) (codeSlice_head (codeSlice_tail p9)) s10 pc10
  have hm110 : s11.mem = s.mem := m11.trans (m10.trans hm90)
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r11 .x29).trans ((r10 .x29 (by decide)).trans h9_29)
  have h11_30 : s11.getReg .x30 = BitVec.ofNat 64 k := (r11 .x30).trans ((r10 .x30 (by decide)).trans h9_30)
  have hcTo11 := (((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11
  have hval_iff : w4CellVal cells w3Cells w4Cells srcC = w4CellVal cells w3Cells w4Cells dstC ↔
      Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta + 1) (by omega) =
        Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1) (by omega) := by
    change cells (.base ⟨.determinant, j * w4.w4SlideBeta + 1⟩) = w4Cells ⟨.w4SavedDet, j⟩ ↔ _
    rw [hDetVal, hSavedVal]; exact Int.ofNat_inj
  by_cases hdet_eq : Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta + 1) (by omega) =
      Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1) (by omega)
  · -- Unchanged: `x10 = 1 → IDX_W4_SLIDE_SCAN_P_NEXT`
    left
    have hne0 : s10.getReg .x10 ≠ s10.getReg .x0 := by rw [r10_10, ite_eq_left (hval_iff.mpr hdet_eq), MachineState.getReg_x0]; decide
    rw [ite_eq_right hne0] at pc11
    have core11 := core.of_w4_step h11_29 h11_30 (CellControl64.of_memory hm110) (core.realizes.of_mem_eq hm110)
    obtain ⟨sN, kN, pcN, coreN⟩ := hNext s11 w4Live w4Cells w4Words pc11 core11 hZ
    exact ⟨sN, _, _, dirtyP, needD, fuel, dropP, w4Live, w4Cells, _, hcTo11.trans kN, by omega, by omega, pcN, coreN,
      hdp_lt, hnd_lt, le_rfl, le_rfl, by simp, by simp [hW4], by simp [hW13], by simp [hW14],
      fun w h0 _ _ _ => by simp [h0], hSavedLive, by rw [hSavedVal, hdet_eq], fun _ _ => ⟨id, rfl⟩,
      fun _ _ h => ⟨h, fun _ => hdet_eq⟩, fun _ _ h => ⟨h, fun _ => hdet_eq⟩, fun _ _ => rfl, hdropP_det, hfuel_eq⟩
  · -- Changed: `x10 = 0`, copy `srcC → dstC`, set dirty bits, check `fuel < 5 → ESCAPE` else `fuel -= 5`
    have heq0 : s10.getReg .x10 = s10.getReg .x0 := by
      rw [r10_10, ite_eq_right (fun h => hdet_eq (hval_iff.mp h)), MachineState.getReg_x0]
    rw [ite_eq_left heq0] at pc11
    have hstrict_drop : 100 * Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta + 1) (by omega) ≤
        99 * Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1) (by omega) := by
      rcases hsodP j hj with ⟨h, _⟩ | h
      · exact absurd h hdet_eq
      · exact h.le
    let dropP' : Nat → Nat := fun i => if i = j then dropP i + 1 else dropP i
    have hdropP'_det : ∀ i (hi : i < w4QP k w4.w4SlideBeta),
        100 ^ dropP' i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropP' i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) := by
      intro i hi; dsimp only [dropP']; split_ifs with hij
      · subst hij
        calc 100 ^ (dropP i + 1) * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1) (by omega)
            = 100 ^ dropP i * (100 * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1) (by omega)) := by rw [pow_succ]; ring
          _ ≤ 100 ^ dropP i * (99 * Hex.GramSchmidt.Int.gramDet b0 (i * w4.w4SlideBeta + 1) (by omega)) := Nat.mul_le_mul_left _ hstrict_drop
          _ = 99 * (100 ^ dropP i * Hex.GramSchmidt.Int.gramDet b0 (i * w4.w4SlideBeta + 1) (by omega)) := by ring
          _ ≤ 99 * (99 ^ dropP i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1) (by omega)) := Nat.mul_le_mul_left _ hdropP0_j
          _ = 99 ^ (dropP i + 1) * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1) (by omega) := by rw [pow_succ]; ring
      · exact hdropP_det i hi
    have hsum_inc : (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP' i) =
        (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) + 1 := sum_range_inc_at hj dropP
    -- Copy `srcC → dstC`:
    obtain ⟨s12, k12, pc12, m12, r12_20, r12⟩ := ex_add (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x20 .x19 .x0 (by decide) (codeSlice_head p10) s11 pc11
    have h12_18 : s12.getReg .x18 = srcC.pointer w4 (bkzHeap p k a b) :=
      (r12 .x18 (by decide)).trans ((r11 .x18).trans ((r10 .x18 (by decide)).trans h9_18))
    have h12_20 : s12.getReg .x20 = dstC.pointer w4 (bkzHeap p k a b) := by
      rw [r12_20, r11 .x19, r10 .x19 (by decide), h9_19, MachineState.getReg_x0, BitVec.add_zero]
    have hm120 : s12.mem = s.mem := m12.trans hm110
    set cnt := Digit32Cell.usedLength s12 (srcC.pointer w4 (bkzHeap p k a b))
    have hcnt_le : cnt ≤ w4.bkzCfg.capC := by simpa only [cnt, Digit32Cell.usedLength, MachineState.getMem, hm120] using hDetUse
    obtain ⟨s13, cr13, _⟩ := w4_call_copy (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
      (by unfold IDX_W4_SLIDE_SCAN_P; omega) (codeSlice_head p11) s12 pc12 (core.realizes.of_mem_eq hm120) hacc
      srcC dstC (detCell_placed _ (by omega)) trivial (w4SavedDet_placed j (by omega))
      (by intro h; dsimp only [dstC, srcC, W4AnyCell.ofW4, W4AnyCell.ofBase] at h; cases h)
      h12_18 h12_20 cnt rfl hcnt_le
    have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (cr13.registers .x29 (by decide)).trans ((r12 .x29 (by decide)).trans h11_29)
    have h13_30 : s13.getReg .x30 = BitVec.ofNat 64 k := (cr13.registers .x30 (by decide)).trans ((r12 .x30 (by decide)).trans h11_30)
    -- Update `dirtyP` (`|= 1 << j`) and `needD` (`|= 1 << (j-1)` if `j≠0`, `|= 1 << j` if `j<Q_D`):
    have hdp64 : dirtyP < 2 ^ 64 := lt_of_lt_of_le hdp_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hnd64 : needD < 2 ^ 64 := lt_of_lt_of_le hnd_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hshj64 : 1 <<< j < 2 ^ 64 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    set dirtyP' := dirtyP ||| (1 <<< j)
    set needD1 := if j = 0 then needD else needD ||| (1 <<< (j - 1))
    set needD' := if j < w4QD k w4.w4SlideBeta then needD1 ||| (1 <<< j) else needD1
    have hp12' := p12
    simp only [show W4Region.w4ZRaw.base w4 + 0 = W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 by simp [W4WordKind.toRegion]] at hp12'
    obtain ⟨s14, k14, pc14, m14, r14_5, r14⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 hp12'
      s13 (by rw [cr13.pc]; exact congrArg pcAt (by omega)) h13_29 cr13.realizes hacc
    obtain ⟨s15, k15, pc15, m15, r15_7, r15⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x7 .x0 (by decide) 1 (codeSlice_head p13) s14 pc14
    obtain ⟨s16, k16, pc16, m16, r16_8, r16⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      .x8 (by decide) .w4Persist 13 (w4Persist_placed 13 (by decide)) (hvP 13 (by decide)) (by simpa only [W4WordKind.toRegion] using p14)
      s15 pc15 ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide) (by decide)).trans h13_29)) (cr13.realizes.of_mem_eq (m15.trans m14)) hacc
    obtain ⟨s17, k17, pc17, m17, r17_9, r17⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x9 .x7 .x5 (by decide) (codeSlice_head p15) s16 pc16
    obtain ⟨s18, k18, pc18, m18, r18_8, r18⟩ := ex_or (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x8 .x8 .x9 (by decide) (codeSlice_head p16) s17 pc17
    have h16_5 : s16.getReg .x5 = BitVec.ofNat 64 j := (r16 .x5 (by decide) (by decide)).trans ((r15 .x5 (by decide)).trans (r14_5.trans hZ))
    have h16_7 : s16.getReg .x7 = 1#64 := (r16 .x7 (by decide) (by decide)).trans (by rw [r15_7, MachineState.getReg_x0]; decide)
    have h18_8 : s18.getReg .x8 = BitVec.ofNat 64 dirtyP' := by
      rw [r18_8, r17 .x8 (by decide), r16_8, hW13, r17_9, h16_7, h16_5, bv_shl_one (by omega), bv_or_ofNat hdp64 hshj64]
    have h18_29 : s18.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r18 .x29 (by decide)).trans ((r17 .x29 (by decide)).trans ((r16 .x29 (by decide) (by decide)).trans ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide) (by decide)).trans h13_29))))
    have h18_30 : s18.getReg .x30 = BitVec.ofNat 64 k :=
      (r18 .x30 (by decide)).trans ((r17 .x30 (by decide)).trans ((r16 .x30 (by decide) (by decide)).trans ((r15 .x30 (by decide)).trans ((r14 .x30 (by decide) (by decide)).trans h13_30))))
    have hm1813 : s18.mem = s13.mem := m18.trans (m17.trans (m16.trans (m15.trans m14)))
    obtain ⟨s19, k19, pc19, hr19, cf19, r19⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      .x8 (by decide) .w4Persist 13 (w4Persist_placed 13 (by decide)) (hvP 13 (by decide)) (by simpa only [W4WordKind.toRegion] using p17)
      s18 pc18 h18_29 (cr13.realizes.of_mem_eq hm1813) hacc
    obtain ⟨s20, k20, pc20, m20, r20_8, r20⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      .x8 (by decide) .w4Persist 14 (w4Persist_placed 14 (by decide)) (hvP 14 (by decide)) (by simpa only [W4WordKind.toRegion] using p18)
      s19 pc19 ((r19 .x29 (by decide)).trans h18_29) hr19 hacc
    obtain ⟨s21, k21, pc21, m21, r21_10, r21⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      .x10 (by decide) .w4Persist 29 (w4Persist_placed 29 (by decide)) (hvP 29 (by decide)) (by simpa only [W4WordKind.toRegion] using p19)
      s20 pc20 ((r20 .x29 (by decide) (by decide)).trans ((r19 .x29 (by decide)).trans h18_29)) (hr19.of_mem_eq m20) hacc
    obtain ⟨s22, bs22, k22, hbs22, pc22, m22, r22⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      (by unfold IDX_W4_SLIDE_SP_NO_PREV; omega) .x5 .x0 (codeSlice_head p20) (codeSlice_head (codeSlice_tail p20)) s21 pc21
    have h21_5 : s21.getReg .x5 = BitVec.ofNat 64 j :=
      (r21 .x5 (by decide) (by decide)).trans ((r20 .x5 (by decide) (by decide)).trans ((r19 .x5 (by decide)).trans ((r18 .x5 (by decide)).trans ((r17 .x5 (by decide)).trans h16_5))))
    have h21_7 : s21.getReg .x7 = 1#64 :=
      (r21 .x7 (by decide) (by decide)).trans ((r20 .x7 (by decide) (by decide)).trans ((r19 .x7 (by decide)).trans ((r18 .x7 (by decide)).trans ((r17 .x7 (by decide)).trans h16_7))))
    have h21_8 : s21.getReg .x8 = BitVec.ofNat 64 needD := (r21 .x8 (by decide) (by decide)).trans (r20_8.trans (by simp [hW14]))
    have h21_10 : s21.getReg .x10 = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) := r21_10.trans (by simp [hW29])
    have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r21 .x29 (by decide) (by decide)).trans ((r20 .x29 (by decide) (by decide)).trans ((r19 .x29 (by decide)).trans h18_29))
    have h21_30 : s21.getReg .x30 = BitVec.ofNat 64 k :=
      (r21 .x30 (by decide) (by decide)).trans ((r20 .x30 (by decide) (by decide)).trans ((r19 .x30 (by decide)).trans h18_30))
    have hToNP : ∃ sA stA, Cps (w4Image w4 esc) regs4 s22 sA stA stA ∧ stA ≤ 3 ∧
        sA.pc = pcAt IDX_W4_SLIDE_SP_NO_PREV ∧ sA.mem = s22.mem ∧
        sA.getReg .x8 = BitVec.ofNat 64 needD1 ∧ sA.getReg .x5 = BitVec.ofNat 64 j ∧ sA.getReg .x7 = 1#64 ∧
        sA.getReg .x10 = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) ∧
        sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
      by_cases hj0 : j = 0
      · have heq : s21.getReg .x5 = s21.getReg .x0 := by rw [h21_5, hj0, MachineState.getReg_x0]
        rw [ite_eq_right (not_not.mpr heq)] at pc22
        exact ⟨s22, 0, Cps.refl _ _ _, by decide, pc22, rfl,
          (r22 .x8).trans (by rw [h21_8]; simp [needD1, hj0]), (r22 .x5).trans h21_5, (r22 .x7).trans h21_7,
          (r22 .x10).trans h21_10, (r22 .x29).trans h21_29, (r22 .x30).trans h21_30⟩
      · have hne : s21.getReg .x5 ≠ s21.getReg .x0 := by
          rw [h21_5, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at this; omega
        rw [ite_eq_left hne] at pc22
        obtain ⟨a1, ka1, pca1, ma1, ra1_9, ra1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x9 .x5 (by decide) (-1) (codeSlice_head p21) s22 pc22
        obtain ⟨a2, ka2, pca2, ma2, ra2_9, ra2⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x9 .x7 .x9 (by decide) (codeSlice_head p22) a1 pca1
        obtain ⟨a3, ka3, pca3, ma3, ra3_8, ra3⟩ := ex_or (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega) .x8 .x8 .x9 (by decide) (codeSlice_head p23) a2 pca2
        have ha1_9 : a1.getReg .x9 = BitVec.ofNat 64 (j - 1) := by rw [ra1_9, r22 .x5, h21_5]; exact bv_sub_imm (m := 1) (by omega) (by omega) (by decide)
        have hsh1_64 : 1 <<< (j - 1) < 2 ^ 64 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        have ha3_8 : a3.getReg .x8 = BitVec.ofNat 64 needD1 := by
          rw [ra3_8, ra2 .x8 (by decide), ra1 .x8 (by decide), r22 .x8, h21_8,
            ra2_9, ra1 .x7 (by decide), r22 .x7, h21_7, ha1_9, bv_shl_one (by omega), bv_or_ofNat hnd64 hsh1_64]
          simp [needD1, hj0]
        exact ⟨a3, 3, (ka1.trans ka2).trans ka3, le_rfl,
          by simpa only [IDX_W4_SLIDE_SCAN_P, IDX_W4_SLIDE_SP_NO_PREV] using pca3, ma3.trans (ma2.trans ma1), ha3_8,
          (ra3 .x5 (by decide)).trans ((ra2 .x5 (by decide)).trans ((ra1 .x5 (by decide)).trans ((r22 .x5).trans h21_5))),
          (ra3 .x7 (by decide)).trans ((ra2 .x7 (by decide)).trans ((ra1 .x7 (by decide)).trans ((r22 .x7).trans h21_7))),
          (ra3 .x10 (by decide)).trans ((ra2 .x10 (by decide)).trans ((ra1 .x10 (by decide)).trans ((r22 .x10).trans h21_10))),
          (ra3 .x29 (by decide)).trans ((ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans ((r22 .x29).trans h21_29))),
          (ra3 .x30 (by decide)).trans ((ra2 .x30 (by decide)).trans ((ra1 .x30 (by decide)).trans ((r22 .x30).trans h21_30)))⟩
    obtain ⟨sA, stA, kA, hstA, pcA, mA, hA_8, hA_5, hA_7, hA_10, hA_29, hA_30⟩ := hToNP
    have hnd1_64 : needD1 < 2 ^ 64 := by
      dsimp only [needD1]; split_ifs
      · exact hnd64
      · exact Nat.or_lt_two_pow hnd64 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega))
    obtain ⟨sB, bsB, kB, hbsB, pcB, mB, rB⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_PREV; omega)
      (by unfold IDX_W4_SLIDE_SP_NO_CUR; omega) .x5 .x10 (codeSlice_head np0) (codeSlice_head (codeSlice_tail np0)) sA pcA
    have hToNC : ∃ sC stC, Cps (w4Image w4 esc) regs4 sB sC stC stC ∧ stC ≤ 2 ∧
        sC.pc = pcAt IDX_W4_SLIDE_SP_NO_CUR ∧ sC.mem = sB.mem ∧
        sC.getReg .x8 = BitVec.ofNat 64 needD' ∧
        sC.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sC.getReg .x30 = BitVec.ofNat 64 k := by
      by_cases hjd : j < w4QD k w4.w4SlideBeta
      · have hlt : (sA.getReg .x5).toNat < (sA.getReg .x10).toNat := by
          rw [hA_5, hA_10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjd
        rw [ite_eq_left hlt] at pcB
        obtain ⟨b1, kb1, pcb1, mb1, rb1_9, rb1⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_PREV; omega) .x9 .x7 .x5 (by decide) (codeSlice_head np1) sB pcB
        obtain ⟨b2, kb2, pcb2, mb2, rb2_8, rb2⟩ := ex_or (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_PREV; omega) .x8 .x8 .x9 (by decide) (codeSlice_head np2) b1 pcb1
        have hb2_8 : b2.getReg .x8 = BitVec.ofNat 64 needD' := by
          rw [rb2_8, rb1 .x8 (by decide), rB .x8, hA_8, rb1_9, rB .x7, hA_7, rB .x5, hA_5, bv_shl_one (by omega), bv_or_ofNat hnd1_64 hshj64]
          simp [needD', hjd]
        exact ⟨b2, 2, kb1.trans kb2, le_rfl, by simpa only [IDX_W4_SLIDE_SP_NO_PREV, IDX_W4_SLIDE_SP_NO_CUR] using pcb2,
          mb2.trans mb1, hb2_8, (rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans ((rB .x29).trans hA_29)),
          (rb2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans ((rB .x30).trans hA_30))⟩
      · have hnotlt : ¬ (sA.getReg .x5).toNat < (sA.getReg .x10).toNat := by
          rw [hA_5, hA_10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjd
        rw [ite_eq_right hnotlt] at pcB
        exact ⟨sB, 0, Cps.refl _ _ _, by decide, pcB, rfl, (rB .x8).trans (by rw [hA_8]; simp [needD', hjd]),
          (rB .x29).trans hA_29, (rB .x30).trans hA_30⟩
    obtain ⟨sC, stC, kC, hstC, pcC, mC, hC_8, hC_29, hC_30⟩ := hToNC
    have hmC19 : sC.mem = s19.mem := mC.trans (mB.trans (mA.trans (m22.trans (m21.trans m20))))
    -- Store `needD'`, load `fuel`, check `fuel < 5 → IDX_W4_ESCAPE`:
    obtain ⟨u1, ku1, pcu1, hru1, cfu1, ru1⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_CUR; omega)
      .x8 (by decide) .w4Persist 14 (w4Persist_placed 14 (by decide)) (hvP 14 (by decide)) (by simpa only [W4WordKind.toRegion] using nc0)
      sC pcC hC_29 (hr19.of_mem_eq hmC19) hacc
    obtain ⟨u2, ku2, pcu2, mu2, ru2_8, ru2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_CUR; omega)
      .x8 (by decide) .w4Persist 4 (w4Persist_placed 4 (by decide)) (hvP 4 (by decide)) (by simpa only [W4WordKind.toRegion] using nc1)
      u1 pcu1 ((ru1 .x29 (by decide)).trans hC_29) hru1 hacc
    obtain ⟨u3, ku3, pcu3, mu3, ru3_9, ru3⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_CUR; omega) .x9 .x0 (by decide) 5 (codeSlice_head nc2) u2 pcu2
    obtain ⟨u4, bsu4, ku4, hbsu4, pcu4, mu4, ru4⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_CUR; omega)
      (by unfold IDX_W4_ESCAPE; omega) .x8 .x9 (codeSlice_head nc3) (codeSlice_head (codeSlice_tail nc3))
      (codeSlice_head (codeSlice_tail (codeSlice_tail nc3))) u3 pcu3
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 fuel := (ru3 .x8 (by decide)).trans (ru2_8.trans (by simp [hW4]))
    have hu3_9 : u3.getReg .x9 = 5#64 := by rw [ru3_9, MachineState.getReg_x0]; decide
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (ru4 .x29 (by decide)).trans ((ru3 .x29 (by decide)).trans ((ru2 .x29 (by decide) (by decide)).trans ((ru1 .x29 (by decide)).trans hC_29)))
    have hu4_30 : u4.getReg .x30 = BitVec.ofNat 64 k :=
      (ru4 .x30 (by decide)).trans ((ru3 .x30 (by decide)).trans ((ru2 .x30 (by decide) (by decide)).trans ((ru1 .x30 (by decide)).trans hC_30)))
    have hmu41 : u4.mem = u1.mem := mu4.trans (mu3.trans mu2)
    have hcf_u4 : ControlFrame s u4 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun hmu41 _).trans ((cfu1 slot hsl).trans ((congrFun hmC19 _).trans ((cf19 slot hsl).trans
        ((congrFun hm1813 _).trans ((cr13.controls slot hsl).trans (congrFun hm120 _))))))
    have hcToU4 := (((((((((((((((((hcTo11.trans k12).trans cr13.execution).trans k14).trans k15).trans k16).trans k17).trans k18).trans k19).trans k20).trans k21).trans k22).trans kA).trans kB).trans kC).trans ku1).trans ku2).trans ku3).trans ku4
    have hfuel64 : fuel < 2 ^ 64 := by have := sp.hfuel_lt; omega
    by_cases hlt5 : fuel < 5
    · -- Escape branch!
      right
      have hlt_r : (u3.getReg .x8).toNat < (u3.getReg .x9).toNat := by
        rw [hu3_8, hu3_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfuel64]; exact hlt5
      rw [ite_eq_left hlt_r] at pcu4
      exact ⟨u4, _, _, dropP', _, _, _, hcToU4, by omega, by omega, pcu4,
        core.of_w4_step hu4_29 hu4_30 hcf_u4 (hru1.of_mem_eq hmu41), hdropP'_det, by omega⟩
    · -- Continue branch (`fuel' = fuel - 5 → SLIDE_SCAN_P_NEXT → SLIDE_SCAN_P`):
      left
      have hnot_r : ¬ (u3.getReg .x8).toNat < (u3.getReg .x9).toNat := by
        rw [hu3_8, hu3_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfuel64]; exact hlt5
      rw [ite_eq_right hnot_r] at pcu4
      obtain ⟨u5, ku5, pcu5, mu5, ru5_8, ru5⟩ := ex_sub (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_CUR; omega) .x8 .x8 .x9 (by decide) (codeSlice_head nc4) u4 pcu4
      have hu5_8 : u5.getReg .x8 = BitVec.ofNat 64 (fuel - 5) := by
        rw [ru5_8, ru4 .x8 (by decide), hu3_8, ru4 .x9 (by decide), hu3_9]; exact bv_sub_ofNat (by omega)
      have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (ru5 .x29 (by decide)).trans hu4_29
      have hu5_30 : u5.getReg .x30 = BitVec.ofNat 64 k := (ru5 .x30 (by decide)).trans hu4_30
      obtain ⟨u6, ku6, pcu6, hru6, cfu6, ru6⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SP_NO_CUR; omega)
        .x8 (by decide) .w4Persist 4 (w4Persist_placed 4 (by decide)) (hvP 4 (by decide)) (by simpa only [W4WordKind.toRegion] using nc5)
        u5 pcu5 hu5_29 ((hru1.of_mem_eq hmu41).of_mem_eq mu5) hacc
      have coreU6 := core.of_w4_step ((ru6 .x29 (by decide)).trans hu5_29) ((ru6 .x30 (by decide)).trans hu5_30)
        (fun slot hsl => (cfu6 slot hsl).trans ((congrFun mu5 _).trans (hcf_u4 slot hsl))) hru6
      obtain ⟨sN, kN, pcN, coreN⟩ := hNext u6 _ _ _ (by simpa only [IDX_W4_SLIDE_SP_NO_CUR, IDX_W4_SLIDE_SCAN_P_NEXT] using pcu6) coreU6 (by simp [hZ])
      have hj_sub_lt : j ≠ 0 → j - 1 < w4QD k w4.w4SlideBeta := fun hj0 => by
        rw [lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega), show j - 1 + 1 = j by omega]; omega
      have hnd1_lt : needD1 < 2 ^ w4QD k w4.w4SlideBeta := by
        dsimp only [needD1]; split_ifs with hj0
        · exact hnd_lt
        · exact nat_or_pow2_lt hnd_lt (hj_sub_lt hj0)
      have hnd'_lt : needD' < 2 ^ w4QD k w4.w4SlideBeta := by
        dsimp only [needD']; split_ifs with hjd
        · exact nat_or_pow2_lt hnd1_lt hjd
        · exact hnd1_lt
      have hpsi : w4SlidePsi k w4.w4SlideBeta dirtyP' needD' (fuel - 5) ≤ w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel := by
        unfold w4SlidePsi
        have hcP := maskCard_setBit_le (m := dirtyP) hj
        have hcD1 : maskCard (w4QD k w4.w4SlideBeta) needD1 ≤ maskCard (w4QD k w4.w4SlideBeta) needD + 1 := by
          dsimp only [needD1]; split_ifs with hj0
          · omega
          · exact maskCard_setBit_le (hj_sub_lt hj0)
        have hcD2 : maskCard (w4QD k w4.w4SlideBeta) needD' ≤ maskCard (w4QD k w4.w4SlideBeta) needD1 + 1 := by
          dsimp only [needD']; split_ifs with hjd
          · exact maskCard_setBit_le hjd
          · omega
        dsimp only [dirtyP']; omega
      refine ⟨sN, _, _, dirtyP', needD', fuel - 5, dropP', _, _, _, ((hcToU4.trans ku5).trans ku6).trans kN,
        by omega, by omega, pcN, coreN, nat_or_pow2_lt hdp_lt hj, hnd'_lt, by omega, hpsi,
        by simp, by simp [hu5_8], by simp [h18_8], by simp [hC_8],
        fun w h0 h4 h13 h14 => by simp [h0, h4, h13, h14],
        Or.inl rfl, by simp [updateW4Cells, dstC, srcC, W4AnyCell.ofW4, W4AnyCell.ofBase, w4CellVal, w3CellVal, hDetVal],
        fun c hne => ⟨Or.inr, by simp [updateW4Cells, dstC, W4AnyCell.ofW4, hne]⟩,
        fun i hi hbf => ?_, fun i hi hbf => ?_, fun i hne => by simp [dropP', hne], hdropP'_det, by omega⟩
      · have ⟨ha, hb⟩ := testBit_or_eq_false hbf
        rw [testBit_one_shiftLeft] at hb
        exact ⟨ha, fun heq => by subst heq; simp at hb⟩
      · have h1 : needD1.testBit i = false ∧ i ≠ j := by
          dsimp only [needD'] at hbf; split_ifs at hbf with hjd
          · have ⟨ha, hb⟩ := testBit_or_eq_false hbf; rw [testBit_one_shiftLeft] at hb; exact ⟨ha, of_decide_eq_false hb⟩
          · exact ⟨hbf, by omega⟩
        refine ⟨?_, fun hor => ?_⟩
        · dsimp only [needD1] at h1; split_ifs at h1 with hj0
          · exact h1.1
          · exact (testBit_or_eq_false h1.1).1
        · rcases hor with rfl | hadd
          · exact absurd rfl h1.2
          · have hj0 : j ≠ 0 := by omega
            have h11 := h1.1; dsimp only [needD1] at h11; rw [ite_eq_right hj0] at h11
            have hb := (testBit_or_eq_false h11).2; rw [testBit_one_shiftLeft] at hb
            have : i = j - 1 := by omega
            simp [this] at hb

private theorem slide_scan_p_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bInit b0 b1 : Hex.Matrix Int k k}
    (hind0 : b0.independent)
    (hsodP : ∀ j (hj : j < w4QP k w4.w4SlideBeta),
      SpanOrDrop99 b0 b1 (j * w4.w4SlideBeta + 1) (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega))
    (dropD : Nat → Nat) (dropP0 : Nat → Nat)
    (hdropP0_det : ∀ i (hi : i < w4QP k w4.w4SlideBeta),
      100 ^ dropP0 i * Hex.GramSchmidt.Int.gramDet b0 (i * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
      99 ^ dropP0 i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem j dirtyP needD fuel : Nat) (dropP : Nat → Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : j + rem = w4QP k w4.w4SlideBeta) →
      dirtyP < 2 ^ w4QP k w4.w4SlideBeta → needD < 2 ^ w4QD k w4.w4SlideBeta → fuel ≤ w4.w4SlideFuel →
      (∀ i, j ≤ i → dropP i = dropP0 i) →
      (∀ i (hi : i < w4QP k w4.w4SlideBeta),
        100 ^ dropP i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropP i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) →
      fuel + 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) +
        7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i) = w4.w4SlideFuel →
      s.pc = pcAt IDX_W4_SLIDE_SCAN_P →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 j →
      w4Words ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel →
      w4Words ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP →
      w4Words ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD →
      w4Words ⟨.w4Persist, 15⟩ = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta) →
      w4Words ⟨.w4Persist, 29⟩ = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) →
      (∀ i, i < w4QP k w4.w4SlideBeta → w4Live ⟨.w4SavedDet, i⟩) →
      (∀ i (hi : i < w4QP k w4.w4SlideBeta), j ≤ i → w4Cells ⟨.w4SavedDet, i⟩ =
        Hex.GramSchmidt.Int.gramDet b0 (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) →
      (∀ i (hi : i < j), w4Cells ⟨.w4SavedDet, i⟩ =
        Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff (β := w4.w4SlideBeta) (q := i) hk2 (by have := sp.hβ_64; omega)).mp (by omega); omega)) →
      (∃ t st cy dirtyP' needD' fuel', ∃ (dropP' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (230 + 18 * w4.bkzCfg.capC) + 24 ∧ cy ≤ rem * (240 + 18 * w4.bkzCfg.capC) + 24 ∧
        t.pc = pcAt IDX_W4_SLIDE_SCAN_D_INIT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        dirtyP' < 2 ^ w4QP k w4.w4SlideBeta ∧ needD' < 2 ^ w4QD k w4.w4SlideBeta ∧ fuel' ≤ fuel ∧
        w4SlidePsi k w4.w4SlideBeta dirtyP' needD' fuel' ≤ w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel ∧
        w4Words' ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel' ∧
        w4Words' ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP' ∧
        w4Words' ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD' ∧
        (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 0⟩ → w ≠ ⟨.w4Persist, 4⟩ → w ≠ ⟨.w4Persist, 13⟩ → w ≠ ⟨.w4Persist, 14⟩ → w4Words' w = w4Words w) ∧
        (∀ i, i < w4QP k w4.w4SlideBeta → w4Live' ⟨.w4SavedDet, i⟩) ∧
        (∀ i (hi : i < w4QP k w4.w4SlideBeta), w4Cells' ⟨.w4SavedDet, i⟩ =
          Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
        (∀ c : W4Cell, (∀ i, i < w4QP k w4.w4SlideBeta → c ≠ ⟨.w4SavedDet, i⟩) → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
        (∀ i (hi : i < w4QP k w4.w4SlideBeta), dirtyP'.testBit i = false →
          dirtyP.testBit i = false ∧ (j ≤ i → Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) =
            Hex.GramSchmidt.Int.gramDet b0 (i * w4.w4SlideBeta + 1)
              (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega))) ∧
        (∀ i (hi : i < w4QD k w4.w4SlideBeta), needD'.testBit i = false →
          needD.testBit i = false ∧
          (j ≤ i → Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
            (by have h1 := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; have h2 : (i + 1) * w4.w4SlideBeta = i * w4.w4SlideBeta + w4.w4SlideBeta := Nat.succ_mul i _; omega) =
            Hex.GramSchmidt.Int.gramDet b0 (i * w4.w4SlideBeta + 1)
              (by have h1 := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; have h2 : (i + 1) * w4.w4SlideBeta = i * w4.w4SlideBeta + w4.w4SlideBeta := Nat.succ_mul i _; omega)) ∧
          (j ≤ i + 1 → i + 1 < w4QP k w4.w4SlideBeta → Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta + 1)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) =
            Hex.GramSchmidt.Int.gramDet b0 ((i + 1) * w4.w4SlideBeta + 1)
              (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega))) ∧
        (∀ i (hi : i < w4QP k w4.w4SlideBeta),
          100 ^ dropP' i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
          99 ^ dropP' i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
        fuel' + 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP' i) +
          7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i) = w4.w4SlideFuel) ∨
      (∃ t st cy, ∃ (dropP' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (230 + 18 * w4.bkzCfg.capC) + 24 ∧ cy ≤ rem * (240 + 18 * w4.bkzCfg.capC) + 24 ∧
        t.pc = pcAt IDX_W4_ESCAPE ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        (∀ i (hi : i < w4QP k w4.w4SlideBeta),
          100 ^ dropP' i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
          99 ^ dropP' i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
        w4.w4SlideFuel < 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP' i) +
          7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i)) := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 := w4QP_le_16 hk1024 sp.hβ_64
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  have hv15 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 15 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 15 (w4Persist_placed 15 (by decide))
  have hsp := (w4Segs_SLIDE_DISPATCH w4 esc hw3).seg_SLIDE_SCAN_P
  unfold segW4_SLIDE_SCAN_P at hsp
  obtain ⟨p0, h⟩ := codeSlice_w4Seq_cons hsp; obtain ⟨p1, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨p2, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, Nat.add_assoc] at p1 p2
  induction rem with
  | zero =>
    intro j dirtyP needD fuel dropP s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hsum hdp hnd hfl hdropEq hdropDet hfeq hpc core hZ hW4 hW13 hW14 hW15 hW29 hSL hSV0 hSV1
    left
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using p0)
      s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      .x6 (by decide) .w4Persist 15 (w4Persist_placed 15 (by decide)) hv15 (by simpa only [W4WordKind.toRegion] using p1)
      s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_P; omega)
      (by unfold IDX_W4_SLIDE_SCAN_D_INIT; omega) .x5 .x6 (codeSlice_head p2) (codeSlice_head (codeSlice_tail p2)) s2 pc2
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ, r2_6, hW15, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    exact ⟨s3, _, _, dirtyP, needD, fuel, dropP, w4Live, w4Cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3),
      hdp, hnd, le_rfl, le_rfl, hW4, hW13, hW14, fun _ _ _ _ _ => rfl, hSL,
      fun i hi => hSV1 i (by omega), fun _ _ => ⟨id, rfl⟩,
      fun i hi hbf => ⟨hbf, fun hge => by omega⟩,
      fun i hi hbf => ⟨hbf, fun hge => by have := w4QD_le_w4QP (β := w4.w4SlideBeta) hk2 (by have := sp.hβ_64; omega); omega, fun _ hlt => by omega⟩,
      hdropDet, hfeq⟩
  | succ rem' ih =>
    intro j dirtyP needD fuel dropP s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hsum hdp hnd hfl hdropEq hdropDet hfeq hpc core hZ hW4 hW13 hW14 hW15 hW29 hSL hSV0 hSV1
    have hj : j < w4QP k w4.w4SlideBeta := by omega
    have hj_k := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj
    have hdrop0_j := hdropEq j le_rfl ▸ hdropP0_det j hj
    rcases slide_scan_p_body_at hs sp hk2 hkp hp hinput hsodP j dirtyP needD fuel hj hdp hnd hfl dropP dropD
        hdropDet hdrop0_j hfeq core hpc hZ hW4 hW13 hW14 hW15 hW29 (hSL j hj) (hSV0 j hj le_rfl)
        (gramDet_pos_all b0 hind0 (j * w4.w4SlideBeta + 1) (by omega)) with
      ⟨s1, st1, cy1, dp1, nd1, fl1, dP1, w4L1, w4C1, w4W1, k1, hst1, hcy1, pc1, core1,
        hdp1, hnd1, hfl1, hpsi1, h1_Z, h1_W4, h1_W13, h1_W14, h1_Woth, h1_SLj, h1_SVj, h1_Coth,
        h1_dpF, h1_ndF, h1_dPoth, h1_dPdet, h1_feq⟩ |
      ⟨sE, stE, cyE, dPE, w4LE, w4CE, w4WE, kE, hstE, hcyE, pcE, coreE, hdPE, hexhE⟩
    · rcases ih (j + 1) dp1 nd1 fl1 dP1 s1 live w3Live w4L1 cells w3Cells w4C1 words w3Words w4W1
          (by omega) hdp1 hnd1 (hfl1.trans hfl)
          (fun i hi => (h1_dPoth i (by omega)).trans (hdropEq i (by omega))) h1_dPdet h1_feq pc1 core1
          h1_Z h1_W4 h1_W13 h1_W14
          ((h1_Woth _ (by decide) (by decide) (by decide) (by decide)).trans hW15)
          ((h1_Woth _ (by decide) (by decide) (by decide) (by decide)).trans hW29)
          (fun i hi => by
            by_cases hij : i = j
            · subst hij; exact h1_SLj
            · exact (h1_Coth _ (by intro h; cases h; exact hij rfl)).1 (hSL i hi))
          (fun i hi hge => (h1_Coth _ (by intro h; cases h; omega)).2.trans (hSV0 i hi (by omega)))
          (fun i hi => by
            by_cases hij : i = j
            · subst hij; exact h1_SVj
            · exact (h1_Coth _ (by intro h; cases h; exact hij rfl)).2.trans (hSV1 i (by omega))) with
        ⟨t, st2, cy2, dp2, nd2, fl2, dP2, w4L2, w4C2, w4W2, k2, hst2, hcy2, pc2, core2,
          hdp2, hnd2, hfl2, hpsi2, h2_W4, h2_W13, h2_W14, h2_Woth, h2_SL, h2_SV, h2_Coth,
          h2_dpF, h2_ndF, h2_dPdet, h2_feq⟩ |
        ⟨t, st2, cy2, dP2, w4L2, w4C2, w4W2, k2, hst2, hcy2, pc2, core2, h2_dPdet, h2_exh⟩
      · left
        refine ⟨t, _, _, dp2, nd2, fl2, dP2, w4L2, w4C2, w4W2, k1.trans k2, ?_, ?_, pc2, core2,
          hdp2, hnd2, hfl2.trans hfl1, hpsi2.trans hpsi1, h2_W4, h2_W13, h2_W14,
          fun w h0 h4 h13 h14 => (h2_Woth w h0 h4 h13 h14).trans (h1_Woth w h0 h4 h13 h14),
          h2_SL, h2_SV,
          fun c hc => ⟨fun hl => (h2_Coth c hc).1 ((h1_Coth c (hc j hj)).1 hl), (h2_Coth c hc).2.trans (h1_Coth c (hc j hj)).2⟩,
          fun i hi hbf => ?_, fun i hi hbf => ?_, h2_dPdet, h2_feq⟩
        · have : (rem' + 1) * (230 + 18 * w4.bkzCfg.capC) = rem' * (230 + 18 * w4.bkzCfg.capC) + (230 + 18 * w4.bkzCfg.capC) := by ring
          omega
        · have : (rem' + 1) * (240 + 18 * w4.bkzCfg.capC) = rem' * (240 + 18 * w4.bkzCfg.capC) + (240 + 18 * w4.bkzCfg.capC) := by ring
          omega
        · obtain ⟨hbf1, heq2⟩ := h2_dpF i hi hbf
          obtain ⟨hbf0, heq1⟩ := h1_dpF i hi hbf1
          exact ⟨hbf0, fun hge => if hij : i = j then by subst hij; exact heq1 rfl else heq2 (by omega)⟩
        · obtain ⟨hbf1, heq2a, heq2b⟩ := h2_ndF i hi hbf
          obtain ⟨hbf0, heq1⟩ := h1_ndF i hi hbf1
          refine ⟨hbf0, fun hge => ?_, fun hge hlt => ?_⟩
          · by_cases hij : i = j
            · subst hij; exact heq1 (Or.inl rfl)
            · exact heq2a (by omega)
          · by_cases hij : i + 1 = j
            · subst hij; exact heq1 (Or.inr rfl)
            · exact heq2b (by omega) hlt
      · right
        refine ⟨t, _, _, dP2, w4L2, w4C2, w4W2, k1.trans k2, ?_, ?_, pc2, core2, h2_dPdet, h2_exh⟩
        · have : (rem' + 1) * (230 + 18 * w4.bkzCfg.capC) = rem' * (230 + 18 * w4.bkzCfg.capC) + (230 + 18 * w4.bkzCfg.capC) := by ring
          omega
        · have : (rem' + 1) * (240 + 18 * w4.bkzCfg.capC) = rem' * (240 + 18 * w4.bkzCfg.capC) + (240 + 18 * w4.bkzCfg.capC) := by ring
          omega
    · right
      refine ⟨sE, stE, cyE, dPE, w4LE, w4CE, w4WE, kE, ?_, ?_, pcE, coreE, hdPE, hexhE⟩
      · have : (rem' + 1) * (230 + 18 * w4.bkzCfg.capC) = rem' * (230 + 18 * w4.bkzCfg.capC) + (230 + 18 * w4.bkzCfg.capC) := by ring
        omega
      · have : (rem' + 1) * (240 + 18 * w4.bkzCfg.capC) = rem' * (240 + 18 * w4.bkzCfg.capC) + (240 + 18 * w4.bkzCfg.capC) := by ring
        omega

private theorem slide_scan_d_body_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bInit b0 b1 : Hex.Matrix Int k k}
    (hsodD : ∀ j (hj : j < w4QD k w4.w4SlideBeta),
      SpanOrDrop99 b0 b1 ((j + 1) * w4.w4SlideBeta) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega))
    (j dirtyP needD fuel : Nat) (hj : j < w4QD k w4.w4SlideBeta)
    (hdp_lt : dirtyP < 2 ^ w4QP k w4.w4SlideBeta) (hnd_lt : needD < 2 ^ w4QD k w4.w4SlideBeta)
    (hfuel_lt : fuel ≤ w4.w4SlideFuel)
    (dropP dropD : Nat → Nat)
    (hdropD_det : ∀ i (hi : i < w4QD k w4.w4SlideBeta),
      100 ^ dropD i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
      99 ^ dropD i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega))
    (hdropD0_j : 100 ^ dropD j * Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega) ≤
      99 ^ dropD j * Hex.GramSchmidt.Int.gramDet bInit ((j + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega))
    (hfuel_eq : fuel + 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) +
      7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i) = w4.w4SlideFuel)
    {s : State} {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 s
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc : s.pc = pcAt IDX_W4_SLIDE_SCAN_D)
    (hZ : w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 j)
    (hW4 : w4Words ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel)
    (hW13 : w4Words ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP)
    (hW14 : w4Words ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD)
    (hW15 : w4Words ⟨.w4Persist, 15⟩ = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta))
    (hW29 : w4Words ⟨.w4Persist, 29⟩ = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta))
    (hSavedLive : w4Live ⟨.w4SavedDet, 16 + j⟩)
    (hSavedVal : w4Cells ⟨.w4SavedDet, 16 + j⟩ = Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta)
      (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega))
    (hposB0 : 0 < Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta)
      (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    (∃ t st cy dirtyP' needD' fuel', ∃ (dropD' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s t st cy ∧
      st ≤ 240 + 18 * w4.bkzCfg.capC ∧ cy ≤ 250 + 18 * w4.bkzCfg.capC ∧
      t.pc = pcAt IDX_W4_SLIDE_SCAN_D ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      dirtyP' < 2 ^ w4QP k w4.w4SlideBeta ∧ needD' < 2 ^ w4QD k w4.w4SlideBeta ∧ fuel' ≤ fuel ∧
      w4SlidePsi k w4.w4SlideBeta dirtyP' needD' fuel' ≤ w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel ∧
      w4Words' ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 (j + 1) ∧
      w4Words' ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel' ∧
      w4Words' ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP' ∧
      w4Words' ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD' ∧
      (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 0⟩ → w ≠ ⟨.w4Persist, 4⟩ → w ≠ ⟨.w4Persist, 13⟩ → w ≠ ⟨.w4Persist, 14⟩ → w4Words' w = w4Words w) ∧
      w4Live' ⟨.w4SavedDet, 16 + j⟩ ∧
      w4Cells' ⟨.w4SavedDet, 16 + j⟩ = Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega) ∧
      (∀ c : W4Cell, c ≠ ⟨.w4SavedDet, 16 + j⟩ → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
      (∀ i, i < w4QP k w4.w4SlideBeta → dirtyP'.testBit i = false →
        dirtyP.testBit i = false ∧ ((i = j ∨ i = j + 1) → Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega) =
          Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega))) ∧
      (∀ i, i < w4QD k w4.w4SlideBeta → needD'.testBit i = false →
        needD.testBit i = false ∧ (i = j → Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega) =
          Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega))) ∧
      (∀ i, i ≠ j → dropD' i = dropD i) ∧
      (∀ i (hi : i < w4QD k w4.w4SlideBeta),
        100 ^ dropD' i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropD' i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
      fuel' + 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) +
        7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD' i) = w4.w4SlideFuel) ∨
    (∃ t st cy, ∃ (dropD' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s t st cy ∧
      st ≤ 240 + 18 * w4.bkzCfg.capC ∧ cy ≤ 250 + 18 * w4.bkzCfg.capC ∧
      t.pc = pcAt IDX_W4_ESCAPE ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      (∀ i (hi : i < w4QD k w4.w4SlideBeta),
        100 ^ dropD' i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropD' i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
      w4.w4SlideFuel < 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) +
        7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD' i)) := by
  intro regs4
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 := w4QP_le_16 hk1024 sp.hβ_64
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  have hqd_le_qp := w4QD_le_w4QP (β := w4.w4SlideBeta) hk2 (by have := sp.hβ_64; omega)
  have hβ_lt : w4.w4SlideBeta < 2 ^ 33 := by
    have := sp.hβ_le_cfg; have := hs.cfg_valid.2.2.2.1; have := hs.cfg_valid.2.1; omega
  have hj_k : (j + 1) * w4.w4SlideBeta + 1 ≤ k := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  have hvP : ∀ i < 32, W4WordKind.w4Persist.toRegion.base w4 + 8 * i < 2 ^ 44 := fun i hi =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) i (w4Persist_placed i hi)
  have hSDb := hs.w4SavedDet_base16_lt_44
  obtain ⟨_, _, hDetAll⟩ := core.det_info hs (by omega) hkp hp hinput
  obtain ⟨hDetVal, hDetPos, hDetUse⟩ := hDetAll ((j + 1) * w4.w4SlideBeta) (by omega)
  have sl := w4Segs_SLIDE_DISPATCH w4 esc hw3
  have hsd := sl.seg_SLIDE_SCAN_D; unfold segW4_SLIDE_SCAN_D at hsd
  obtain ⟨d0, h⟩ := codeSlice_w4Seq_cons hsd; obtain ⟨d1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d17, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d18, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d19, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d20, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d21, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d22, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst5,
    len_loadCellPtrReg, Nat.add_assoc] at d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22
  have hnn := sl.seg_SLIDE_SD_NO_NEXT; unfold segW4_SLIDE_SD_NO_NEXT at hnn
  obtain ⟨nn0, h⟩ := codeSlice_w4Seq_cons hnn; obtain ⟨nn1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nn2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nn3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nn4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nn5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nn6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nn7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nn8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nn9, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at nn1 nn2 nn3 nn4 nn5 nn6 nn7 nn8 nn9
  have hnx := sl.seg_SLIDE_SCAN_D_NEXT; unfold segW4_SLIDE_SCAN_D_NEXT at hnx
  obtain ⟨nx0, h⟩ := codeSlice_w4Seq_cons hnx; obtain ⟨nx1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nx2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nx3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at nx1 nx2 nx3
  have hNext : ∀ (sN : State) (w4LN : W4Cell → Prop) (w4CN : W4Cell → Int) (w4WN : W4Word → Word),
      sN.pc = pcAt IDX_W4_SLIDE_SCAN_D_NEXT →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 sN
        live w3Live w4LN cells w3Cells w4CN words w3Words w4WN →
      w4WN ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 j →
      ∃ t, Cps (w4Image w4 esc) regs4 sN t 20 20 ∧ t.pc = pcAt IDX_W4_SLIDE_SCAN_D ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
          live w3Live w4LN cells w3Cells w4CN words w3Words
          (fun x => if x = ⟨.w4ZRaw, 0⟩ then BitVec.ofNat 64 (j + 1) else w4WN x) := by
    intro sN w4LN w4CN w4WN pcN coreN hZN
    obtain ⟨n1, kn1, pcn1, mn1, rn1_5, rn1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D_NEXT; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using nx0)
      sN pcN coreN.w3.reg29 coreN.realizes hacc
    obtain ⟨n2, kn2, pcn2, mn2, rn2_5, rn2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D_NEXT; omega) .x5 .x5 (by decide) 1 (codeSlice_head nx1) n1 pcn1
    have hn2_5 : n2.getReg .x5 = BitVec.ofNat 64 (j + 1) := by rw [rn2_5, rn1_5, hZN, bv_add_one]
    have hn2_29 : n2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (rn2 .x29 (by decide)).trans ((rn1 .x29 (by decide) (by decide)).trans coreN.w3.reg29)
    have hn2_30 : n2.getReg .x30 = BitVec.ofNat 64 k := (rn2 .x30 (by decide)).trans ((rn1 .x30 (by decide) (by decide)).trans coreN.w3.reg30)
    obtain ⟨n3, kn3, pcn3, hrn3, cfn3, rn3⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D_NEXT; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using nx2)
      n2 pcn2 hn2_29 (coreN.realizes.of_mem_eq (mn2.trans mn1)) hacc
    rw [hn2_5] at hrn3
    obtain ⟨n4, kn4, pcn4, mn4, rn4⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D_NEXT; omega)
      (by unfold IDX_W4_SLIDE_SCAN_D; omega) (codeSlice_head nx3) n3 pcn3
    have hcf4 : ControlFrame sN n4 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun mn4 _).trans ((cfn3 slot hsl).trans (congrFun (mn2.trans mn1) _))
    exact ⟨n4, ((kn1.trans kn2).trans kn3).trans kn4, pcn4,
      coreN.of_w4_step ((rn4 .x29).trans ((rn3 .x29 (by decide)).trans hn2_29))
        ((rn4 .x30).trans ((rn3 .x30 (by decide)).trans hn2_30)) hcf4 (hrn3.of_mem_eq mn4)⟩
  -- Execute `d0..d10` (load `j`, `Q_D`, pointers, call `CELL_EQ_SUB`, branch on `x10`):
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
    .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using d0)
    s hpc core.w3.reg29 core.realizes hacc
  obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
    .x6 (by decide) .w4Persist 29 (w4Persist_placed 29 (by decide)) (hvP 29 (by decide)) (by simpa only [W4WordKind.toRegion] using d1)
    s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
  obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
    (by unfold IDX_W4_SLIDE_DISPATCH; omega) .x5 .x6 (codeSlice_head d2) (codeSlice_head (codeSlice_tail d2)) s2 pc2
  have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
    rw [r2 .x5 (by decide) (by decide), r1_5, hZ, r2_6, hW29, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hj
  rw [ite_eq_left hlt] at pc3
  have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 j := (r3 .x5).trans ((r2 .x5 (by decide) (by decide)).trans (r1_5.trans hZ))
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
    (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
  obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x7 (by decide) w4.w4SlideBeta hβ_lt d3 s3 pc3
  obtain ⟨s5, k5, pc5, m5, r5_8, r5⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x8 .x5 (by decide) 1 (codeSlice_head d4) s4 pc4
  obtain ⟨s6, k6, pc6, m6, r6_7, r6⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x7 .x8 .x7 (by decide) (codeSlice_head d5) s5 pc5
  have h6_7 : s6.getReg .x7 = BitVec.ofNat 64 ((j + 1) * w4.w4SlideBeta) := by
    rw [r6_7, r5_8, r4 .x5 (by decide), h3_5, bv_add_one, r5 .x7 (by decide), r4_7, bv_mul_ofNat]
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29))
  have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30))
  have h6_5 : s6.getReg .x5 = BitVec.ofNat 64 j := (r6 .x5 (by decide)).trans ((r5 .x5 (by decide)).trans ((r4 .x5 (by decide)).trans h3_5))
  obtain ⟨s7, k7, pc7, m7, r7_18, r7⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
    .x18 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride
    (by decide) (by decide) d6 s6 pc6 h6_29 h6_7
  obtain ⟨s8, k8, pc8, m8, r8_8, r8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x8 .x5 (by decide) 16 (codeSlice_head d7) s7 pc7
  have h8_8 : s8.getReg .x8 = BitVec.ofNat 64 (16 + j) := by
    rw [r8_8, r7 .x5 (by decide) (by decide), h6_5, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (Nat.add_comm j 16)
  obtain ⟨s9, k9, pc9, m9, r9_19, r9⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
    .x19 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4SavedDet.base w4) (W4Region.w4SavedDet.stride w4)
    hSDb.1 hSDb.2 d8 s8 pc8 ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h6_29)) h8_8
  obtain ⟨s10, k10, pc10, m10, r10_1, r10⟩ := ex_jal_x1 (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
    (by unfold IDX_W4_CELL_EQ_SUB; omega) (codeSlice_head d9) s9 pc9
  have hm100 : s10.mem = s.mem := m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))))))
  let srcC : W4AnyCell := W4AnyCell.ofBase ⟨.determinant, (j + 1) * w4.w4SlideBeta⟩
  let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4SavedDet, 16 + j⟩
  have h10_18 : s10.getReg .x18 = srcC.pointer w4 (bkzHeap p k a b) :=
    (r10 .x18 (by decide)).trans ((r9 .x18 (by decide) (by decide)).trans ((r8 .x18 (by decide)).trans (r7_18.trans (det_ptr_eq w4 _ _))))
  have h10_19 : s10.getReg .x19 = dstC.pointer w4 (bkzHeap p k a b) := (r10 .x19 (by decide)).trans (r9_19.trans (savedDet_ptr_eq w4 _ _))
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h6_29)))
  have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k :=
    (r10 .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide) (by decide)).trans h6_30)))
  obtain ⟨s11, st11, k11, hst11, pc11, m11, r11_10, r11⟩ := sub_cell_eq_at (regions := regs4) hw3 (by unfold IDX_W4_SLIDE_SCAN_D; omega)
    s10 pc10 r10_1 (core.realizes.of_mem_eq hm100) hacc srcC dstC (detCell_placed _ (by omega)) trivial
    (w4SavedDet_placed (16 + j) (by omega)) hSavedLive hDetPos (by change 0 < w4Cells ⟨.w4SavedDet, 16 + j⟩; rw [hSavedVal]; exact_mod_cast hposB0)
    (by change Kind.determinant.capacity < 2 ^ 60; decide) h10_18 h10_19
  have huse10 : Digit32Cell.usedLength s10 (srcC.pointer w4 (bkzHeap p k a b)) ≤ w4.bkzCfg.capC := by
    simpa only [Digit32Cell.usedLength, MachineState.getMem, hm100] using hDetUse
  obtain ⟨s12, bs12, k12, hbs12, pc12, m12, r12⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
    (by unfold IDX_W4_SLIDE_SCAN_D_NEXT; omega) .x10 .x0 (codeSlice_head d10) (codeSlice_head (codeSlice_tail d10)) s11 pc11
  have hm120 : s12.mem = s.mem := m12.trans (m11.trans hm100)
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r12 .x29).trans ((r11 .x29 (by decide)).trans h10_29)
  have h12_30 : s12.getReg .x30 = BitVec.ofNat 64 k := (r12 .x30).trans ((r11 .x30 (by decide)).trans h10_30)
  have hcTo12 := ((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans k12
  have hval_iff : w4CellVal cells w3Cells w4Cells srcC = w4CellVal cells w3Cells w4Cells dstC ↔
      Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta) (by omega) =
        Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta) (by omega) := by
    change cells (.base ⟨.determinant, (j + 1) * w4.w4SlideBeta⟩) = w4Cells ⟨.w4SavedDet, 16 + j⟩ ↔ _
    rw [hDetVal, hSavedVal]; exact Int.ofNat_inj
  by_cases hdet_eq : Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta) (by omega) =
      Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta) (by omega)
  · left
    have hne0 : s11.getReg .x10 ≠ s11.getReg .x0 := by rw [r11_10, ite_eq_left (hval_iff.mpr hdet_eq), MachineState.getReg_x0]; decide
    rw [ite_eq_right hne0] at pc12
    have core12 := core.of_w4_step h12_29 h12_30 (CellControl64.of_memory hm120) (core.realizes.of_mem_eq hm120)
    obtain ⟨sN, kN, pcN, coreN⟩ := hNext s12 w4Live w4Cells w4Words pc12 core12 hZ
    exact ⟨sN, _, _, dirtyP, needD, fuel, dropD, w4Live, w4Cells, _, hcTo12.trans kN, by omega, by omega, pcN, coreN,
      hdp_lt, hnd_lt, le_rfl, le_rfl, by simp, by simp [hW4], by simp [hW13], by simp [hW14],
      fun w h0 _ _ _ => by simp [h0], hSavedLive, by rw [hSavedVal, hdet_eq], fun _ _ => ⟨id, rfl⟩,
      fun _ _ h => ⟨h, fun _ => hdet_eq⟩, fun _ _ h => ⟨h, fun _ => hdet_eq⟩, fun _ _ => rfl, hdropD_det, hfuel_eq⟩
  · have heq0 : s11.getReg .x10 = s11.getReg .x0 := by
      rw [r11_10, ite_eq_right (fun h => hdet_eq (hval_iff.mp h)), MachineState.getReg_x0]
    rw [ite_eq_left heq0] at pc12
    have hstrict_drop : 100 * Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta) (by omega) ≤
        99 * Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta) (by omega) := by
      rcases hsodD j hj with ⟨h, _⟩ | h
      · exact absurd h hdet_eq
      · exact h.le
    let dropD' : Nat → Nat := fun i => if i = j then dropD i + 1 else dropD i
    have hdropD'_det : ∀ i (hi : i < w4QD k w4.w4SlideBeta),
        100 ^ dropD' i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropD' i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) := by
      intro i hi; dsimp only [dropD']; split_ifs with hij
      · subst hij
        calc 100 ^ (dropD i + 1) * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta) (by omega)
            = 100 ^ dropD i * (100 * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta) (by omega)) := by rw [pow_succ]; ring
          _ ≤ 100 ^ dropD i * (99 * Hex.GramSchmidt.Int.gramDet b0 ((i + 1) * w4.w4SlideBeta) (by omega)) := Nat.mul_le_mul_left _ hstrict_drop
          _ = 99 * (100 ^ dropD i * Hex.GramSchmidt.Int.gramDet b0 ((i + 1) * w4.w4SlideBeta) (by omega)) := by ring
          _ ≤ 99 * (99 ^ dropD i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta) (by omega)) := Nat.mul_le_mul_left _ hdropD0_j
          _ = 99 ^ (dropD i + 1) * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta) (by omega) := by rw [pow_succ]; ring
      · exact hdropD_det i hi
    have hsum_inc : (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD' i) =
        (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i) + 1 := sum_range_inc_at hj dropD
    obtain ⟨s13, k13, pc13, m13, r13_20, r13⟩ := ex_add (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x20 .x19 .x0 (by decide) (codeSlice_head d11) s12 pc12
    have h13_18 : s13.getReg .x18 = srcC.pointer w4 (bkzHeap p k a b) :=
      (r13 .x18 (by decide)).trans ((r12 .x18).trans ((r11 .x18 (by decide)).trans h10_18))
    have h13_20 : s13.getReg .x20 = dstC.pointer w4 (bkzHeap p k a b) := by
      rw [r13_20, r12 .x19, r11 .x19 (by decide), h10_19, MachineState.getReg_x0, BitVec.add_zero]
    have hm130 : s13.mem = s.mem := m13.trans hm120
    set cnt := Digit32Cell.usedLength s13 (srcC.pointer w4 (bkzHeap p k a b))
    have hcnt_le : cnt ≤ w4.bkzCfg.capC := by simpa only [cnt, Digit32Cell.usedLength, MachineState.getMem, hm130] using hDetUse
    obtain ⟨s14, cr14, _⟩ := w4_call_copy (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
      (by unfold IDX_W4_SLIDE_SCAN_D; omega) (codeSlice_head d12) s13 pc13 (core.realizes.of_mem_eq hm130) hacc
      srcC dstC (detCell_placed _ (by omega)) trivial (w4SavedDet_placed (16 + j) (by omega))
      (by intro h; dsimp only [dstC, srcC, W4AnyCell.ofW4, W4AnyCell.ofBase] at h; cases h)
      h13_18 h13_20 cnt rfl hcnt_le
    have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (cr14.registers .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h12_29)
    have h14_30 : s14.getReg .x30 = BitVec.ofNat 64 k := (cr14.registers .x30 (by decide)).trans ((r13 .x30 (by decide)).trans h12_30)
    have hdp64 : dirtyP < 2 ^ 64 := lt_of_lt_of_le hdp_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hnd64 : needD < 2 ^ 64 := lt_of_lt_of_le hnd_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hshj64 : 1 <<< j < 2 ^ 64 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    set dirtyP1 := dirtyP ||| (1 <<< j)
    set dirtyP' := if j + 1 < w4QP k w4.w4SlideBeta then dirtyP1 ||| (1 <<< (j + 1)) else dirtyP1
    set needD' := needD ||| (1 <<< j)
    have hd13' := d13
    simp only [show W4Region.w4ZRaw.base w4 + 0 = W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 by simp [W4WordKind.toRegion]] at hd13'
    obtain ⟨s15, k15, pc15, m15, r15_5, r15⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 hd13'
      s14 (by rw [cr14.pc]; exact congrArg pcAt (by omega)) h14_29 cr14.realizes hacc
    obtain ⟨s16, k16, pc16, m16, r16_7, r16⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x7 .x0 (by decide) 1 (codeSlice_head d14) s15 pc15
    obtain ⟨s17, k17, pc17, m17, r17_8, r17⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
      .x8 (by decide) .w4Persist 13 (w4Persist_placed 13 (by decide)) (hvP 13 (by decide)) (by simpa only [W4WordKind.toRegion] using d15)
      s16 pc16 ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide) (by decide)).trans h14_29)) (cr14.realizes.of_mem_eq (m16.trans m15)) hacc
    obtain ⟨s18, k18, pc18, m18, r18_9, r18⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x9 .x7 .x5 (by decide) (codeSlice_head d16) s17 pc17
    obtain ⟨s19, k19, pc19, m19, r19_8, r19⟩ := ex_or (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x8 .x8 .x9 (by decide) (codeSlice_head d17) s18 pc18
    obtain ⟨s20, k20, pc20, m20, r20_9, r20⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x9 .x5 (by decide) 1 (codeSlice_head d18) s19 pc19
    have h17_5 : s17.getReg .x5 = BitVec.ofNat 64 j := (r17 .x5 (by decide) (by decide)).trans ((r16 .x5 (by decide)).trans (r15_5.trans hZ))
    have h17_7 : s17.getReg .x7 = 1#64 := (r17 .x7 (by decide) (by decide)).trans (by rw [r16_7, MachineState.getReg_x0]; decide)
    have h19_8 : s19.getReg .x8 = BitVec.ofNat 64 dirtyP1 := by
      rw [r19_8, r18 .x8 (by decide), r17_8, hW13, r18_9, h17_7, h17_5, bv_shl_one (by omega), bv_or_ofNat hdp64 hshj64]
    have h20_9 : s20.getReg .x9 = BitVec.ofNat 64 (j + 1) := by
      rw [r20_9, r19 .x5 (by decide), r18 .x5 (by decide), h17_5, bv_add_one]
    have h20_29 : s20.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r20 .x29 (by decide)).trans ((r19 .x29 (by decide)).trans ((r18 .x29 (by decide)).trans ((r17 .x29 (by decide) (by decide)).trans ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide) (by decide)).trans h14_29)))))
    have h20_30 : s20.getReg .x30 = BitVec.ofNat 64 k :=
      (r20 .x30 (by decide)).trans ((r19 .x30 (by decide)).trans ((r18 .x30 (by decide)).trans ((r17 .x30 (by decide) (by decide)).trans ((r16 .x30 (by decide)).trans ((r15 .x30 (by decide) (by decide)).trans h14_30)))))
    have hm2014 : s20.mem = s14.mem := m20.trans (m19.trans (m18.trans (m17.trans (m16.trans m15))))
    obtain ⟨s21, k21, pc21, m21, r21_10, r21⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
      .x10 (by decide) .w4Persist 15 (w4Persist_placed 15 (by decide)) (hvP 15 (by decide)) (by simpa only [W4WordKind.toRegion] using d19)
      s20 pc20 h20_29 (cr14.realizes.of_mem_eq hm2014) hacc
    obtain ⟨s22, bs22, k22, hbs22, pc22, m22, r22⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
      (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega) .x9 .x10 (codeSlice_head d20) (codeSlice_head (codeSlice_tail d20)) s21 pc21
    have h21_5 : s21.getReg .x5 = BitVec.ofNat 64 j := (r21 .x5 (by decide) (by decide)).trans ((r20 .x5 (by decide)).trans ((r19 .x5 (by decide)).trans ((r18 .x5 (by decide)).trans h17_5)))
    have h21_7 : s21.getReg .x7 = 1#64 := (r21 .x7 (by decide) (by decide)).trans ((r20 .x7 (by decide)).trans ((r19 .x7 (by decide)).trans ((r18 .x7 (by decide)).trans h17_7)))
    have h21_8 : s21.getReg .x8 = BitVec.ofNat 64 dirtyP1 := (r21 .x8 (by decide) (by decide)).trans ((r20 .x8 (by decide)).trans h19_8)
    have h21_9 : s21.getReg .x9 = BitVec.ofNat 64 (j + 1) := (r21 .x9 (by decide) (by decide)).trans h20_9
    have h21_10 : s21.getReg .x10 = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta) := r21_10.trans hW15
    have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r21 .x29 (by decide) (by decide)).trans h20_29
    have h21_30 : s21.getReg .x30 = BitVec.ofNat 64 k := (r21 .x30 (by decide) (by decide)).trans h20_30
    have hdp1_64 : dirtyP1 < 2 ^ 64 := Nat.or_lt_two_pow hdp64 hshj64
    have hToNN : ∃ sA stA, Cps (w4Image w4 esc) regs4 s22 sA stA stA ∧ stA ≤ 2 ∧
        sA.pc = pcAt IDX_W4_SLIDE_SD_NO_NEXT ∧ sA.mem = s22.mem ∧
        sA.getReg .x8 = BitVec.ofNat 64 dirtyP' ∧ sA.getReg .x5 = BitVec.ofNat 64 j ∧ sA.getReg .x7 = 1#64 ∧
        sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
      by_cases hjp : j + 1 < w4QP k w4.w4SlideBeta
      · have hlt : (s21.getReg .x9).toNat < (s21.getReg .x10).toNat := by
          rw [h21_9, h21_10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjp
        rw [ite_eq_left hlt] at pc22
        obtain ⟨a1, ka1, pca1, ma1, ra1_9, ra1⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x9 .x7 .x9 (by decide) (codeSlice_head d21) s22 pc22
        obtain ⟨a2, ka2, pca2, ma2, ra2_8, ra2⟩ := ex_or (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega) .x8 .x8 .x9 (by decide) (codeSlice_head d22) a1 pca1
        have hshj1 : 1 <<< (j + 1) < 2 ^ 64 := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        have ha2_8 : a2.getReg .x8 = BitVec.ofNat 64 dirtyP' := by
          rw [ra2_8, ra1 .x8 (by decide), r22 .x8, h21_8, ra1_9, r22 .x7, h21_7, r22 .x9, h21_9,
            bv_shl_one (by omega), bv_or_ofNat hdp1_64 hshj1]; simp [dirtyP', hjp]
        exact ⟨a2, 2, ka1.trans ka2, le_rfl, by simpa only [IDX_W4_SLIDE_SCAN_D, IDX_W4_SLIDE_SD_NO_NEXT] using pca2,
          ma2.trans ma1, ha2_8, (ra2 .x5 (by decide)).trans ((ra1 .x5 (by decide)).trans ((r22 .x5).trans h21_5)),
          (ra2 .x7 (by decide)).trans ((ra1 .x7 (by decide)).trans ((r22 .x7).trans h21_7)),
          (ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans ((r22 .x29).trans h21_29)),
          (ra2 .x30 (by decide)).trans ((ra1 .x30 (by decide)).trans ((r22 .x30).trans h21_30))⟩
      · have hnotlt : ¬ (s21.getReg .x9).toNat < (s21.getReg .x10).toNat := by
          rw [h21_9, h21_10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjp
        rw [ite_eq_right hnotlt] at pc22
        exact ⟨s22, 0, Cps.refl _ _ _, by decide, pc22, rfl, (r22 .x8).trans (by rw [h21_8]; simp [dirtyP', hjp]),
          (r22 .x5).trans h21_5, (r22 .x7).trans h21_7, (r22 .x29).trans h21_29, (r22 .x30).trans h21_30⟩
    obtain ⟨sA, stA, kA, hstA, pcA, mA, hA_8, hA_5, hA_7, hA_29, hA_30⟩ := hToNN
    have hmA14 : sA.mem = s14.mem := mA.trans (m22.trans (m21.trans hm2014))
    -- Execute `nn0..nn7` (store `dirtyP'`, load/set/store `needD'`, load `fuel`, check `fuel < 7 → ESCAPE`):
    obtain ⟨u1, ku1, pcu1, hru1, cfu1, ru1⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega)
      .x8 (by decide) .w4Persist 13 (w4Persist_placed 13 (by decide)) (hvP 13 (by decide)) (by simpa only [W4WordKind.toRegion] using nn0)
      sA pcA hA_29 (cr14.realizes.of_mem_eq hmA14) hacc
    obtain ⟨u2, ku2, pcu2, mu2, ru2_8, ru2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega)
      .x8 (by decide) .w4Persist 14 (w4Persist_placed 14 (by decide)) (hvP 14 (by decide)) (by simpa only [W4WordKind.toRegion] using nn1)
      u1 pcu1 ((ru1 .x29 (by decide)).trans hA_29) hru1 hacc
    obtain ⟨u3, ku3, pcu3, mu3, ru3_9, ru3⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega) .x9 .x7 .x5 (by decide) (codeSlice_head nn2) u2 pcu2
    obtain ⟨u4, ku4, pcu4, mu4, ru4_8, ru4⟩ := ex_or (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega) .x8 .x8 .x9 (by decide) (codeSlice_head nn3) u3 pcu3
    have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 needD := ru2_8.trans (by simp [hW14])
    have hu4_8 : u4.getReg .x8 = BitVec.ofNat 64 needD' := by
      rw [ru4_8, ru3 .x8 (by decide), hu2_8, ru3_9,
        ru2 .x7 (by decide) (by decide), ru1 .x7 (by decide), hA_7,
        ru2 .x5 (by decide) (by decide), ru1 .x5 (by decide), hA_5,
        bv_shl_one (by omega), bv_or_ofNat hnd64 hshj64]
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (ru4 .x29 (by decide)).trans ((ru3 .x29 (by decide)).trans ((ru2 .x29 (by decide) (by decide)).trans ((ru1 .x29 (by decide)).trans hA_29)))
    have hu4_30 : u4.getReg .x30 = BitVec.ofNat 64 k :=
      (ru4 .x30 (by decide)).trans ((ru3 .x30 (by decide)).trans ((ru2 .x30 (by decide) (by decide)).trans ((ru1 .x30 (by decide)).trans hA_30)))
    have hmu41 : u4.mem = u1.mem := mu4.trans (mu3.trans mu2)
    obtain ⟨u5, ku5, pcu5, hru5, cfu5, ru5⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega)
      .x8 (by decide) .w4Persist 14 (w4Persist_placed 14 (by decide)) (hvP 14 (by decide)) (by simpa only [W4WordKind.toRegion] using nn4)
      u4 pcu4 hu4_29 (hru1.of_mem_eq hmu41) hacc
    obtain ⟨u6, ku6, pcu6, mu6, ru6_8, ru6⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega)
      .x8 (by decide) .w4Persist 4 (w4Persist_placed 4 (by decide)) (hvP 4 (by decide)) (by simpa only [W4WordKind.toRegion] using nn5)
      u5 pcu5 ((ru5 .x29 (by decide)).trans hu4_29) hru5 hacc
    obtain ⟨u7, ku7, pcu7, mu7, ru7_9, ru7⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega) .x9 .x0 (by decide) 7 (codeSlice_head nn6) u6 pcu6
    obtain ⟨u8, bsu8, ku8, hbsu8, pcu8, mu8, ru8⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega)
      (by unfold IDX_W4_ESCAPE; omega) .x8 .x9 (codeSlice_head nn7) (codeSlice_head (codeSlice_tail nn7))
      (codeSlice_head (codeSlice_tail (codeSlice_tail nn7))) u7 pcu7
    have hu7_8 : u7.getReg .x8 = BitVec.ofNat 64 fuel := (ru7 .x8 (by decide)).trans (ru6_8.trans (by simp [hW4]))
    have hu7_9 : u7.getReg .x9 = 7#64 := by rw [ru7_9, MachineState.getReg_x0]; decide
    have hu8_29 : u8.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (ru8 .x29 (by decide)).trans ((ru7 .x29 (by decide)).trans ((ru6 .x29 (by decide) (by decide)).trans ((ru5 .x29 (by decide)).trans hu4_29)))
    have hu8_30 : u8.getReg .x30 = BitVec.ofNat 64 k :=
      (ru8 .x30 (by decide)).trans ((ru7 .x30 (by decide)).trans ((ru6 .x30 (by decide) (by decide)).trans ((ru5 .x30 (by decide)).trans hu4_30)))
    have hmu85 : u8.mem = u5.mem := mu8.trans (mu7.trans mu6)
    have hcf_u8 : ControlFrame s u8 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun hmu85 _).trans ((cfu5 slot hsl).trans ((congrFun hmu41 _).trans ((cfu1 slot hsl).trans
        ((congrFun hmA14 _).trans ((cr14.controls slot hsl).trans (congrFun hm130 _))))))
    have hcToU8 := ((((((((((((((((((hcTo12.trans k13).trans cr14.execution).trans k15).trans k16).trans k17).trans k18).trans k19).trans k20).trans k21).trans k22).trans kA).trans ku1).trans ku2).trans ku3).trans ku4).trans ku5).trans ku6).trans ku7).trans ku8
    have hfuel64 : fuel < 2 ^ 64 := by have := sp.hfuel_lt; omega
    by_cases hlt7 : fuel < 7
    · right
      have hlt_r : (u7.getReg .x8).toNat < (u7.getReg .x9).toNat := by
        rw [hu7_8, hu7_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfuel64]; exact hlt7
      rw [ite_eq_left hlt_r] at pcu8
      exact ⟨u8, _, _, dropD', _, _, _, hcToU8, by omega, by omega, pcu8,
        core.of_w4_step hu8_29 hu8_30 hcf_u8 (hru5.of_mem_eq hmu85), hdropD'_det, by omega⟩
    · left
      have hnot_r : ¬ (u7.getReg .x8).toNat < (u7.getReg .x9).toNat := by
        rw [hu7_8, hu7_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfuel64]; exact hlt7
      rw [ite_eq_right hnot_r] at pcu8
      obtain ⟨u9, ku9, pcu9, mu9, ru9_8, ru9⟩ := ex_sub (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega) .x8 .x8 .x9 (by decide) (codeSlice_head nn8) u8 pcu8
      have hu9_8 : u9.getReg .x8 = BitVec.ofNat 64 (fuel - 7) := by
        rw [ru9_8, ru8 .x8 (by decide), hu7_8, ru8 .x9 (by decide), hu7_9]; exact bv_sub_ofNat (by omega)
      have hu9_29 : u9.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (ru9 .x29 (by decide)).trans hu8_29
      have hu9_30 : u9.getReg .x30 = BitVec.ofNat 64 k := (ru9 .x30 (by decide)).trans hu8_30
      obtain ⟨u10, ku10, pcu10, hru10, cfu10, ru10⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SD_NO_NEXT; omega)
        .x8 (by decide) .w4Persist 4 (w4Persist_placed 4 (by decide)) (hvP 4 (by decide)) (by simpa only [W4WordKind.toRegion] using nn9)
        u9 pcu9 hu9_29 ((hru5.of_mem_eq hmu85).of_mem_eq mu9) hacc
      have coreU10 := core.of_w4_step ((ru10 .x29 (by decide)).trans hu9_29) ((ru10 .x30 (by decide)).trans hu9_30)
        (fun slot hsl => (cfu10 slot hsl).trans ((congrFun mu9 _).trans (hcf_u8 slot hsl))) hru10
      obtain ⟨sN, kN, pcN, coreN⟩ := hNext u10 _ _ _ (by simpa only [IDX_W4_SLIDE_SD_NO_NEXT, IDX_W4_SLIDE_SCAN_D_NEXT] using pcu10) coreU10 (by simp [hZ])
      have hj_qp : j < w4QP k w4.w4SlideBeta := lt_of_lt_of_le hj hqd_le_qp
      have hdp1_lt : dirtyP1 < 2 ^ w4QP k w4.w4SlideBeta := nat_or_pow2_lt hdp_lt hj_qp
      have hdp'_lt : dirtyP' < 2 ^ w4QP k w4.w4SlideBeta := by
        dsimp only [dirtyP']; split_ifs with hjp
        · exact nat_or_pow2_lt hdp1_lt hjp
        · exact hdp1_lt
      have hpsi : w4SlidePsi k w4.w4SlideBeta dirtyP' needD' (fuel - 7) ≤ w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel := by
        unfold w4SlidePsi
        have hcP1 := maskCard_setBit_le (m := dirtyP) hj_qp
        have hcP2 : maskCard (w4QP k w4.w4SlideBeta) dirtyP' ≤ maskCard (w4QP k w4.w4SlideBeta) dirtyP1 + 1 := by
          dsimp only [dirtyP']; split_ifs with hjp
          · exact maskCard_setBit_le hjp
          · omega
        have hcD := maskCard_setBit_le (m := needD) hj
        dsimp only [dirtyP1, needD'] at hcP2 ⊢; omega
      refine ⟨sN, _, _, dirtyP', needD', fuel - 7, dropD', _, _, _, ((hcToU8.trans ku9).trans ku10).trans kN,
        by omega, by omega, pcN, coreN, hdp'_lt, nat_or_pow2_lt hnd_lt hj, by omega, hpsi,
        by simp, by simp [hu9_8], by simp [hA_8], by simp [hu4_8],
        fun w h0 h4 h13 h14 => by simp [h0, h4, h13, h14],
        Or.inl rfl, by simp [updateW4Cells, dstC, srcC, W4AnyCell.ofW4, W4AnyCell.ofBase, w4CellVal, w3CellVal, hDetVal],
        fun c hne => ⟨Or.inr, by simp [updateW4Cells, dstC, W4AnyCell.ofW4, hne]⟩,
        fun i hi hbf => ?_, fun i hi hbf => ?_, fun i hne => by simp [dropD', hne], hdropD'_det, by omega⟩
      · have h1 : dirtyP1.testBit i = false ∧ i ≠ j + 1 := by
          dsimp only [dirtyP'] at hbf; split_ifs at hbf with hjp
          · have ⟨ha, hb⟩ := testBit_or_eq_false hbf; rw [testBit_one_shiftLeft] at hb; exact ⟨ha, of_decide_eq_false hb⟩
          · exact ⟨hbf, by omega⟩
        have ⟨ha, hb⟩ := testBit_or_eq_false h1.1; rw [testBit_one_shiftLeft] at hb
        exact ⟨ha, fun hor => by
          rcases hor with rfl | rfl
          · simp at hb
          · exact absurd rfl h1.2⟩
      · have ⟨ha, hb⟩ := testBit_or_eq_false hbf; rw [testBit_one_shiftLeft] at hb
        exact ⟨ha, fun heq => by subst heq; simp at hb⟩

private theorem slide_scan_d_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bInit b0 b1 : Hex.Matrix Int k k}
    (hind0 : b0.independent)
    (hsodD : ∀ j (hj : j < w4QD k w4.w4SlideBeta),
      SpanOrDrop99 b0 b1 ((j + 1) * w4.w4SlideBeta) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega))
    (dropP : Nat → Nat) (dropD0 : Nat → Nat)
    (hdropD0_det : ∀ i (hi : i < w4QD k w4.w4SlideBeta),
      100 ^ dropD0 i * Hex.GramSchmidt.Int.gramDet b0 ((i + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
      99 ^ dropD0 i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem j dirtyP needD fuel : Nat) (dropD : Nat → Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : j + rem = w4QD k w4.w4SlideBeta) →
      dirtyP < 2 ^ w4QP k w4.w4SlideBeta → needD < 2 ^ w4QD k w4.w4SlideBeta → fuel ≤ w4.w4SlideFuel →
      (∀ i, j ≤ i → dropD i = dropD0 i) →
      (∀ i (hi : i < w4QD k w4.w4SlideBeta),
        100 ^ dropD i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropD i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) →
      fuel + 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) +
        7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD i) = w4.w4SlideFuel →
      s.pc = pcAt IDX_W4_SLIDE_SCAN_D →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 j →
      w4Words ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel →
      w4Words ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP →
      w4Words ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD →
      w4Words ⟨.w4Persist, 15⟩ = BitVec.ofNat 64 (w4QP k w4.w4SlideBeta) →
      w4Words ⟨.w4Persist, 29⟩ = BitVec.ofNat 64 (w4QD k w4.w4SlideBeta) →
      (∀ i, i < w4QD k w4.w4SlideBeta → w4Live ⟨.w4SavedDet, 16 + i⟩) →
      (∀ i (hi : i < w4QD k w4.w4SlideBeta), j ≤ i → w4Cells ⟨.w4SavedDet, 16 + i⟩ =
        Hex.GramSchmidt.Int.gramDet b0 ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) →
      (∀ i (hi : i < j), w4Cells ⟨.w4SavedDet, 16 + i⟩ =
        Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (k := k) (β := w4.w4SlideBeta) (q := i) (by omega) (by have := sp.hβ_64; omega)).mp (by omega); omega)) →
      (∃ t st cy dirtyP' needD' fuel', ∃ (dropD' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (240 + 18 * w4.bkzCfg.capC) + 24 ∧ cy ≤ rem * (250 + 18 * w4.bkzCfg.capC) + 24 ∧
        t.pc = pcAt IDX_W4_SLIDE_DISPATCH ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        dirtyP' < 2 ^ w4QP k w4.w4SlideBeta ∧ needD' < 2 ^ w4QD k w4.w4SlideBeta ∧ fuel' ≤ fuel ∧
        w4SlidePsi k w4.w4SlideBeta dirtyP' needD' fuel' ≤ w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel ∧
        w4Words' ⟨.w4Persist, 4⟩ = BitVec.ofNat 64 fuel' ∧
        w4Words' ⟨.w4Persist, 13⟩ = BitVec.ofNat 64 dirtyP' ∧
        w4Words' ⟨.w4Persist, 14⟩ = BitVec.ofNat 64 needD' ∧
        (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 0⟩ → w ≠ ⟨.w4Persist, 4⟩ → w ≠ ⟨.w4Persist, 13⟩ → w ≠ ⟨.w4Persist, 14⟩ → w4Words' w = w4Words w) ∧
        (∀ i, i < w4QD k w4.w4SlideBeta → w4Live' ⟨.w4SavedDet, 16 + i⟩) ∧
        (∀ i (hi : i < w4QD k w4.w4SlideBeta), w4Cells' ⟨.w4SavedDet, 16 + i⟩ =
          Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
        (∀ c : W4Cell, (∀ i, i < w4QD k w4.w4SlideBeta → c ≠ ⟨.w4SavedDet, 16 + i⟩) → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
        (∀ i (hi : i < w4QP k w4.w4SlideBeta), dirtyP'.testBit i = false →
          dirtyP.testBit i = false ∧
          (∀ (hid : i < w4QD k w4.w4SlideBeta), j ≤ i → Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hid; omega) =
            Hex.GramSchmidt.Int.gramDet b0 ((i + 1) * w4.w4SlideBeta)
              (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hid; omega)) ∧
          (∀ (hi1 : 1 ≤ i) (hid : i - 1 < w4QD k w4.w4SlideBeta), j ≤ i - 1 → Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta)
            (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) =
            Hex.GramSchmidt.Int.gramDet b0 (i * w4.w4SlideBeta)
              (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega))) ∧
        (∀ i (hi : i < w4QD k w4.w4SlideBeta), needD'.testBit i = false →
          needD.testBit i = false ∧ (j ≤ i → Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) =
            Hex.GramSchmidt.Int.gramDet b0 ((i + 1) * w4.w4SlideBeta)
              (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega))) ∧
        (∀ i (hi : i < w4QD k w4.w4SlideBeta),
          100 ^ dropD' i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
          99 ^ dropD' i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
        fuel' + 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) +
          7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD' i) = w4.w4SlideFuel) ∨
      (∃ t st cy, ∃ (dropD' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (240 + 18 * w4.bkzCfg.capC) + 24 ∧ cy ≤ rem * (250 + 18 * w4.bkzCfg.capC) + 24 ∧
        t.pc = pcAt IDX_W4_ESCAPE ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        (∀ i (hi : i < w4QD k w4.w4SlideBeta),
          100 ^ dropD' i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
          99 ^ dropD' i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
            (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
        w4.w4SlideFuel < 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP i) +
          7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD' i)) := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  have hv29 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 29 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 29 (w4Persist_placed 29 (by decide))
  have hsd := (w4Segs_SLIDE_DISPATCH w4 esc hw3).seg_SLIDE_SCAN_D
  unfold segW4_SLIDE_SCAN_D at hsd
  obtain ⟨d0, h⟩ := codeSlice_w4Seq_cons hsd; obtain ⟨d1, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d2, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, Nat.add_assoc] at d1 d2
  induction rem with
  | zero =>
    intro j dirtyP needD fuel dropD s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hsum hdp hnd hfl hdropEq hdropDet hfeq hpc core hZ hW4 hW13 hW14 hW15 hW29 hSL hSV0 hSV1
    left
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
      .x5 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using d0)
      s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
      .x6 (by decide) .w4Persist 29 (w4Persist_placed 29 (by decide)) hv29 (by simpa only [W4WordKind.toRegion] using d1)
      s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D; omega)
      (by unfold IDX_W4_SLIDE_DISPATCH; omega) .x5 .x6 (codeSlice_head d2) (codeSlice_head (codeSlice_tail d2)) s2 pc2
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ, r2_6, hW29, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    exact ⟨s3, _, _, dirtyP, needD, fuel, dropD, w4Live, w4Cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3),
      hdp, hnd, le_rfl, le_rfl, hW4, hW13, hW14, fun _ _ _ _ _ => rfl, hSL,
      fun i hi => hSV1 i (by omega), fun _ _ => ⟨id, rfl⟩,
      fun i hi hbf => ⟨hbf, fun hid hge => by omega, fun hi1 hid hge => by omega⟩,
      fun i hi hbf => ⟨hbf, fun hge => by omega⟩,
      hdropDet, hfeq⟩
  | succ rem' ih =>
    intro j dirtyP needD fuel dropD s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hsum hdp hnd hfl hdropEq hdropDet hfeq hpc core hZ hW4 hW13 hW14 hW15 hW29 hSL hSV0 hSV1
    have hj : j < w4QD k w4.w4SlideBeta := by omega
    have hj_k := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj
    have hdrop0_j := hdropEq j le_rfl ▸ hdropD0_det j hj
    rcases slide_scan_d_body_at hs sp hk2 hkp hp hinput hsodD j dirtyP needD fuel hj hdp hnd hfl dropP dropD
        hdropDet hdrop0_j hfeq core hpc hZ hW4 hW13 hW14 hW15 hW29 (hSL j hj) (hSV0 j hj le_rfl)
        (gramDet_pos_all b0 hind0 ((j + 1) * w4.w4SlideBeta) (by omega)) with
      ⟨s1, st1, cy1, dp1, nd1, fl1, dD1, w4L1, w4C1, w4W1, k1, hst1, hcy1, pc1, core1,
        hdp1, hnd1, hfl1, hpsi1, h1_Z, h1_W4, h1_W13, h1_W14, h1_Woth, h1_SLj, h1_SVj, h1_Coth,
        h1_dpF, h1_ndF, h1_dDoth, h1_dDdet, h1_feq⟩ |
      ⟨sE, stE, cyE, dDE, w4LE, w4CE, w4WE, kE, hstE, hcyE, pcE, coreE, hdDE, hexhE⟩
    · rcases ih (j + 1) dp1 nd1 fl1 dD1 s1 live w3Live w4L1 cells w3Cells w4C1 words w3Words w4W1
          (by omega) hdp1 hnd1 (hfl1.trans hfl)
          (fun i hi => (h1_dDoth i (by omega)).trans (hdropEq i (by omega))) h1_dDdet h1_feq pc1 core1
          h1_Z h1_W4 h1_W13 h1_W14
          ((h1_Woth _ (by decide) (by decide) (by decide) (by decide)).trans hW15)
          ((h1_Woth _ (by decide) (by decide) (by decide) (by decide)).trans hW29)
          (fun i hi => by
            by_cases hij : i = j
            · subst hij; exact h1_SLj
            · exact (h1_Coth _ (by intro h; have := congrArg W4Cell.index h; dsimp at this; omega)).1 (hSL i hi))
          (fun i hi hge => (h1_Coth _ (by intro h; have := congrArg W4Cell.index h; dsimp at this; omega)).2.trans (hSV0 i hi (by omega)))
          (fun i hi => by
            by_cases hij : i = j
            · subst hij; exact h1_SVj
            · exact (h1_Coth _ (by intro h; have := congrArg W4Cell.index h; dsimp at this; omega)).2.trans (hSV1 i (by omega))) with
        ⟨t, st2, cy2, dp2, nd2, fl2, dD2, w4L2, w4C2, w4W2, k2, hst2, hcy2, pc2, core2,
          hdp2, hnd2, hfl2, hpsi2, h2_W4, h2_W13, h2_W14, h2_Woth, h2_SL, h2_SV, h2_Coth,
          h2_dpF, h2_ndF, h2_dDdet, h2_feq⟩ |
        ⟨t, st2, cy2, dD2, w4L2, w4C2, w4W2, k2, hst2, hcy2, pc2, core2, h2_dDdet, h2_exh⟩
      · left
        refine ⟨t, _, _, dp2, nd2, fl2, dD2, w4L2, w4C2, w4W2, k1.trans k2, ?_, ?_, pc2, core2,
          hdp2, hnd2, hfl2.trans hfl1, hpsi2.trans hpsi1, h2_W4, h2_W13, h2_W14,
          fun w h0 h4 h13 h14 => (h2_Woth w h0 h4 h13 h14).trans (h1_Woth w h0 h4 h13 h14),
          h2_SL, h2_SV,
          fun c hc => ⟨fun hl => (h2_Coth c hc).1 ((h1_Coth c (hc j hj)).1 hl), (h2_Coth c hc).2.trans (h1_Coth c (hc j hj)).2⟩,
          fun i hi hbf => ?_, fun i hi hbf => ?_, h2_dDdet, h2_feq⟩
        · have : (rem' + 1) * (240 + 18 * w4.bkzCfg.capC) = rem' * (240 + 18 * w4.bkzCfg.capC) + (240 + 18 * w4.bkzCfg.capC) := by ring
          omega
        · have : (rem' + 1) * (250 + 18 * w4.bkzCfg.capC) = rem' * (250 + 18 * w4.bkzCfg.capC) + (250 + 18 * w4.bkzCfg.capC) := by ring
          omega
        · obtain ⟨hbf1, heq2a, heq2b⟩ := h2_dpF i hi hbf
          obtain ⟨hbf0, heq1⟩ := h1_dpF i hi hbf1
          refine ⟨hbf0, fun hid hge => ?_, fun hi1 hid hge => ?_⟩
          · by_cases hij : i = j
            · subst hij; exact heq1 (Or.inl rfl)
            · exact heq2a hid (by omega)
          · by_cases hij : i - 1 = j
            · have hi_eq : i = j + 1 := by omega
              subst hi_eq; exact heq1 (Or.inr rfl)
            · exact heq2b hi1 hid (by omega)
        · obtain ⟨hbf1, heq2⟩ := h2_ndF i hi hbf
          obtain ⟨hbf0, heq1⟩ := h1_ndF i hi hbf1
          exact ⟨hbf0, fun hge => if hij : i = j then by subst hij; exact heq1 rfl else heq2 (by omega)⟩
      · right
        refine ⟨t, _, _, dD2, w4L2, w4C2, w4W2, k1.trans k2, ?_, ?_, pc2, core2, h2_dDdet, h2_exh⟩
        · have : (rem' + 1) * (240 + 18 * w4.bkzCfg.capC) = rem' * (240 + 18 * w4.bkzCfg.capC) + (240 + 18 * w4.bkzCfg.capC) := by ring
          omega
        · have : (rem' + 1) * (250 + 18 * w4.bkzCfg.capC) = rem' * (250 + 18 * w4.bkzCfg.capC) + (250 + 18 * w4.bkzCfg.capC) := by ring
          omega
    · right
      refine ⟨sE, stE, cyE, dDE, w4LE, w4CE, w4WE, kE, ?_, ?_, pcE, coreE, hdDE, hexhE⟩
      · have : (rem' + 1) * (240 + 18 * w4.bkzCfg.capC) = rem' * (240 + 18 * w4.bkzCfg.capC) + (240 + 18 * w4.bkzCfg.capC) := by ring
        omega
      · have : (rem' + 1) * (250 + 18 * w4.bkzCfg.capC) = rem' * (250 + 18 * w4.bkzCfg.capC) + (250 + 18 * w4.bkzCfg.capC) := by ring
        omega

/-- Master `SLIDE_AFTER_CALL` execution theorem (`IDX_W4_SLIDE_AFTER_CALL`):
scans all `Q_P` primal and `Q_D` dual cuts, landing EITHER at `IDX_W4_SLIDE_DISPATCH` with
preserved `W4SlideMathInv ∧ W4SlideMemInv ∧ Ψ' ≤ Ψ_mid`, OR at `IDX_W4_ESCAPE` with fuel exhausted! -/
theorem blkW4_slide_after_call_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bInit b0 b1 : Hex.Matrix Int k k}
    {dirtyP0 needD0 dirtyP_mid needD_mid fuel : Nat} {dropP0 dropD0 : Nat → Nat}
    (mInv0 : W4SlideMathInv w4.w4SlideBeta (w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta)
      bInit b0 dirtyP0 needD0 fuel w4.w4SlideFuel dropP0 dropD0)
    (hdp_mid_lt : dirtyP_mid < 2 ^ w4QP k w4.w4SlideBeta)
    (hnd_mid_lt : needD_mid < 2 ^ w4QD k w4.w4SlideBeta)
    (hsodP : ∀ j (hj : j < w4QP k w4.w4SlideBeta),
      SpanOrDrop99 b0 b1 (j * w4.w4SlideBeta + 1) (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega))
    (hsodD : ∀ j (hj : j < w4QD k w4.w4SlideBeta),
      SpanOrDrop99 b0 b1 ((j + 1) * w4.w4SlideBeta) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega))
    (hpres_blocks : ∀ (dp' nd' : Nat),
      (∀ j (hj : j < w4QP k w4.w4SlideBeta), dp'.testBit j = false →
        dirtyP_mid.testBit j = false ∧
        Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta + 1) (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega) =
          Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1) (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega) ∧
        (∀ (hjd : j < w4QD k w4.w4SlideBeta),
          Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hjd; omega) =
            Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hjd; omega)) ∧
        (∀ (hj1 : 1 ≤ j) (hjd : j - 1 < w4QD k w4.w4SlideBeta),
          Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta) (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega) =
            Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta) (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hj; omega))) →
      (∀ j (hj : j < w4QD k w4.w4SlideBeta), nd'.testBit j = false →
        needD_mid.testBit j = false ∧
        Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega) =
          Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega) ∧
        Hex.GramSchmidt.Int.gramDet b1 (j * w4.w4SlideBeta + 1)
          (by have h1 := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; have h2 : (j + 1) * w4.w4SlideBeta = j * w4.w4SlideBeta + w4.w4SlideBeta := Nat.succ_mul j _; omega) =
          Hex.GramSchmidt.Int.gramDet b0 (j * w4.w4SlideBeta + 1)
            (by have h1 := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; have h2 : (j + 1) * w4.w4SlideBeta = j * w4.w4SlideBeta + w4.w4SlideBeta := Nat.succ_mul j _; omega) ∧
        (j + 1 < w4QP k w4.w4SlideBeta →
          Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * w4.w4SlideBeta + 1) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega) =
            Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * w4.w4SlideBeta + 1) (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hj; omega))) →
      (∀ j, j < w4QP k w4.w4SlideBeta → dp'.testBit j = false → PrimalClean99 b1 (j * w4.w4SlideBeta) (min ((j + 1) * w4.w4SlideBeta) k)) ∧
      (∀ j, j < w4QD k w4.w4SlideBeta → nd'.testBit j = false →
        DualClean99 b1 (j * w4.w4SlideBeta + 1) (min ((j + 1) * w4.w4SlideBeta + 1) k) (Nat.min_le_right _ _) ∧
        (j * w4.w4SlideBeta + 1 + w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta < min ((j + 1) * w4.w4SlideBeta + 1) k →
          W3FrameClean b1 1 (j * w4.w4SlideBeta + 1) (min ((j + 1) * w4.w4SlideBeta + 1) k)
            (w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta) mInv0.hb1_pos (Nat.min_le_right _ _))))
    (hfull1 : Hex.GramSchmidt.Int.gramDet b1 k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl)
    {s0 : State} {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_SLIDE_AFTER_CALL)
    (memMid : W4SlideMemInv w4 k b0 dirtyP_mid needD_mid fuel w4Live w4Cells w4Words) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    (∃ t st cy dirtyP' needD' fuel', ∃ (dropP' dropD' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ 32 * (250 + 18 * w4.bkzCfg.capC) + 80 ∧ cy ≤ 32 * (255 + 18 * w4.bkzCfg.capC) + 80 ∧
      t.pc = pcAt IDX_W4_SLIDE_DISPATCH ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      w4SlidePsi k w4.w4SlideBeta dirtyP' needD' fuel' ≤ w4SlidePsi k w4.w4SlideBeta dirtyP_mid needD_mid fuel ∧
      W4SlideMathInv w4.w4SlideBeta (w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta)
        bInit b1 dirtyP' needD' fuel' w4.w4SlideFuel dropP' dropD' ∧
      W4SlideMemInv w4 k b1 dirtyP' needD' fuel' w4Live' w4Cells' w4Words') ∨
    (∃ t st cy, ∃ (dropP' dropD' : Nat → Nat), ∃ w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ 32 * (250 + 18 * w4.bkzCfg.capC) + 80 ∧ cy ≤ 32 * (255 + 18 * w4.bkzCfg.capC) + 80 ∧
      t.pc = pcAt IDX_W4_ESCAPE ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis b1 t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      (∀ i (hi : i < w4QP k w4.w4SlideBeta),
        100 ^ dropP' i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropP' i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
          (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
      (∀ i (hi : i < w4QD k w4.w4SlideBeta),
        100 ^ dropD' i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
        99 ^ dropD' i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
          (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega)) ∧
      w4.w4SlideFuel < 5 * (∑ i ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP' i) +
        7 * (∑ i ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD' i)) := by
  intro regs4
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 := w4QP_le_16 hk1024 sp.hβ_64
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (w4ZRaw0_placed hs.cfg_valid)
  obtain ⟨hind1, hlll1, _⟩ := core0.det_info hs (by omega) hkp hp hinput
  have hdropP0_b1 : ∀ i (hi : i < w4QP k w4.w4SlideBeta),
      100 ^ dropP0 i * Hex.GramSchmidt.Int.gramDet b1 (i * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) ≤
      99 ^ dropP0 i * Hex.GramSchmidt.Int.gramDet bInit (i * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hi; omega) := fun i hi =>
    le_trans (Nat.mul_le_mul_left _ (hsodP i hi).le) (mInv0.dropP_det i hi)
  have hdropD0_b1 : ∀ i (hi : i < w4QD k w4.w4SlideBeta),
      100 ^ dropD0 i * Hex.GramSchmidt.Int.gramDet b1 ((i + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) ≤
      99 ^ dropD0 i * Hex.GramSchmidt.Int.gramDet bInit ((i + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hi; omega) := fun i hi =>
    le_trans (Nat.mul_le_mul_left _ (hsodD i hi).le) (mInv0.dropD_det i hi)
  have sl := w4Segs_SLIDE_DISPATCH w4 esc hw3
  have ha0 := sl.seg_SLIDE_AFTER_CALL; unfold segW4_SLIDE_AFTER_CALL at ha0
  obtain ⟨ac0, _⟩ := codeSlice_w4Seq_cons ha0
  obtain ⟨s1, k1, pc1, hr1, cf1, r1⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_AFTER_CALL; omega)
    .x0 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using ac0)
    s0 hpc0 core0.w3.reg29 core0.realizes hacc
  have core1 := core0.of_w4_step ((r1 .x29 (by decide)).trans core0.w3.reg29)
    ((r1 .x30 (by decide)).trans core0.w3.reg30) cf1 hr1
  have hfuel_le0 : fuel ≤ w4.w4SlideFuel := by have := mInv0.fuel_eq; omega
  rcases slide_scan_p_loop_at hs sp hk2 hkp hp hinput mInv0.indCur hsodP dropD0 dropP0 mInv0.dropP_det
      (w4QP k w4.w4SlideBeta) 0 dirtyP_mid needD_mid fuel dropP0 s1 live w3Live w4Live cells w3Cells w4Cells words w3Words _
      (Nat.zero_add _) hdp_mid_lt hnd_mid_lt hfuel_le0 (fun _ _ => rfl) hdropP0_b1 mInv0.fuel_eq
      (by simpa only [IDX_W4_SLIDE_AFTER_CALL, IDX_W4_SLIDE_SCAN_P] using pc1) core1
      (by simp [MachineState.getReg_x0]) (by simp [memMid.fuel_eq]) (by simp [memMid.dirtyP_eq])
      (by simp [memMid.needD_eq]) (by simp [memMid.qp_eq]) (by simp [memMid.qd_eq])
      memMid.savedP_live (fun i hi _ => memMid.savedP_val i hi) (fun _ h => by omega) with
    ⟨s2, st2, cy2, dp1, nd1, fl1, dP1, w4L1, w4C1, w4W1, k2, hst2, hcy2, pc2, core2,
      hdp1, hnd1, hfl1, hpsi1, h2_W4, h2_W13, h2_W14, h2_Woth, h2_SL, h2_SV, h2_Coth,
      h2_dpF, h2_ndF, h2_dPdet, h2_feq⟩ |
    ⟨sE, stE, cyE, dPE, w4LE, w4CE, w4WE, kE, hstE, hcyE, pcE, coreE, hdPE, hexhE⟩
  · -- Now execute `SLIDE_SCAN_D_INIT` + `slide_scan_d_loop_at`:
    have hsdi := sl.seg_SLIDE_SCAN_D_INIT; unfold segW4_SLIDE_SCAN_D_INIT at hsdi
    obtain ⟨di0, _⟩ := codeSlice_w4Seq_cons hsdi
    obtain ⟨s3, k3, pc3, hr3, cf3, r3⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_SLIDE_SCAN_D_INIT; omega)
      .x0 (by decide) .w4ZRaw 0 (w4ZRaw0_placed hs.cfg_valid) hvZ0 (by simpa only [W4WordKind.toRegion, Nat.mul_zero] using di0)
      s2 pc2 core2.w3.reg29 core2.realizes hacc
    have core3 := core2.of_w4_step ((r3 .x29 (by decide)).trans core2.w3.reg29)
      ((r3 .x30 (by decide)).trans core2.w3.reg30) cf3 hr3
    have hD_ne_P : ∀ q, q < w4QD k w4.w4SlideBeta → ∀ i, i < w4QP k w4.w4SlideBeta → (⟨.w4SavedDet, 16 + q⟩ : W4Cell) ≠ ⟨.w4SavedDet, i⟩ := by
      intro q _ i hi h; have := congrArg W4Cell.index h; dsimp at this; omega
    have hP_ne_D : ∀ q, q < w4QP k w4.w4SlideBeta → ∀ i, i < w4QD k w4.w4SlideBeta → (⟨.w4SavedDet, q⟩ : W4Cell) ≠ ⟨.w4SavedDet, 16 + i⟩ := by
      intro q hq i _ h; have := congrArg W4Cell.index h; dsimp at this; omega
    rcases slide_scan_d_loop_at hs sp hk2 hkp hp hinput mInv0.indCur hsodD dP1 dropD0 mInv0.dropD_det
        (w4QD k w4.w4SlideBeta) 0 dp1 nd1 fl1 dropD0 s3 live w3Live w4L1 cells w3Cells w4C1 words w3Words _
        (Nat.zero_add _) hdp1 hnd1 (hfl1.trans hfuel_le0) (fun _ _ => rfl) hdropD0_b1 h2_feq
        (by simpa only [IDX_W4_SLIDE_SCAN_D_INIT, IDX_W4_SLIDE_SCAN_D] using pc3) core3
        (by simp [MachineState.getReg_x0]) (by simp [h2_W4]) (by simp [h2_W13]) (by simp [h2_W14])
        (by simp [h2_Woth ⟨.w4Persist, 15⟩ (by decide) (by decide) (by decide) (by decide), memMid.qp_eq])
        (by simp [h2_Woth ⟨.w4Persist, 29⟩ (by decide) (by decide) (by decide) (by decide), memMid.qd_eq])
        (fun i hi => (h2_Coth _ (hD_ne_P i hi)).1 (memMid.savedD_live i hi))
        (fun i hi _ => (h2_Coth _ (hD_ne_P i hi)).2.trans (memMid.savedD_val i hi)) (fun _ h => by omega) with
      ⟨s4, st4, cy4, dp2, nd2, fl2, dD2, w4L2, w4C2, w4W2, k4, hst4, hcy4, pc4, core4,
        hdp2, hnd2, hfl2, hpsi2, h4_W4, h4_W13, h4_W14, h4_Woth, h4_SL, h4_SV, h4_Coth,
        h4_dpF, h4_ndF, h4_dDdet, h4_feq⟩ |
      ⟨sE, stE, cyE, dDE, w4LE, w4CE, w4WE, kE, hstE, hcyE, pcE, coreE, hdDE, hexhE⟩
    · left
      have ⟨hPrimal, hDual⟩ := hpres_blocks dp2 nd2
        (fun j hj hbf => by
          obtain ⟨hbf1, heqDj, heqDjP⟩ := h4_dpF j hj hbf
          obtain ⟨hbf0, heqP⟩ := h2_dpF j hj hbf1
          exact ⟨hbf0, heqP (Nat.zero_le _), fun hjd => heqDj hjd (Nat.zero_le _), fun hj1 hjd => heqDjP hj1 hjd (Nat.zero_le _)⟩)
        (fun j hj hbf => by
          obtain ⟨hbf1, heqD⟩ := h4_ndF j hj hbf
          obtain ⟨hbf0, heqP1, heqP2⟩ := h2_ndF j hj hbf1
          exact ⟨hbf0, heqD (Nat.zero_le _), heqP1 (Nat.zero_le _), fun hjp => heqP2 (Nat.zero_le _) hjp⟩)
      have hW4_keep : ∀ idx, idx ≠ 4 → idx ≠ 13 → idx ≠ 14 → w4W2 ⟨.w4Persist, idx⟩ = w4Words ⟨.w4Persist, idx⟩ := fun idx h4 h13 h14 => by
        rw [h4_Woth ⟨.w4Persist, idx⟩ (fun h => by cases h) (by intro h; cases h; exact h4 rfl) (by intro h; cases h; exact h13 rfl) (by intro h; cases h; exact h14 rfl)]
        have hstep1 : w4W1 ⟨.w4Persist, idx⟩ = w4Words ⟨.w4Persist, idx⟩ := by
          have := h2_Woth ⟨.w4Persist, idx⟩ (fun h => by cases h) (by intro h; cases h; exact h4 rfl) (by intro h; cases h; exact h13 rfl) (by intro h; cases h; exact h14 rfl)
          simpa using this
        simpa using hstep1
      refine ⟨s4, _, _, dp2, nd2, fl2, dP1, dD2, w4L2, w4C2, w4W2, ((k1.trans k2).trans k3).trans k4, ?_, ?_, pc4, core4,
        hpsi2.trans hpsi1,
        ⟨hk2, mInv0.hβ2, mInv0.hβ96, mInv0.hb1_pos, mInv0.indInit, mInv0.lllInit, hind1, hlll1,
          hfull1.trans mInv0.fullDet, hdp2, hnd2, hPrimal, hDual, h2_dPdet, h4_dDdet, h4_feq⟩,
        ⟨hk2, memMid.hβ1, (hW4_keep 0 (by decide) (by decide) (by decide)).trans memMid.state1,
          h4_W4, h4_W13, h4_W14,
          (hW4_keep 15 (by decide) (by decide) (by decide)).trans memMid.qp_eq,
          (hW4_keep 29 (by decide) (by decide) (by decide)).trans memMid.qd_eq,
          fun q hq => (h4_Coth _ (hP_ne_D q hq)).1 (h2_SL q hq),
          fun q hq => (h4_Coth _ (hP_ne_D q hq)).2.trans (h2_SV q hq), h4_SL, h4_SV⟩⟩
      · have h1 : w4QP k w4.w4SlideBeta * (230 + 18 * w4.bkzCfg.capC) ≤ 16 * (230 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqp16
        have h2 : w4QD k w4.w4SlideBeta * (240 + 18 * w4.bkzCfg.capC) ≤ 16 * (240 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqd16
        omega
      · have h1 : w4QP k w4.w4SlideBeta * (240 + 18 * w4.bkzCfg.capC) ≤ 16 * (240 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqp16
        have h2 : w4QD k w4.w4SlideBeta * (250 + 18 * w4.bkzCfg.capC) ≤ 16 * (250 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqd16
        omega
    · right
      refine ⟨sE, _, _, dP1, dDE, w4LE, w4CE, w4WE, ((k1.trans k2).trans k3).trans kE, ?_, ?_, pcE, coreE, h2_dPdet, hdDE, hexhE⟩
      · have h1 : w4QP k w4.w4SlideBeta * (230 + 18 * w4.bkzCfg.capC) ≤ 16 * (230 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqp16
        have h2 : w4QD k w4.w4SlideBeta * (240 + 18 * w4.bkzCfg.capC) ≤ 16 * (240 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqd16
        omega
      · have h1 : w4QP k w4.w4SlideBeta * (240 + 18 * w4.bkzCfg.capC) ≤ 16 * (240 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqp16
        have h2 : w4QD k w4.w4SlideBeta * (250 + 18 * w4.bkzCfg.capC) ≤ 16 * (250 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqd16
        omega
  · right
    refine ⟨sE, _, _, dPE, dropD0, w4LE, w4CE, w4WE, k1.trans kE, ?_, ?_, pcE, coreE, hdPE, hdropD0_b1, hexhE⟩
    · have h1 : w4QP k w4.w4SlideBeta * (230 + 18 * w4.bkzCfg.capC) ≤ 16 * (230 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqp16
      omega
    · have h1 : w4QP k w4.w4SlideBeta * (240 + 18 * w4.bkzCfg.capC) ≤ 16 * (240 + 18 * w4.bkzCfg.capC) := Nat.mul_le_mul_right _ hqp16
      omega

/-! ## Section 5: Master Slide Reduction Loop (`w4_slide_loop_at`) -/

private theorem w4_slide_loop_aux {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (certs : W4SubSolverCerts w4)
    (hkMin : w4.w4MinDim ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bInit : Hex.Matrix Int k k} :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let b1 := w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta
    let stepCap := w4SlideCallCap w4 maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 + w4SlideStepOverhead w4
    ∀ (n : Nat) (bCur : Hex.Matrix Int k k) (dirtyP needD fuel : Nat) (firstDone : Bool)
      (dropP dropD : Nat → Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      w4SlidePsi k w4.w4SlideBeta dirtyP needD fuel ≤ n →
      s.pc = pcAt IDX_W4_SLIDE_DISPATCH →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bCur s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      W4SlideMathInv w4.w4SlideBeta b1 bInit bCur dirtyP needD fuel w4.w4SlideFuel dropP dropD →
      W4SlideMemInv w4 k bCur dirtyP needD fuel w4Live w4Cells w4Words →
      (firstDone = true → w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64) →
      (firstDone = false → dirtyP.testBit 0 = true) →
      ∃ (bOut : Hex.Matrix Int k k) (t : State) (st cy : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop) (w4Live' : W4Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int) (w4Cells' : W4Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word) (w4Words' : W4Word → Word),
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ n * stepCap + 30 ∧ cy ≤ n * stepCap + 30 ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bOut t
          live' w3Live' w4Live' cells' w3Cells' w4Cells' words' w3Words' w4Words' ∧
        ((t.pc = pcAt IDX_W4_PREP ∧ HasW4SlideCleanD bOut w4.w4SlideBeta b1) ∨
         (t.pc = pcAt IDX_W4_ESCAPE ∧
          w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64 ∧
          Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet bInit k le_rfl ∧
          ∃ (dropP' dropD' : Nat → Nat),
            (∀ q (hq : q < w4QP k w4.w4SlideBeta),
              100 ^ dropP' q * Hex.GramSchmidt.Int.gramDet bOut (q * w4.w4SlideBeta + 1)
                (by have := (lt_w4QP_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega) ≤
              99 ^ dropP' q * Hex.GramSchmidt.Int.gramDet bInit (q * w4.w4SlideBeta + 1)
                (by have := (lt_w4QP_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega)) ∧
            (∀ q (hq : q < w4QD k w4.w4SlideBeta),
              100 ^ dropD' q * Hex.GramSchmidt.Int.gramDet bOut ((q + 1) * w4.w4SlideBeta)
                (by have := (lt_w4QD_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega) ≤
              99 ^ dropD' q * Hex.GramSchmidt.Int.gramDet bInit ((q + 1) * w4.w4SlideBeta)
                (by have := (lt_w4QD_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega)) ∧
            w4.w4SlideFuel < 5 * (∑ q ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP' q) +
              7 * (∑ q ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD' q))) := by
  intro regs4 b1 stepCap n
  have hk2 : 2 ≤ k := by have := sp.hβ_64; have := sp.hβ_le_min; omega
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  induction n with
  | zero =>
    intro bCur dirtyP needD fuel firstDone dropP dropD s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hpsi hpc core mInv memInv _ _
    have hdp0 : dirtyP = 0 := (maskCard_eq_zero_iff mInv.dirtyP_lt).mp (by unfold w4SlidePsi at hpsi; omega)
    have hnd0 : needD = 0 := (maskCard_eq_zero_iff mInv.needD_lt).mp (by unfold w4SlidePsi at hpsi; omega)
    obtain ⟨t, bs, k1, hbs, pc1, _, core1, hclean⟩ :=
      (blkW4_slide_dispatch_at hs sp hk2 hkp hp core hpc mInv memInv).1 ⟨hdp0, hnd0⟩
    exact ⟨bCur, t, bs, bs, live, w3Live, w4Live, cells, w3Cells, w4Cells, words, w3Words, w4Words,
      k1, by omega, by omega, core1, Or.inl ⟨pc1, hclean⟩⟩
  | succ n' ih =>
    intro bCur dirtyP needD fuel firstDone dropP dropD s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hpsi hpc core mInv memInv hAct hBit0
    have hdisp := blkW4_slide_dispatch_at hs sp hk2 hkp hp core hpc mInv memInv
    by_cases hdp0 : dirtyP = 0
    · by_cases hnd0 : needD = 0
      · obtain ⟨t, bs, k1, hbs, pc1, _, core1, hclean⟩ := hdisp.1 ⟨hdp0, hnd0⟩
        exact ⟨bCur, t, bs, bs, live, w3Live, w4Live, cells, w3Cells, w4Cells, words, w3Words, w4Words,
          k1, by omega, by omega, core1, Or.inl ⟨pc1, hclean⟩⟩
      · -- Dual block `D_q`! Note `firstDone` MUST be `true` since `dirtyP = 0`!
        have hfdT : firstDone = true := by
          cases firstDone
          · have := hBit0 rfl; rw [hdp0, Nat.zero_testBit] at this; cases this
          · rfl
        obtain ⟨q, s1, st1, cy1, ndMid, w4W1, hq_lt, hqbit, k1, hst1, hcy1, pc1, core1, hndEq, hndMidLt,
          hpsiMid, memMid, h1_21, h1_22, h1_23⟩ := hdisp.2.2 hdp0 hnd0
        have hq_k := (lt_w4QD_iff (by omega) (by have := sp.hβ_64; omega)).mp hq_lt
        have hq_add : (q + 1) * w4.w4SlideBeta = q * w4.w4SlideBeta + w4.w4SlideBeta := Nat.succ_mul q _
        have hdiff_eq : (q + 1) * w4.w4SlideBeta + 1 - (q * w4.w4SlideBeta + 1) = w4.w4SlideBeta := by omega
        obtain ⟨bNext, _, lastCh, s2, st2, cy2, l2, w3l2, c2, w3c2, w2, w3w2, k2, hst2, hcy2, pc2, core2,
            h2_act, hrel2, hfc2⟩ :=
          w4_slide_call_at (mode := true) hs certs hk2 hkp hp (by have := sp.hβ_64; omega) hq_k (by have := sp.hβ_le_cfg; omega)
            (by have := sp.hβ_le_dual; omega) basis hinput bCur s1 core1 pc1 h1_21 h1_22 h1_23 (fun _ => hAct hfdT)
        obtain ⟨s3, bs3, k3, hbs3, pc3, _, core3⟩ :=
          (blkW4_entry_dispatch_at hs sp.hmin_lt hk1024 hkp hp core2 pc2 1 (Or.inr (Or.inl rfl)) memMid.state1).1 rfl
        have hrel_sod := w4_slide_dual_cuts_sod hk2 (by have := sp.hβ_64; omega) hq_lt hrel2
        have hfcSelf : lastCh = false → q * w4.w4SlideBeta + 1 + b1 < (q + 1) * w4.w4SlideBeta + 1 →
            W3FrameClean bNext 1 (q * w4.w4SlideBeta + 1) ((q + 1) * w4.w4SlideBeta + 1) b1 mInv.hb1_pos hq_k := by
          intro hlc hlt; have h := hfc2 hlc (by rw [hdiff_eq]; exact hlt)
          simpa only [b1, hdiff_eq, ↓reduceIte] using h
        have hpresD := w4_slide_preserve_after_dual hk2 (by have := sp.hβ_64; omega) mInv.hb1_pos hq_lt mInv.indCur hrel2 hfcSelf
        have hfull2 : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet bCur k le_rfl :=
          core2.w3.fullDet.trans core.w3.fullDet.symm
        rcases blkW4_slide_after_call_at hs sp hk2 hkp hp hinput mInv (Nat.pow_pos (by decide))
            hndMidLt hrel_sod.1 hrel_sod.2
            (fun dp' nd' hdpF hndF => ⟨fun j hj hbf => by
              obtain ⟨_, hEqP, hEqDj, hEqDjP⟩ := hdpF j hj hbf
              exact hpresD.1 j hj (mInv.primal_clean j hj (by rw [hdp0, Nat.zero_testBit])) hEqP hEqDj hEqDjP,
              fun j hj hbf => by
                obtain ⟨hndMidF, hEqD, hEqPl, hEqPr⟩ := hndF j hj hbf
                exact hpresD.2 j hj (fun heq => by subst heq; exact hEqD)
                  (fun hne => by
                    have hnd0F : needD.testBit j = false := by
                      rw [hndEq, Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false hne, Bool.xor_false] at hndMidF
                      exact hndMidF
                    exact mInv.dual_clean j hj hnd0F)
                  (fun hlt => hEqPr (by have := w4QD_le_w4QP (β := w4.w4SlideBeta) hk2 (by have := sp.hβ_64; omega); omega)) (fun _ => hEqPl)⟩)
            hfull2 core3 pc3 memMid with
          ⟨s4, st4, cy4, dp2, nd2, fl2, dP2, dD2, w4L4, w4C4, w4W4, k4, hst4, hcy4, pc4, core4, hpsi4, mInv4, memInv4⟩ |
          ⟨sE, stE, cyE, dPE, dDE, w4LE, w4CE, w4WE, kE, hstE, hcyE, pcE, coreE, hdPE, hdDE, hexhE⟩
        · obtain ⟨bOut, t, stR, cyR, lR, w3lR, w4lR, cR, w3cR, w4cR, wR, w3wR, w4wR, kR, hstR, hcyR, coreR, hOut⟩ :=
            ih bNext dp2 nd2 fl2 true dP2 dD2 s4 l2 w3l2 w4L4 c2 w3c2 w4C4 w2 w3w2 w4W4
              (by rw [hdp0] at hpsi; omega) pc4 core4 mInv4 memInv4 (fun _ => h2_act) (fun h => by cases h)
          refine ⟨bOut, t, _, _, lR, w3lR, w4lR, cR, w3cR, w4cR, wR, w3wR, w4wR, (((k1.trans k2).trans k3).trans k4).trans kR,
            ?_, ?_, coreR, hOut⟩
          · have : (n' + 1) * stepCap = n' * stepCap + stepCap := by ring
            have hov : 180 + 14 + (32 * (250 + 18 * w4.bkzCfg.capC) + 80) ≤ w4SlideStepOverhead w4 := by unfold w4SlideStepOverhead; omega
            dsimp only [stepCap] at *; omega
          · have : (n' + 1) * stepCap = n' * stepCap + stepCap := by ring
            have hov : 190 + 14 + (32 * (255 + 18 * w4.bkzCfg.capC) + 80) ≤ w4SlideStepOverhead w4 := by unfold w4SlideStepOverhead; omega
            dsimp only [stepCap] at *; omega
        · refine ⟨bNext, sE, _, _, l2, w3l2, w4LE, c2, w3c2, w4CE, w2, w3w2, w4WE, (((k1.trans k2).trans k3).trans kE),
            ?_, ?_, coreE, Or.inr ⟨pcE, h2_act, hfull2.trans mInv.fullDet, dPE, dDE, hdPE, hdDE, hexhE⟩⟩
          · have : (n' + 1) * stepCap = n' * stepCap + stepCap := by ring
            have hov : 180 + 14 + (32 * (250 + 18 * w4.bkzCfg.capC) + 80) ≤ w4SlideStepOverhead w4 := by unfold w4SlideStepOverhead; omega
            dsimp only [stepCap] at *; omega
          · have : (n' + 1) * stepCap = n' * stepCap + stepCap := by ring
            have hov : 190 + 14 + (32 * (255 + 18 * w4.bkzCfg.capC) + 80) ≤ w4SlideStepOverhead w4 := by unfold w4SlideStepOverhead; omega
            dsimp only [stepCap] at *; omega
    · -- Primal block `P_q`!
      obtain ⟨q, s1, st1, cy1, dpMid, ndMid, w4W1, hq_lt, hqbit, hq0_of_bit0, k1, hst1, hcy1, pc1, core1,
        hdpEq, hdpMidLt, hndMidLt, hndMidF, hpsiMid, memMid, h1_21, h1_22, h1_23⟩ := hdisp.2.1 hdp0
      have hq_k := (lt_w4QP_iff hk2 (by have := sp.hβ_64; omega)).mp hq_lt
      have hq_add : (q + 1) * w4.w4SlideBeta = q * w4.w4SlideBeta + w4.w4SlideBeta := Nat.succ_mul q _
      have hWAct_call : min ((q + 1) * w4.w4SlideBeta) k - q * w4.w4SlideBeta ≤ w4.bkzCfg.betaLvl1 →
          w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64 := by
        intro hle
        cases hfd : firstDone with
        | true => exact hAct hfd
        | false =>
          exfalso
          have hq0 : q = 0 := hq0_of_bit0 (hBit0 hfd)
          subst hq0
          have hmin : min ((0 + 1) * w4.w4SlideBeta) k = w4.w4SlideBeta := by simp only [Nat.zero_add, Nat.one_mul]; exact Nat.min_eq_left (by have := sp.hβ_le_min; omega)
          rw [hmin, Nat.zero_mul, Nat.sub_zero] at hle
          have := sp.hβ_gt_b1; omega
      obtain ⟨bNext, _, lastCh, s2, st2, cy2, l2, w3l2, c2, w3c2, w2, w3w2, k2, hst2, hcy2, pc2, core2,
          h2_act, hrel2, _⟩ :=
        w4_slide_call_at (mode := false) hs certs hk2 hkp hp (by have := sp.hβ_64; omega) (Nat.min_le_right _ _)
          (by have := sp.hβ_le_cfg; omega) (by have := sp.hβ_le_dual; omega) basis hinput bCur s1 core1 pc1
          h1_21 h1_22 h1_23 hWAct_call
      obtain ⟨s3, bs3, k3, hbs3, pc3, _, core3⟩ :=
        (blkW4_entry_dispatch_at hs sp.hmin_lt hk1024 hkp hp core2 pc2 1 (Or.inr (Or.inl rfl)) memMid.state1).1 rfl
      have hrel_sod := w4_slide_primal_cuts_sod hk2 (by have := sp.hβ_64; omega) hq_lt hrel2
      have hpresP := w4_slide_preserve_after_primal hk2 (by have := sp.hβ_64; omega) mInv.hb1_pos hq_lt mInv.indCur hrel2
      have hfull2 : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet bCur k le_rfl :=
        core2.w3.fullDet.trans core.w3.fullDet.symm
      rcases blkW4_slide_after_call_at hs sp hk2 hkp hp hinput mInv hdpMidLt hndMidLt hrel_sod.1 hrel_sod.2
          (fun dp' nd' hdpF hndF => ⟨fun j hj hbf => by
            obtain ⟨hdpMidF, hEqP, hEqDj, hEqDjP⟩ := hdpF j hj hbf
            exact hpresP.1 j hj (fun heq => by subst heq; exact hEqP)
              (fun hne => by
                have hdp0F : dirtyP.testBit j = false := by
                  rw [hdpEq, Nat.testBit_xor, testBit_one_shiftLeft, decide_eq_false hne, Bool.xor_false] at hdpMidF
                  exact hdpMidF
                exact mInv.primal_clean j hj hdp0F)
              (fun _ hjd => hEqDj hjd) (fun hgt hjd => hEqDjP (by omega) hjd),
            fun j hj hbf => by
              obtain ⟨hndMidF', _, hEqPl, hEqPr⟩ := hndF j hj hbf
              obtain ⟨hnd0F, hne1, hne2⟩ := hndMidF j hj hndMidF'
              have hd0 := mInv.dual_clean j hj hnd0F
              exact hpresP.2 j hj hne1 hne2 hd0.1 hd0.2 (fun _ => hEqPl) (fun hlt => hEqPr (by omega))⟩)
          hfull2 core3 pc3 memMid with
        ⟨s4, st4, cy4, dp2, nd2, fl2, dP2, dD2, w4L4, w4C4, w4W4, k4, hst4, hcy4, pc4, core4, hpsi4, mInv4, memInv4⟩ |
        ⟨sE, stE, cyE, dPE, dDE, w4LE, w4CE, w4WE, kE, hstE, hcyE, pcE, coreE, hdPE, hdDE, hexhE⟩
      · obtain ⟨bOut, t, stR, cyR, lR, w3lR, w4lR, cR, w3cR, w4cR, wR, w3wR, w4wR, kR, hstR, hcyR, coreR, hOut⟩ :=
          ih bNext dp2 nd2 fl2 true dP2 dD2 s4 l2 w3l2 w4L4 c2 w3c2 w4C4 w2 w3w2 w4W4
            (by omega) pc4 core4 mInv4 memInv4 (fun _ => h2_act) (fun h => by cases h)
        refine ⟨bOut, t, _, _, lR, w3lR, w4lR, cR, w3cR, w4cR, wR, w3wR, w4wR, (((k1.trans k2).trans k3).trans k4).trans kR,
          ?_, ?_, coreR, hOut⟩
        · have : (n' + 1) * stepCap = n' * stepCap + stepCap := by ring
          have hov : 200 + 14 + (32 * (250 + 18 * w4.bkzCfg.capC) + 80) ≤ w4SlideStepOverhead w4 := by unfold w4SlideStepOverhead; omega
          dsimp only [stepCap] at *; omega
        · have : (n' + 1) * stepCap = n' * stepCap + stepCap := by ring
          have hov : 210 + 14 + (32 * (255 + 18 * w4.bkzCfg.capC) + 80) ≤ w4SlideStepOverhead w4 := by unfold w4SlideStepOverhead; omega
          dsimp only [stepCap] at *; omega
      · refine ⟨bNext, sE, _, _, l2, w3l2, w4LE, c2, w3c2, w4CE, w2, w3w2, w4WE, (((k1.trans k2).trans k3).trans kE),
          ?_, ?_, coreE, Or.inr ⟨pcE, h2_act, hfull2.trans mInv.fullDet, dPE, dDE, hdPE, hdDE, hexhE⟩⟩
        · have : (n' + 1) * stepCap = n' * stepCap + stepCap := by ring
          have hov : 200 + 14 + (32 * (250 + 18 * w4.bkzCfg.capC) + 80) ≤ w4SlideStepOverhead w4 := by unfold w4SlideStepOverhead; omega
          dsimp only [stepCap] at *; omega
        · have : (n' + 1) * stepCap = n' * stepCap + stepCap := by ring
          have hov : 210 + 14 + (32 * (255 + 18 * w4.bkzCfg.capC) + 80) ≤ w4SlideStepOverhead w4 := by unfold w4SlideStepOverhead; omega
          dsimp only [stepCap] at *; omega

/-- **Master Slide Reduction Theorem** (`IDX_W4_SLIDE_INIT → IDX_W4_PREP ∨ IDX_W4_ESCAPE`):
executes `SLIDE_INIT` + the full Slide loop, terminating in `≤ w4SlideLoopCap` cycles at EITHER:
- `IDX_W4_PREP` with `HasW4SlideCleanD bOut w4.w4SlideBeta (w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta)`, OR
- `IDX_W4_ESCAPE` with `W3P_ACTIVE = 1#64` and fuel-exhausted determinant-drop witness (`5 * ∑ dropP + 7 * ∑ dropD > w4.w4SlideFuel`)! -/
theorem w4_slide_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (certs : W4SubSolverCerts w4)
    (hkMin : w4.w4MinDim ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bInit : Hex.Matrix Int k k} {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bInit s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_SLIDE_INIT)
    (hSt1 : w4Words ⟨.w4Persist, 0⟩ = 1#64) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let b1 := w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta
    let cap := w4SlideLoopCap w4 maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2
    ∃ (bOut : Hex.Matrix Int k k) (t : State) (st cy : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop) (w4Live' : W4Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int) (w4Cells' : W4Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word) (w4Words' : W4Word → Word),
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ cap ∧ cy ≤ cap ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bOut t
        live' w3Live' w4Live' cells' w3Cells' w4Cells' words' w3Words' w4Words' ∧
      ((t.pc = pcAt IDX_W4_PREP ∧ HasW4SlideCleanD bOut w4.w4SlideBeta b1) ∨
       (t.pc = pcAt IDX_W4_ESCAPE ∧
        w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64 ∧
        Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet bInit k le_rfl ∧
        ∃ (dropP' dropD' : Nat → Nat),
          (∀ q (hq : q < w4QP k w4.w4SlideBeta),
            100 ^ dropP' q * Hex.GramSchmidt.Int.gramDet bOut (q * w4.w4SlideBeta + 1)
              (by have := (lt_w4QP_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega) ≤
            99 ^ dropP' q * Hex.GramSchmidt.Int.gramDet bInit (q * w4.w4SlideBeta + 1)
              (by have := (lt_w4QP_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega)) ∧
          (∀ q (hq : q < w4QD k w4.w4SlideBeta),
            100 ^ dropD' q * Hex.GramSchmidt.Int.gramDet bOut ((q + 1) * w4.w4SlideBeta)
              (by have := (lt_w4QD_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega) ≤
            99 ^ dropD' q * Hex.GramSchmidt.Int.gramDet bInit ((q + 1) * w4.w4SlideBeta)
              (by have := (lt_w4QD_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega)) ∧
          w4.w4SlideFuel < 5 * (∑ q ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP' q) +
            7 * (∑ q ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD' q))) := by
  intro regs4 b1 cap
  have hk2 : 2 ≤ k := by have := sp.hβ_64; have := sp.hβ_le_min; omega
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hqp16 := w4QP_le_16 hk1024 sp.hβ_64
  have hqd16 := w4QD_le_16 hk1024 sp.hβ_64
  obtain ⟨s1, st1, cy1, w4L1, w4C1, w4W1, k1, hst1, hcy1, pc1, core1, mInv1, memInv1, hbit0⟩ :=
    blkW4_slide_init_at hs sp certs hk2 hkp hp hinput core0 hpc0 hSt1
  have hpsi0 : w4SlidePsi k w4.w4SlideBeta (2 ^ w4QP k w4.w4SlideBeta - 1) (2 ^ w4QD k w4.w4SlideBeta - 1)
      w4.w4SlideFuel ≤ 64 + w4.w4SlideFuel := by
    unfold w4SlidePsi
    have h1 := maskCard_le (w4QP k w4.w4SlideBeta) (2 ^ w4QP k w4.w4SlideBeta - 1)
    have h2 := maskCard_le (w4QD k w4.w4SlideBeta) (2 ^ w4QD k w4.w4SlideBeta - 1)
    omega
  obtain ⟨bOut, t, st2, cy2, l2, w3l2, w4l2, c2, w3c2, w4c2, w2, w3w2, w4w2, k2, hst2, hcy2, core2, hOut⟩ :=
    w4_slide_loop_aux hs sp certs hkMin hkp hp hinput (64 + w4.w4SlideFuel) bInit _ _ _ false _ _
      s1 live w3Live w4L1 cells w3Cells w4C1 words w3Words w4W1 hpsi0 pc1 core1 mInv1 memInv1
      (fun h => by cases h) (fun _ => hbit0)
  refine ⟨bOut, t, _, _, l2, w3l2, w4l2, c2, w3c2, w4c2, w2, w3w2, w4w2, k1.trans k2, ?_, ?_, core2, hOut⟩
  · unfold cap w4SlideLoopCap; omega
  · unfold cap w4SlideLoopCap; omega

end HermiteSVP.W4.ExecutionSlide

#print axioms HermiteSVP.W4.ExecutionSlide.blkW4_slide_init_at
#print axioms HermiteSVP.W4.ExecutionSlide.blkW4_slide_dispatch_at
#print axioms HermiteSVP.W4.ExecutionSlide.blkW4_slide_after_call_at
#print axioms HermiteSVP.W4.ExecutionSlide.w4_slide_loop_at
