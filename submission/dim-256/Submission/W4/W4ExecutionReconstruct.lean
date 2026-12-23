import Submission.W4.W4ExecutionBabai

/-!
# Wave-4 Collision Vector Reconstruction (`Submission/W4/W4ExecutionReconstruct.lean`)

Verified RV64IM execution of `blkW4_RECONSTRUCT` (`IDX_W4_RECONSTRUCT → IDX_W4_DONE_EXIT`):
- If `hit_flag = 0`, jumps immediately to `IDX_W4_DONE_EXIT` with `W4OutputReady` for `b_0`.
- If `hit_flag = 1` with colliding masked seeds `s₁ ≠ s₂` (`babaiSeedKey5 ... s₁ = babaiSeedKey5 ... s₂`),
  recomputes `u₁` (`slot = 0`) and `u₂` (`slot = 1`) via `sub_babai_at`, forms `du = u₁ - u₂ ≠ 0`
  in `w4U1`, reconstructs `v = ∑ du_j b_j` in `Kind.activeBasis[0..k-1]` and `‖v‖²` in `Kind.wide[0]`,
  compares `‖v‖² < D[1] = ‖b_0‖²`, overwrites `Kind.basis[0, 0..k-1]` iff `‖v‖² < ‖b_0‖²`, and
  delivers `W4OutputReady` with exact non-zero lattice membership and Gram-Schmidt norm bound!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionReconstruct

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32 Digit32Cell Digit32MemorySplice SignedMemory LimbMemory
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.Layout
  HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives
  HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros
  HermiteSVP.Bkz.W3ControlBlocks HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine
  HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.SlideMath
  HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.ExecutionEscape HermiteSVP.W4.ExecutionPrep
  HermiteSVP.W4.BabaiMath HermiteSVP.W4.ExecutionBabai
  HermiteSVP.W4.Log2DrawMath HermiteSVP.W4.BabaiSoundness HermiteSVP.W4.RandBkzBridge

/-! ## Section 1: Compact Pointer, Frame, & Capacity Helpers -/

private theorem W4Realizes.cellValid_any {w4 : W4Config} {s : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (r : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (c : W4AnyCell) (hp : c.placed w4) (hl : W4IsLive live w3Live w4Live c) :
    Digit32Cell.Valid s (c.pointer w4 heap) (c.capacity w4) ∧
    Digit32Cell.value s (c.pointer w4 heap) = w4CellVal cells w3Cells w4Cells c := by
  cases c with
  | w3 a => exact r.w3.cellValid_any a hp hl
  | w4 c => exact r.w4CellValid c hp hl

private theorem wide_const_lt_44 (i : Nat) (hi : i < 4) :
    Kind.wide.base + Kind.wide.stride * i + 16 < 2 ^ 44 := by
  have h1 : Kind.wide.base + Kind.wide.stride * 4 + 16 < 2 ^ 44 := by
    norm_num [Kind.base, Kind.stride, Kind.capacity]
  have h2 : Kind.wide.stride * i ≤ Kind.wide.stride * 4 := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem det1_const_lt_44 :
    Kind.determinant.base + Kind.determinant.stride * 1 + 16 < 2 ^ 44 := by
  norm_num [Kind.base, Kind.stride, Kind.capacity]

private theorem basis_base16_lt_44 : Kind.basis.base + 16 < 2 ^ 44 := by
  norm_num [Kind.base, Kind.stride, Kind.capacity]
private theorem basis_stride_lt_33 : Kind.basis.stride < 2 ^ 33 := by
  norm_num [Kind.stride, Kind.capacity]
private theorem activeBasis_base16_lt_44 : Kind.activeBasis.base + 16 < 2 ^ 44 := by
  norm_num [Kind.base, Kind.stride, Kind.capacity]
private theorem activeBasis_stride_lt_33 : Kind.activeBasis.stride < 2 ^ 33 := by
  norm_num [Kind.stride, Kind.capacity]

private theorem bv_shl10_ofNat {n : Nat} (h : n < 2 ^ 54) :
    BitVec.ofNat 64 n <<< (10#6).toNat = BitVec.ofNat 64 (1024 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 2 ^ (10 % 2 ^ 6) = 1024 by decide]; omega

private theorem basis_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (Kind.basis.base + Kind.basis.stride * idx) + 16) =
      (W4AnyCell.ofBase ⟨.basis, idx⟩).pointer w4 heap := by
  unfold W4AnyCell.ofBase W4AnyCell.pointer W3AnyCell.pointer AnyCell.pointer Cell.pointer Cell.offset
  dsimp only

private theorem activeBasis_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (Kind.activeBasis.base + Kind.activeBasis.stride * idx) + 16) =
      (W4AnyCell.ofBase ⟨.activeBasis, idx⟩).pointer w4 heap := by
  unfold W4AnyCell.ofBase W4AnyCell.pointer W3AnyCell.pointer AnyCell.pointer Cell.pointer Cell.offset
  dsimp only

private theorem u1_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (W4Region.w4U1.base w4 + W4Region.w4U1.stride w4 * idx) + 16) =
      (W4AnyCell.ofW4 ⟨.w4U1, idx⟩).pointer w4 heap :=
  congrArg (BitVec.ofNat 64) (by
    change heap + (W4Region.w4U1.base w4 + W4Region.w4U1.stride w4 * idx) + 16 =
      heap + (W4Region.w4U1.base w4 + idx * W4Region.w4U1.stride w4) + 16
    rw [Nat.mul_comm])

private theorem u2_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (W4Region.w4U2.base w4 + W4Region.w4U2.stride w4 * idx) + 16) =
      (W4AnyCell.ofW4 ⟨.w4U2, idx⟩).pointer w4 heap :=
  congrArg (BitVec.ofNat 64) (by
    change heap + (W4Region.w4U2.base w4 + W4Region.w4U2.stride w4 * idx) + 16 =
      heap + (W4Region.w4U2.base w4 + idx * W4Region.w4U2.stride w4) + 16
    rw [Nat.mul_comm])


private theorem core_of_scratch_step {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s t : State}
    {live live' : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live w4Live' : W4Cell → Prop}
    {cells cells' : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells w4Cells' : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words w4Words' : W4Word → Word}
    (core : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (h29 : t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : t.getReg .x30 = BitVec.ofNat 64 k)
    (hcf : ControlFrame s t (bkzHeap p k a b))
    (hreal : W4Realizes w4 t (bkzHeap p k a b) live' w3Live w4Live' cells' w3Cells w4Cells' words w3Words w4Words')
    (hkeep : ∀ c : Cell, c.kind ≠ .wide → c.kind ≠ .activeBasis → cells' (.base c) = cells (.base c)) :
    W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
      live' w3Live w4Live' cells' w3Cells w4Cells' words w3Words w4Words' := by
  have hconsts : CellLovasz64.Constants (fun c => cells' (.base c)) := by
    unfold CellLovasz64.Constants; dsimp only
    rw [hkeep CellLovasz64.constantThree (by decide) (by decide),
      hkeep CellLovasz64.constantFifty (by decide) (by decide)]
    exact core.w3.consts
  have hconstOne : cells' (.base constantOne) = 1 :=
    (hkeep constantOne (by decide) (by decide)).trans core.w3.constOne
  have hnat : ∃ sState : Hex.Internal.LLLState k k,
      sState.b = bMat ∧ TargetBounds.Boundary sState ∧
      Hex.isLLLReduced bMat (99 / 100) (1 / 2) ∧
      Controller64.NativeView (CellPlan64.project (fun c => cells' (.base c))) sState := by
    obtain ⟨sState, hb, hbd, hlll, hnv⟩ := core.w3.nativeState
    refine ⟨sState, hb, hbd, hlll, ⟨fun i j => ?_, fun i j hji => ?_, fun i => ?_⟩⟩
    · have h1 := hnv.basis i j
      simpa only [CellPlan64.project, Initializer64.Cell.toLayout] using
        (hkeep ⟨.basis, 1024 * i.val + j.val⟩ (by dsimp; decide) (by dsimp; decide)).trans h1
    · have h1 := hnv.coefficient i j hji
      simpa only [CellPlan64.project, Initializer64.Cell.toLayout] using
        (hkeep ⟨.nu, 1024 * i.val + j.val⟩ (by dsimp; decide) (by dsimp; decide)).trans h1
    · have h1 := hnv.determinant i
      simpa only [CellPlan64.project, Initializer64.Cell.toLayout] using
        (hkeep ⟨.determinant, i.val⟩ (by dsimp; decide) (by dsimp; decide)).trans h1
  exact ⟨⟨h29, h30, (hcf 1 (by decide)).trans core.w3.slotDest, (hcf 2 (by decide)).trans core.w3.slotDim,
    hreal.w3, hconsts, hconstOne, hnat, core.w3.memLattice, core.w3.fullDet⟩, hreal⟩

private theorem basis_entry_abs_lt {k : Nat} {bMat : Hex.Matrix Int k k}
    {sState : Hex.Internal.LLLState k k} (hb : sState.b = bMat) (hbd : TargetBounds.Boundary sState)
    (j c : Fin k) : |(bMat.row j)[c]| < (2 : Int) ^ (32 * 19) := by
  have hcoord := TargetBounds.Boundary.coordinate hbd j c
  change |(sState.b.row j)[c]| < TargetBounds.coordinateLimit at hcoord
  rw [hb] at hcoord
  have hlim : TargetBounds.coordinateLimit < (2 : Int) ^ (32 * 19) := by
    unfold TargetBounds.coordinateLimit; exact pow_lt_pow_right₀ (by norm_num) (by decide)
  exact lt_trans hcoord hlim

private theorem basis_entry_row0_norm_eq {k : Nat} (hk1 : 1 ≤ k) {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (hind : bMat.independent)
    (hmemLat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) :
    (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) = ∑ c : Fin k, ((bMat.row ⟨0, hk1⟩)[c]) ^ 2 := by
  let du0 : Fin 1 → Int := fun _ => 1
  have hrm := reconstruct_vec_math hind le_rfl hk1 hmemLat du0 ⟨⟨0, by decide⟩, by decide⟩
  have hfunEq : (fun c : Fin k => ∑ j : Fin 1, du0 j * (bMat.row ⟨j.val, by omega⟩)[c]) =
      fun c => (bMat.row ⟨0, hk1⟩)[c] := by
    funext c; simp [du0]
  have hR := hrm.2.2
  rw [hfunEq] at hR
  have hrhs : (∑ i : Fin 1, (((du0 i : ℝ) + ∑ j : Fin 1, if i.val < j.val then
      (du0 j : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
      else 0) ^ 2 * gsoNormR bMat i.val)) = (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : ℝ) := by
    simp only [Fin.sum_univ_one, Fin.val_zero, lt_self_iff_false, ↓reduceIte, du0, Int.cast_one, add_zero, one_pow, one_mul]
    unfold gsoNormR
    simp only [show (0 : Nat) < k by omega, ↓reduceDIte]
    rw [gso_normSq_eq_div_gramDet bMat hind ⟨0, hk1⟩]
    simp [Hex.GramSchmidt.Int.gramDet_zero]
  rw [hrhs] at hR
  exact_mod_cast hR.symm

private theorem sign_word_eq_zero_imp_nonneg {s : State} {ptr : Word} {cap : Nat}
    (vc : Digit32Cell.Valid s ptr cap)
    (h0 : s.getMem (ptr + signExtend12 (-8)) = 0#64) :
    0 ≤ Digit32Cell.value s ptr := by
  have hm8 : ptr + signExtend12 (-8) = ptr - 8 := by
    rw [show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
  rw [hm8] at h0
  have hsw := CellInputs64.sign_word s ptr cap vc
  have hs : Digit32Cell.sign s ptr = false := by
    cases hb : Digit32Cell.sign s ptr
    · rfl
    · rw [hb, h0] at hsw; cases hsw
  change (if Digit32Cell.sign s ptr then -(Digit32.value (Digit32Cell.words s ptr) : Int)
      else (Digit32.value (Digit32Cell.words s ptr) : Int)) ≥ 0
  rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.natCast_nonneg _

private theorem sign_word_ne_zero_imp_nonpos {s : State} {ptr : Word} {cap : Nat}
    (vc : Digit32Cell.Valid s ptr cap)
    (hne : s.getMem (ptr + signExtend12 (-8)) ≠ 0#64) :
    Digit32Cell.value s ptr ≤ 0 := by
  have hm8 : ptr + signExtend12 (-8) = ptr - 8 := by
    rw [show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
  rw [hm8] at hne
  have hsw := CellInputs64.sign_word s ptr cap vc
  have hs : Digit32Cell.sign s ptr = true := by
    cases hb : Digit32Cell.sign s ptr
    · rw [hb] at hsw; exact absurd hsw hne
    · rfl
  change (if Digit32Cell.sign s ptr then -(Digit32.value (Digit32Cell.words s ptr) : Int)
      else (Digit32.value (Digit32Cell.words s ptr) : Int)) ≤ 0
  rw [hs]; simp only [↓reduceIte]; exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)

/-! ## Section 2: `rec_du_loop_at` (`w4U1[j] := u1[j] - u2[j]`) -/

private theorem rec_du_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (u1 u2 : Fin mStar → Int)
    (hu1 : ∀ u : Fin mStar, |u1 u| < (2 : Int) ^ (32 * 32))
    (hu2 : ∀ u : Fin mStar, |u2 u| < (2 : Int) ^ (32 * 32)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem j : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      j + rem = mStar →
      s.pc = pcAt IDX_W4_REC_DU_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 1⟩ = BitVec.ofNat 64 j →
      w4Words ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar →
      (∀ u : Fin mStar, w4Live ⟨.w4U1, u.val⟩ ∧
        w4Cells ⟨.w4U1, u.val⟩ = if u.val < j then u1 u - u2 u else u1 u) →
      (∀ u : Fin mStar, w4Live ⟨.w4U2, u.val⟩ ∧ w4Cells ⟨.w4U2, u.val⟩ = u2 u) →
      ∃ t st cy w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * 1600 + 25 ∧ cy ≤ rem * 1600 + 25 ∧
        t.pc = pcAt IDX_W4_REC_VEC_INIT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        w4Words' ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar ∧
        (∀ u : Fin mStar, w4Live' ⟨.w4U1, u.val⟩ ∧ w4Cells' ⟨.w4U1, u.val⟩ = u1 u - u2 u) := by
  intro regs4 rem
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hpatch := w4Image_patched w4 esc hw3
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvZ1 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ7 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvU1 := w4U1_base16_lt_44 hs
  have hvU2 := w4U2_base16_lt_44 hs
  have hvW0 : W4Region.w4Work.base w4 + 16 + W4Region.w4Work.stride w4 * 0 < 2 ^ 44 := by
    have := w4Work_base16_lt_44 hs; omega
  have hseg := (w4Segs_RECONSTRUCT w4 esc hw3).seg_REC_DU_LOOP
  unfold segW4_REC_DU_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c14, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst,
    len_loadCellPtrReg, len_loadCellPtrConst, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  induction rem with
  | zero =>
    intro j s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ1 hZ7 hU1 _
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c0 s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x6 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 c1 s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_REC_DU_LOOP; omega) (by unfold IDX_W4_REC_VEC_INIT; omega)
      .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ1, r2_6, hZ7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    exact ⟨s3, _, _, w4Live, w4Cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3),
      hZ7, fun u => ⟨(hU1 u).1, by rw [(hU1 u).2, ite_eq_left (by omega)]⟩⟩
  | succ rem' ih =>
    intro j s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ1 hZ7 hU1 hU2
    have hjm : j < mStar := by omega
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c0 s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x6 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 c1 s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_REC_DU_LOOP; omega) (by unfold IDX_W4_REC_VEC_INIT; omega)
      .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ1, r2_6, hZ7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjm
    rw [ite_eq_left hlt] at pc3
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 j := (r3 .x5).trans ((r2 .x5 (by decide) (by decide)).trans (r1_5.trans hZ1))
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    obtain ⟨s4, k4, pc4, m4, r4_18, r4⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x18 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4) hvU1 (w4Work_stride_lt_33 hs) c3 s3 pc3 h3_29 h3_5
    obtain ⟨s5, k5, pc5, m5, r5_19, r5⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x19 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4U2.base w4) (W4Region.w4U2.stride w4) hvU2 (w4Work_stride_lt_33 hs) c4 s4 pc4
      ((r4 .x29 (by decide) (by decide)).trans h3_29) ((r4 .x5 (by decide) (by decide)).trans h3_5)
    obtain ⟨s6, k6, pc6, m6, r6_20, r6⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0 hvW0 c5 s5 pc5
      ((r5 .x29 (by decide) (by decide)).trans ((r4 .x29 (by decide) (by decide)).trans h3_29))
    have hm6 : s6.mem = s.mem := m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))
    have hr6 := core.realizes.of_mem_eq hm6
    set cU1 : W4AnyCell := .ofW4 ⟨.w4U1, j⟩
    set cU2 : W4AnyCell := .ofW4 ⟨.w4U2, j⟩
    set cW0 : W4AnyCell := .ofW4 ⟨.w4Work, 0⟩
    have hpU1 : cU1.placed w4 := by change j < w4.bkzCfg.maxDim; omega
    have hpU2 : cU2.placed w4 := by change j < w4.bkzCfg.maxDim; omega
    have hpW0 : cW0.placed w4 := by change 0 < 16; decide
    have hv1 := (hr6.cellValid_any cU1 hpU1 (hU1 ⟨j, hjm⟩).1)
    have hv2 := (hr6.cellValid_any cU2 hpU2 (hU2 ⟨j, hjm⟩).1)
    have hlen1 : Digit32Cell.usedLength s6 (cU1.pointer w4 (bkzHeap p k a b)) ≤ 32 := by
      apply digit32Cell_usedLength_le_of_abs_lt hv1.1 (by decide)
      rw [hv1.2]; change |w4Cells ⟨.w4U1, j⟩| < _; rw [(hU1 ⟨j, hjm⟩).2, ite_eq_right (by omega : ¬ j < j)]; exact hu1 ⟨j, hjm⟩
    have hlen2 : Digit32Cell.usedLength s6 (cU2.pointer w4 (bkzHeap p k a b)) ≤ 32 := by
      apply digit32Cell_usedLength_le_of_abs_lt hv2.1 (by decide)
      rw [hv2.2]; change |w4Cells ⟨.w4U2, j⟩| < _; rw [(hU2 ⟨j, hjm⟩).2]; exact hu2 ⟨j, hjm⟩
    have hfitsW0 : max (Digit32Cell.usedLength s6 (cU1.pointer w4 (bkzHeap p k a b)))
        (Digit32Cell.usedLength s6 (cU2.pointer w4 (bkzHeap p k a b))) + 1 ≤ cW0.capacity w4 := by
      change _ ≤ w4.w4WorkCap; have := bp.hwWorkCap_ge; omega
    obtain ⟨s7, cy7, cr7, hcy7⟩ := w4_call_add_sub hpatch true (by unfold IDX_W4_REC_DU_LOOP; omega)
      (codeSlice_head c6) s6 pc6 hr6 hacc cU1 cU2 cW0
      hpU1 (hU1 ⟨j, hjm⟩).1 hpU2 (hU2 ⟨j, hjm⟩).1 hpW0 (by simp [cU1, cW0, W4AnyCell.ofW4]) (by simp [cU2, cW0, W4AnyCell.ofW4])
      ((r6 .x18 (by decide)).trans ((r5 .x18 (by decide) (by decide)).trans (r4_18.trans (u1_ptr_eq w4 _ j))))
      ((r6 .x19 (by decide)).trans (r5_19.trans (u2_ptr_eq w4 _ j)))
      (r6_20.trans (w4Work_ptr_eq w4 _ 0)) _ _ rfl rfl hfitsW0
    -- Copy `w4Work[0]` → `w4U1[j]`
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr7.registers .x29 (Or.inl rfl)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide) (by decide)).trans ((r4 .x29 (by decide) (by decide)).trans h3_29)))
    have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
      (cr7.registers .x30 (Or.inr rfl)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide) (by decide)).trans ((r4 .x30 (by decide) (by decide)).trans h3_30)))
    obtain ⟨s8, k8, pc8, m8, r8_18, r8⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0 hvW0 c7 s7 (by rw [cr7.pc]; exact congrArg pcAt (by omega)) h7_29
    obtain ⟨s9, k9, pc9, m9, r9_5, r9⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c8 s8 pc8
      ((r8 .x29 (by decide)).trans h7_29) (cr7.realizes.of_mem_eq m8) hacc
    obtain ⟨s10, k10, pc10, m10, r10_20, r10⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x20 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4) hvU1 (w4Work_stride_lt_33 hs) c9 s9 pc9
      ((r9 .x29 (by decide) (by decide)).trans ((r8 .x29 (by decide)).trans h7_29)) (r9_5.trans hZ1)
    have hr10 := cr7.realizes.of_mem_eq (m10.trans (m9.trans m8))
    have hduVal : updateW4Cells w4Cells cW0 (w4CellVal cells w3Cells w4Cells cU1 - w4CellVal cells w3Cells w4Cells cU2) ⟨.w4Work, 0⟩ =
        u1 ⟨j, hjm⟩ - u2 ⟨j, hjm⟩ := by
      simp only [w4CellVal, updateW4Cells, W4AnyCell.ofW4, cW0, cU1, cU2, ↓reduceIte, (hU1 ⟨j, hjm⟩).2, ite_eq_right (by omega : ¬ j < j), (hU2 ⟨j, hjm⟩).2]
    have hvW0' := hr10.cellValid_any cW0 hpW0 (by change addLiveW4 w4Live cW0 ⟨.w4Work, 0⟩; left; rfl)
    have hlenW0 : Digit32Cell.usedLength s10 (cW0.pointer w4 (bkzHeap p k a b)) ≤ 33 := by
      apply digit32Cell_usedLength_le_of_abs_lt hvW0'.1 (by decide)
      rw [hvW0'.2]; change |updateW4Cells w4Cells cW0 (if true = true then _ else _) ⟨.w4Work, 0⟩| < _; simp only [↓reduceIte]; rw [hduVal]
      have h1 := hu1 ⟨j, hjm⟩; have h2 := hu2 ⟨j, hjm⟩
      have h3 : |u1 ⟨j, hjm⟩ - u2 ⟨j, hjm⟩| ≤ |u1 ⟨j, hjm⟩| + |u2 ⟨j, hjm⟩| := abs_sub _ _
      have h4 : (2 : Int) ^ (32 * 32) + (2 : Int) ^ (32 * 32) ≤ (2 : Int) ^ (32 * 33) := by rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by decide)
      linarith
    have hfitsU1 : Digit32Cell.usedLength s10 (cW0.pointer w4 (bkzHeap p k a b)) ≤ cU1.capacity w4 := by
      change _ ≤ w4.w4WorkCap; have := bp.hwWorkCap_ge; omega
    obtain ⟨s11, cr11, _⟩ := w4_call_copy hpatch (by unfold IDX_W4_REC_DU_LOOP; omega)
      (codeSlice_head c10) s10 pc10 hr10 hacc cW0 cU1
      hpW0 (by change addLiveW4 w4Live cW0 ⟨.w4Work, 0⟩; left; rfl) hpU1 (by simp [cW0, cU1, W4AnyCell.ofW4])
      ((r10 .x18 (by decide) (by decide)).trans ((r9 .x18 (by decide) (by decide)).trans (r8_18.trans (w4Work_ptr_eq w4 _ 0))))
      (r10_20.trans (u1_ptr_eq w4 _ j)) _ rfl hfitsU1
    have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr11.registers .x29 (Or.inl rfl)).trans ((r10 .x29 (by decide) (by decide)).trans ((r9 .x29 (by decide) (by decide)).trans ((r8 .x29 (by decide)).trans h7_29)))
    have h11_30 : s11.getReg .x30 = BitVec.ofNat 64 k :=
      (cr11.registers .x30 (Or.inr rfl)).trans ((r10 .x30 (by decide) (by decide)).trans ((r9 .x30 (by decide) (by decide)).trans ((r8 .x30 (by decide)).trans h7_30)))
    -- Increment `j` and loop back
    obtain ⟨s12, k12, pc12, m12, r12_5, r12⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c11 s11 (by rw [cr11.pc]; exact congrArg pcAt (by omega)) h11_29 cr11.realizes hacc
    obtain ⟨s13, k13, pc13, m13, r13_5, r13⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x5 .x5 (by decide) 1 (codeSlice_head c12) s12 pc12
    have h13_5 : s13.getReg .x5 = BitVec.ofNat 64 (j + 1) := by rw [r13_5, r12_5, hZ1, bv_add_one]
    obtain ⟨s14, k14, pc14, hr14, cf14, r14⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c13 s13 pc13
      ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide) (by decide)).trans h11_29)) (cr11.realizes.of_mem_eq (m13.trans m12)) hacc
    obtain ⟨s15, k15, pc15, m15, r15⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_REC_DU_LOOP; omega)
      (by unfold IDX_W4_REC_DU_LOOP; omega) (codeSlice_head c14) s14 pc14
    have hcf15 : ControlFrame s s15 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun m15 _).trans ((cf14 slot hsl).trans ((congrFun (m13.trans m12) _).trans
        ((cr11.controls slot hsl).trans ((congrFun (m10.trans (m9.trans m8)) _).trans
          ((cr7.controls slot hsl).trans (congrFun hm6 _))))))
    have core15 := core.of_w4_step
      ((r15 .x29).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide) (by decide)).trans h11_29))))
      ((r15 .x30).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide) (by decide)).trans h11_30))))
      hcf15 (hr14.of_mem_eq m15)
    obtain ⟨t, stR, cyR, w4LR, w4CR, w4WR, kR, hstR, hcyR, pcR, coreR, hZ7R, hU1R⟩ :=
      ih (j + 1) s15 live w3Live _ cells w3Cells _ words w3Words _ (by omega) pc15 core15
        (by simp [h13_5]) (by simp [hZ7])
        (fun u => by
          by_cases hu : u.val = j
          · refine ⟨by left; exact congrArg (W4Cell.mk .w4U1) hu, ?_⟩
            simp only [updateW4Cells, w4CellVal, W4AnyCell.ofW4, cU1, cW0, hu, ↓reduceIte]
            change updateW4Cells w4Cells cW0 (w4CellVal cells w3Cells w4Cells cU1 - w4CellVal cells w3Cells w4Cells cU2) ⟨.w4Work, 0⟩ = _
            rw [hduVal, ite_eq_left (by omega : j < j + 1)]
            exact congrArg (fun x => u1 x - u2 x) (Fin.ext hu.symm)
          · have hne : (⟨.w4U1, u.val⟩ : W4Cell) ≠ ⟨.w4U1, j⟩ := fun h => hu (by cases h; rfl)
            refine ⟨by right; right; exact (hU1 u).1, ?_⟩
            simp only [updateW4Cells, W4AnyCell.ofW4, cU1, cW0, hne, (show (⟨.w4U1, u.val⟩ : W4Cell) ≠ ⟨.w4Work, 0⟩ by intro h; cases h), ↓reduceIte, (hU1 u).2]
            by_cases hlt' : u.val < j
            · rw [ite_eq_left hlt', ite_eq_left (by omega : u.val < j + 1)]
            · rw [ite_eq_right hlt', ite_eq_right (by omega : ¬ u.val < j + 1)])
        (fun u => ⟨by right; right; exact (hU2 u).1, by
          simp only [updateW4Cells, W4AnyCell.ofW4, cU1, cW0, (show (⟨.w4U2, u.val⟩ : W4Cell) ≠ ⟨.w4U1, j⟩ by intro h; cases h),
            (show (⟨.w4U2, u.val⟩ : W4Cell) ≠ ⟨.w4Work, 0⟩ by intro h; cases h), ↓reduceIte, (hU2 u).2]⟩)
    have hcPre := ((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans cr7.execution).trans k8).trans k9).trans k10).trans cr11.execution).trans k12).trans k13).trans (k14.trans k15)
    refine ⟨t, _, _, w4LR, w4CR, w4WR, hcPre.trans kR, ?_, ?_, pcR, coreR, hZ7R, hU1R⟩
    · have : (rem' + 1) * 1600 = rem' * 1600 + 1600 := by ring
      omega
    · have : (rem' + 1) * 1600 = rem' * 1600 + 1600 := by ring
      omega

/-! ## Section 3: `rec_cj_loop_at` (`activeBasis[c] += du[j] * b[j, c]`) -/

private theorem rec_cj_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (du : Fin mStar → Int) (hdu : ∀ u : Fin mStar, |du u| < (2 : Int) ^ (32 * 33))
    (c : Fin k) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem j : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      j + rem = mStar →
      s.pc = pcAt IDX_W4_REC_CJ_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 1⟩ = BitVec.ofNat 64 j →
      w4Words ⟨.w4ZRaw, 5⟩ = BitVec.ofNat 64 c.val →
      w4Words ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar →
      (∀ u : Fin mStar, w4Live ⟨.w4U1, u.val⟩ ∧ w4Cells ⟨.w4U1, u.val⟩ = du u) →
      cells (.base ⟨.activeBasis, c.val⟩) = (∑ u : Fin mStar, if u.val < j then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0) →
      ∃ t st cy cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * 13000 + 25 ∧ cy ≤ rem * 13000 + 25 ∧
        t.pc = pcAt IDX_W4_REC_NORM_ACC ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells' w3Cells w4Cells words w3Words w4Words' ∧
        w4Words' ⟨.w4ZRaw, 5⟩ = BitVec.ofNat 64 c.val ∧
        w4Words' ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar ∧
        cells' (.base ⟨.wide, 0⟩) = cells (.base ⟨.wide, 0⟩) ∧
        (∀ x : Nat, x ≠ c.val → cells' (.base ⟨.activeBasis, x⟩) = cells (.base ⟨.activeBasis, x⟩)) ∧
        cells' (.base ⟨.activeBasis, c.val⟩) = ∑ u : Fin mStar, du u * (bMat.row ⟨u.val, by omega⟩)[c] := by
  intro regs4 rem
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hpatch := w4Image_patched w4 esc hw3
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvZ1 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ5 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 5 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ7 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvU1 := w4U1_base16_lt_44 hs
  have hseg := (w4Segs_RECONSTRUCT w4 esc hw3).seg_REC_CJ_LOOP
  unfold segW4_REC_CJ_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c17, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c18, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c19, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c20, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c21, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c22, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst,
    len_loadCellPtrReg, len_loadCellPtrConst, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22
  induction rem with
  | zero =>
    intro j s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ1 hZ5 hZ7 _ hAcc
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c0 s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x6 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 c1 s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_REC_CJ_LOOP; omega) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ1, r2_6, hZ7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    exact ⟨s3, _, _, cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3),
      hZ5, hZ7, rfl, fun _ _ => rfl, by rw [hAcc]; exact Finset.sum_congr rfl (fun u _ => ite_eq_left (by omega))⟩
  | succ rem' ih =>
    intro j s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ1 hZ5 hZ7 hU1 hAcc
    have hjm : j < mStar := by omega
    obtain ⟨sState, hbMat, hbd, _, hnv⟩ := core.w3.nativeState
    have hbasisVal : cells (.base ⟨.basis, 1024 * j + c.val⟩) = (bMat.row ⟨j, by omega⟩)[c] := by
      have h1 := hnv.basis ⟨j, by omega⟩ c; rw [hbMat] at h1; exact h1
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c0 s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x6 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 c1 s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_REC_CJ_LOOP; omega) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 pc2
    have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ1, r2_6, hZ7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjm
    rw [ite_eq_left hlt] at pc3
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 j := (r3 .x5).trans ((r2 .x5 (by decide) (by decide)).trans (r1_5.trans hZ1))
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    obtain ⟨s4, k4, pc4, m4, r4_18, r4⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x18 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4) hvU1 (w4Work_stride_lt_33 hs) c3 s3 pc3 h3_29 h3_5
    have h4_29 := (r4 .x29 (by decide) (by decide)).trans h3_29
    have h4_5 := (r4 .x5 (by decide) (by decide)).trans h3_5
    obtain ⟨s5, k5, pc5, m5, r5_7, r5⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x7 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 c4 s4 pc4 h4_29
      (core.realizes.of_mem_eq (m4.trans (m3.trans (m2.trans m1)))) hacc
    obtain ⟨s6, k6, pc6, m6, r6_8, r6⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x8 .x5 (by decide) 10#6 (codeSlice_head c5) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7_8, r7⟩ := ex_add (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x8 .x8 .x7 (by decide) (codeSlice_head c6) s6 pc6
    have h7_8 : s7.getReg .x8 = BitVec.ofNat 64 (1024 * j + c.val) := by
      rw [r7_8, r6_8, r5 .x5 (by decide) (by decide), h4_5, bv_shl10_ofNat (by omega), r6 .x7 (by decide), r5_7, hZ5, ← BitVec.ofNat_add]
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide) (by decide)).trans h4_29))
    have h7_18 : s7.getReg .x18 = (W4AnyCell.ofW4 ⟨.w4U1, j⟩).pointer w4 (bkzHeap p k a b) :=
      (r7 .x18 (by decide)).trans ((r6 .x18 (by decide)).trans ((r5 .x18 (by decide) (by decide)).trans (r4_18.trans (u1_ptr_eq w4 _ j))))
    obtain ⟨s8, k8, pc8, m8, r8_19, r8⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x19 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.basis.base Kind.basis.stride basis_base16_lt_44 basis_stride_lt_33 c7 s7 pc7 h7_29 h7_8
    obtain ⟨s9, k9, pc9, m9, r9_20, r9⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (wide_const_lt_44 1 (by decide)) c8 s8 pc8
      ((r8 .x29 (by decide) (by decide)).trans h7_29)
    have hm9 : s9.mem = s.mem := m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))))
    have hr9 := core.realizes.of_mem_eq hm9
    set cU1 : W4AnyCell := .ofW4 ⟨.w4U1, j⟩
    set cBas : W4AnyCell := .ofBase ⟨.basis, 1024 * j + c.val⟩
    set cAct : W4AnyCell := .ofBase ⟨.activeBasis, c.val⟩
    set cW1 : W4AnyCell := .ofBase ⟨.wide, 1⟩
    set cW2 : W4AnyCell := .ofBase ⟨.wide, 2⟩
    have hpU1 : cU1.placed w4 := by change j < w4.bkzCfg.maxDim; omega
    have hpBas : cBas.placed w4 := by change 1024 * j + c.val < Kind.basis.count; dsimp only [Kind.count]; omega
    have hpAct : cAct.placed w4 := by change c.val < Kind.activeBasis.count; dsimp only [Kind.count]; omega
    have hpW1 : cW1.placed w4 := by change 1 < Kind.wide.count; decide
    have hpW2 : cW2.placed w4 := by change 2 < Kind.wide.count; decide
    have hvU1' := hr9.cellValid_any cU1 hpU1 (hU1 ⟨j, hjm⟩).1
    have hvBas' := hr9.cellValid_any cBas hpBas trivial
    have hlenU1 : Digit32Cell.usedLength s9 (cU1.pointer w4 (bkzHeap p k a b)) ≤ 33 := by
      apply digit32Cell_usedLength_le_of_abs_lt hvU1'.1 (by decide)
      rw [hvU1'.2]; change |w4Cells ⟨.w4U1, j⟩| < _; rw [(hU1 ⟨j, hjm⟩).2]; exact hdu ⟨j, hjm⟩
    have hlenBas : Digit32Cell.usedLength s9 (cBas.pointer w4 (bkzHeap p k a b)) ≤ 19 := by
      have := hvBas'.1.fits; exact this
    have hfitsW1 : Digit32Cell.usedLength s9 (cU1.pointer w4 (bkzHeap p k a b)) +
        Digit32Cell.usedLength s9 (cBas.pointer w4 (bkzHeap p k a b)) ≤ cW1.capacity w4 := by
      change _ ≤ Kind.wide.capacity; dsimp only [Kind.capacity]; omega
    -- `wide[1] := du[j] * b[j, c]`
    obtain ⟨s10, st10, cy10, cr10, hsc10, hcy10⟩ := w4_call_mul hpatch (by unfold IDX_W4_REC_CJ_LOOP; omega)
      (codeSlice_head c9) s9 pc9 hr9 hacc cU1 cBas cW1
      hpU1 (hU1 ⟨j, hjm⟩).1 hpBas trivial hpW1 (by simp [cU1, cW1, W4AnyCell.ofW4, W4AnyCell.ofBase]) (by simp [cBas, cW1, W4AnyCell.ofBase])
      ((r9 .x18 (by decide)).trans ((r8 .x18 (by decide) (by decide)).trans h7_18))
      ((r9 .x19 (by decide)).trans (r8_19.trans (basis_ptr_eq w4 _ _)))
      (r9_20.trans (wide_ptr_eq w4 _ 1)) _ _ rfl rfl hfitsW1
    have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr10.registers .x29 (Or.inl rfl)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide) (by decide)).trans h7_29))
    have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k :=
      (cr10.registers .x30 (Or.inr rfl)).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide) (by decide)).trans
        ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide) (by decide)).trans ((r4 .x30 (by decide) (by decide)).trans h3_30))))))
    -- `wide[2] := activeBasis[c] + wide[1]`
    obtain ⟨s11, k11, pc11, m11, r11_7, r11⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x7 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 c10 s10 (by rw [cr10.pc]; exact congrArg pcAt (by omega)) h10_29 cr10.realizes hacc
    obtain ⟨s12, k12, pc12, m12, r12_18, r12⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x18 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.activeBasis.base Kind.activeBasis.stride activeBasis_base16_lt_44 activeBasis_stride_lt_33 c11 s11 pc11
      ((r11 .x29 (by decide) (by decide)).trans h10_29) (r11_7.trans hZ5)
    obtain ⟨s13, k13, pc13, m13, r13_19, r13⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (wide_const_lt_44 1 (by decide)) c12 s12 pc12
      ((r12 .x29 (by decide) (by decide)).trans ((r11 .x29 (by decide) (by decide)).trans h10_29))
    obtain ⟨s14, k14, pc14, m14, r14_20, r14⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (wide_const_lt_44 2 (by decide)) c13 s13 pc13
      ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide) (by decide)).trans ((r11 .x29 (by decide) (by decide)).trans h10_29)))
    have hr14 := cr10.realizes.of_mem_eq (m14.trans (m13.trans (m12.trans m11)))
    have hterm_lt : ∀ u : Fin mStar, |du u * (bMat.row ⟨u.val, by omega⟩)[c]| < (2 : Int) ^ (32 * 52) := fun u => by
      rw [abs_mul]
      have h1 := hdu u
      have h2 := basis_entry_abs_lt hbMat hbd ⟨u.val, by omega⟩ c
      have hmul : |du u| * |(bMat.row ⟨u.val, by omega⟩)[c]| < (2 : Int) ^ (32 * 33) * (2 : Int) ^ (32 * 19) :=
        mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
      rwa [← pow_add] at hmul
    have hsum_lt : ∀ r : Nat, r ≤ mStar →
        |∑ u : Fin mStar, if u.val < r then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0| < (2 : Int) ^ (32 * 53) := fun r hr => by
      have h1 : |∑ u : Fin mStar, if u.val < r then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0| ≤
          ∑ u : Fin mStar, |if u.val < r then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ u : Fin mStar, |if u.val < r then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0| ≤
          ∑ _u : Fin mStar, (2 : Int) ^ (32 * 52) := Finset.sum_le_sum (fun u _ => by
        split_ifs
        · exact (hterm_lt u).le
        · rw [abs_zero]; exact pow_nonneg (by decide : (0 : Int) ≤ 2) _ )
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 : (mStar : Int) * (2 : Int) ^ (32 * 52) < (2 : Int) ^ (32 * 53) := by
        have hm1024 : (mStar : Int) < (2 : Int) ^ 32 := by omega
        have := mul_lt_mul_of_pos_right hm1024 (pow_pos (by decide : (0 : Int) < 2) (32 * 52))
        rwa [← pow_add] at this
      linarith
    have hprodVal : updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas) (.base ⟨.wide, 1⟩) =
        du ⟨j, hjm⟩ * (bMat.row ⟨j, by omega⟩)[c] := by
      simp only [w4CellVal, w3CellVal, updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, W4AnyCell.ofW4, cW1, cU1, cBas, ↓reduceIte, (hU1 ⟨j, hjm⟩).2, hbasisVal]
    have hactVal : updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas) (.base ⟨.activeBasis, c.val⟩) =
        ∑ u : Fin mStar, if u.val < j then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0 := by
      simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW1, (show (AnyCell.base ⟨.activeBasis, c.val⟩) ≠ .base ⟨.wide, 1⟩ by intro h; cases h), ↓reduceIte, hAcc]
    have hvAct' := hr14.cellValid_any cAct hpAct trivial
    have hvW1' := hr14.cellValid_any cW1 hpW1 trivial
    have hlenAct : Digit32Cell.usedLength s14 (cAct.pointer w4 (bkzHeap p k a b)) ≤ 53 := by
      apply digit32Cell_usedLength_le_of_abs_lt hvAct'.1 (by decide)
      rw [hvAct'.2]; change |updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas) (.base ⟨.activeBasis, c.val⟩)| < _
      rw [hactVal]; exact hsum_lt j (by omega)
    have hlenW1 : Digit32Cell.usedLength s14 (cW1.pointer w4 (bkzHeap p k a b)) ≤ 52 := by
      apply digit32Cell_usedLength_le_of_abs_lt hvW1'.1 (by decide)
      rw [hvW1'.2]; change |updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas) (.base ⟨.wide, 1⟩)| < _
      rw [hprodVal]; exact hterm_lt ⟨j, hjm⟩
    have hfitsW2 : max (Digit32Cell.usedLength s14 (cAct.pointer w4 (bkzHeap p k a b)))
        (Digit32Cell.usedLength s14 (cW1.pointer w4 (bkzHeap p k a b))) + 1 ≤ cW2.capacity w4 := by
      change _ ≤ Kind.wide.capacity; dsimp only [Kind.capacity]; omega
    obtain ⟨s15, cy15, cr15, hcy15⟩ := w4_call_add_sub hpatch false (by unfold IDX_W4_REC_CJ_LOOP; omega)
      (codeSlice_head c14) s14 pc14 hr14 hacc cAct cW1 cW2
      hpAct trivial hpW1 trivial hpW2 (by simp [cAct, cW2, W4AnyCell.ofBase]) (by simp [cW1, cW2, W4AnyCell.ofBase])
      ((r14 .x18 (by decide)).trans ((r13 .x18 (by decide)).trans (r12_18.trans (activeBasis_ptr_eq w4 _ c.val))))
      ((r14 .x19 (by decide)).trans (r13_19.trans (wide_ptr_eq w4 _ 1)))
      (r14_20.trans (wide_ptr_eq w4 _ 2)) _ _ rfl rfl hfitsW2
    have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr15.registers .x29 (Or.inl rfl)).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide) (by decide)).trans ((r11 .x29 (by decide) (by decide)).trans h10_29))))
    have h15_30 : s15.getReg .x30 = BitVec.ofNat 64 k :=
      (cr15.registers .x30 (Or.inr rfl)).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide) (by decide)).trans ((r11 .x30 (by decide) (by decide)).trans h10_30))))
    -- Copy `wide[2]` → `activeBasis[c]`
    obtain ⟨s16, k16, pc16, m16, r16_18, r16⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (wide_const_lt_44 2 (by decide)) c15 s15 (by rw [cr15.pc]; exact congrArg pcAt (by omega)) h15_29
    obtain ⟨s17, k17, pc17, m17, r17_7, r17⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x7 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 c16 s16 pc16
      ((r16 .x29 (by decide)).trans h15_29) (cr15.realizes.of_mem_eq m16) hacc
    obtain ⟨s18, k18, pc18, m18, r18_20, r18⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x20 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.activeBasis.base Kind.activeBasis.stride activeBasis_base16_lt_44 activeBasis_stride_lt_33 c17 s17 pc17
      ((r17 .x29 (by decide) (by decide)).trans ((r16 .x29 (by decide)).trans h15_29)) (r17_7.trans hZ5)
    have hr18 := cr15.realizes.of_mem_eq (m18.trans (m17.trans m16))
    have hnextSum : (∑ u : Fin mStar, if u.val < j then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0) +
        du ⟨j, hjm⟩ * (bMat.row ⟨j, by omega⟩)[c] =
        ∑ u : Fin mStar, if u.val < j + 1 then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0 := by
      have hterm : ∀ u : Fin mStar, (if u.val < j + 1 then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0) =
          (if u.val < j then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0) +
          (if u = ⟨j, hjm⟩ then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0) := fun u => by
        by_cases hu : u.val = j
        · have heq : u = ⟨j, hjm⟩ := Fin.ext hu
          subst heq; simp [show j < j + 1 by omega]
        · have hne : u ≠ ⟨j, hjm⟩ := fun h => hu (congrArg Fin.val h)
          simp only [hne, ↓reduceIte, add_zero]
          by_cases hlt' : u.val < j
          · rw [ite_eq_left (by omega : u.val < j + 1), ite_eq_left hlt']
          · rw [ite_eq_right (by omega : ¬ u.val < j + 1), ite_eq_right hlt']
      symm
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hW2Val : updateW4BkzCells (updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas))
        cW2 (if false then w4CellVal (updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas)) w3Cells w4Cells cAct -
              w4CellVal (updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas)) w3Cells w4Cells cW1
            else w4CellVal (updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas)) w3Cells w4Cells cAct +
              w4CellVal (updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas)) w3Cells w4Cells cW1) (.base ⟨.wide, 2⟩) =
        ∑ u : Fin mStar, if u.val < j + 1 then du u * (bMat.row ⟨u.val, by omega⟩)[c] else 0 := by
      have hupd : ∀ (f : AnyCell → Int) (v : Int), updateW4BkzCells f cW2 v (.base ⟨.wide, 2⟩) = v := fun f v => by
        simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW2, ↓reduceIte]
      rw [hupd, if_neg Bool.false_ne_true]
      change updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas) (.base ⟨.activeBasis, c.val⟩) +
        updateW4BkzCells cells cW1 (w4CellVal cells w3Cells w4Cells cU1 * w4CellVal cells w3Cells w4Cells cBas) (.base ⟨.wide, 1⟩) = _
      rw [hactVal, hprodVal, hnextSum]
    have hvW2' := hr18.cellValid_any cW2 hpW2 trivial
    have hlenW2 : Digit32Cell.usedLength s18 (cW2.pointer w4 (bkzHeap p k a b)) ≤ 53 := by
      apply digit32Cell_usedLength_le_of_abs_lt hvW2'.1 (by decide)
      rw [hvW2'.2]; convert hsum_lt (j + 1) (by omega) using 2; exact hW2Val
    have hfitsAct : Digit32Cell.usedLength s18 (cW2.pointer w4 (bkzHeap p k a b)) ≤ cAct.capacity w4 := by
      change _ ≤ Kind.activeBasis.capacity; dsimp only [Kind.capacity]; omega
    obtain ⟨s19, cr19, _⟩ := w4_call_copy hpatch (by unfold IDX_W4_REC_CJ_LOOP; omega)
      (codeSlice_head c18) s18 pc18 hr18 hacc cW2 cAct
      hpW2 trivial hpAct (by simp [cW2, cAct, W4AnyCell.ofBase])
      ((r18 .x18 (by decide) (by decide)).trans ((r17 .x18 (by decide) (by decide)).trans (r16_18.trans (wide_ptr_eq w4 _ 2))))
      (r18_20.trans (activeBasis_ptr_eq w4 _ c.val)) _ rfl hfitsAct
    have h19_29 : s19.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr19.registers .x29 (Or.inl rfl)).trans ((r18 .x29 (by decide) (by decide)).trans ((r17 .x29 (by decide) (by decide)).trans ((r16 .x29 (by decide)).trans h15_29)))
    have h19_30 : s19.getReg .x30 = BitVec.ofNat 64 k :=
      (cr19.registers .x30 (Or.inr rfl)).trans ((r18 .x30 (by decide) (by decide)).trans ((r17 .x30 (by decide) (by decide)).trans ((r16 .x30 (by decide)).trans h15_30)))
    -- Increment `j` and loop back
    obtain ⟨s20, k20, pc20, m20, r20_5, r20⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c19 s19 (by rw [cr19.pc]; exact congrArg pcAt (by omega)) h19_29 cr19.realizes hacc
    obtain ⟨s21, k21, pc21, m21, r21_5, r21⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x5 .x5 (by decide) 1 (codeSlice_head c20) s20 pc20
    have h21_5 : s21.getReg .x5 = BitVec.ofNat 64 (j + 1) := by rw [r21_5, r20_5, hZ1, bv_add_one]
    obtain ⟨s22, k22, pc22, hr22, cf22, r22⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 c21 s21 pc21
      ((r21 .x29 (by decide)).trans ((r20 .x29 (by decide) (by decide)).trans h19_29)) (cr19.realizes.of_mem_eq (m21.trans m20)) hacc
    obtain ⟨s23, k23, pc23, m23, r23⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_REC_CJ_LOOP; omega)
      (by unfold IDX_W4_REC_CJ_LOOP; omega) (codeSlice_head c22) s22 pc22
    have hcf23 : ControlFrame s s23 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun m23 _).trans ((cf22 slot hsl).trans ((congrFun (m21.trans m20) _).trans
        ((cr19.controls slot hsl).trans ((congrFun (m18.trans (m17.trans m16)) _).trans
          ((cr15.controls slot hsl).trans ((congrFun (m14.trans (m13.trans (m12.trans m11))) _).trans
            ((cr10.controls slot hsl).trans (congrFun hm9 _))))))))
    have hlive_eq : addLiveW4Bkz (addLiveW4Bkz (addLiveW4Bkz live cW1) cW2) cAct = live := rfl
    have hw3live_eq : addLiveW4W3 (addLiveW4W3 (addLiveW4W3 w3Live cW1) cW2) cAct = w3Live := rfl
    have hw4live_eq : addLiveW4 (addLiveW4 (addLiveW4 w4Live cW1) cW2) cAct = w4Live := rfl
    have hw3c_eq : ∀ v1 v2 v3 : Int, updateW4W3Cells (updateW4W3Cells (updateW4W3Cells w3Cells cW1 v1) cW2 v2) cAct v3 = w3Cells := fun _ _ _ => rfl
    have hw4c_eq : ∀ v1 v2 v3 : Int, updateW4Cells (updateW4Cells (updateW4Cells w4Cells cW1 v1) cW2 v2) cAct v3 = w4Cells := fun _ _ _ => rfl
    have hr23 := hr22.of_mem_eq m23
    rw [hlive_eq, hw3live_eq, hw4live_eq, hw3c_eq, hw4c_eq] at hr23
    have core23 := core_of_scratch_step core
      ((r23 .x29).trans ((r22 .x29 (by decide)).trans ((r21 .x29 (by decide)).trans ((r20 .x29 (by decide) (by decide)).trans h19_29))))
      ((r23 .x30).trans ((r22 .x30 (by decide)).trans ((r21 .x30 (by decide)).trans ((r20 .x30 (by decide) (by decide)).trans h19_30))))
      hcf23 hr23 (fun x hnw hna => by
        simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cAct, cW2, cW1]
        rw [ite_eq_right (fun h => hna (by cases h; rfl)),
            ite_eq_right (fun h => hnw (by cases h; rfl)),
            ite_eq_right (fun h => hnw (by cases h; rfl))])
    obtain ⟨t, stR, cyR, cellsR, w4WR, kR, hstR, hcyR, pcR, coreR, hZ5R, hZ7R, hW0R, hActOthR, hActR⟩ :=
      ih (j + 1) s23 live w3Live w4Live _ w3Cells w4Cells words w3Words _ (by omega) pc23 core23
        (by simp [h21_5]) (by simp [hZ5]) (by simp [hZ7]) hU1
        (by simp only [updateW4BkzCells, updateBkzCells, updateMap, w4CellVal, w3CellVal, W4AnyCell.ofBase, cAct, cW2, ↓reduceIte]; exact hW2Val)
    have hcPre := ((((((((((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans cr10.execution).trans k11).trans k12).trans k13).trans k14).trans cr15.execution).trans k16).trans k17).trans k18).trans cr19.execution).trans k20).trans k21).trans (k22.trans k23)
    have hmul_cy : cy10 ≤ 14 * 33 * 19 + 21 * 33 + 11 * 19 + 18 := by
      have hm1 : 14 * Digit32Cell.usedLength s9 (cU1.pointer w4 (bkzHeap p k a b)) *
          Digit32Cell.usedLength s9 (cBas.pointer w4 (bkzHeap p k a b)) ≤ 14 * 33 * 19 := by
        rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul hlenU1 hlenBas)
      omega
    refine ⟨t, _, _, cellsR, w4WR, hcPre.trans kR, ?_, ?_, pcR, coreR, hZ5R, hZ7R,
      hW0R.trans (by simp [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cAct, cW2, cW1]),
      fun x hx => (hActOthR x hx).trans (by
        simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cAct, cW2, cW1, (show (AnyCell.base ⟨.activeBasis, x⟩) ≠ .base ⟨.activeBasis, c.val⟩ by intro h; cases h; exact hx rfl),
          (show (AnyCell.base ⟨.activeBasis, x⟩) ≠ .base ⟨.wide, 2⟩ by intro h; cases h),
          (show (AnyCell.base ⟨.activeBasis, x⟩) ≠ .base ⟨.wide, 1⟩ by intro h; cases h), ↓reduceIte]),
      hActR⟩
    · have : (rem' + 1) * 13000 = rem' * 13000 + 13000 := by ring
      omega
    · have : (rem' + 1) * 13000 = rem' * 13000 + 13000 := by ring
      omega

/-! ## Section 4: `rec_c_loop_at` (All Coordinates `vFun` & Squared Norm `‖v‖²`) -/

private theorem rec_c_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (du : Fin mStar → Int) (hdu : ∀ u : Fin mStar, |du u| < (2 : Int) ^ (32 * 33)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let vFun : Fin k → Int := fun c => ∑ j : Fin mStar, du j * (bMat.row ⟨j.val, by omega⟩)[c]
    ∀ (rem c : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      c + rem = k →
      s.pc = pcAt IDX_W4_REC_C_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 5⟩ = BitVec.ofNat 64 c →
      w4Words ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar →
      (∀ u : Fin mStar, w4Live ⟨.w4U1, u.val⟩ ∧ w4Cells ⟨.w4U1, u.val⟩ = du u) →
      (∀ u : Fin k, u.val < c → cells (.base ⟨.activeBasis, u.val⟩) = vFun u) →
      cells (.base ⟨.wide, 0⟩) = (∑ u : Fin k, if u.val < c then (vFun u) ^ 2 else 0) →
      ∃ t st cy cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (mStar * 13000 + 50000) + 15 ∧ cy ≤ rem * (mStar * 13000 + 50000) + 15 ∧
        t.pc = pcAt IDX_W4_REC_CMP ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells' w3Cells w4Cells words w3Words w4Words' ∧
        (∀ u : Fin k, cells' (.base ⟨.activeBasis, u.val⟩) = vFun u) ∧
        cells' (.base ⟨.wide, 0⟩) = ∑ u : Fin k, (vFun u) ^ 2 := by
  intro regs4 vFun rem
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hpatch := w4Image_patched w4 esc hw3
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hvZ1 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ5 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 5 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have sl := w4Segs_RECONSTRUCT w4 esc hw3
  have hcl := sl.seg_REC_C_LOOP; unfold segW4_REC_C_LOOP at hcl
  obtain ⟨a0, h⟩ := codeSlice_w4Seq_cons hcl; obtain ⟨a1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadCellPtrReg, Nat.add_assoc] at a1 a2 a3 a4 a5
  have hna := sl.seg_REC_NORM_ACC; unfold segW4_REC_NORM_ACC at hna
  obtain ⟨n0, h⟩ := codeSlice_w4Seq_cons hna; obtain ⟨n1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨n2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨n3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨n4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨n5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨n6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨n7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨n8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨n9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨n10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨n11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨n12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨n13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨n14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨n15, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst,
    len_loadCellPtrReg, len_loadCellPtrConst, Nat.add_assoc] at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15
  induction rem with
  | zero =>
    intro c s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ5 _ _ hAct hW0
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_C_LOOP; omega)
      .x5 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 a0 s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, bs2, k2, hbs2, pc2, m2, r2⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_REC_C_LOOP; omega) (by unfold IDX_W4_REC_CMP; omega)
      .x5 .x30 (codeSlice_head a1) (codeSlice_head (codeSlice_tail a1)) s1 pc1
    have hnotlt : ¬ (s1.getReg .x5).toNat < (s1.getReg .x30).toNat := by
      rw [r1_5, hZ5, r1 .x30 (by decide) (by decide), core.w3.reg30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc2
    have hm2 : s2.mem = s.mem := m2.trans m1
    exact ⟨s2, _, _, cells, w4Words, k1.trans k2, by omega, by omega, pc2,
      core.of_w4_step ((r2 .x29).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
        ((r2 .x30).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
        (CellControl64.of_memory hm2) (core.realizes.of_mem_eq hm2),
      fun u => hAct u (by omega), by rw [hW0]; exact Finset.sum_congr rfl (fun u _ => ite_eq_left (by omega))⟩
  | succ rem' ih =>
    intro c s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ5 hZ7 hU1 hAct hW0
    have hck : c < k := by omega
    obtain ⟨sState, hbMat, hbd, _, _⟩ := core.w3.nativeState
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_C_LOOP; omega)
      .x5 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 a0 s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, bs2, k2, hbs2, pc2, m2, r2⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_REC_C_LOOP; omega) (by unfold IDX_W4_REC_CMP; omega)
      .x5 .x30 (codeSlice_head a1) (codeSlice_head (codeSlice_tail a1)) s1 pc1
    have hlt : (s1.getReg .x5).toNat < (s1.getReg .x30).toNat := by
      rw [r1_5, hZ5, r1 .x30 (by decide) (by decide), core.w3.reg30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hck
    rw [ite_eq_left hlt] at pc2
    have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 c := (r2 .x5).trans (r1_5.trans hZ5)
    have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r2 .x29).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)
    have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (r2 .x30).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)
    obtain ⟨s3, k3, pc3, m3, r3_20, r3⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_C_LOOP; omega)
      .x20 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.activeBasis.base Kind.activeBasis.stride activeBasis_base16_lt_44 activeBasis_stride_lt_33 a2 s2 pc2 h2_29 h2_5
    obtain ⟨s4, k4, pc4, m4, r4_10, r4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_REC_C_LOOP; omega)
      .x10 .x0 (by decide) 0 (codeSlice_head a3) s3 pc3
    have h4_10 : s4.getReg .x10 = 0#64 := by rw [r4_10, MachineState.getReg_x0]; decide
    set cAct : W4AnyCell := .ofBase ⟨.activeBasis, c⟩
    set cW0 : W4AnyCell := .ofBase ⟨.wide, 0⟩
    set cW1 : W4AnyCell := .ofBase ⟨.wide, 1⟩
    set cW2 : W4AnyCell := .ofBase ⟨.wide, 2⟩
    have hpAct : cAct.placed w4 := by change c < Kind.activeBasis.count; dsimp only [Kind.count]; omega
    have hpW0 : cW0.placed w4 := by change 0 < Kind.wide.count; decide
    have hpW1 : cW1.placed w4 := by change 1 < Kind.wide.count; decide
    have hpW2 : cW2.placed w4 := by change 2 < Kind.wide.count; decide
    obtain ⟨s5, cr5, _⟩ := w4_call_set_small hpatch (by have := bp.hwWorkCap_ge; omega) w4.bkzCfg.capC_pos
      (by unfold IDX_W4_REC_C_LOOP; omega) (codeSlice_head a4) s4 pc4
      (core.realizes.of_mem_eq (m4.trans (m3.trans (m2.trans m1)))) hacc cAct hpAct
      ((r4 .x20 (by decide)).trans (r3_20.trans (activeBasis_ptr_eq w4 _ c))) (by rw [h4_10]; decide)
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr5.registers .x29 (Or.inl rfl)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide) (by decide)).trans h2_29))
    have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k :=
      (cr5.registers .x30 (Or.inr rfl)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide) (by decide)).trans h2_30))
    obtain ⟨s6, k6, pc6, hr6, cf6, r6⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_REC_C_LOOP; omega)
      .x0 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 a5 s5 (by rw [cr5.pc]; exact congrArg pcAt (by omega)) h5_29 cr5.realizes hacc
    have hcf6 : ControlFrame s s6 (bkzHeap p k a b) := fun slot hsl =>
      (cf6 slot hsl).trans ((cr5.controls slot hsl).trans (congrFun (m4.trans (m3.trans (m2.trans m1))) _))
    have core6 := core_of_scratch_step core ((r6 .x29 (by decide)).trans h5_29) ((r6 .x30 (by decide)).trans h5_30) hcf6 hr6
      (fun x _ hna => by simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cAct]; rw [ite_eq_right (fun h => hna (by cases h; rfl))])
    -- Run inner `rec_cj_loop_at`!
    obtain ⟨s7, st7, cy7, cells7, w4W7, k7, hst7, hcy7, pc7, core7, hZ5_7, hZ7_7, hW0_7, hActOth7, hAct7⟩ :=
      rec_cj_loop_at hs bp hkp hp hm1 hmk du hdu ⟨c, hck⟩ mStar 0 s6 live w3Live w4Live _ w3Cells w4Cells words w3Words _
        (by omega) (by rw [pc6]; exact congrArg pcAt (by unfold IDX_W4_REC_C_LOOP IDX_W4_REC_CJ_LOOP; omega)) core6
        (by simp [MachineState.getReg_x0]) (by simp [hZ5]) (by simp [hZ7]) hU1
        (by simp [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cAct, h4_10])
    -- Run `segW4_REC_NORM_ACC`: square `activeBasis[c]`, add to `wide[0]`, increment `c`!
    obtain ⟨s8, k8, pc8, m8, r8_7, r8⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x7 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 n0 s7 pc7 core7.w3.reg29 core7.realizes hacc
    obtain ⟨s9, k9, pc9, m9, r9_18, r9⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x18 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.activeBasis.base Kind.activeBasis.stride activeBasis_base16_lt_44 activeBasis_stride_lt_33 n1 s8 pc8
      ((r8 .x29 (by decide) (by decide)).trans core7.w3.reg29) (r8_7.trans hZ5_7)
    obtain ⟨s10, k10, pc10, m10, r10_19, r10⟩ := ex_add (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x19 .x18 .x0 (by decide) (codeSlice_head n2) s9 pc9
    obtain ⟨s11, k11, pc11, m11, r11_20, r11⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (wide_const_lt_44 1 (by decide)) n3 s10 pc10
      ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide)).trans ((r8 .x29 (by decide) (by decide)).trans core7.w3.reg29)))
    have hr11 := core7.realizes.of_mem_eq (m11.trans (m10.trans (m9.trans m8)))
    have hvFun_lt : ∀ u : Fin k, |vFun u| < (2 : Int) ^ (32 * 53) := fun u => by
      have h1 : |vFun u| ≤ ∑ j : Fin mStar, |du j * (bMat.row ⟨j.val, by omega⟩)[u]| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ j : Fin mStar, |du j * (bMat.row ⟨j.val, by omega⟩)[u]| ≤ ∑ _j : Fin mStar, (2 : Int) ^ (32 * 52) :=
        Finset.sum_le_sum (fun j _ => by
          rw [abs_mul]
          have a1 := hdu j; have a2 := basis_entry_abs_lt hbMat hbd ⟨j.val, by omega⟩ u
          have := mul_lt_mul'' a1 a2 (abs_nonneg _) (abs_nonneg _); rw [← pow_add] at this; exact this.le)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have hm1024 : (mStar : Int) < (2 : Int) ^ 32 := by omega
      have h3 := mul_lt_mul_of_pos_right hm1024 (pow_pos (by decide : (0 : Int) < 2) (32 * 52))
      rw [← pow_add] at h3; linarith
    have hvSq_lt : ∀ u : Fin k, |(vFun u) ^ 2| < (2 : Int) ^ (32 * 106) := fun u => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
      have h1 := hvFun_lt u
      have := mul_lt_mul'' h1 h1 (abs_nonneg _) (abs_nonneg _)
      rw [← pow_add] at this; exact this
    have hvNorm_lt : ∀ r : Nat, r ≤ k → |∑ u : Fin k, if u.val < r then (vFun u) ^ 2 else 0| < (2 : Int) ^ (32 * 107) := fun r hr => by
      have hnn : 0 ≤ ∑ u : Fin k, if u.val < r then (vFun u) ^ 2 else 0 := Finset.sum_nonneg (fun u _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      rw [abs_of_nonneg hnn]
      have h2 : (∑ u : Fin k, if u.val < r then (vFun u) ^ 2 else 0) ≤ ∑ _u : Fin k, (2 : Int) ^ (32 * 106) :=
        Finset.sum_le_sum (fun u _ => by
          split_ifs
          · have := hvSq_lt u; rw [abs_of_nonneg (sq_nonneg _)] at this; exact this.le
          · exact pow_nonneg (by decide : (0 : Int) ≤ 2) _)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have hk32 : (k : Int) < (2 : Int) ^ 32 := by omega
      have h3 := mul_lt_mul_of_pos_right hk32 (pow_pos (by decide : (0 : Int) < 2) (32 * 106))
      rw [← pow_add] at h3; linarith
    have hvAct11 := hr11.cellValid_any cAct hpAct trivial
    have hlenAct11 : Digit32Cell.usedLength s11 (cAct.pointer w4 (bkzHeap p k a b)) ≤ 53 := by
      apply digit32Cell_usedLength_le_of_abs_lt hvAct11.1 (by decide)
      rw [hvAct11.2]; change |cells7 (.base ⟨.activeBasis, c⟩)| < _; rw [hAct7]; exact hvFun_lt ⟨c, hck⟩
    have hfitsSq : Digit32Cell.usedLength s11 (cAct.pointer w4 (bkzHeap p k a b)) +
        Digit32Cell.usedLength s11 (cAct.pointer w4 (bkzHeap p k a b)) ≤ cW1.capacity w4 := by
      change _ ≤ Kind.wide.capacity; dsimp only [Kind.capacity]; omega
    obtain ⟨s12, st12, cy12, cr12, hsc12, hcy12⟩ := w4_call_mul hpatch (by unfold IDX_W4_REC_NORM_ACC; omega)
      (codeSlice_head n4) s11 pc11 hr11 hacc cAct cAct cW1
      hpAct trivial hpAct trivial hpW1 (by simp [cAct, cW1, W4AnyCell.ofBase]) (by simp [cAct, cW1, W4AnyCell.ofBase])
      ((r11 .x18 (by decide)).trans ((r10 .x18 (by decide)).trans (r9_18.trans (activeBasis_ptr_eq w4 _ c))))
      ((r11 .x19 (by decide)).trans (by rw [r10_19, MachineState.getReg_x0, BitVec.add_zero, r9_18]; exact activeBasis_ptr_eq w4 _ c))
      (r11_20.trans (wide_ptr_eq w4 _ 1)) _ _ rfl rfl hfitsSq
    have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr12.registers .x29 (Or.inl rfl)).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide)).trans ((r8 .x29 (by decide) (by decide)).trans core7.w3.reg29))))
    have h12_30 : s12.getReg .x30 = BitVec.ofNat 64 k :=
      (cr12.registers .x30 (Or.inr rfl)).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide)).trans ((r8 .x30 (by decide) (by decide)).trans core7.w3.reg30))))
    -- `wide[2] := wide[0] + wide[1]`
    obtain ⟨s13, k13, pc13, m13, r13_18, r13⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (wide_const_lt_44 0 (by decide)) n5 s12 (by rw [cr12.pc]; exact congrArg pcAt (by omega)) h12_29
    obtain ⟨s14, k14, pc14, m14, r14_19, r14⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (wide_const_lt_44 1 (by decide)) n6 s13 pc13 ((r13 .x29 (by decide)).trans h12_29)
    obtain ⟨s15, k15, pc15, m15, r15_20, r15⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (wide_const_lt_44 2 (by decide)) n7 s14 pc14 ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h12_29))
    have hr15 := cr12.realizes.of_mem_eq (m15.trans (m14.trans m13))
    have hW0_15 : updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct) (.base ⟨.wide, 0⟩) =
        ∑ u : Fin k, if u.val < c then (vFun u) ^ 2 else 0 := by
      simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW1, (show (AnyCell.base ⟨.wide, 0⟩) ≠ .base ⟨.wide, 1⟩ by intro h; cases h), ↓reduceIte, hW0_7]
      simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cAct, (show (AnyCell.base ⟨.wide, 0⟩) ≠ .base ⟨.activeBasis, c⟩ by intro h; cases h), ↓reduceIte, hW0]
    have hW1_15 : updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct) (.base ⟨.wide, 1⟩) =
        (vFun ⟨c, hck⟩) ^ 2 := by
      simp only [w4CellVal, w3CellVal, updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW1, cAct, ↓reduceIte, hAct7, ← sq]; rfl
    have hlenW0 : Digit32Cell.usedLength s15 (cW0.pointer w4 (bkzHeap p k a b)) ≤ 107 := by
      apply digit32Cell_usedLength_le_of_abs_lt (hr15.cellValid_any cW0 hpW0 trivial).1 (by decide)
      rw [(hr15.cellValid_any cW0 hpW0 trivial).2]; change |updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct) (.base ⟨.wide, 0⟩)| < _
      rw [hW0_15]; exact hvNorm_lt c (by omega)
    have hlenW1 : Digit32Cell.usedLength s15 (cW1.pointer w4 (bkzHeap p k a b)) ≤ 106 := by
      apply digit32Cell_usedLength_le_of_abs_lt (hr15.cellValid_any cW1 hpW1 trivial).1 (by decide)
      rw [(hr15.cellValid_any cW1 hpW1 trivial).2]; change |updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct) (.base ⟨.wide, 1⟩)| < _
      rw [hW1_15]; exact hvSq_lt ⟨c, hck⟩
    have hfitsW2' : max (Digit32Cell.usedLength s15 (cW0.pointer w4 (bkzHeap p k a b)))
        (Digit32Cell.usedLength s15 (cW1.pointer w4 (bkzHeap p k a b))) + 1 ≤ cW2.capacity w4 := by
      change _ ≤ Kind.wide.capacity; dsimp only [Kind.capacity]; omega
    obtain ⟨s16, cy16, cr16, hcy16⟩ := w4_call_add_sub hpatch false (by unfold IDX_W4_REC_NORM_ACC; omega)
      (codeSlice_head n8) s15 pc15 hr15 hacc cW0 cW1 cW2
      hpW0 trivial hpW1 trivial hpW2 (by simp [cW0, cW2, W4AnyCell.ofBase]) (by simp [cW1, cW2, W4AnyCell.ofBase])
      ((r15 .x18 (by decide)).trans ((r14 .x18 (by decide)).trans (r13_18.trans (wide_ptr_eq w4 _ 0))))
      ((r15 .x19 (by decide)).trans (r14_19.trans (wide_ptr_eq w4 _ 1)))
      (r15_20.trans (wide_ptr_eq w4 _ 2)) _ _ rfl rfl hfitsW2'
    have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr16.registers .x29 (Or.inl rfl)).trans ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h12_29)))
    have h16_30 : s16.getReg .x30 = BitVec.ofNat 64 k :=
      (cr16.registers .x30 (Or.inr rfl)).trans ((r15 .x30 (by decide)).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans h12_30)))
    -- Copy `wide[2]` → `wide[0]`
    obtain ⟨s17, k17, pc17, m17, r17_18, r17⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (wide_const_lt_44 2 (by decide)) n9 s16 (by rw [cr16.pc]; exact congrArg pcAt (by omega)) h16_29
    obtain ⟨s18, k18, pc18, m18, r18_20, r18⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (wide_const_lt_44 0 (by decide)) n10 s17 pc17 ((r17 .x29 (by decide)).trans h16_29)
    have hr18 := cr16.realizes.of_mem_eq (m18.trans m17)
    have hnextNorm : (∑ u : Fin k, if u.val < c then (vFun u) ^ 2 else 0) + (vFun ⟨c, hck⟩) ^ 2 =
        ∑ u : Fin k, if u.val < c + 1 then (vFun u) ^ 2 else 0 := by
      have hterm : ∀ u : Fin k, (if u.val < c + 1 then (vFun u) ^ 2 else 0) =
          (if u.val < c then (vFun u) ^ 2 else 0) + (if u = ⟨c, hck⟩ then (vFun u) ^ 2 else 0) := fun u => by
        by_cases hu : u.val = c
        · have heq : u = ⟨c, hck⟩ := Fin.ext hu; subst heq; simp [show c < c + 1 by omega]
        · have hne : u ≠ ⟨c, hck⟩ := fun h => hu (congrArg Fin.val h)
          simp only [hne, ↓reduceIte, add_zero]
          by_cases hlt' : u.val < c
          · rw [ite_eq_left (by omega : u.val < c + 1), ite_eq_left hlt']
          · rw [ite_eq_right (by omega : ¬ u.val < c + 1), ite_eq_right hlt']
      symm; simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hW2_18 : updateW4BkzCells (updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct))
        cW2 (if false then w4CellVal (updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct)) w3Cells w4Cells cW0 -
              w4CellVal (updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct)) w3Cells w4Cells cW1
            else w4CellVal (updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct)) w3Cells w4Cells cW0 +
              w4CellVal (updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct)) w3Cells w4Cells cW1) (.base ⟨.wide, 2⟩) =
        ∑ u : Fin k, if u.val < c + 1 then (vFun u) ^ 2 else 0 := by
      have hupd : ∀ (f : AnyCell → Int) (v : Int), updateW4BkzCells f cW2 v (.base ⟨.wide, 2⟩) = v := fun f v => by
        simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW2, ↓reduceIte]
      rw [hupd, if_neg Bool.false_ne_true]
      change updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct) (.base ⟨.wide, 0⟩) +
        updateW4BkzCells cells7 cW1 (w4CellVal cells7 w3Cells w4Cells cAct * w4CellVal cells7 w3Cells w4Cells cAct) (.base ⟨.wide, 1⟩) = _
      rw [hW0_15, hW1_15, hnextNorm]
    have hlenW2' : Digit32Cell.usedLength s18 (cW2.pointer w4 (bkzHeap p k a b)) ≤ 107 := by
      apply digit32Cell_usedLength_le_of_abs_lt (hr18.cellValid_any cW2 hpW2 trivial).1 (by decide)
      rw [(hr18.cellValid_any cW2 hpW2 trivial).2]; convert hvNorm_lt (c + 1) (by omega) using 2; exact hW2_18
    have hfitsW0' : Digit32Cell.usedLength s18 (cW2.pointer w4 (bkzHeap p k a b)) ≤ cW0.capacity w4 := by
      change _ ≤ Kind.wide.capacity; dsimp only [Kind.capacity]; omega
    obtain ⟨s19, cr19, _⟩ := w4_call_copy hpatch (by unfold IDX_W4_REC_NORM_ACC; omega)
      (codeSlice_head n11) s18 pc18 hr18 hacc cW2 cW0
      hpW2 trivial hpW0 (by simp [cW2, cW0, W4AnyCell.ofBase])
      ((r18 .x18 (by decide)).trans (r17_18.trans (wide_ptr_eq w4 _ 2)))
      (r18_20.trans (wide_ptr_eq w4 _ 0)) _ rfl hfitsW0'
    have h19_29 : s19.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr19.registers .x29 (Or.inl rfl)).trans ((r18 .x29 (by decide)).trans ((r17 .x29 (by decide)).trans h16_29))
    have h19_30 : s19.getReg .x30 = BitVec.ofNat 64 k :=
      (cr19.registers .x30 (Or.inr rfl)).trans ((r18 .x30 (by decide)).trans ((r17 .x30 (by decide)).trans h16_30))
    -- Increment `c` and jump to `IDX_W4_REC_C_LOOP`
    obtain ⟨s20, k20, pc20, m20, r20_5, r20⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x5 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 n12 s19 (by rw [cr19.pc]; exact congrArg pcAt (by omega)) h19_29 cr19.realizes hacc
    obtain ⟨s21, k21, pc21, m21, r21_5, r21⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x5 .x5 (by decide) 1 (codeSlice_head n13) s20 pc20
    have h21_5 : s21.getReg .x5 = BitVec.ofNat 64 (c + 1) := by rw [r21_5, r20_5, hZ5_7, bv_add_one]
    obtain ⟨s22, k22, pc22, hr22, cf22, r22⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      .x5 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 n14 s21 pc21
      ((r21 .x29 (by decide)).trans ((r20 .x29 (by decide) (by decide)).trans h19_29)) (cr19.realizes.of_mem_eq (m21.trans m20)) hacc
    obtain ⟨s23, k23, pc23, m23, r23⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_REC_NORM_ACC; omega)
      (by unfold IDX_W4_REC_C_LOOP; omega) (codeSlice_head n15) s22 pc22
    have hcf23 : ControlFrame s7 s23 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun m23 _).trans ((cf22 slot hsl).trans ((congrFun (m21.trans m20) _).trans
        ((cr19.controls slot hsl).trans ((congrFun (m18.trans m17) _).trans
          ((cr16.controls slot hsl).trans ((congrFun (m15.trans (m14.trans m13)) _).trans
            ((cr12.controls slot hsl).trans (congrFun (m11.trans (m10.trans (m9.trans m8))) _))))))))
    have core23 := core_of_scratch_step core7
      ((r23 .x29).trans ((r22 .x29 (by decide)).trans ((r21 .x29 (by decide)).trans ((r20 .x29 (by decide) (by decide)).trans h19_29))))
      ((r23 .x30).trans ((r22 .x30 (by decide)).trans ((r21 .x30 (by decide)).trans ((r20 .x30 (by decide) (by decide)).trans h19_30))))
      hcf23 (hr22.of_mem_eq m23) (fun x hnw _ => by
        simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW0, cW2, cW1]
        rw [ite_eq_right (fun h => hnw (by cases h; rfl)),
            ite_eq_right (fun h => hnw (by cases h; rfl)),
            ite_eq_right (fun h => hnw (by cases h; rfl))])
    obtain ⟨t, stR, cyR, cellsR, w4WR, kR, hstR, hcyR, pcR, coreR, hActR, hW0R⟩ :=
      ih (c + 1) s23 live w3Live w4Live _ w3Cells w4Cells words w3Words _ (by omega) pc23 core23
        (by simp [h21_5]) (by simp [hZ7_7]) hU1
        (fun u hu => by
          simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW0, cW2, cW1, (show (AnyCell.base ⟨.activeBasis, u.val⟩) ≠ .base ⟨.wide, 0⟩ by intro h; cases h),
            (show (AnyCell.base ⟨.activeBasis, u.val⟩) ≠ .base ⟨.wide, 2⟩ by intro h; cases h),
            (show (AnyCell.base ⟨.activeBasis, u.val⟩) ≠ .base ⟨.wide, 1⟩ by intro h; cases h), ↓reduceIte]
          by_cases huc : u.val = c
          · have heq : u = ⟨c, hck⟩ := Fin.ext huc; subst heq; exact hAct7
          · rw [hActOth7 u.val huc]; simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cAct, (show (AnyCell.base ⟨.activeBasis, u.val⟩) ≠ .base ⟨.activeBasis, c⟩ by intro h; cases h; exact huc rfl), ↓reduceIte]
            exact hAct u (by omega))
        (by simp only [updateW4BkzCells, updateBkzCells, updateMap, w4CellVal, w3CellVal, W4AnyCell.ofBase, cW0, cW2, ↓reduceIte]; exact hW2_18)
    have hcPre := ((((((((((((((((((((k1.trans k2).trans k3).trans k4).trans cr5.execution).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans cr12.execution).trans k13).trans k14).trans k15).trans cr16.execution).trans k17).trans k18).trans cr19.execution).trans k20).trans k21).trans (k22.trans k23)
    have hsq_cy : cy12 ≤ 14 * 53 * 53 + 21 * 53 + 11 * 53 + 18 := by
      have hm1 : Digit32Cell.usedLength s11 (cAct.pointer w4 (bkzHeap p k a b)) *
          Digit32Cell.usedLength s11 (cAct.pointer w4 (bkzHeap p k a b)) ≤ 53 * 53 := Nat.mul_le_mul hlenAct11 hlenAct11
      have h14 : 14 * Digit32Cell.usedLength s11 (cAct.pointer w4 (bkzHeap p k a b)) *
          Digit32Cell.usedLength s11 (cAct.pointer w4 (bkzHeap p k a b)) ≤ 14 * 53 * 53 := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 14 hm1
      omega
    refine ⟨t, _, _, cellsR, w4WR, hcPre.trans kR, ?_, ?_, pcR, coreR, hActR, hW0R⟩
    · have : (rem' + 1) * (mStar * 13000 + 50000) = rem' * (mStar * 13000 + 50000) + (mStar * 13000 + 50000) := by ring
      omega
    · have : (rem' + 1) * (mStar * 13000 + 50000) = rem' * (mStar * 13000 + 50000) + (mStar * 13000 + 50000) := by ring
      omega

/-! ## Section 5: `rec_store_loop_at` (Copy `activeBasis[c] → basis[0, c]`) -/

private theorem rec_store_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) {basis : Basis k}
    (vFun : Fin k → Int) (hvFit : ∀ u : Fin k, |vFun u| < (2 : Int) ^ (32 * 19)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem c : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      c + rem = k →
      s.pc = pcAt IDX_W4_REC_STORE_LOOP →
      s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) →
      s.getReg .x30 = BitVec.ofNat 64 k →
      s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) →
      s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k →
      W4Realizes w4 s (bkzHeap p k a b) live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 5⟩ = BitVec.ofNat 64 c →
      (∀ u : Fin k, cells (.base ⟨.activeBasis, u.val⟩) = vFun u) →
      (∀ u : Fin k, u.val < c → cells (.base (CellStaging64.basis 0 u.val)) = vFun u) →
      ∃ t st cy,
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * 220 + 15 ∧ cy ≤ rem * 220 + 15 ∧
        t.pc = pcAt IDX_W4_DONE_EXIT ∧
        W4OutputReady (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis t vFun := by
  intro regs4 rem
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hpatch := w4Image_patched w4 esc hw3
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hvZ5 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 5 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hseg := (w4Segs_RECONSTRUCT w4 esc hw3).seg_REC_STORE_LOOP
  unfold segW4_REC_STORE_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadCellPtrReg, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8
  induction rem with
  | zero =>
    intro c s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc h29 h30 hsl1 hsl2 hreal hZ5 _ hDone
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_STORE_LOOP; omega)
      .x5 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 c0 s hpc h29 hreal hacc
    obtain ⟨s2, bs2, k2, hbs2, pc2, m2, r2⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_REC_STORE_LOOP; omega) (by unfold IDX_W4_DONE_EXIT; omega)
      .x5 .x30 (codeSlice_head c1) (codeSlice_head (codeSlice_tail c1)) s1 pc1
    have hnotlt : ¬ (s1.getReg .x5).toNat < (s1.getReg .x30).toNat := by
      rw [r1_5, hZ5, r1 .x30 (by decide) (by decide), h30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc2
    have hm2 : s2.mem = s.mem := m2.trans m1
    exact ⟨s2, _, _, k1.trans k2, by omega, by omega, pc2,
      ⟨(r2 .x29).trans ((r1 .x29 (by decide) (by decide)).trans h29),
       (r2 .x30).trans ((r1 .x30 (by decide) (by decide)).trans h30),
       (congrFun hm2 _).trans hsl1, (congrFun hm2 _).trans hsl2,
       fun x => cells (.base x), (hreal.of_mem_eq hm2).w3.bkz.toBase, fun u => hDone u (by omega)⟩⟩
  | succ rem' ih =>
    intro c s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc h29 h30 hsl1 hsl2 hreal hZ5 hAct hDone
    have hck : c < k := by omega
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_STORE_LOOP; omega)
      .x5 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 c0 s hpc h29 hreal hacc
    obtain ⟨s2, bs2, k2, hbs2, pc2, m2, r2⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_REC_STORE_LOOP; omega) (by unfold IDX_W4_DONE_EXIT; omega)
      .x5 .x30 (codeSlice_head c1) (codeSlice_head (codeSlice_tail c1)) s1 pc1
    have hlt : (s1.getReg .x5).toNat < (s1.getReg .x30).toNat := by
      rw [r1_5, hZ5, r1 .x30 (by decide) (by decide), h30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hck
    rw [ite_eq_left hlt] at pc2
    have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 c := (r2 .x5).trans (r1_5.trans hZ5)
    have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r2 .x29).trans ((r1 .x29 (by decide) (by decide)).trans h29)
    have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (r2 .x30).trans ((r1 .x30 (by decide) (by decide)).trans h30)
    obtain ⟨s3, k3, pc3, m3, r3_18, r3⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_STORE_LOOP; omega)
      .x18 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.activeBasis.base Kind.activeBasis.stride activeBasis_base16_lt_44 activeBasis_stride_lt_33 c2 s2 pc2 h2_29 h2_5
    obtain ⟨s4, k4, pc4, m4, r4_20, r4⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_REC_STORE_LOOP; omega)
      .x20 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.basis.base Kind.basis.stride basis_base16_lt_44 basis_stride_lt_33 c3 s3 pc3
      ((r3 .x29 (by decide) (by decide)).trans h2_29) ((r3 .x5 (by decide) (by decide)).trans h2_5)
    have hm4 : s4.mem = s.mem := m4.trans (m3.trans (m2.trans m1))
    have hr4 := hreal.of_mem_eq hm4
    set cAct : W4AnyCell := .ofBase ⟨.activeBasis, c⟩
    set cBas : W4AnyCell := .ofBase ⟨.basis, c⟩
    have hpAct : cAct.placed w4 := by change c < Kind.activeBasis.count; dsimp only [Kind.count]; omega
    have hpBas : cBas.placed w4 := by change c < Kind.basis.count; dsimp only [Kind.count]; omega
    have hvAct' := hr4.cellValid_any cAct hpAct trivial
    have hlenAct : Digit32Cell.usedLength s4 (cAct.pointer w4 (bkzHeap p k a b)) ≤ 19 := by
      apply digit32Cell_usedLength_le_of_abs_lt hvAct'.1 (by decide)
      rw [hvAct'.2]; change |cells (.base ⟨.activeBasis, c⟩)| < _; rw [hAct ⟨c, hck⟩]; exact hvFit ⟨c, hck⟩
    have hfitsBas : Digit32Cell.usedLength s4 (cAct.pointer w4 (bkzHeap p k a b)) ≤ cBas.capacity w4 := by
      change _ ≤ Kind.basis.capacity; exact hlenAct
    obtain ⟨s5, cr5, _⟩ := w4_call_copy hpatch (by unfold IDX_W4_REC_STORE_LOOP; omega)
      (codeSlice_head c4) s4 pc4 hr4 hacc cAct cBas
      hpAct trivial hpBas (by simp [cAct, cBas, W4AnyCell.ofBase])
      ((r4 .x18 (by decide) (by decide)).trans (r3_18.trans (activeBasis_ptr_eq w4 _ c)))
      (r4_20.trans (basis_ptr_eq w4 _ c)) _ rfl hfitsBas
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (cr5.registers .x29 (Or.inl rfl)).trans ((r4 .x29 (by decide) (by decide)).trans ((r3 .x29 (by decide) (by decide)).trans h2_29))
    have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k :=
      (cr5.registers .x30 (Or.inr rfl)).trans ((r4 .x30 (by decide) (by decide)).trans ((r3 .x30 (by decide) (by decide)).trans h2_30))
    obtain ⟨s6, k6, pc6, m6, r6_5, r6⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_REC_STORE_LOOP; omega)
      .x5 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 c5 s5 (by rw [cr5.pc]; exact congrArg pcAt (by omega)) h5_29 cr5.realizes hacc
    obtain ⟨s7, k7, pc7, m7, r7_5, r7⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_REC_STORE_LOOP; omega)
      .x5 .x5 (by decide) 1 (codeSlice_head c6) s6 pc6
    have h7_5 : s7.getReg .x5 = BitVec.ofNat 64 (c + 1) := by rw [r7_5, r6_5, hZ5, bv_add_one]
    obtain ⟨s8, k8, pc8, hr8, cf8, r8⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_REC_STORE_LOOP; omega)
      .x5 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ5 c7 s7 pc7
      ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide) (by decide)).trans h5_29)) (cr5.realizes.of_mem_eq (m7.trans m6)) hacc
    obtain ⟨s9, k9, pc9, m9, r9⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_REC_STORE_LOOP; omega)
      (by unfold IDX_W4_REC_STORE_LOOP; omega) (codeSlice_head c8) s8 pc8
    have hcf9 : ControlFrame s s9 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun m9 _).trans ((cf8 slot hsl).trans ((congrFun (m7.trans m6) _).trans ((cr5.controls slot hsl).trans (congrFun hm4 _))))
    obtain ⟨t, stR, cyR, kR, hstR, hcyR, pcR, hOutR⟩ :=
      ih (c + 1) s9 live w3Live w4Live _ w3Cells w4Cells words w3Words _ (by omega) pc9
        ((r9 .x29).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide) (by decide)).trans h5_29))))
        ((r9 .x30).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide) (by decide)).trans h5_30))))
        ((hcf9 1 (by decide)).trans hsl1) ((hcf9 2 (by decide)).trans hsl2)
        (hr8.of_mem_eq m9) (by simp [h7_5])
        (fun u => by simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cBas, (show (AnyCell.base ⟨.activeBasis, u.val⟩) ≠ .base ⟨.basis, c⟩ by intro h; cases h), ↓reduceIte]; exact hAct u)
        (fun u hu => by
          change updateW4BkzCells cells cBas (w4CellVal cells w3Cells w4Cells cAct) (.base ⟨.basis, 1024 * 0 + u.val⟩) = vFun u
          simp only [Nat.mul_zero, Nat.zero_add]
          by_cases huc : u.val = c
          · have heq : u = ⟨c, hck⟩ := Fin.ext huc; subst heq
            simp only [updateW4BkzCells, updateBkzCells, updateMap, w4CellVal, w3CellVal, W4AnyCell.ofBase, cBas, cAct, ↓reduceIte, hAct ⟨c, hck⟩]
          · simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cBas, (show (AnyCell.base ⟨.basis, u.val⟩) ≠ .base ⟨.basis, c⟩ by intro h; cases h; exact huc rfl), ↓reduceIte]
            simpa only [CellStaging64.basis, Nat.mul_zero, Nat.zero_add] using hDone u (by omega))
    have hcPre := (((((((k1.trans k2).trans k3).trans k4).trans cr5.execution).trans k6).trans k7).trans k8).trans k9
    refine ⟨t, _, _, hcPre.trans kR, ?_, ?_, pcR, hOutR⟩
    · have : (rem' + 1) * 220 = rem' * 220 + 220 := by ring
      omega
    · have : (rem' + 1) * 220 = rem' * 220 + 220 := by ring
      omega

/-! ## Section 6: Master Reconstruction Theorem `blkW4_reconstruct_at` -/

/-- Master verified execution of `blkW4_RECONSTRUCT` (`IDX_W4_RECONSTRUCT → IDX_W4_DONE_EXIT`).
Delivers `W4OutputReady` for a guaranteed non-zero lattice vector `w` with `‖w‖² ≤ ‖b_0‖²`, AND
whenever `hitFlag = true` with colliding masked seeds `(s₁, s₂)`, additionally proves
`‖w‖² ≤ ‖v‖² = ∑ i, (du_i + ∑_{j > i} du_j μ[j, i])² ‖b*_i‖²` where `du = u₁ - u₂ ≠ 0`! -/
theorem blkW4_reconstruct_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (hitFlag : Bool) (seed1 seed2 : Fin 6 → Word) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hpc0 : s0.pc = pcAt IDX_W4_RECONSTRUCT)
    (hHitWord : w4Words ⟨.w4Persist, 6⟩ = if hitFlag then 1#64 else 0#64)
    (hHitSpec : hitFlag = true →
      seedMasked w4.eBits seed1 ∧ seedMasked w4.eBits seed2 ∧ seed1 ≠ seed2 ∧
      babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt seed1 = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt seed2 ∧
      (∀ u : Fin 6, w4Words ⟨.w4Persist, 16 + u.val⟩ = seed1 u) ∧
      (∀ u : Fin 6, w4Words ⟨.w4Persist, 22 + u.val⟩ = seed2 u)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let μT := muTildeReal w4.wMuDigits muInt
    let u1 := babaiU pAlloc μT (unpackZScaled pAlloc eAlloc seed1)
    let u2 := babaiU pAlloc μT (unpackZScaled pAlloc eAlloc seed2)
    let du : Fin mStar → Int := fun i => u1 i - u2 i
    ∃ w t st cy,
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ w4ReconstructCap w4 maxDim ∧ cy ≤ w4ReconstructCap w4 maxDim ∧
      t.pc = pcAt IDX_W4_DONE_EXIT ∧
      W4OutputReady (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis t w ∧
      Hex.Matrix.memLattice (bkzFromBasis basis) (_root_.Vector.ofFn w) ∧
      (∃ c : Fin k, w c ≠ 0) ∧
      (∑ c : Fin k, (w c) ^ 2 : Int) ≤ (Hex.GramSchmidt.Int.gramDet bMat 1 (by omega) : Int) ∧
      (hitFlag = true →
        (∃ i : Fin mStar, du i ≠ 0) ∧
        babaiCell pAlloc μT (unpackZScaled pAlloc eAlloc seed1) = babaiCell pAlloc μT (unpackZScaled pAlloc eAlloc seed2) ∧
        ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) ≤
          ∑ i : Fin mStar,
            (((du i : ℝ) + ∑ j : Fin mStar, if i.val < j.val then
              (du j : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
              else 0) ^ 2 * gsoNormR bMat i.val)) := by
  intro regs4 μT u1 u2 du
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hpatch := w4Image_patched w4 esc hw3
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk1 : 1 ≤ k := by omega
  have hvP : ∀ u < 32, W4WordKind.w4Persist.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) u (by change u < 32; exact hu)
  have hvQ : ∀ u < 16, W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4QueryBuf (by decide) u (by change u < 16; exact hu)
  have hvZ : ∀ u < 8, W4WordKind.w4ZRaw.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) u (by change u < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have sl := w4Segs_RECONSTRUCT w4 esc hw3
  have hrec := sl.seg_RECONSTRUCT; unfold segW4_RECONSTRUCT at hrec
  obtain ⟨r0, h⟩ := codeSlice_w4Seq_cons hrec; obtain ⟨r1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r17, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r18, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r19, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r20, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r21, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r22, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r23, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r24, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r25, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r26, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r27, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r28, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r29, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r30, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
  obtain ⟨sState0, hbMat0, hbd0, _, hnv0⟩ := core0.w3.nativeState
  have hind0 : bMat.independent := hbMat0 ▸ hbd0.independent
  -- Row 0 lattice properties (reused for BOTH `hitFlag = false` and `‖v‖² ≥ D[1]`!)
  have hrow0_props :
      Hex.Matrix.memLattice (bkzFromBasis basis) (_root_.Vector.ofFn (fun c => (bMat.row ⟨0, hk1⟩)[c])) ∧
      (∃ c : Fin k, (bMat.row ⟨0, hk1⟩)[c] ≠ 0) ∧
      (∑ c : Fin k, ((bMat.row ⟨0, hk1⟩)[c]) ^ 2 : Int) = (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) := by
    have hdu0 : ∃ i : Fin mStar, (fun j : Fin mStar => if j.val = 0 then (1 : Int) else 0) i ≠ 0 :=
      ⟨⟨0, hm1⟩, by simp⟩
    have hrm := reconstruct_vec_math hind0 hm1 hmk core0.w3.memLattice (fun j : Fin mStar => if j.val = 0 then (1 : Int) else 0) hdu0
    have hfunEq : (fun c : Fin k => ∑ j : Fin mStar, (if j.val = 0 then (1 : Int) else 0) * (bMat.row ⟨j.val, by omega⟩)[c]) =
        fun c => (bMat.row ⟨0, hk1⟩)[c] := by
      funext c
      rw [Finset.sum_eq_single (⟨0, hm1⟩ : Fin mStar)]
      · simp
      · intro j _ hj; rw [ite_eq_right (fun h => hj (Fin.ext h)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfunEq] at hrm
    exact ⟨hrm.1, hrm.2.1, (basis_entry_row0_norm_eq hk1 hind0 core0.w3.memLattice).symm⟩
  -- Load `hit_flag` (`w4Persist[6]`) and branch!
  obtain ⟨s1, k1, pc1, m1, r1_5, r1'⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_RECONSTRUCT; omega)
    .x5 (by decide) .w4Persist 6 (by change 6 < 32; decide) (hvP 6 (by decide)) r0 s0 hpc0 core0.w3.reg29 core0.realizes hacc
  obtain ⟨s2, bs2, k2, hbs2, pc2, m2, r2'⟩ := ex_bne_jal (regions := regs4)
    (by unfold IDX_W4_RECONSTRUCT; omega) (by unfold IDX_W4_DONE_EXIT; omega)
    .x5 .x0 (codeSlice_head r1) (codeSlice_head (codeSlice_tail r1)) s1 pc1
  cases hitFlag with
  | false =>
    have heq0 : s1.getReg .x5 = s1.getReg .x0 := by
      rw [r1_5, hHitWord, MachineState.getReg_x0]; rfl
    rw [ite_eq_right (not_not.mpr heq0)] at pc2
    have hm2 : s2.mem = s0.mem := m2.trans m1
    have core2 := core0.of_w4_step
      ((r2' .x29).trans ((r1' .x29 (by decide) (by decide)).trans core0.w3.reg29))
      ((r2' .x30).trans ((r1' .x30 (by decide) (by decide)).trans core0.w3.reg30))
      (CellControl64.of_memory hm2) (core0.realizes.of_mem_eq hm2)
    refine ⟨fun c => (bMat.row ⟨0, hk1⟩)[c], s2, _, _, k1.trans k2, ?_, ?_, pc2,
      W4CoreInv.toOutputReady hk1 core2, hrow0_props.1, hrow0_props.2.1, le_of_eq hrow0_props.2.2, fun h => by cases h⟩
    · unfold w4ReconstructCap; omega
    · unfold w4ReconstructCap; omega
  | true =>
    obtain ⟨hm1_s, hm2_s, hsne, hkeyEq, hS1W, hS2W⟩ := hHitSpec rfl
    have hne0 : s1.getReg .x5 ≠ s1.getReg .x0 := by
      rw [r1_5, hHitWord, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne0] at pc2
    have hm2 : s2.mem = s0.mem := m2.trans m1
    have core2 := core0.of_w4_step
      ((r2' .x29).trans ((r1' .x29 (by decide) (by decide)).trans core0.w3.reg29))
      ((r2' .x30).trans ((r1' .x30 (by decide) (by decide)).trans core0.w3.reg30))
      (CellControl64.of_memory hm2) (core0.realizes.of_mem_eq hm2)
    -- Helper: copy 6 words from `w4Persist[srcBase..srcBase+5]` to `w4QueryBuf[5..10]`!
    have hcopy6 : ∀ (idx0 srcBase : Nat) (sd : Fin 6 → Word) (sA : State)
        (w4LA : W4Cell → Prop) (w4CA : W4Cell → Int) (w4WA : W4Word → Word),
        idx0 + 108 < 2 ^ 18 → srcBase + 6 ≤ 32 →
        CodeSlice (w4Image w4 esc) idx0 (w4LdConst .x6 (W4Region.w4Persist.base w4 + 8 * (srcBase + 0))) →
        CodeSlice (w4Image w4 esc) (idx0 + 9) (w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 40)) →
        CodeSlice (w4Image w4 esc) (idx0 + 18) (w4LdConst .x6 (W4Region.w4Persist.base w4 + 8 * (srcBase + 1))) →
        CodeSlice (w4Image w4 esc) (idx0 + 27) (w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 48)) →
        CodeSlice (w4Image w4 esc) (idx0 + 36) (w4LdConst .x6 (W4Region.w4Persist.base w4 + 8 * (srcBase + 2))) →
        CodeSlice (w4Image w4 esc) (idx0 + 45) (w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 56)) →
        CodeSlice (w4Image w4 esc) (idx0 + 54) (w4LdConst .x6 (W4Region.w4Persist.base w4 + 8 * (srcBase + 3))) →
        CodeSlice (w4Image w4 esc) (idx0 + 63) (w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 64)) →
        CodeSlice (w4Image w4 esc) (idx0 + 72) (w4LdConst .x6 (W4Region.w4Persist.base w4 + 8 * (srcBase + 4))) →
        CodeSlice (w4Image w4 esc) (idx0 + 81) (w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 72)) →
        CodeSlice (w4Image w4 esc) (idx0 + 90) (w4LdConst .x6 (W4Region.w4Persist.base w4 + 8 * (srcBase + 5))) →
        CodeSlice (w4Image w4 esc) (idx0 + 99) (w4SdConst .x6 (W4Region.w4QueryBuf.base w4 + 80)) →
        sA.pc = pcAt idx0 →
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat sA
          live w3Live w4LA cells w3Cells w4CA words w3Words w4WA →
        (∀ u : Fin 6, w4WA ⟨.w4Persist, srcBase + u.val⟩ = sd u) →
        ∃ sB w4WB, Cps (w4Image w4 esc) regs4 sA sB 108 108 ∧ sB.pc = pcAt (idx0 + 108) ∧
          W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat sB
            live w3Live w4LA cells w3Cells w4CA words w3Words w4WB ∧
          (∀ u : Fin 6, w4WB ⟨.w4QueryBuf, 5 + u.val⟩ = sd u) ∧
          (∀ w : W4Word, (∀ u : Fin 6, w ≠ ⟨.w4QueryBuf, 5 + u.val⟩) → w4WB w = w4WA w) := by
      intro idx0 srcBase sd sA w4LA w4CA w4WA hidx hsb l0 st0 l1 st1 l2 st2 l3 st3 l4 st4 l5 st5 hpcA coreA hsd
      obtain ⟨a0, ka0, pca0, ma0, ra0_6, ra0⟩ := ex_w4_ld_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4Persist (srcBase + 0) (by change srcBase + 0 < 32; omega) (hvP (srcBase + 0) (by omega)) l0 sA hpcA coreA.w3.reg29 coreA.realizes hacc
      obtain ⟨b0, kb0, pcb0, hrb0, cfb0, rb0⟩ := ex_w4_sd_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4QueryBuf 5 (by change 5 < 16; decide) (hvQ 5 (by decide)) st0 a0 pca0 ((ra0 .x29 (by decide) (by decide)).trans coreA.w3.reg29) (coreA.realizes.of_mem_eq ma0) hacc
      have hb0_29 := (rb0 .x29 (by decide)).trans ((ra0 .x29 (by decide) (by decide)).trans coreA.w3.reg29)
      obtain ⟨a1, ka1, pca1, ma1, ra1_6, ra1⟩ := ex_w4_ld_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4Persist (srcBase + 1) (by change srcBase + 1 < 32; omega) (hvP (srcBase + 1) (by omega)) l1 b0 (by simpa only [Nat.add_assoc] using pcb0) hb0_29 hrb0 hacc
      obtain ⟨b1, kb1, pcb1, hrb1, cfb1, rb1⟩ := ex_w4_sd_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4QueryBuf 6 (by change 6 < 16; decide) (hvQ 6 (by decide)) st1 a1 (by simpa only [Nat.add_assoc] using pca1) ((ra1 .x29 (by decide) (by decide)).trans hb0_29) (hrb0.of_mem_eq ma1) hacc
      have hb1_29 := (rb1 .x29 (by decide)).trans ((ra1 .x29 (by decide) (by decide)).trans hb0_29)
      obtain ⟨a2, ka2, pca2, ma2, ra2_6, ra2⟩ := ex_w4_ld_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4Persist (srcBase + 2) (by change srcBase + 2 < 32; omega) (hvP (srcBase + 2) (by omega)) l2 b1 (by simpa only [Nat.add_assoc] using pcb1) hb1_29 hrb1 hacc
      obtain ⟨b2, kb2, pcb2, hrb2, cfb2, rb2⟩ := ex_w4_sd_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4QueryBuf 7 (by change 7 < 16; decide) (hvQ 7 (by decide)) st2 a2 (by simpa only [Nat.add_assoc] using pca2) ((ra2 .x29 (by decide) (by decide)).trans hb1_29) (hrb1.of_mem_eq ma2) hacc
      have hb2_29 := (rb2 .x29 (by decide)).trans ((ra2 .x29 (by decide) (by decide)).trans hb1_29)
      obtain ⟨a3, ka3, pca3, ma3, ra3_6, ra3⟩ := ex_w4_ld_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4Persist (srcBase + 3) (by change srcBase + 3 < 32; omega) (hvP (srcBase + 3) (by omega)) l3 b2 (by simpa only [Nat.add_assoc] using pcb2) hb2_29 hrb2 hacc
      obtain ⟨b3, kb3, pcb3, hrb3, cfb3, rb3⟩ := ex_w4_sd_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4QueryBuf 8 (by change 8 < 16; decide) (hvQ 8 (by decide)) st3 a3 (by simpa only [Nat.add_assoc] using pca3) ((ra3 .x29 (by decide) (by decide)).trans hb2_29) (hrb2.of_mem_eq ma3) hacc
      have hb3_29 := (rb3 .x29 (by decide)).trans ((ra3 .x29 (by decide) (by decide)).trans hb2_29)
      obtain ⟨a4, ka4, pca4, ma4, ra4_6, ra4⟩ := ex_w4_ld_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4Persist (srcBase + 4) (by change srcBase + 4 < 32; omega) (hvP (srcBase + 4) (by omega)) l4 b3 (by simpa only [Nat.add_assoc] using pcb3) hb3_29 hrb3 hacc
      obtain ⟨b4, kb4, pcb4, hrb4, cfb4, rb4⟩ := ex_w4_sd_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4QueryBuf 9 (by change 9 < 16; decide) (hvQ 9 (by decide)) st4 a4 (by simpa only [Nat.add_assoc] using pca4) ((ra4 .x29 (by decide) (by decide)).trans hb3_29) (hrb3.of_mem_eq ma4) hacc
      have hb4_29 := (rb4 .x29 (by decide)).trans ((ra4 .x29 (by decide) (by decide)).trans hb3_29)
      obtain ⟨a5, ka5, pca5, ma5, ra5_6, ra5⟩ := ex_w4_ld_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4Persist (srcBase + 5) (by change srcBase + 5 < 32; omega) (hvP (srcBase + 5) (by omega)) l5 b4 (by simpa only [Nat.add_assoc] using pcb4) hb4_29 hrb4 hacc
      obtain ⟨b5, kb5, pcb5, hrb5, cfb5, rb5⟩ := ex_w4_sd_const_slice (regions := regs4) (by omega) .x6 (by decide) .w4QueryBuf 10 (by change 10 < 16; decide) (hvQ 10 (by decide)) st5 a5 (by simpa only [Nat.add_assoc] using pca5) ((ra5 .x29 (by decide) (by decide)).trans hb4_29) (hrb4.of_mem_eq ma5) hacc
      have hb5_29 := (rb5 .x29 (by decide)).trans ((ra5 .x29 (by decide) (by decide)).trans hb4_29)
      have hb5_30 := (rb5 .x30 (by decide)).trans ((ra5 .x30 (by decide) (by decide)).trans ((rb4 .x30 (by decide)).trans ((ra4 .x30 (by decide) (by decide)).trans
        ((rb3 .x30 (by decide)).trans ((ra3 .x30 (by decide) (by decide)).trans ((rb2 .x30 (by decide)).trans ((ra2 .x30 (by decide) (by decide)).trans
          ((rb1 .x30 (by decide)).trans ((ra1 .x30 (by decide) (by decide)).trans ((rb0 .x30 (by decide)).trans ((ra0 .x30 (by decide) (by decide)).trans coreA.w3.reg30)))))))))))
      have hcf5 : ControlFrame sA b5 (bkzHeap p k a b) := fun slot hsl =>
        (cfb5 slot hsl).trans ((congrFun ma5 _).trans ((cfb4 slot hsl).trans ((congrFun ma4 _).trans
          ((cfb3 slot hsl).trans ((congrFun ma3 _).trans ((cfb2 slot hsl).trans ((congrFun ma2 _).trans
            ((cfb1 slot hsl).trans ((congrFun ma1 _).trans ((cfb0 slot hsl).trans (congrFun ma0 _)))))))))))
      have hck6 := ((((((((((ka0.trans kb0).trans ka1).trans kb1).trans ka2).trans kb2).trans ka3).trans kb3).trans ka4).trans kb4).trans ka5).trans kb5
      let w4WB : W4Word → Word := fun w =>
        if w = ⟨.w4QueryBuf, 10⟩ then a5.getReg .x6 else
        if w = ⟨.w4QueryBuf, 9⟩ then a4.getReg .x6 else
        if w = ⟨.w4QueryBuf, 8⟩ then a3.getReg .x6 else
        if w = ⟨.w4QueryBuf, 7⟩ then a2.getReg .x6 else
        if w = ⟨.w4QueryBuf, 6⟩ then a1.getReg .x6 else
        if w = ⟨.w4QueryBuf, 5⟩ then a0.getReg .x6 else w4WA w
      refine ⟨b5, w4WB, hck6, by simpa only [Nat.add_assoc] using pcb5, coreA.of_w4_step hb5_29 hb5_30 hcf5 hrb5, ?_, ?_⟩
      · intro u; fin_cases u
        · simpa [w4WB, ra0_6] using hsd ⟨0, by decide⟩
        · simpa [w4WB, ra1_6] using hsd ⟨1, by decide⟩
        · simpa [w4WB, ra2_6] using hsd ⟨2, by decide⟩
        · simpa [w4WB, ra3_6] using hsd ⟨3, by decide⟩
        · simpa [w4WB, ra4_6] using hsd ⟨4, by decide⟩
        · simpa [w4WB, ra5_6] using hsd ⟨5, by decide⟩
      · intro w hw
        have h5 := hw ⟨5, by decide⟩; have h4 := hw ⟨4, by decide⟩; have h3 := hw ⟨3, by decide⟩
        have h2 := hw ⟨2, by decide⟩; have h1 := hw ⟨1, by decide⟩; have h0 := hw ⟨0, by decide⟩
        dsimp only at h5 h4 h3 h2 h1 h0
        simp only [w4WB, h5, h4, h3, h2, h1, h0, ↓reduceIte]
    -- Helper: lift `W4PrepState` across `w4QueryBuf[5..10]` writes
    have hprep_lift : ∀ {w4LA : W4Cell → Prop} {w4CA : W4Cell → Int} {w4WA w4WB : W4Word → Word},
        W4PrepState w4 esc bMat mStar hm1 hmk w4LA w4CA w4WA pAlloc eAlloc muInt →
        (∀ w : W4Word, (∀ u : Fin 6, w ≠ ⟨.w4QueryBuf, 5 + u.val⟩) → w4WB w = w4WA w) →
        W4PrepState w4 esc bMat mStar hm1 hmk w4LA w4CA w4WB pAlloc eAlloc muInt := fun pr hkeep =>
      { hmDet := pr.hmDet
        mPersist := (hkeep _ (fun _ h => by cases h)).trans pr.mPersist
        mZRaw := (hkeep _ (fun _ h => by cases h)).trans pr.mZRaw
        hsumP := pr.hsumP
        hsumE := pr.hsumE
        w4P_eq := fun u => (hkeep _ (fun _ h => by cases h)).trans (pr.w4P_eq u)
        w4E_eq := fun u => (hkeep _ (fun _ h => by cases h)).trans (pr.w4E_eq u)
        work14_l := pr.work14_l
        work14_v := pr.work14_v
        work15_l := pr.work15_l
        work15_v := pr.work15_v
        muLive := pr.muLive
        muVal := pr.muVal
        muAbsLe := pr.muAbsLe
        muErr := pr.muErr
        prefSlack := pr.prefSlack
        detRatio := pr.detRatio
        greedyP := pr.greedyP
        greedyE := pr.greedyE }
    -- Copy `seed1` → `w4QueryBuf[5..10]` and call `sub_babai_at` (`slot = 0`)
    obtain ⟨s3, w4W3, k3, pc3, core3, hSeed3, hKeep3⟩ := hcopy6 (IDX_W4_RECONSTRUCT + 11) 16 seed1 s2 w4Live w4Cells w4Words
      (by unfold IDX_W4_RECONSTRUCT; omega) (by decide)
      (by simpa only [Nat.add_assoc] using r2) (by simpa only [Nat.add_assoc] using r3)
      (by simpa only [Nat.add_assoc] using r4) (by simpa only [Nat.add_assoc] using r5)
      (by simpa only [Nat.add_assoc] using r6) (by simpa only [Nat.add_assoc] using r7)
      (by simpa only [Nat.add_assoc] using r8) (by simpa only [Nat.add_assoc] using r9)
      (by simpa only [Nat.add_assoc] using r10) (by simpa only [Nat.add_assoc] using r11)
      (by simpa only [Nat.add_assoc] using r12) (by simpa only [Nat.add_assoc] using r13)
      (by simpa only [Nat.add_assoc] using pc2) core2 hS1W
    obtain ⟨s4, k4, pc4, m4, r4_20, r4'⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_RECONSTRUCT; omega)
      .x20 .x0 (by decide) 0 (codeSlice_head r14) s3 (by simpa only [Nat.add_assoc] using pc3)
    obtain ⟨s5, k5, pc5, m5, r5_1, r5'⟩ := ex_jal_x1 (regions := regs4) (tgt := IDX_W4_BABAI_SUB) (by unfold IDX_W4_RECONSTRUCT; omega)
      (by unfold IDX_W4_BABAI_SUB; omega) (by simpa only [IDX_W4_RECONSTRUCT] using codeSlice_head r15) s4 pc4
    have core5 := core3.of_w4_step ((r5' .x29 (by decide)).trans ((r4' .x29 (by decide)).trans core3.w3.reg29))
      ((r5' .x30 (by decide)).trans ((r4' .x30 (by decide)).trans core3.w3.reg30))
      (CellControl64.of_memory (m5.trans m4)) (core3.realizes.of_mem_eq (m5.trans m4))
    obtain ⟨s6, st6, cy6, w4L6, w4C6, w4W6, k6, hst6, hcy6, pc6, core6, prep6, hW6, hC6, hU1_6, _⟩ :=
      sub_babai_at hs bp hkp hp hm1 hmk (retIdx := IDX_W4_RECONSTRUCT + 121) (by unfold IDX_W4_RECONSTRUCT; omega)
        seed1 0 (Or.inl rfl) core5 (hprep_lift prep0 hKeep3) hSeed3 pc5
        (by simpa only [Nat.add_assoc] using r5_1)
        (by rw [r5' .x20 (by decide), r4_20, MachineState.getReg_x0]; decide)
    -- Copy `seed2` → `w4QueryBuf[5..10]` and call `sub_babai_at` (`slot = 1`)
    have hS2W6 : ∀ u : Fin 6, w4W6 ⟨.w4Persist, 22 + u.val⟩ = seed2 u := fun u =>
      (hW6 _ (fun h => by injection h with _ h2; omega) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans
        ((hKeep3 _ (fun _ h => by cases h)).trans (hS2W u))
    obtain ⟨s7, w4W7, k7, pc7, core7, hSeed7, hKeep7⟩ := hcopy6 (IDX_W4_RECONSTRUCT + 121) 22 seed2 s6 w4L6 w4C6 w4W6
      (by unfold IDX_W4_RECONSTRUCT; omega) (by decide)
      (by simpa only [Nat.add_assoc] using r16) (by simpa only [Nat.add_assoc] using r17)
      (by simpa only [Nat.add_assoc] using r18) (by simpa only [Nat.add_assoc] using r19)
      (by simpa only [Nat.add_assoc] using r20) (by simpa only [Nat.add_assoc] using r21)
      (by simpa only [Nat.add_assoc] using r22) (by simpa only [Nat.add_assoc] using r23)
      (by simpa only [Nat.add_assoc] using r24) (by simpa only [Nat.add_assoc] using r25)
      (by simpa only [Nat.add_assoc] using r26) (by simpa only [Nat.add_assoc] using r27)
      pc6 core6 hS2W6
    obtain ⟨s8, k8, pc8, m8, r8_20, r8'⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_RECONSTRUCT; omega)
      .x20 .x0 (by decide) 1 (codeSlice_head r28) s7 (by simpa only [Nat.add_assoc] using pc7)
    obtain ⟨s9, k9, pc9, m9, r9_1, r9'⟩ := ex_jal_x1 (regions := regs4) (tgt := IDX_W4_BABAI_SUB) (by unfold IDX_W4_RECONSTRUCT; omega)
      (by unfold IDX_W4_BABAI_SUB; omega) (by simpa only [IDX_W4_RECONSTRUCT] using codeSlice_head r29) s8 pc8
    have core9 := core7.of_w4_step ((r9' .x29 (by decide)).trans ((r8' .x29 (by decide)).trans core7.w3.reg29))
      ((r9' .x30 (by decide)).trans ((r8' .x30 (by decide)).trans core7.w3.reg30))
      (CellControl64.of_memory (m9.trans m8)) (core7.realizes.of_mem_eq (m9.trans m8))
    obtain ⟨s10, st10, cy10, w4L10, w4C10, w4W10, k10, hst10, hcy10, pc10, core10, prep10, _, hC10, hU2_10, _⟩ :=
      sub_babai_at hs bp hkp hp hm1 hmk (retIdx := IDX_W4_RECONSTRUCT + 231) (by unfold IDX_W4_RECONSTRUCT; omega)
        seed2 1 (Or.inr rfl) core9 (hprep_lift prep6 hKeep7) hSeed7 pc9
        (by simpa only [Nat.add_assoc] using r9_1)
        (by rw [r9' .x20 (by decide), r8_20, MachineState.getReg_x0]; decide)
    -- Store `w4ZRaw[1] := 0`, entering `IDX_W4_REC_DU_LOOP`!
    obtain ⟨s11, k11, pc11, hr11, cf11, r11'⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_RECONSTRUCT; omega)
      .x0 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) (hvZ 1 (by decide)) r30 s10 pc10 core10.w3.reg29 core10.realizes hacc
    have core11 := core10.of_w4_step ((r11' .x29 (by decide)).trans core10.w3.reg29) ((r11' .x30 (by decide)).trans core10.w3.reg30) cf11 hr11
    -- Run `rec_du_loop_at`!
    have hu1_lt : ∀ u : Fin mStar, |u1 u| < (2 : Int) ^ (32 * 32) := fun u =>
      babaiU_abs_lt_pow32 (by omega) pp.hwMu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed1 u
    have hu2_lt : ∀ u : Fin mStar, |u2 u| < (2 : Int) ^ (32 * 32) := fun u =>
      babaiU_abs_lt_pow32 (by omega) pp.hwMu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed2 u
    have hU1_11 : ∀ u : Fin mStar, w4L10 ⟨.w4U1, u.val⟩ ∧ w4C10 ⟨.w4U1, u.val⟩ = if u.val < 0 then u1 u - u2 u else u1 u := fun u => by
      have hc := hC10 ⟨.w4U1, u.val⟩ (fun _ _ h => by cases h) (by intro h; cases h)
      exact ⟨hc.1 (hU1_6 u).1, hc.2.trans (by simp only [Nat.not_lt_zero, ↓reduceIte]; exact (hU1_6 u).2)⟩
    have hU2_11 : ∀ u : Fin mStar, w4L10 ⟨.w4U2, u.val⟩ ∧ w4C10 ⟨.w4U2, u.val⟩ = u2 u := fun u => by
      simpa only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hU2_10 u
    obtain ⟨s12, st12, cy12, w4L12, w4C12, w4W12, k12, hst12, hcy12, pc12, core12, hZ7_12, hDU12⟩ :=
      rec_du_loop_at hs bp hkp hp hm1 hmk u1 u2 hu1_lt hu2_lt mStar 0 s11 live w3Live w4L10 cells w3Cells w4C10 words w3Words _
        (by omega) (by rw [pc11]; exact congrArg pcAt (by unfold IDX_W4_RECONSTRUCT IDX_W4_REC_DU_LOOP; omega)) core11
        (by simp [MachineState.getReg_x0]) (by simp [prep10.mZRaw]) hU1_11 hU2_11
    -- Run `segW4_REC_VEC_INIT`: `wide[0] := 0`, `w4ZRaw[5] := 0`!
    have hvi := sl.seg_REC_VEC_INIT; unfold segW4_REC_VEC_INIT at hvi
    obtain ⟨vi0, h⟩ := codeSlice_w4Seq_cons hvi; obtain ⟨vi1, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨vi2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨vi3, _⟩ := codeSlice_w4Seq_cons h
    simp only [List.length_cons, List.length_nil, len_loadCellPtrConst, len_w4SdConst, Nat.add_assoc] at vi1 vi2 vi3
    obtain ⟨s13, k13, pc13, m13, r13_20, r13'⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_VEC_INIT; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (wide_const_lt_44 0 (by decide)) vi0 s12 pc12 core12.w3.reg29
    obtain ⟨s14, k14, pc14, m14, r14_10, r14'⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_REC_VEC_INIT; omega)
      .x10 .x0 (by decide) 0 (codeSlice_head vi1) s13 pc13
    have h14_10 : s14.getReg .x10 = 0#64 := by rw [r14_10, MachineState.getReg_x0]; decide
    set cW0 : W4AnyCell := .ofBase ⟨.wide, 0⟩
    set cD1 : W4AnyCell := .ofBase ⟨.determinant, 1⟩
    set cW2 : W4AnyCell := .ofBase ⟨.wide, 2⟩
    have hpW0 : cW0.placed w4 := by change 0 < Kind.wide.count; decide
    have hpD1 : cD1.placed w4 := detCell_placed 1 (by decide)
    have hpW2 : cW2.placed w4 := by change 2 < Kind.wide.count; decide
    obtain ⟨s15, cr15, _⟩ := w4_call_set_small hpatch (by have := bp.hwWorkCap_ge; omega) w4.bkzCfg.capC_pos
      (by unfold IDX_W4_REC_VEC_INIT; omega) (codeSlice_head vi2) s14 pc14
      (core12.realizes.of_mem_eq (m14.trans m13)) hacc cW0 hpW0
      ((r14' .x20 (by decide)).trans (r13_20.trans (wide_ptr_eq w4 _ 0))) (by rw [h14_10]; decide)
    have h15_29 := (cr15.registers .x29 (Or.inl rfl)).trans ((r14' .x29 (by decide)).trans ((r13' .x29 (by decide)).trans core12.w3.reg29))
    have h15_30 := (cr15.registers .x30 (Or.inr rfl)).trans ((r14' .x30 (by decide)).trans ((r13' .x30 (by decide)).trans core12.w3.reg30))
    obtain ⟨s16, k16, pc16, hr16, cf16, r16'⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_REC_VEC_INIT; omega)
      .x0 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) (hvZ 5 (by decide)) vi3 s15 (by rw [cr15.pc]; exact congrArg pcAt (by omega)) h15_29 cr15.realizes hacc
    have hcf16 : ControlFrame s12 s16 (bkzHeap p k a b) := fun slot hsl =>
      (cf16 slot hsl).trans ((cr15.controls slot hsl).trans (congrFun (m14.trans m13) _))
    have core16 := core_of_scratch_step core12 ((r16' .x29 (by decide)).trans h15_29) ((r16' .x30 (by decide)).trans h15_30) hcf16 hr16
      (fun x hnw _ => by simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW0]; rw [ite_eq_right (fun h => hnw (by cases h; rfl))])
    -- Run `rec_c_loop_at`!
    have hdu_lt : ∀ u : Fin mStar, |du u| < (2 : Int) ^ (32 * 33) := fun u => by
      have h1 := hu1_lt u; have h2 := hu2_lt u
      have h3 : |u1 u - u2 u| ≤ |u1 u| + |u2 u| := abs_sub _ _
      have h4 : (2 : Int) ^ (32 * 32) + (2 : Int) ^ (32 * 32) ≤ (2 : Int) ^ (32 * 33) := by rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by decide)
      linarith
    obtain ⟨s17, st17, cy17, cells17, w4W17, k17, hst17, hcy17, pc17, core17, hAct17, hW0_17⟩ :=
      rec_c_loop_at hs bp hkp hp hm1 hmk du hdu_lt k 0 s16 live w3Live w4L12 _ w3Cells w4C12 words w3Words _
        (by omega) (by rw [pc16]; exact congrArg pcAt (by unfold IDX_W4_REC_VEC_INIT IDX_W4_REC_C_LOOP; omega)) core16
        (by simp [MachineState.getReg_x0]) (by simp [hZ7_12]) hDU12
        (fun _ hu => by omega) (by simp [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW0, h14_10])
    -- Collision math: `babaiCell s1 = babaiCell s2` and `du ≠ 0` and exact GS norm identity!
    have hcellEq : babaiCell pAlloc μT (unpackZScaled pAlloc eAlloc seed1) =
        babaiCell pAlloc μT (unpackZScaled pAlloc eAlloc seed2) :=
      packKey5_inj prep0.hsumP pp.hbBits_le
        (fun i => babaiCell_lt pAlloc μT _ i) (fun i => babaiCell_lt pAlloc μT _ i) hkeyEq
    have hzNe : unpackZScaled pAlloc eAlloc seed1 ≠ unpackZScaled pAlloc eAlloc seed2 := fun h =>
      hsne (unpackZScaled_inj_of_masked prep0.hsumE pp.heBits_le hm1_s hm2_s h)
    have hduNe : ∃ i : Fin mStar, du i ≠ 0 := by
      obtain ⟨i, hi⟩ := babai_collision_nonzero (fun j => congrFun hcellEq j) hzNe
      exact ⟨i, sub_ne_zero.mpr hi⟩
    have hrm := reconstruct_vec_math hind0 hm1 hmk core0.w3.memLattice du hduNe
    set vFun : Fin k → Int := fun c => ∑ j : Fin mStar, du j * (bMat.row ⟨j.val, by omega⟩)[c]
    -- Run `segW4_REC_CMP`: `wide[2] := wide[0] - determinant[1]`, branch on sign word!
    have hcmp := sl.seg_REC_CMP; unfold segW4_REC_CMP at hcmp
    obtain ⟨cm0, h⟩ := codeSlice_w4Seq_cons hcmp; obtain ⟨cm1, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨cm2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨cm3, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨cm4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨cm5, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨cm6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨cm7, _⟩ := codeSlice_w4Seq_cons h
    simp only [List.length_cons, List.length_nil, len_loadCellPtrConst, len_w4SdConst, Nat.add_assoc] at cm1 cm2 cm3 cm4 cm5 cm6 cm7
    obtain ⟨s18, k18, pc18, m18, r18_18, r18'⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_CMP; omega)
      .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (wide_const_lt_44 0 (by decide)) cm0 s17 pc17 core17.w3.reg29
    obtain ⟨s19, k19, pc19, m19, r19_19, r19'⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_CMP; omega)
      .x19 (by decide) (by decide) Kind.determinant.base Kind.determinant.stride 1 det1_const_lt_44 cm1 s18 pc18 ((r18' .x29 (by decide)).trans core17.w3.reg29)
    obtain ⟨s20, k20, pc20, m20, r20_20, r20'⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_CMP; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (wide_const_lt_44 2 (by decide)) cm2 s19 pc19 ((r19' .x29 (by decide)).trans ((r18' .x29 (by decide)).trans core17.w3.reg29))
    have hr20 := core17.realizes.of_mem_eq (m20.trans (m19.trans m18))
    obtain ⟨sState17, hbMat17, hbd17, _, hnv17⟩ := core17.w3.nativeState
    have hD1Val : cells17 (.base ⟨.determinant, 1⟩) = (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) := by
      have h1 := hnv17.determinant ⟨1, by omega⟩
      have h2 := hbd17.valid.d_eq 1 (by omega)
      rw [hbMat17] at h2; exact h1.trans (congrArg Int.ofNat h2)
    have hD1_le : (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) ≤ 2 ^ 1098 := by
      have h1 := (TargetBounds.Boundary.determinant hbd17 ⟨1, by omega⟩).2
      have h2 := hbd17.valid.d_eq 1 (by omega)
      rw [hbMat17] at h2
      change (sState17.d.get ⟨1, by omega⟩ : Int) ≤ 2 ^ (1098 * 1) at h1
      rw [show 1098 * 1 = 1098 by decide] at h1
      rw [← h2]; exact h1
    have hvNorm_lt' : |∑ u : Fin k, (vFun u) ^ 2| < (2 : Int) ^ (32 * 107) := by
      have hnn : 0 ≤ ∑ u : Fin k, (vFun u) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      rw [abs_of_nonneg hnn]
      have h1 : ∀ u : Fin k, (vFun u) ^ 2 ≤ (2 : Int) ^ (32 * 106) := fun u => by
        have hsum : |vFun u| ≤ ∑ j : Fin mStar, |du j * (bMat.row ⟨j.val, by omega⟩)[u]| := Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ j : Fin mStar, |du j * (bMat.row ⟨j.val, by omega⟩)[u]| ≤ ∑ _j : Fin mStar, (2 : Int) ^ (32 * 52) :=
          Finset.sum_le_sum (fun j _ => by
            rw [abs_mul]; have a1 := hdu_lt j; have a2 := basis_entry_abs_lt hbMat0 hbd0 ⟨j.val, by omega⟩ u
            have := mul_lt_mul'' a1 a2 (abs_nonneg _) (abs_nonneg _); rw [← pow_add] at this; exact this.le)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        have hm32 : (mStar : Int) < (2 : Int) ^ 32 := by omega
        have h3 := mul_lt_mul_of_pos_right hm32 (pow_pos (by decide : (0 : Int) < 2) (32 * 52))
        rw [← pow_add] at h3
        have h4 : |vFun u| < (2 : Int) ^ (32 * 53) := by linarith
        have h5 := mul_lt_mul'' h4 h4 (abs_nonneg _) (abs_nonneg _)
        rw [← sq, sq_abs, ← pow_add] at h5; exact h5.le
      have hsum2 : (∑ u : Fin k, (vFun u) ^ 2) ≤ ∑ _u : Fin k, (2 : Int) ^ (32 * 106) := Finset.sum_le_sum (fun u _ => h1 u)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum2
      have hk32 : (k : Int) < (2 : Int) ^ 32 := by omega
      have h3 := mul_lt_mul_of_pos_right hk32 (pow_pos (by decide : (0 : Int) < 2) (32 * 106))
      rw [← pow_add] at h3; linarith
    have hlenW0_20 : Digit32Cell.usedLength s20 (cW0.pointer w4 (bkzHeap p k a b)) ≤ 107 := by
      apply digit32Cell_usedLength_le_of_abs_lt (hr20.cellValid_any cW0 hpW0 trivial).1 (by decide)
      rw [(hr20.cellValid_any cW0 hpW0 trivial).2]; change |cells17 (.base ⟨.wide, 0⟩)| < _; rw [hW0_17]; exact hvNorm_lt'
    have hlenD1_20 : Digit32Cell.usedLength s20 (cD1.pointer w4 (bkzHeap p k a b)) ≤ 35 := by
      apply digit32Cell_usedLength_le_of_abs_lt (hr20.cellValid_any cD1 hpD1 trivial).1 (by decide)
      rw [(hr20.cellValid_any cD1 hpD1 trivial).2]; change |cells17 (.base ⟨.determinant, 1⟩)| < _; rw [hD1Val]
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      have : (2 : Int) ^ 1098 < (2 : Int) ^ (32 * 35) := pow_lt_pow_right₀ (by norm_num) (by decide)
      linarith
    have hfitsCmp : max (Digit32Cell.usedLength s20 (cW0.pointer w4 (bkzHeap p k a b)))
        (Digit32Cell.usedLength s20 (cD1.pointer w4 (bkzHeap p k a b))) + 1 ≤ cW2.capacity w4 := by
      change _ ≤ Kind.wide.capacity; dsimp only [Kind.capacity]; omega
    obtain ⟨s21, cy21, cr21, hcy21⟩ := w4_call_add_sub hpatch true (by unfold IDX_W4_REC_CMP; omega)
      (codeSlice_head cm3) s20 pc20 hr20 hacc cW0 cD1 cW2
      hpW0 trivial hpD1 trivial hpW2 (by simp [cW0, cW2, W4AnyCell.ofBase]) (by simp [cD1, cW2, W4AnyCell.ofBase])
      ((r20' .x18 (by decide)).trans ((r19' .x18 (by decide)).trans (r18_18.trans (wide_ptr_eq w4 _ 0))))
      ((r20' .x19 (by decide)).trans (r19_19.trans (det_ptr_eq w4 _ 1)))
      (r20_20.trans (wide_ptr_eq w4 _ 2)) _ _ rfl rfl hfitsCmp
    have h21_29 := (cr21.registers .x29 (Or.inl rfl)).trans ((r20' .x29 (by decide)).trans ((r19' .x29 (by decide)).trans ((r18' .x29 (by decide)).trans core17.w3.reg29)))
    have h21_30 := (cr21.registers .x30 (Or.inr rfl)).trans ((r20' .x30 (by decide)).trans ((r19' .x30 (by decide)).trans ((r18' .x30 (by decide)).trans core17.w3.reg30)))
    obtain ⟨s22, k22, pc22, m22, r22_18, r22'⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_REC_CMP; omega)
      .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (wide_const_lt_44 2 (by decide)) cm4 s21 (by rw [cr21.pc]; exact congrArg pcAt (by omega)) h21_29
    have hm8_eq : s22.getReg .x18 + signExtend12 (-8) = cW2.pointer w4 (bkzHeap p k a b) - 8 := by
      rw [r22_18, wide_ptr_eq w4 _ 2, show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
    have hvalidSign : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regs4 (s22.getReg .x18 + signExtend12 (-8)) := by
      rw [hm8_eq]; exact hacc.w4AnyCell_sign cW2 hpW2
    obtain ⟨s23, k23, pc23, m23, r23_5, r23'⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_REC_CMP; omega)
      .x5 .x18 (by decide) (-8) (codeSlice_head cm5) s22 pc22 hvalidSign
    obtain ⟨s24, bs24, k24, hbs24, pc24, m24, r24'⟩ := ex_bne_jal (regions := regs4)
      (by unfold IDX_W4_REC_CMP; omega) (by unfold IDX_W4_DONE_EXIT; omega)
      .x5 .x0 (codeSlice_head cm6) (codeSlice_head (codeSlice_tail cm6)) s23 pc23
    have hdiffVal : Digit32Cell.value s22 (cW2.pointer w4 (bkzHeap p k a b)) =
        (∑ u : Fin k, (vFun u) ^ 2) - (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) := by
      have hv := ((cr21.realizes.of_mem_eq m22).cellValid_any cW2 hpW2 trivial).2
      rw [hv]; simp only [w4CellVal, w3CellVal, updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW2, cW0, cD1, ↓reduceIte, hW0_17, hD1Val]
    have hcf24 : ControlFrame s17 s24 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun (m24.trans (m23.trans m22)) _).trans ((cr21.controls slot hsl).trans (congrFun (m20.trans (m19.trans m18)) _))
    have h24_29 := (r24' .x29).trans ((r23' .x29 (by decide)).trans ((r22' .x29 (by decide)).trans h21_29))
    have h24_30 := (r24' .x30).trans ((r23' .x30 (by decide)).trans ((r22' .x30 (by decide)).trans h21_30))
    have hcTo24 := ((((((((((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans k12).trans k13).trans k14).trans cr15.execution).trans k16).trans k17).trans k18).trans k19).trans k20).trans cr21.execution).trans ((k22.trans k23).trans k24)
    have hrec_cap_base : ∀ extra : Nat, extra ≤ k * 220 + 30 →
        (9 + bs2 + 108 + 1 + 1 + st6 + 108 + 1 + 1 + st10 + 9 + st12 + 8 + 1 + 6 + 9 + st17 + 8 + 8 + 8 + cy21 + 8 + 1 + bs24 + extra ≤
          w4ReconstructCap w4 maxDim) ∧
        (9 + bs2 + 108 + 1 + 1 + cy6 + 108 + 1 + 1 + cy10 + 9 + cy12 + 8 + 1 + 6 + 9 + cy17 + 8 + 8 + 8 + cy21 + 8 + 1 + bs24 + extra ≤
          w4ReconstructCap w4 maxDim) := fun extra hex => by
      unfold w4ReconstructCap
      have hkm : k ≤ maxDim := by omega
      have hmm : mStar ≤ maxDim := by omega
      have h1 : k * (mStar * 13000 + 50000) ≤ maxDim * maxDim * 13000 + maxDim * 50000 := by
        calc k * (mStar * 13000 + 50000) = k * mStar * 13000 + k * 50000 := by ring
          _ ≤ maxDim * maxDim * 13000 + maxDim * 50000 :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hkm hmm)) (Nat.mul_le_mul_right _ hkm)
      have h2 : mStar * 1600 ≤ maxDim * 1600 := Nat.mul_le_mul_right _ hmm
      have h3 : k * 220 ≤ maxDim * 220 := Nat.mul_le_mul_right _ hkm
      have h4 : maxDim * maxDim * 13000 ≤ maxDim * maxDim * 25000 := Nat.mul_le_mul_left _ (by decide)
      omega
    by_cases hneSign : s23.getReg .x5 ≠ s23.getReg .x0
    · -- `sign ≠ 0` → `‖v‖² ≤ D[1]`: copy `vFun` into `Kind.basis[0, 0..k-1]` via `rec_store_loop_at`!
      rw [ite_eq_left hneSign] at pc24
      have hleD1 : (∑ u : Fin k, (vFun u) ^ 2 : Int) ≤ (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) := by
        have hnp := sign_word_ne_zero_imp_nonpos ((cr21.realizes.of_mem_eq m22).cellValid_any cW2 hpW2 trivial).1
          (by rw [← wide_ptr_eq w4 _ 2, ← r22_18, ← r23_5]; simpa [MachineState.getReg_x0] using hneSign)
        omega
      obtain ⟨s25, k25, pc25, hr25, cf25, r25'⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_REC_CMP; omega)
        .x0 (by decide) .w4ZRaw 5 (by change 5 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) (hvZ 5 (by decide)) cm7 s24 pc24 h24_29
        (cr21.realizes.of_mem_eq (m24.trans (m23.trans m22))) hacc
      have hvFit : ∀ u : Fin k, |vFun u| < (2 : Int) ^ (32 * 19) := fun u => by
        have hsq : (vFun u) ^ 2 ≤ ∑ c' : Fin k, (vFun c') ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ u)
        have hlt2 : (vFun u) ^ 2 < ((2 : Int) ^ (32 * 19)) ^ 2 := by
          have : (2 : Int) ^ 1098 < ((2 : Int) ^ (32 * 19)) ^ 2 := by rw [← pow_mul]; exact pow_lt_pow_right₀ (by norm_num) (by decide)
          linarith
        by_contra hge; push Not at hge
        have hsq2 : ((2 : Int) ^ (32 * 19)) ^ 2 ≤ |vFun u| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hge 2
        rw [sq_abs] at hsq2; linarith
      obtain ⟨t, stS, cyS, kS, hstS, hcyS, pcS, hOutS⟩ :=
        rec_store_loop_at hs bp hkp hp vFun hvFit k 0 s25 live w3Live w4L12 _ w3Cells w4C12 words w3Words _
          (by omega) (by rw [pc25]; exact congrArg pcAt (by unfold IDX_W4_REC_CMP IDX_W4_REC_STORE_LOOP; omega))
          ((r25' .x29 (by decide)).trans h24_29) ((r25' .x30 (by decide)).trans h24_30)
          ((cf25 1 (by decide)).trans ((hcf24 1 (by decide)).trans core17.w3.slotDest))
          ((cf25 2 (by decide)).trans ((hcf24 2 (by decide)).trans core17.w3.slotDim))
          hr25 (by simp [MachineState.getReg_x0])
          (fun u => by simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW2, (show (AnyCell.base ⟨.activeBasis, u.val⟩) ≠ .base ⟨.wide, 2⟩ by intro h; cases h), ↓reduceIte]; exact hAct17 u)
          (fun _ hu => by omega)
      have hbnd := hrec_cap_base (9 + stS) (by omega)
      have hbnd2 := hrec_cap_base (9 + cyS) (by omega)
      exact ⟨vFun, t, _, _, (hcTo24.trans k25).trans kS, by omega, by omega, pcS, hOutS,
        hrm.1, hrm.2.1, hleD1, fun _ => ⟨hduNe, hcellEq, le_of_eq hrm.2.2⟩⟩
    · -- `sign = 0` → `‖v‖² ≥ D[1]`: jumped straight to `IDX_W4_DONE_EXIT` keeping `b_0`!
      rw [ite_eq_right hneSign] at pc24
      have hgeD1 : (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) ≤ (∑ u : Fin k, (vFun u) ^ 2 : Int) := by
        have hnn := sign_word_eq_zero_imp_nonneg ((cr21.realizes.of_mem_eq m22).cellValid_any cW2 hpW2 trivial).1
          (by rw [← wide_ptr_eq w4 _ 2, ← r22_18, ← r23_5]; push Not at hneSign; simpa [MachineState.getReg_x0] using hneSign)
        omega
      have core24 := core_of_scratch_step core17 h24_29 h24_30 hcf24 (cr21.realizes.of_mem_eq (m24.trans (m23.trans m22)))
        (fun x hnw _ => by simp only [updateW4BkzCells, updateBkzCells, updateMap, W4AnyCell.ofBase, cW2]; rw [ite_eq_right (fun h => hnw (by cases h; rfl))])
      have hbnd := hrec_cap_base 0 (by omega)
      have hle_v : ((∑ c : Fin k, ((bMat.row ⟨0, hk1⟩)[c]) ^ 2 : Int) : ℝ) ≤
          ∑ i : Fin mStar,
            (((du i : ℝ) + ∑ j : Fin mStar, if i.val < j.val then
              (du j : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
              else 0) ^ 2 * gsoNormR bMat i.val) := by
        rw [← hrm.2.2, hrow0_props.2.2]
        exact_mod_cast hgeD1
      exact ⟨fun c => (bMat.row ⟨0, hk1⟩)[c], s24, _, _, hcTo24, by omega, by omega, pc24,
        W4CoreInv.toOutputReady hk1 core24, hrow0_props.1, hrow0_props.2.1, le_of_eq hrow0_props.2.2,
        fun _ => ⟨hduNe, hcellEq, hle_v⟩⟩

end HermiteSVP.W4.ExecutionReconstruct

#print axioms HermiteSVP.W4.ExecutionReconstruct.blkW4_reconstruct_at
