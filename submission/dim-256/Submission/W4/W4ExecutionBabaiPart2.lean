import Submission.W4.W4ExecutionBabaiPart1

/-!
# Wave-4 Babai Nearest-Plane Subroutine Execution (`Submission/W4/W4ExecutionBabai.lean`)

Verified RV64IM execution of `blkW4_BABAI_SUB` (`sub_babai_at`):
`IDX_W4_BABAI_SUB → return (pcAt retIdx)` for `slot ∈ {0, 1}`.

Unpacks `m*` seed coordinates from `w4QueryBuf[5..10]` (`seed : Fin 6 → Word`), executes
top-down fixed-precision Babai nearest-plane rounding using `w4MuTilde`, writes the exact
integer coefficients `u_i = babaiU` into `w4U1[i]` (`slot = 0`) or `w4U2[i]` (`slot = 1`),
and packs the exact `B`-bit cell key `babaiSeedKey5` into `w4QueryBuf[0..4]`, preserving
all `W4CoreInv`, `W4PrepState`, `w4QueryBuf[5..10]`, `w4Table`, and the other `w4U` array!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionBabai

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
  HermiteSVP.W4.Log2DrawMath HermiteSVP.W4.BabaiSoundness HermiteSVP.W4.RandBkzBridge
  HermiteSVP.W4.BabaiMath

/-! ## Section 1: Compact Instruction, Pointer, & Bit-Manipulation Helpers -/

theorem babai_acc_abs_lt {m w eBits : Nat} (hm : m ≤ 1024) (hw : 1 ≤ w) (he : eBits ≤ 384)
    {pAlloc eAlloc : Fin m → Nat} (hsumE : (∑ u : Fin m, eAlloc u) = eBits)
    {muInt : Fin m → Fin m → Int}
    (hmu : ∀ a b : Fin m, a.val < b.val → |muInt b a| ≤ (2 : Int) ^ (32 * w - 1))
    (seed : Fin 6 → Word) (i : Fin m) (j : Nat) (hjm : j ≤ m) :
    let uVal := babaiU pAlloc (muTildeReal w muInt) (unpackZScaled pAlloc eAlloc seed)
    |(unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w) -
      ∑ u : Fin m, if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0| <
      (2 : Int) ^ (32 * (33 + w)) := by
  intro uVal
  have hei : eAlloc i ≤ 384 := by
    have := Finset.single_le_sum (f := eAlloc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  have hz_lt : (unpackZRaw eAlloc seed i : Int) < (2 : Int) ^ 384 := by
    exact_mod_cast lt_of_lt_of_le (unpackZRaw_lt eAlloc seed i) (Nat.pow_le_pow_right (by decide) hei)
  have h1 : |(unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w)| < (2 : Int) ^ (384 + 32 * w) := by
    rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)), pow_add]
    exact mul_lt_mul_of_pos_right hz_lt (pow_pos (by decide : (0 : Int) < 2) _)
  have hterm : ∀ u : Fin m,
      |if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0| ≤
        (2 : Int) ^ (32 * 32) * (2 : Int) ^ (32 * w - 1) := fun u => by
    split_ifs with hc
    · rw [abs_mul]
      have hu := le_of_lt (babaiU_abs_lt_pow32 (pAlloc := pAlloc) hm hw he hsumE hmu seed u)
      exact mul_le_mul hu (hmu i u hc.1) (abs_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
    · rw [abs_zero]; exact mul_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 2) _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
  have hsum_le : |∑ u : Fin m, if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0| ≤
      (m : Int) * ((2 : Int) ^ (32 * 32) * (2 : Int) ^ (32 * w - 1)) := by
    calc _ ≤ ∑ u : Fin m, |if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin m, ((2 : Int) ^ (32 * 32) * (2 : Int) ^ (32 * w - 1)) := Finset.sum_le_sum (fun u _ => hterm u)
      _ = (m : Int) * ((2 : Int) ^ (32 * 32) * (2 : Int) ^ (32 * w - 1)) := by simp
  have h2 : (m : Int) * ((2 : Int) ^ (32 * 32) * (2 : Int) ^ (32 * w - 1)) ≤ (2 : Int) ^ (1033 + 32 * w) := by
    have hm10 : (m : Int) ≤ (2 : Int) ^ 10 := by exact_mod_cast hm
    calc _ ≤ (2 : Int) ^ 10 * ((2 : Int) ^ (32 * 32) * (2 : Int) ^ (32 * w - 1)) :=
          mul_le_mul_of_nonneg_right hm10 (mul_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 2) _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _))
      _ = (2 : Int) ^ (10 + 32 * 32 + (32 * w - 1)) := by rw [← mul_assoc, ← pow_add, ← pow_add]
      _ = (2 : Int) ^ (1033 + 32 * w) := congrArg ((2 : Int) ^ ·) (by omega)
  have h3 : (2 : Int) ^ (384 + 32 * w) ≤ (2 : Int) ^ (1033 + 32 * w) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (2 : Int) ^ (1033 + 32 * w) + (2 : Int) ^ (1033 + 32 * w) ≤ (2 : Int) ^ (32 * (33 + w)) := by
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have habs := abs_sub ((unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w))
    (∑ u : Fin m, if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0)
  linarith

theorem babai_j_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (seed : Fin 6 → Word) (slot : Nat) (hslot : slot = 0 ∨ slot = 1) (i : Fin mStar) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let uk : W4CellKind := if slot = 0 then .w4U1 else .w4U2
    let uVal := babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)
    let jCap := 14 * 32 * w4.wMuDigits + 70 * (34 + w4.wMuDigits) + 300
    ∀ (rem j : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : j + rem = mStar) → i.val + 1 ≤ j →
      s.pc = pcAt IDX_W4_BABAI_J_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt →
      w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 i.val →
      w4Words ⟨.w4ZRaw, 1⟩ = BitVec.ofNat 64 j →
      w4Words ⟨.w4ZRaw, 4⟩ = BitVec.ofNat 64 slot →
      (∀ u : Fin mStar, i.val < u.val → w4Live ⟨uk, u.val⟩ ∧ w4Cells ⟨uk, u.val⟩ = uVal u) →
      w4Live ⟨.w4Work, 0⟩ →
      w4Cells ⟨.w4Work, 0⟩ = (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
        (∑ u : Fin mStar, if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0) →
      ∃ t st cy w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * jCap + 22 ∧ cy ≤ rem * jCap + 22 ∧
        t.pc = pcAt IDX_W4_BABAI_ROUND ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 1⟩ → w4Words' w = w4Words w) ∧
        (∀ c : W4Cell, c ≠ ⟨.w4Work, 0⟩ → c ≠ ⟨.w4Work, 1⟩ → c ≠ ⟨.w4Work, 2⟩ →
          (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
        w4Live' ⟨.w4Work, 0⟩ ∧
        w4Cells' ⟨.w4Work, 0⟩ = (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
          ∑ u : Fin mStar, if i.val < u.val then uVal u * muInt u i else 0 := by
  intro regs4 uk uVal jCap rem
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hmu1 := pp.hwMu1; have hmu64 := pp.hwMu_le; have hcapGe := bp.hwWorkCap_ge
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ1 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ4 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 4 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 4 (by change 4 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ7 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hU1b := w4U1_base16_lt_44 hs; have hU2b := w4U2_base16_lt_44 hs
  have hWst := w4Work_stride_lt_33 hs
  have hMtb := w4MuTilde_base16_lt_44 hs pp
  have hMtst : W4Region.w4MuTilde.stride w4 < 2 ^ 33 := by
    have : W4Region.w4MuTilde.stride w4 = 16 + 8 * (w4.wMuDigits + 2) := rfl; omega
  have hW0b := w4Work_idx_lt_44 hs (idx := 0) (by decide)
  have hW1b := w4Work_idx_lt_44 hs (idx := 1) (by decide)
  have hW2b := w4Work_idx_lt_44 hs (idx := 2) (by decide)
  have sl := w4Segs_BABAI_SUB w4 esc hw3
  have hj_s := sl.seg_BABAI_J_LOOP; unfold segW4_BABAI_J_LOOP at hj_s
  obtain ⟨a0, h⟩ := codeSlice_w4Seq_cons hj_s; obtain ⟨a1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a6, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_loadCellPtrReg, Nat.add_assoc] at a1 a2 a3 a4 a5 a6
  have ha0' : CodeSlice (w4Image w4 esc) _ (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1)) := a0
  have ha1' : CodeSlice (w4Image w4 esc) _ (w4LdConst .x6 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7)) := a1
  have ha3' : CodeSlice (w4Image w4 esc) _ (w4LdConst .x7 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 4)) := a3
  have hu2 := sl.seg_BABAI_J_U2; unfold segW4_BABAI_J_U2 at hu2
  obtain ⟨u20, _⟩ := codeSlice_w4Seq_cons hu2
  have hjm := sl.seg_BABAI_J_MU; unfold segW4_BABAI_J_MU at hjm
  obtain ⟨m0, h⟩ := codeSlice_w4Seq_cons hjm; obtain ⟨m1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨m2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨m3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨m4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨m5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨m6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨m7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨m8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨m9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨m10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨m11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨m12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨m13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨m14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨m15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨m16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨m17, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst5, len_loadCellPtrReg, len_loadCellPtrConst, Nat.add_assoc] at m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17
  have hm0' : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_J_MU (w4LdConst .x6 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := m0
  induction rem with
  | zero =>
    intro j s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hij hpc core prep hZ0 hZ1 hZ4 hU hW0L hW0V
    obtain ⟨s1, k1, pc1, mm1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 ha0' s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, mm2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
      .x6 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 ha1' s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq mm1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, mm3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
      (by unfold IDX_W4_BABAI_ROUND; omega) .x5 .x6 (codeSlice_head a2) (codeSlice_head (codeSlice_tail a2)) s2 pc2
    have hnot : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ1, r2_6, prep.mZRaw, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc3
    have hm30 : s3.mem = s.mem := mm3.trans (mm2.trans mm1)
    have hjm_eq : j = mStar := by omega
    have hsum_eq : (∑ u : Fin mStar, if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0) =
        ∑ u : Fin mStar, if i.val < u.val then uVal u * muInt u i else 0 :=
      Finset.sum_congr rfl fun u _ => by simp only [hjm_eq, u.isLt, and_true]
    exact ⟨s3, _, _, w4Live, w4Cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm30) (core.realizes.of_mem_eq hm30),
      fun _ _ => rfl, fun _ _ _ _ => ⟨id, rfl⟩, hW0L, hsum_eq ▸ hW0V⟩
  | succ rem' ih =>
    intro j s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hij hpc core prep hZ0 hZ1 hZ4 hU hW0L hW0V
    have hjlt : j < mStar := by omega
    obtain ⟨s1, k1, pc1, mm1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 ha0' s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, mm2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
      .x6 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 ha1' s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq mm1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, mm3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
      (by unfold IDX_W4_BABAI_ROUND; omega) .x5 .x6 (codeSlice_head a2) (codeSlice_head (codeSlice_tail a2)) s2 pc2
    have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ1, r2_6, prep.mZRaw, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjlt
    rw [ite_eq_left hlt] at pc3
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 j := (r3 .x5).trans ((r2 .x5 (by decide) (by decide)).trans (r1_5.trans hZ1))
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    have hm30 : s3.mem = s.mem := mm3.trans (mm2.trans mm1)
    obtain ⟨s4, k4, pc4, mm4, r4_7, r4⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
      .x7 (by decide) .w4ZRaw 4 (by change 4 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ4 ha3' s3 pc3 h3_29 (core.realizes.of_mem_eq hm30) hacc
    obtain ⟨s5, bs5, k5, hbs5, pc5, mm5, r5⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
      (by unfold IDX_W4_BABAI_J_U2; omega) .x7 .x0 (codeSlice_head a4) (codeSlice_head (codeSlice_tail a4)) s4 pc4
    have h5_5 : s5.getReg .x5 = BitVec.ofNat 64 j := (r5 .x5).trans ((r4 .x5 (by decide) (by decide)).trans h3_5)
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r5 .x29).trans ((r4 .x29 (by decide) (by decide)).trans h3_29)
    have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (r5 .x30).trans ((r4 .x30 (by decide) (by decide)).trans h3_30)
    have hm50 : s5.mem = s.mem := (mm5.trans mm4).trans hm30
    let uC : W4AnyCell := W4AnyCell.ofW4 ⟨uk, j⟩
    have huP : uC.placed w4 := by
      rcases hslot with rfl | rfl <;> change j < w4.bkzCfg.maxDim <;> omega
    have hToMu : ∃ sA stA cyA, Cps (w4Image w4 esc) regs4 s5 sA stA cyA ∧ stA ≤ 16 ∧ cyA ≤ 17 ∧
        sA.pc = pcAt IDX_W4_BABAI_J_MU ∧ sA.mem = s.mem ∧
        sA.getReg .x5 = BitVec.ofNat 64 j ∧ sA.getReg .x18 = uC.pointer w4 (bkzHeap p k a b) ∧
        sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
      rcases hslot with h0 | h1
      · have heq0 : s4.getReg .x7 = s4.getReg .x0 := by rw [r4_7, hZ4, h0, MachineState.getReg_x0]
        rw [ite_eq_left heq0] at pc5
        obtain ⟨a1, ka1, pca1, ma1, ra1_18, ra1⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega)
          .x18 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4) hU1b hWst a5 s5 pc5 h5_29 h5_5
        obtain ⟨a2, ka2, pca2, ma2, ra2⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BABAI_J_LOOP; omega) (by unfold IDX_W4_BABAI_J_MU; omega) (codeSlice_head a6) a1 pca1
        refine ⟨a2, 16, 17, ka1.trans ka2, le_rfl, le_rfl, pca2, (ma2.trans ma1).trans hm50,
          (ra2 .x5).trans ((ra1 .x5 (by decide) (by decide)).trans h5_5), ?_,
          (ra2 .x29).trans ((ra1 .x29 (by decide) (by decide)).trans h5_29),
          (ra2 .x30).trans ((ra1 .x30 (by decide) (by decide)).trans h5_30)⟩
        rw [ra2 .x18, ra1_18]; simpa [uC, uk, h0] using w4U1_ptr_eq w4 (bkzHeap p k a b) j
      · have hne0 : s4.getReg .x7 ≠ s4.getReg .x0 := by rw [r4_7, hZ4, h1, MachineState.getReg_x0]; decide
        rw [ite_eq_right hne0] at pc5
        obtain ⟨a1, ka1, pca1, ma1, ra1_18, ra1⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_BABAI_J_U2; omega)
          .x18 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4U2.base w4) (W4Region.w4U2.stride w4) hU2b hWst u20 s5 pc5 h5_29 h5_5
        refine ⟨a1, 15, 16, ka1, by decide, by decide, by simpa only [IDX_W4_BABAI_J_U2, IDX_W4_BABAI_J_MU] using pca1,
          ma1.trans hm50, (ra1 .x5 (by decide) (by decide)).trans h5_5, ?_,
          (ra1 .x29 (by decide) (by decide)).trans h5_29, (ra1 .x30 (by decide) (by decide)).trans h5_30⟩
        rw [ra1_18]; simpa [uC, uk, h1] using w4U2_ptr_eq w4 (bkzHeap p k a b) j
    obtain ⟨s6, st6, cy6, k6, hst6, hcy6, pc6, hm60, h6_5, h6_18, h6_29, h6_30⟩ := hToMu
    -- `J_MU`: load `i`, compute `j * maxDim + i`, load `w4MuTilde[j*maxDim+i]` and `w4Work[1]`, call `LEAF_MUL`
    obtain ⟨s7, k7, pc7, mm7, r7_6, r7⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x6 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hm0' s6 pc6 h6_29 (core.realizes.of_mem_eq hm60) hacc
    obtain ⟨s8, k8, pc8, mm8, r8_7, r8⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x7 (by decide) w4.bkzCfg.maxDim (by have := hs.cfg_valid.2.1; omega) m1 s7 pc7
    obtain ⟨s9, k9, pc9, mm9, r9_7, r9⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega) .x7 .x5 .x7 (by decide) (codeSlice_head m2) s8 pc8
    obtain ⟨s10, k10, pc10, mm10, r10_7, r10⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega) .x7 .x7 .x6 (by decide) (codeSlice_head m3) s9 pc9
    have h10_7 : s10.getReg .x7 = BitVec.ofNat 64 (j * w4.bkzCfg.maxDim + i.val) := by
      rw [r10_7, r9_7, r8 .x5 (by decide), r7 .x5 (by decide) (by decide), h6_5, r8_7,
        r9 .x6 (by decide), r8 .x6 (by decide), r7_6, hZ0, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h6_29)))
    obtain ⟨s11, k11, pc11, mm11, r11_19, r11⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x19 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4MuTilde.base w4) (W4Region.w4MuTilde.stride w4) hMtb.1 hMtst m4 s10 pc10 h10_29 h10_7
    obtain ⟨s12, k12, pc12, mm12, r12_20, r12⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1 hW1b m5 s11 pc11 ((r11 .x29 (by decide) (by decide)).trans h10_29)
    have hm120 : s12.mem = s.mem := (mm12.trans (mm11.trans (mm10.trans (mm9.trans (mm8.trans mm7))))).trans hm60
    have h12_18 : s12.getReg .x18 = uC.pointer w4 (bkzHeap p k a b) :=
      (r12 .x18 (by decide)).trans ((r11 .x18 (by decide) (by decide)).trans ((r10 .x18 (by decide)).trans ((r9 .x18 (by decide)).trans ((r8 .x18 (by decide)).trans ((r7 .x18 (by decide) (by decide)).trans h6_18)))))
    let muC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + i.val⟩
    let w0C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 0⟩
    let w1C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 1⟩
    let w2C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 2⟩
    have hmuP : muC.placed w4 := by
      change j * w4.bkzCfg.maxDim + i.val < w4.bkzCfg.maxDim * w4.bkzCfg.maxDim
      have h1 : (j + 1) * w4.bkzCfg.maxDim ≤ w4.bkzCfg.maxDim * w4.bkzCfg.maxDim := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have h12_19 : s12.getReg .x19 = muC.pointer w4 (bkzHeap p k a b) :=
      (r12 .x19 (by decide)).trans (r11_19.trans (w4MuTilde_ptr_eq w4 _ _))
    have h12_20 : s12.getReg .x20 = w1C.pointer w4 (bkzHeap p k a b) := r12_20.trans (w4Work_ptr_eq w4 _ 1)
    have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r12 .x29 (by decide)).trans ((r11 .x29 (by decide) (by decide)).trans h10_29)
    have h12_30 : s12.getReg .x30 = BitVec.ofNat 64 k :=
      (r12 .x30 (by decide)).trans ((r11 .x30 (by decide) (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide) (by decide)).trans h6_30)))))
    -- Bounds on operand limb lengths for `LEAF_MUL`: `len(u[j]) ≤ 32`, `len(muInt[j,i]) ≤ w4.wMuDigits`
    have hreal12 := core.realizes.of_mem_eq hm120
    have hij_lt : i.val < (⟨j, hjlt⟩ : Fin mStar).val := by show i.val < j; omega
    have huL := (hU ⟨j, hjlt⟩ hij_lt).1
    have huV := (hU ⟨j, hjlt⟩ hij_lt).2
    have hmuL := prep.muLive i ⟨j, hjlt⟩ hij_lt
    have hmuV := prep.muVal i ⟨j, hjlt⟩ hij_lt
    set lenU := Digit32Cell.usedLength s12 (uC.pointer w4 (bkzHeap p k a b))
    set lenMu := Digit32Cell.usedLength s12 (muC.pointer w4 (bkzHeap p k a b))
    have hlenU_le : lenU ≤ 32 := by
      have hv := hreal12.w4CellValid ⟨uk, j⟩ huP huL
      apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by decide)
      rw [hv.2, huV]
      exact babaiU_abs_lt_pow32 (by omega) hmu1 pp.heBits_le prep.hsumE prep.muAbsLe seed ⟨j, hjlt⟩
    have hlenMu_le : lenMu ≤ w4.wMuDigits := by
      have hv := hreal12.w4CellValid ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + i.val⟩ hmuP hmuL
      apply digit32Cell_usedLength_le_of_abs_lt hv.1 hmu1
      rw [hv.2, hmuV]
      have h1 := prep.muAbsLe i ⟨j, hjlt⟩ hij_lt
      have h2 : (2 : Int) ^ (32 * w4.wMuDigits - 1) < (2 : Int) ^ (32 * w4.wMuDigits) := pow_lt_pow_right₀ (by norm_num) (by omega)
      omega
    have hneW1U : w1C ≠ uC := by rcases hslot with rfl | rfl <;> (intro h; dsimp only [w1C, uC, uk, W4AnyCell.ofW4] at h; cases h)
    obtain ⟨s13, stM, cyM, cr13, hstM, hcyM⟩ := w4_call_mul (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
      (by unfold IDX_W4_BABAI_J_MU; omega) (codeSlice_head m6) s12 pc12 hreal12 hacc
      uC muC w1C huP huL hmuP hmuL (by change 1 < 16; decide) hneW1U (by intro h; dsimp only [w1C, muC, W4AnyCell.ofW4] at h; cases h)
      h12_18 h12_19 h12_20 lenU lenMu rfl rfl (by change lenU + lenMu ≤ w4.w4WorkCap; omega)
    -- `LEAF_SUB`: `w4Work[2] := w4Work[0] - w4Work[1]`
    have h13_29 := (cr13.registers .x29 (by decide)).trans h12_29
    have h13_30 := (cr13.registers .x30 (by decide)).trans h12_30
    obtain ⟨s14, k14, pc14, mm14, r14_18, r14⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0 hW0b m7 s13 (by rw [cr13.pc]; exact congrArg pcAt (by omega)) h13_29
    obtain ⟨s15, k15, pc15, mm15, r15_19, r15⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x19 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1 hW1b m8 s14 pc14 ((r14 .x29 (by decide)).trans h13_29)
    obtain ⟨s16, k16, pc16, mm16, r16_20, r16⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2 hW2b m9 s15 pc15 ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans h13_29))
    have hm1613 : s16.mem = s13.mem := mm16.trans (mm15.trans mm14)
    have hreal16 := cr13.realizes.of_mem_eq hm1613
    set lenW0 := Digit32Cell.usedLength s16 (w0C.pointer w4 (bkzHeap p k a b))
    set lenW1 := Digit32Cell.usedLength s16 (w1C.pointer w4 (bkzHeap p k a b))
    have hlenW0_le : lenW0 ≤ 33 + w4.wMuDigits := by
      have hv := hreal16.w4CellValid ⟨.w4Work, 0⟩ (by change 0 < 16; decide) (Or.inr hW0L)
      apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by omega)
      rw [hv.2]; simp only [updateW4Cells, W4AnyCell.ofW4, w1C, show (⟨.w4Work, 0⟩ : W4Cell) ≠ ⟨.w4Work, 1⟩ by decide, ↓reduceIte, hW0V]
      exact babai_acc_abs_lt (pAlloc := pAlloc) (by omega) hmu1 pp.heBits_le prep.hsumE prep.muAbsLe seed i j (by omega)
    have hlenW1_le : lenW1 ≤ 32 + w4.wMuDigits := by
      have hv := hreal16.w4CellValid ⟨.w4Work, 1⟩ (by change 1 < 16; decide) (Or.inl rfl)
      apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by omega)
      rw [hv.2]; simp only [updateW4Cells, W4AnyCell.ofW4, w1C, uC, muC, ↓reduceIte, w4CellVal, huV, hmuV, abs_mul]
      have h1 := babaiU_abs_lt_pow32 (pAlloc := pAlloc) (by omega) hmu1 pp.heBits_le prep.hsumE prep.muAbsLe seed ⟨j, hjlt⟩
      have h2 : |muInt ⟨j, hjlt⟩ i| < (2 : Int) ^ (32 * w4.wMuDigits) :=
        lt_of_le_of_lt (prep.muAbsLe i ⟨j, hjlt⟩ (by omega)) (pow_lt_pow_right₀ (by norm_num) (by omega))
      rw [show 32 * (32 + w4.wMuDigits) = 32 * 32 + 32 * w4.wMuDigits by omega, pow_add]
      exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
    obtain ⟨s17, cyS, cr17, hcyS⟩ := w4_call_add_sub (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3) true
      (by unfold IDX_W4_BABAI_J_MU; omega) (codeSlice_head m10) s16 pc16 hreal16 hacc
      w0C w1C w2C (by change 0 < 16; decide) (Or.inr hW0L) (by change 1 < 16; decide) (Or.inl rfl) (by change 2 < 16; decide)
      (by decide) (by decide)
      ((r16 .x18 (by decide)).trans ((r15 .x18 (by decide)).trans (r14_18.trans (w4Work_ptr_eq w4 _ 0))))
      ((r16 .x19 (by decide)).trans (r15_19.trans (w4Work_ptr_eq w4 _ 1)))
      (r16_20.trans (w4Work_ptr_eq w4 _ 2))
      lenW0 lenW1 rfl rfl (by change max lenW0 lenW1 + 1 ≤ w4.w4WorkCap; omega)
    -- `LEAF_COPY`: `w4Work[0] := w4Work[2]`
    have h17_29 := (cr17.registers .x29 (by decide)).trans ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans h13_29)))
    have h17_30 := (cr17.registers .x30 (by decide)).trans ((r16 .x30 (by decide)).trans ((r15 .x30 (by decide)).trans ((r14 .x30 (by decide)).trans h13_30)))
    obtain ⟨s18, k18, pc18, mm18, r18_18, r18⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2 hW2b m11 s17 (by rw [cr17.pc]; exact congrArg pcAt (by omega)) h17_29
    obtain ⟨s19, k19, pc19, mm19, r19_20, r19⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0 hW0b m12 s18 pc18 ((r18 .x29 (by decide)).trans h17_29)
    have hreal19 := cr17.realizes.of_mem_eq (mm19.trans mm18)
    have hsum_step : (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
        (∑ u : Fin mStar, if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0) - uVal ⟨j, hjlt⟩ * muInt ⟨j, hjlt⟩ i =
        (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
        ∑ u : Fin mStar, if i.val < u.val ∧ u.val < j + 1 then uVal u * muInt u i else 0 := by
      have hs : (∑ u : Fin mStar, if i.val < u.val ∧ u.val < j + 1 then uVal u * muInt u i else 0) =
          (∑ u : Fin mStar, if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0) + uVal ⟨j, hjlt⟩ * muInt ⟨j, hjlt⟩ i := by
        have hpt : ∀ u : Fin mStar, (if i.val < u.val ∧ u.val < j + 1 then uVal u * muInt u i else 0) =
            (if i.val < u.val ∧ u.val < j then uVal u * muInt u i else 0) + (if u = ⟨j, hjlt⟩ then uVal u * muInt u i else 0) := fun u => by
          by_cases hu : u = ⟨j, hjlt⟩
          · subst hu; simp [show i.val < j by omega]
          · have hne : u.val ≠ j := fun h => hu (Fin.ext h)
            simp only [hu, ↓reduceIte, add_zero]
            by_cases hc : i.val < u.val ∧ u.val < j
            · rw [ite_eq_left ⟨hc.1, by omega⟩, ite_eq_left hc]
            · rw [ite_eq_right (by omega), ite_eq_right hc]
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith
    set lenW2 := Digit32Cell.usedLength s19 (w2C.pointer w4 (bkzHeap p k a b))
    have hlenW2_le : lenW2 ≤ 33 + w4.wMuDigits := by
      have hv := hreal19.w4CellValid ⟨.w4Work, 2⟩ (by change 2 < 16; decide) (Or.inl rfl)
      apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by omega)
      rw [hv.2]
      simp only [updateW4Cells, W4AnyCell.ofW4, w0C, w1C, w2C, uC, muC, ↓reduceIte, w4CellVal, show (⟨.w4Work, 0⟩ : W4Cell) ≠ ⟨.w4Work, 1⟩ by decide, hW0V, huV, hmuV]
      rw [hsum_step]
      exact babai_acc_abs_lt (pAlloc := pAlloc) (by omega) hmu1 pp.heBits_le prep.hsumE prep.muAbsLe seed i (j + 1) (by omega)
    obtain ⟨s20, cr20, _⟩ := w4_call_copy (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
      (by unfold IDX_W4_BABAI_J_MU; omega) (codeSlice_head m13) s19 pc19 hreal19 hacc
      w2C w0C (by change 2 < 16; decide) (Or.inl rfl) (by change 0 < 16; decide) (by decide)
      ((r19 .x18 (by decide)).trans (r18_18.trans (w4Work_ptr_eq w4 _ 2))) (r19_20.trans (w4Work_ptr_eq w4 _ 0))
      lenW2 rfl (by change lenW2 ≤ w4.w4WorkCap; omega)
    -- Increment `w4ZRaw[1]` (`j + 1`) and jump back to `J_LOOP`
    have h20_29 := (cr20.registers .x29 (by decide)).trans ((r19 .x29 (by decide)).trans ((r18 .x29 (by decide)).trans h17_29))
    have h20_30 := (cr20.registers .x30 (by decide)).trans ((r19 .x30 (by decide)).trans ((r18 .x30 (by decide)).trans h17_30))
    obtain ⟨s21, k21, pc21, mm21, r21_5, r21⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 m14 s20
      (by rw [cr20.pc]; exact congrArg pcAt (by omega)) h20_29 cr20.realizes hacc
    obtain ⟨s22, k22, pc22, mm22, r22_5, r22⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega) .x5 .x5 (by decide) 1 (codeSlice_head m15) s21 pc21
    have h22_5 : s22.getReg .x5 = BitVec.ofNat 64 (j + 1) := by rw [r22_5, r21_5, hZ1, bv_add_one]
    obtain ⟨s23, k23, pc23, hr23, cf23, r23⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 m16 s22 pc22
      ((r22 .x29 (by decide)).trans ((r21 .x29 (by decide) (by decide)).trans h20_29)) (cr20.realizes.of_mem_eq (mm22.trans mm21)) hacc
    obtain ⟨s24, k24, pc24, mm24, r24⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BABAI_J_MU; omega) (by unfold IDX_W4_BABAI_J_LOOP; omega) (codeSlice_head m17) s23 pc23
    have hcf24 : ControlFrame s s24 (bkzHeap p k a b) := fun slot' hsl =>
      (congrFun mm24 _).trans ((cf23 slot' hsl).trans ((congrFun (mm22.trans mm21) _).trans ((cr20.controls slot' hsl).trans
        ((congrFun (mm19.trans mm18) _).trans ((cr17.controls slot' hsl).trans ((congrFun hm1613 _).trans
          ((cr13.controls slot' hsl).trans (congrFun hm120 _))))))))
    have core24 := core.of_w4_step
      ((r24 .x29).trans ((r23 .x29 (by decide)).trans ((r22 .x29 (by decide)).trans ((r21 .x29 (by decide) (by decide)).trans h20_29))))
      ((r24 .x30).trans ((r23 .x30 (by decide)).trans ((r22 .x30 (by decide)).trans ((r21 .x30 (by decide) (by decide)).trans h20_30))))
      hcf24 (hr23.of_mem_eq mm24)
    have hkeepC : ∀ c : W4Cell, c ≠ ⟨.w4Work, 0⟩ → c ≠ ⟨.w4Work, 1⟩ → c ≠ ⟨.w4Work, 2⟩ →
        (w4Live c → addLiveW4 (addLiveW4 (addLiveW4 w4Live w1C) w2C) w0C c) ∧
        updateW4Cells (updateW4Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC))
          w2C (w4CellVal cells w3Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC)) w0C -
               w4CellVal cells w3Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC)) w1C))
          w0C (w4CellVal cells w3Cells (updateW4Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC))
          w2C (w4CellVal cells w3Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC)) w0C -
               w4CellVal cells w3Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC)) w1C)) w2C) c = w4Cells c := by
      intro c hc0 hc1 hc2
      refine ⟨fun hl => Or.inr (Or.inr (Or.inr hl)), ?_⟩
      simp only [updateW4Cells, W4AnyCell.ofW4, w0C, w1C, w2C, hc0, hc1, hc2, ↓reduceIte]
    let w4C24 := updateW4Cells (updateW4Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC))
      w2C (w4CellVal cells w3Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC)) w0C -
           w4CellVal cells w3Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC)) w1C))
      w0C (w4CellVal cells w3Cells (updateW4Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC))
      w2C (w4CellVal cells w3Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC)) w0C -
           w4CellVal cells w3Cells (updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells uC * w4CellVal cells w3Cells w4Cells muC)) w1C)) w2C)
    have hprep24 : W4PrepState w4 esc bMat mStar hm1 hmk
        (addLiveW4 (addLiveW4 (addLiveW4 w4Live w1C) w2C) w0C) w4C24
        (fun x => if x = ⟨.w4ZRaw, 1⟩ then s22.getReg .x5 else w4Words x) pAlloc eAlloc muInt :=
      { hmDet := prep.hmDet
        mPersist := by simp [prep.mPersist]
        mZRaw := by simp [prep.mZRaw]
        hsumP := prep.hsumP
        hsumE := prep.hsumE
        w4P_eq := fun u => by simp [prep.w4P_eq u]
        w4E_eq := fun u => by simp [prep.w4E_eq u]
        work14_l := (hkeepC ⟨.w4Work, 14⟩ (by decide) (by decide) (by decide)).1 prep.work14_l
        work14_v := (hkeepC ⟨.w4Work, 14⟩ (by decide) (by decide) (by decide)).2.trans prep.work14_v
        work15_l := (hkeepC ⟨.w4Work, 15⟩ (by decide) (by decide) (by decide)).1 prep.work15_l
        work15_v := (hkeepC ⟨.w4Work, 15⟩ (by decide) (by decide) (by decide)).2.trans prep.work15_v
        muLive := fun a' b' hab => (hkeepC _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).1 (prep.muLive a' b' hab)
        muVal := fun a' b' hab => (hkeepC _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).2.trans (prep.muVal a' b' hab)
        muAbsLe := prep.muAbsLe
        muErr := prep.muErr
        prefSlack := prep.prefSlack
        detRatio := prep.detRatio
        greedyP := prep.greedyP
        greedyE := prep.greedyE }
    have hU24 : ∀ u : Fin mStar, i.val < u.val → _ ∧ _ := fun u hu => by
      have hk := hkeepC ⟨uk, u.val⟩ (by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uk] at h; cases h))
        (by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uk] at h; cases h)) (by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uk] at h; cases h))
      exact ⟨hk.1 (hU u hu).1, hk.2.trans (hU u hu).2⟩
    have hW0_24 : w4C24 ⟨.w4Work, 0⟩ =
        (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
        ∑ u : Fin mStar, if i.val < u.val ∧ u.val < j + 1 then uVal u * muInt u i else 0 := by
      dsimp only [w4C24]
      simp only [updateW4Cells, W4AnyCell.ofW4, ↓reduceIte, w4CellVal, w0C, w1C, w2C, uC, muC, show (⟨.w4Work, 0⟩ : W4Cell) ≠ ⟨.w4Work, 1⟩ by decide, hW0V, huV, hmuV]
      exact hsum_step
    obtain ⟨t, stR, cyR, w4LR, w4CR, w4WR, cR, hstR, hcyR, pcR, coreR, hWothR, hCothR, hW0LR, hW0VR⟩ :=
      ih (j + 1) s24 live w3Live _ cells w3Cells _ words w3Words _ (by omega) (by omega) pc24 core24 hprep24
        (by simp [hZ0]) (by simp [h22_5]) (by simp [hZ4]) hU24 (Or.inl rfl) hW0_24
    have hcStep := (((((((((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans k12).trans cr13.execution).trans k14).trans k15).trans k16).trans cr17.execution).trans k18).trans k19).trans cr20.execution)
    have hcStep2 := ((((hcStep.trans k21).trans k22).trans k23).trans k24).trans cR
    refine ⟨t, _, _, w4LR, w4CR, w4WR, hcStep2, ?_, ?_, pcR, coreR,
      fun w hw => (hWothR w hw).trans (by simp [hw]),
      fun c hc0 hc1 hc2 => ⟨fun hl => (hCothR c hc0 hc1 hc2).1 ((hkeepC c hc0 hc1 hc2).1 hl),
        (hCothR c hc0 hc1 hc2).2.trans ((hkeepC c hc0 hc1 hc2).2)⟩, hW0LR, hW0VR⟩
    · have hmulM : 14 * lenU * lenMu ≤ 14 * 32 * w4.wMuDigits := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hlenU_le) hlenMu_le
      have hmulJ : (rem' + 1) * jCap = rem' * jCap + jCap := by ring
      dsimp only [jCap] at hmulJ hstR ⊢; omega
    · have hmulM : 14 * lenU * lenMu ≤ 14 * 32 * w4.wMuDigits := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hlenU_le) hlenMu_le
      have hmulJ : (rem' + 1) * jCap = rem' * jCap + jCap := by ring
      dsimp only [jCap] at hmulJ hcyR ⊢; omega

/-! ## Section 4: Babai Floor-Division Rounding (`SHR_CPY`, `LOW_CHK`, `babai_round_at`) -/

theorem babai_shr_cpy_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (outLen : Nat) (hout_le : outLen + w4.wMuDigits ≤ w4.w4WorkCap) (hout60 : outLen + w4.wMuDigits < 2 ^ 60) :
    let srcC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 1⟩
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 2⟩
    ∀ (rem d : Nat) (s : State),
      d + rem = outLen →
      s.pc = pcAt IDX_W4_BABAI_SHR_CPY →
      s.getReg .x18 = srcC.pointer w4 heap →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits →
      s.getReg .x8 = BitVec.ofNat 64 outLen →
      s.getReg .x9 = BitVec.ofNat 64 d →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 11 + 2 ∧
        t.pc = pcAt IDX_W4_BABAI_SHR_ADJ ∧
        (∀ u, d ≤ u → u < outLen → t.getMem (atOffset (dstC.pointer w4 heap) u) =
          s.getMem (atOffset (srcC.pointer w4 heap) (u + w4.wMuDigits))) ∧
        (∀ addr, (∀ u, d ≤ u → u < outLen → addr ≠ atOffset (dstC.pointer w4 heap) u) →
          t.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x9, .x10, .x11] → t.getReg r = s.getReg r) := by
  intro srcC dstC rem
  have hseg := (w4Segs_BABAI_SUB w4 esc hw3).seg_BABAI_SHR_CPY; unfold segW4_BABAI_SHR_CPY at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have hsrc_ne_dst : ∀ a b, a < w4.w4WorkCap → b < w4.w4WorkCap →
      atOffset (srcC.pointer w4 heap) a ≠ atOffset (dstC.pointer w4 heap) b := fun a b ha hb => by
    rw [srcC.word_digit, dstC.word_digit]
    exact srcC.words_apart w4 heap dstC (by change 1 < 16; decide) (by change 2 < 16; decide)
      (by decide) acc.space (a + 2) (b + 2) (by change a + 2 < w4.w4WorkCap + 2; omega) (by change b + 2 < w4.w4WorkCap + 2; omega)
  induction rem with
  | zero =>
    intro d s hsum hpc h18 h20 h7 h8 h9
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_SHR_CPY; omega) (by unfold IDX_W4_BABAI_SHR_ADJ; omega)
      .x9 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnot : ¬ (s.getReg .x9).toNat < (s.getReg .x8).toNat := by
      rw [h9, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc1
    exact ⟨s1, bs1, k1, by omega, pc1, fun _ h1 h2 => by omega, fun addr _ => congrFun m1 addr, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro d s hsum hpc h18 h20 h7 h8 h9
    have hdlt : d < outLen := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_SHR_CPY; omega) (by unfold IDX_W4_BABAI_SHR_ADJ; omega)
      .x9 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x9).toNat < (s.getReg .x8).toNat := by
      rw [h9, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hdlt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_10, r2⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) .x10 .x9 .x7 (by decide) (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_10, r3⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) .x10 .x10 (by decide) 3#6 (codeSlice_head c2) s2 pc2
    obtain ⟨s4, k4, pc4, m4, r4_10, r4⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) .x10 .x18 .x10 (by decide) (codeSlice_head c3) s3 pc3
    have h4_10 : s4.getReg .x10 = atOffset (srcC.pointer w4 heap) (d + w4.wMuDigits) := by
      rw [r4_10, r3 .x18 (by decide), r2 .x18 (by decide), r1 .x18, h18, r3_10, r2_10, r1 .x9, h9, r1 .x7, h7,
        ← BitVec.ofNat_add, atOffset_add_shl3 _ (by omega)]
    have haddr4 : s4.getReg .x10 + signExtend12 0 = atOffset (srcC.pointer w4 heap) (d + w4.wMuDigits) := by
      rw [h4_10, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨s5, k5, pc5, m5, r5_11, r5⟩ := ex_load_mem (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) .x11 .x10 (by decide) 0 (codeSlice_head c4) s4 pc4
      (by rw [haddr4]; exact acc.w4AnyCell_digit srcC (by change 1 < 16; decide) (d + w4.wMuDigits) (by change d + w4.wMuDigits < w4.w4WorkCap; omega))
    obtain ⟨s6, k6, pc6, m6, r6_10, r6⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) .x10 .x9 (by decide) 3#6 (codeSlice_head c5) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7_10, r7⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) .x10 .x20 .x10 (by decide) (codeSlice_head c6) s6 pc6
    have h7_10 : s7.getReg .x10 = atOffset (dstC.pointer w4 heap) d := by
      rw [r7_10, r6 .x20 (by decide), r5 .x20 (by decide), r4 .x20 (by decide), r3 .x20 (by decide), r2 .x20 (by decide), r1 .x20, h20,
        r6_10, r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide), r2 .x9 (by decide), r1 .x9, h9, atOffset_add_shl3 _ (by omega)]
    have haddr7 : s7.getReg .x10 + signExtend12 0 = atOffset (dstC.pointer w4 heap) d := by
      rw [h7_10, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨s8, k8, pc8, m8_eq, m8_oth, r8⟩ := ex_store_mem (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) .x10 .x11 0 (codeSlice_head c7) s7 pc7
      (by rw [haddr7]; exact acc.w4AnyCell_digit dstC (by change 2 < 16; decide) d (by change d < w4.w4WorkCap; omega))
    obtain ⟨s9, k9, pc9, m9, r9_9, r9⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) .x9 .x9 (by decide) 1 (codeSlice_head c8) s8 pc8
    obtain ⟨s10, k10, pc10, m10, r10⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_BABAI_SHR_CPY; omega) (by unfold IDX_W4_BABAI_SHR_CPY; omega) (codeSlice_head c9) s9 pc9
    have hpres10 : ∀ r, r ∉ [.x9, .x10, .x11] → s10.getReg r = s.getReg r := fun r hr =>
      (r10 r).trans ((r9 r (fun h => hr (by simp [h]))).trans ((r8 r).trans ((r7 r (fun h => hr (by simp [h]))).trans
        ((r6 r (fun h => hr (by simp [h]))).trans ((r5 r (fun h => hr (by simp [h]))).trans ((r4 r (fun h => hr (by simp [h]))).trans
          ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r)))))))))
    have hm108 : s10.mem = s8.mem := m10.trans m9
    have hm70 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))
    obtain ⟨t, stR, cR, hstR, pcR, hCpy, hOth, rR⟩ :=
      ih (d + 1) s10 (by omega) pc10 ((hpres10 .x18 (by decide)).trans h18) ((hpres10 .x20 (by decide)).trans h20)
        ((hpres10 .x7 (by decide)).trans h7) ((hpres10 .x8 (by decide)).trans h8)
        (by rw [r10 .x9, r9_9, r8 .x9, r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide), r2 .x9 (by decide), r1 .x9, h9, bv_add_one])
    refine ⟨t, _, (((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans cR,
      by omega, pcR, ?_, ?_, fun r hr => (rR r hr).trans (hpres10 r hr)⟩
    · intro u hu1 hu2
      by_cases hud : u = d
      · subst hud
        rw [hOth _ (fun v hv1 hv2 => w4Work_limb_ne 2 (by decide) acc.space (by omega) (by omega) (by omega)),
          show s10.getMem _ = s8.getMem _ from congrFun hm108 _, ← haddr7, m8_eq,
          r7 .x11 (by decide), r6 .x11 (by decide), r5_11, haddr4, show s4.getMem _ = s.getMem _ from congrFun (m4.trans (m3.trans (m2.trans m1))) _]
      · rw [hCpy u (by omega) hu2, show s10.getMem _ = s8.getMem _ from congrFun hm108 _,
          m8_oth _ (by rw [haddr7]; exact hsrc_ne_dst (u + w4.wMuDigits) d (by omega) (by omega)),
          show s7.getMem _ = s.getMem _ from congrFun hm70 _]
    · intro addr had
      rw [hOth addr (fun u hu1 hu2 => had u (by omega) hu2), show s10.getMem addr = s8.getMem addr from congrFun hm108 _,
        m8_oth addr (by rw [haddr7]; exact had d le_rfl hdlt), show s7.getMem addr = s.getMem addr from congrFun hm70 _]

open scoped Classical in
theorem babai_low_chk_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (lim : Nat) (hlim : lim ≤ w4.w4WorkCap) (hlim60 : lim < 2 ^ 60) :
    let srcC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 1⟩
    ∀ (rem d : Nat) (s : State),
      d + rem = lim →
      s.pc = pcAt IDX_W4_BABAI_LOW_CHK →
      s.getReg .x18 = srcC.pointer w4 heap →
      s.getReg .x8 = BitVec.ofNat 64 lim →
      s.getReg .x9 = BitVec.ofNat 64 d →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 9 + 2 ∧
        t.mem = s.mem ∧
        t.pc = pcAt (if ∃ u, d ≤ u ∧ u < lim ∧ s.getMem (atOffset (srcC.pointer w4 heap) u) ≠ 0#64
                     then IDX_W4_BABAI_DEC_ONE else IDX_W4_BABAI_STORE_U) ∧
        (∀ r, r ∉ [.x9, .x10, .x11] → t.getReg r = s.getReg r) := by
  intro srcC rem
  have hseg := (w4Segs_BABAI_SUB w4 esc hw3).seg_BABAI_LOW_CHK; unfold segW4_BABAI_LOW_CHK at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5 c6
  induction rem with
  | zero =>
    intro d s hsum hpc h18 h8 h9
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_LOW_CHK; omega) (by unfold IDX_W4_BABAI_STORE_U; omega)
      .x9 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnot : ¬ (s.getReg .x9).toNat < (s.getReg .x8).toNat := by
      rw [h9, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc1
    have hnone : ¬ ∃ u, d ≤ u ∧ u < lim ∧ s.getMem (atOffset (srcC.pointer w4 heap) u) ≠ 0#64 := by
      rintro ⟨u, h1, h2, _⟩; omega
    exact ⟨s1, bs1, k1, by omega, m1, by rw [ite_eq_right hnone]; exact pc1, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro d s hsum hpc h18 h8 h9
    have hdlt : d < lim := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_LOW_CHK; omega) (by unfold IDX_W4_BABAI_STORE_U; omega)
      .x9 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x9).toNat < (s.getReg .x8).toNat := by
      rw [h9, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hdlt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_10, r2⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_LOW_CHK; omega) .x10 .x9 (by decide) 3#6 (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_10, r3⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_LOW_CHK; omega) .x10 .x18 .x10 (by decide) (codeSlice_head c2) s2 pc2
    have h3_10 : s3.getReg .x10 = atOffset (srcC.pointer w4 heap) d := by
      rw [r3_10, r2 .x18 (by decide), r1 .x18, h18, r2_10, r1 .x9, h9, atOffset_add_shl3 _ (by omega)]
    have haddr3 : s3.getReg .x10 + signExtend12 0 = atOffset (srcC.pointer w4 heap) d := by
      rw [h3_10, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨s4, k4, pc4, m4, r4_11, r4⟩ := ex_load_mem (regions := regions) (by unfold IDX_W4_BABAI_LOW_CHK; omega) .x11 .x10 (by decide) 0 (codeSlice_head c3) s3 pc3
      (by rw [haddr3]; exact acc.w4AnyCell_digit srcC (by change 1 < 16; decide) d (by change d < w4.w4WorkCap; omega))
    obtain ⟨s5, bs5, k5, hbs5, pc5, m5, r5⟩ := ex_beq_jal (regions := regions)
      (by unfold IDX_W4_BABAI_LOW_CHK; omega) (by unfold IDX_W4_BABAI_DEC_ONE; omega)
      .x11 .x0 (codeSlice_head c4) (codeSlice_head (codeSlice_tail c4)) s4 pc4
    have hm5 : s5.mem = s.mem := m5.trans (m4.trans (m3.trans (m2.trans m1)))
    have h4_11 : s4.getReg .x11 = s.getMem (atOffset (srcC.pointer w4 heap) d) := by
      rw [r4_11, haddr3, show s3.getMem _ = s.getMem _ from congrFun (m3.trans (m2.trans m1)) _]
    have hpres5 : ∀ r, r ∉ [.x10, .x11] → s5.getReg r = s.getReg r := fun r hr =>
      (r5 r).trans ((r4 r (fun h => hr (by simp [h]))).trans ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r))))
    by_cases h0 : s.getMem (atOffset (srcC.pointer w4 heap) d) = 0#64
    · have heq : s4.getReg .x11 = s4.getReg .x0 := by rw [h4_11, h0, MachineState.getReg_x0]
      rw [ite_eq_left heq] at pc5
      obtain ⟨s6, k6, pc6, m6, r6_9, r6⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_LOW_CHK; omega) .x9 .x9 (by decide) 1 (codeSlice_head c5) s5 pc5
      obtain ⟨s7, k7, pc7, m7, r7⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_BABAI_LOW_CHK; omega) (by unfold IDX_W4_BABAI_LOW_CHK; omega) (codeSlice_head c6) s6 pc6
      have hm7 : s7.mem = s.mem := (m7.trans m6).trans hm5
      have hpres7 : ∀ r, r ∉ [.x9, .x10, .x11] → s7.getReg r = s.getReg r := fun r hr =>
        (r7 r).trans ((r6 r (fun h => hr (by simp [h]))).trans (hpres5 r (fun h => hr (by simp [h]))))
      obtain ⟨t, stR, cR, hstR, mR, pcR, rR⟩ :=
        ih (d + 1) s7 (by omega) pc7 ((hpres7 .x18 (by decide)).trans h18) ((hpres7 .x8 (by decide)).trans h8)
          (by rw [r7 .x9, r6_9, hpres5 .x9 (by decide), h9, bv_add_one])
      have hiff : (∃ u, d + 1 ≤ u ∧ u < lim ∧ s7.getMem (atOffset (srcC.pointer w4 heap) u) ≠ 0#64) ↔
          (∃ u, d ≤ u ∧ u < lim ∧ s.getMem (atOffset (srcC.pointer w4 heap) u) ≠ 0#64) := by
        constructor
        · rintro ⟨u, h1, h2, hne⟩; refine ⟨u, by omega, h2, ?_⟩
          rwa [show s7.getMem (atOffset (srcC.pointer w4 heap) u) = s.getMem (atOffset (srcC.pointer w4 heap) u) from congrFun hm7 _] at hne
        · rintro ⟨u, h1, h2, hne⟩
          by_cases hud : u = d
          · subst hud; exact absurd h0 hne
          · refine ⟨u, by omega, h2, ?_⟩
            rwa [show s7.getMem (atOffset (srcC.pointer w4 heap) u) = s.getMem (atOffset (srcC.pointer w4 heap) u) from congrFun hm7 _]
      refine ⟨t, _, ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans cR,
        by omega, mR.trans hm7, ?_, fun r hr => (rR r hr).trans (hpres7 r hr)⟩
      rw [pcR]; exact congrArg pcAt (if_congr hiff rfl rfl)
    · have hne : s4.getReg .x11 ≠ s4.getReg .x0 := by rw [h4_11, MachineState.getReg_x0]; exact h0
      rw [ite_eq_right hne] at pc5
      have hex : ∃ u, d ≤ u ∧ u < lim ∧ s.getMem (atOffset (srcC.pointer w4 heap) u) ≠ 0#64 := ⟨d, le_rfl, hdlt, h0⟩
      exact ⟨s5, _, (((k1.trans k2).trans k3).trans k4).trans k5, by omega, hm5, by rw [ite_eq_left hex]; exact pc5,
        fun r hr => hpres5 r (fun h => hr (by simp [h]))⟩

open scoped Classical in
theorem babai_round_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (seed : Fin 6 → Word) (i : Fin mStar) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hW0L : w4Live ⟨.w4Work, 0⟩)
    (hW0V : w4Cells ⟨.w4Work, 0⟩ = (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
      ∑ u : Fin mStar, if i.val < u.val then
        babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed) u * muInt u i else 0)
    (hpc0 : s0.pc = pcAt IDX_W4_BABAI_ROUND) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let uVal := babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)
    let X : Int := w4Cells ⟨.w4Work, 0⟩ + (2 : Int) ^ (32 * w4.wMuDigits - 1)
    ∃ t st w4Live' w4Cells',
      Cps (w4Image w4 esc) regs4 s0 t st st ∧
      st ≤ 85 * (34 + w4.wMuDigits) + 350 ∧
      t.pc = pcAt IDX_W4_BABAI_STORE_U ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words ∧
      (∀ c : W4Cell, c ≠ ⟨.w4Work, 1⟩ → c ≠ ⟨.w4Work, 2⟩ → c ≠ ⟨.w4Work, 3⟩ →
        (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
      w4Live' ⟨.w4Work, 1⟩ ∧ w4Cells' ⟨.w4Work, 1⟩ = X ∧
      w4Live' ⟨.w4Work, 2⟩ ∧ w4Cells' ⟨.w4Work, 2⟩ = uVal i := by
  intro regs4 uVal X
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hmu1 := pp.hwMu1; have hmu64 := pp.hwMu_le; have hcapGe := bp.hwWorkCap_ge
  have hW0b := w4Work_idx_lt_44 hs (idx := 0) (by decide)
  have hW1b := w4Work_idx_lt_44 hs (idx := 1) (by decide)
  have hW2b := w4Work_idx_lt_44 hs (idx := 2) (by decide)
  have hW3b := w4Work_idx_lt_44 hs (idx := 3) (by decide)
  have hW14b := w4Work_idx_lt_44 hs (idx := 14) (by decide)
  have hW15b := w4Work_idx_lt_44 hs (idx := 15) (by decide)
  let w0C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 0⟩
  let w1C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 1⟩
  let w2C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 2⟩
  let w3C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 3⟩
  let w14C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 14⟩
  let w15C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 15⟩
  have hpi_le : pAlloc i ≤ 32 * w4.wMuDigits := by
    have h1 : pAlloc i ≤ ∑ u : Fin mStar, pAlloc u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := prep0.hsumP; have := bp.hbBits_le_mu; omega
  have hbabai_eq := babai_int_eq_real hmu1 pAlloc eAlloc muInt seed i hpi_le
  have hX_fdiv : X.fdiv ((2 : Int) ^ (32 * w4.wMuDigits)) = uVal i := by
    have h1 := hbabai_eq.1; dsimp only [X]; rw [hW0V]; exact h1
  have sl := w4Segs_BABAI_SUB w4 esc hw3
  have hr_s := sl.seg_BABAI_ROUND; unfold segW4_BABAI_ROUND at hr_s
  obtain ⟨r0, h⟩ := codeSlice_w4Seq_cons hr_s; obtain ⟨r1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨r12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨r13, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadCellPtrConst, len_loadConst5, Nat.add_assoc] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  have hsz := sl.seg_BABAI_SHR_ZERO; unfold segW4_BABAI_SHR_ZERO at hsz
  obtain ⟨z0, h⟩ := codeSlice_w4Seq_cons hsz; obtain ⟨z1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨z2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨z3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at z1 z2 z3
  have hsa := sl.seg_BABAI_SHR_ADJ; unfold segW4_BABAI_SHR_ADJ at hsa
  obtain ⟨a0, h⟩ := codeSlice_w4Seq_cons hsa; obtain ⟨a1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at a1 a2 a3
  have hlo := sl.seg_BABAI_LOW_LIM_OK; unfold segW4_BABAI_LOW_LIM_OK at hlo
  obtain ⟨lo0, _⟩ := codeSlice_w4Seq_cons hlo
  have hdo := sl.seg_BABAI_DEC_ONE; unfold segW4_BABAI_DEC_ONE at hdo
  obtain ⟨d0, h⟩ := codeSlice_w4Seq_cons hdo; obtain ⟨d1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d6, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadCellPtrConst, Nat.add_assoc] at d1 d2 d3 d4 d5 d6
  -- Step 1: `LEAF_ADD`: `w4Work[1] := w4Work[0] + w4Work[15]` (`= X`)
  obtain ⟨s1, k1, pc1, m1, r1_18, r1_o⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0 hW0b r0 s0 hpc0 core0.w3.reg29
  obtain ⟨s2, k2, pc2, m2, r2_19, r2_o⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x19 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 15 hW15b r1 s1 pc1 ((r1_o .x29 (by decide)).trans core0.w3.reg29)
  obtain ⟨s3, k3, pc3, m3, r3_20, r3_o⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1 hW1b r2 s2 pc2 ((r2_o .x29 (by decide)).trans ((r1_o .x29 (by decide)).trans core0.w3.reg29))
  have hm30 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have hreal3 := core0.realizes.of_mem_eq hm30
  set lenW0 := Digit32Cell.usedLength s3 (w0C.pointer w4 (bkzHeap p k a b))
  set lenW15 := Digit32Cell.usedLength s3 (w15C.pointer w4 (bkzHeap p k a b))
  have hlenW0_le : lenW0 ≤ 33 + w4.wMuDigits := by
    have hv := hreal3.w4CellValid ⟨.w4Work, 0⟩ (by change 0 < 16; decide) hW0L
    apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by omega)
    rw [hv.2, hW0V]
    have hacc_b := babai_acc_abs_lt (pAlloc := pAlloc) (by omega) hmu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed i mStar le_rfl
    dsimp only at hacc_b
    have hse : (∑ u : Fin mStar, if i.val < u.val ∧ u.val < mStar then uVal u * muInt u i else 0) =
        ∑ u : Fin mStar, if i.val < u.val then uVal u * muInt u i else 0 :=
      Finset.sum_congr rfl fun u _ => by simp only [u.isLt, and_true]
    rwa [hse] at hacc_b
  have hlenW15_le : lenW15 ≤ w4.wMuDigits := by
    have hv := hreal3.w4CellValid ⟨.w4Work, 15⟩ (by change 15 < 16; decide) prep0.work15_l
    apply digit32Cell_usedLength_le_of_abs_lt hv.1 hmu1
    rw [hv.2, prep0.work15_v, abs_of_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 2) _)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨s4, cyA, cr4, hcyA⟩ := w4_call_add_sub (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3) false
    (by unfold IDX_W4_BABAI_ROUND; omega) (codeSlice_head r3) s3 pc3 hreal3 hacc
    w0C w15C w1C (by change 0 < 16; decide) hW0L (by change 15 < 16; decide) prep0.work15_l (by change 1 < 16; decide)
    (by decide) (by decide)
    ((r3_o .x18 (by decide)).trans ((r2_o .x18 (by decide)).trans (r1_18.trans (w4Work_ptr_eq w4 _ 0))))
    ((r3_o .x19 (by decide)).trans (r2_19.trans (w4Work_ptr_eq w4 _ 15)))
    (r3_20.trans (w4Work_ptr_eq w4 _ 1))
    lenW0 lenW15 rfl rfl (by change max lenW0 lenW15 + 1 ≤ w4.w4WorkCap; omega)
  have h4_29 := (cr4.registers .x29 (by decide)).trans ((r3_o .x29 (by decide)).trans ((r2_o .x29 (by decide)).trans ((r1_o .x29 (by decide)).trans core0.w3.reg29)))
  have h4_30 := (cr4.registers .x30 (by decide)).trans ((r3_o .x30 (by decide)).trans ((r2_o .x30 (by decide)).trans ((r1_o .x30 (by decide)).trans core0.w3.reg30)))
  have hX_val : updateW4Cells w4Cells w1C (w4CellVal cells w3Cells w4Cells w0C + w4CellVal cells w3Cells w4Cells w15C) ⟨.w4Work, 1⟩ = X := by
    simp only [updateW4Cells, W4AnyCell.ofW4, w1C, ↓reduceIte, w4CellVal, w0C, w15C, prep0.work15_v, X]
  have hvc1 : Digit32Cell.Valid s4 (w1C.pointer w4 (bkzHeap p k a b)) (w1C.capacity w4) ∧
      Digit32Cell.value s4 (w1C.pointer w4 (bkzHeap p k a b)) = X := by
    have h := cr4.realizes.w4CellValid ⟨.w4Work, 1⟩ (by change 1 < 16; decide) (Or.inl rfl)
    exact ⟨h.1, h.2.trans hX_val⟩
  set lenX := Digit32Cell.usedLength s4 (w1C.pointer w4 (bkzHeap p k a b))
  have hlenX_pos : 1 ≤ lenX := hvc1.1.positive
  have hlenX_le : lenX ≤ 34 + w4.wMuDigits := by
    apply digit32Cell_usedLength_le_of_abs_lt hvc1.1 (by omega)
    rw [hvc1.2]; dsimp only [X]
    have hA : |w4Cells ⟨.w4Work, 0⟩| < (2 : Int) ^ (32 * (33 + w4.wMuDigits)) := by
      rw [hW0V]
      have hacc_b := babai_acc_abs_lt (pAlloc := pAlloc) (by omega) hmu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed i mStar le_rfl
      dsimp only at hacc_b
      have hse : (∑ u : Fin mStar, if i.val < u.val ∧ u.val < mStar then uVal u * muInt u i else 0) =
          ∑ u : Fin mStar, if i.val < u.val then uVal u * muInt u i else 0 :=
        Finset.sum_congr rfl fun u _ => by simp only [u.isLt, and_true]
      rwa [hse] at hacc_b
    have hH : |(2 : Int) ^ (32 * w4.wMuDigits - 1)| < (2 : Int) ^ (32 * (33 + w4.wMuDigits)) := by
      rw [abs_of_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 2) _)]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have h2p : (2 : Int) ^ (32 * (33 + w4.wMuDigits)) + (2 : Int) ^ (32 * (33 + w4.wMuDigits)) ≤ (2 : Int) ^ (32 * (34 + w4.wMuDigits)) := by
      rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [abs_add_le (w4Cells ⟨.w4Work, 0⟩) ((2 : Int) ^ (32 * w4.wMuDigits - 1))]
  -- Step 2: load `x18 = ptr(w4Work[1])`, `x20 = ptr(w4Work[2])`, `x5 = lenX`, `x6 = signWord`, `x7 = w`, branch on `w < lenX`
  obtain ⟨s5, k5, pc5, m5, r5_18, r5_o⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1 hW1b r4 s4 (by rw [cr4.pc]; exact congrArg pcAt (by omega)) h4_29
  obtain ⟨s6, k6, pc6, m6, r6_20, r6_o⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2 hW2b r5 s5 pc5 ((r5_o .x29 (by decide)).trans h4_29)
  have h6_18 : s6.getReg .x18 = w1C.pointer w4 (bkzHeap p k a b) := (r6_o .x18 (by decide)).trans (r5_18.trans (w4Work_ptr_eq w4 _ 1))
  have h6_20 : s6.getReg .x20 = w2C.pointer w4 (bkzHeap p k a b) := r6_20.trans (w4Work_ptr_eq w4 _ 2)
  have hlen1_addr : s6.getReg .x18 + signExtend12 (-16) = w1C.pointer w4 (bkzHeap p k a b) - 16 := by
    rw [h6_18, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
  obtain ⟨s7, k7, pc7, m7, r7_5, r7_o⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x5 .x18 (by decide) (-16) (codeSlice_head r6) s6 pc6
    (by rw [hlen1_addr]; exact hacc.w4AnyCell_length w1C (by change 1 < 16; decide))
  have hsgn1_addr : s7.getReg .x18 + signExtend12 (-8) = w1C.pointer w4 (bkzHeap p k a b) - 8 := by
    rw [r7_o .x18 (by decide), h6_18, show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
  obtain ⟨s8, k8, pc8, m8, r8_6, r8_o⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x6 .x18 (by decide) (-8) (codeSlice_head r7) s7 pc7
    (by rw [hsgn1_addr]; exact hacc.w4AnyCell_sign w1C (by change 1 < 16; decide))
  obtain ⟨s9, k9, pc9, m9, r9_7, r9_o⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x7 (by decide) w4.wMuDigits (by omega) r8 s8 pc8
  obtain ⟨s10, bs10, k10, hbs10, pc10, m10, r10_o⟩ := ex_bltu_jal (regions := regs4)
    (by unfold IDX_W4_BABAI_ROUND; omega) (by unfold IDX_W4_BABAI_SHR_ZERO; omega)
    .x7 .x5 (codeSlice_head r9) (codeSlice_head (codeSlice_tail r9)) s9 pc9
  have hm104 : s10.mem = s4.mem := m10.trans (m9.trans (m8.trans (m7.trans (m6.trans m5))))
  have h9_5 : s9.getReg .x5 = BitVec.ofNat 64 lenX := by
    rw [r9_o .x5 (by decide), r8_o .x5 (by decide), r7_5, hlen1_addr, show s6.getMem _ = s4.getMem _ from congrFun (m6.trans m5) _]
    exact CellArithmetic64.header_of_length s4 _ lenX rfl
  have h9_6 : s9.getReg .x6 = s4.getMem (w1C.pointer w4 (bkzHeap p k a b) - 8) := by
    rw [r9_o .x6 (by decide), r8_6, hsgn1_addr, show s7.getMem _ = s4.getMem _ from congrFun (m7.trans (m6.trans m5)) _]
  have h10_18 : s10.getReg .x18 = w1C.pointer w4 (bkzHeap p k a b) :=
    (r10_o .x18).trans ((r9_o .x18 (by decide)).trans ((r8_o .x18 (by decide)).trans ((r7_o .x18 (by decide)).trans h6_18)))
  have h10_20 : s10.getReg .x20 = w2C.pointer w4 (bkzHeap p k a b) :=
    (r10_o .x20).trans ((r9_o .x20 (by decide)).trans ((r8_o .x20 (by decide)).trans ((r7_o .x20 (by decide)).trans h6_20)))
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r10_o .x29).trans ((r9_o .x29 (by decide)).trans ((r8_o .x29 (by decide)).trans ((r7_o .x29 (by decide)).trans ((r6_o .x29 (by decide)).trans ((r5_o .x29 (by decide)).trans h4_29)))))
  have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k :=
    (r10_o .x30).trans ((r9_o .x30 (by decide)).trans ((r8_o .x30 (by decide)).trans ((r7_o .x30 (by decide)).trans ((r6_o .x30 (by decide)).trans ((r5_o .x30 (by decide)).trans h4_30)))))
  have h10_5 : s10.getReg .x5 = BitVec.ofNat 64 lenX := (r10_o .x5).trans h9_5
  have h10_6 : s10.getReg .x6 = s4.getMem (w1C.pointer w4 (bkzHeap p k a b) - 8) := (r10_o .x6).trans h9_6
  have h10_7 : s10.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits := (r10_o .x7).trans r9_7
  -- Step 3: reach `IDX_W4_BABAI_SHR_ADJ` with `w4Work[2]` holding truncated quotient `qTrunc`!
  let qTrunc : Int :=
    if w4.wMuDigits < lenX then
      let hiVal : Nat := Digit32.value ((Digit32Cell.words s4 (w1C.pointer w4 (bkzHeap p k a b))).drop w4.wMuDigits)
      if Digit32Cell.sign s4 (w1C.pointer w4 (bkzHeap p k a b)) then -(hiVal : Int) else (hiVal : Int)
    else 0
  have hToAdj : ∃ sA stA, Cps (w4Image w4 esc) regs4 s10 sA stA stA ∧ stA ≤ 11 * (34 + w4.wMuDigits) + 10 ∧
      sA.pc = pcAt IDX_W4_BABAI_SHR_ADJ ∧
      sA.getReg .x5 = BitVec.ofNat 64 lenX ∧
      sA.getReg .x6 = s4.getMem (w1C.pointer w4 (bkzHeap p k a b) - 8) ∧
      sA.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits ∧
      sA.getReg .x18 = w1C.pointer w4 (bkzHeap p k a b) ∧
      sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      sA.getReg .x30 = BitVec.ofNat 64 k ∧
      Digit32Cell.Valid sA (w2C.pointer w4 (bkzHeap p k a b)) (w2C.capacity w4) ∧
      Digit32Cell.value sA (w2C.pointer w4 (bkzHeap p k a b)) = qTrunc ∧
      (∀ addr, (∀ d < w2C.capacity w4, addr ≠ atOffset (w2C.pointer w4 (bkzHeap p k a b)) d) →
        addr ≠ w2C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w2C.pointer w4 (bkzHeap p k a b) - 8 →
        sA.getMem addr = s4.getMem addr) := by
    by_cases hgt : w4.wMuDigits < lenX
    · have hlt_b : (s9.getReg .x7).toNat < (s9.getReg .x5).toNat := by
        rw [r9_7, h9_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hgt
      rw [ite_eq_left hlt_b] at pc10
      obtain ⟨b1, kb1, pcb1, mb1, rb1_8, rb1⟩ := ex_sub (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x8 .x5 .x7 (by decide) (codeSlice_head r10) s10 pc10
      have hb1_8 : b1.getReg .x8 = BitVec.ofNat 64 (lenX - w4.wMuDigits) := by
        rw [rb1_8, h10_5, h10_7, bv_sub_ofNat (by omega) (by omega)]
      have hb1_20 : b1.getReg .x20 = w2C.pointer w4 (bkzHeap p k a b) := (rb1 .x20 (by decide)).trans h10_20
      have hlen2_a : b1.getReg .x20 + signExtend12 (-16) = w2C.pointer w4 (bkzHeap p k a b) - 16 := by
        rw [hb1_20, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
      obtain ⟨b2, kb2, pcb2, mb2_eq, mb2_oth, rb2⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x20 .x8 (-16) (codeSlice_head r11) b1 pcb1
        (by rw [hlen2_a]; exact hacc.w4AnyCell_length w2C (by change 2 < 16; decide))
      have hsgn2_a : b2.getReg .x20 + signExtend12 (-8) = w2C.pointer w4 (bkzHeap p k a b) - 8 := by
        rw [rb2 .x20, hb1_20, show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
      obtain ⟨b3, kb3, pcb3, mb3_eq, mb3_oth, rb3⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x20 .x6 (-8) (codeSlice_head r12) b2 pcb2
        (by rw [hsgn2_a]; exact hacc.w4AnyCell_sign w2C (by change 2 < 16; decide))
      obtain ⟨b4, kb4, pcb4, mb4, rb4_9, rb4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_ROUND; omega) .x9 .x0 (by decide) 0 (codeSlice_head r13) b3 pcb3
      have hpres4 : ∀ r, r ∉ [.x8, .x9] → b4.getReg r = s10.getReg r := fun r hr =>
        (rb4 r (fun h => hr (by simp [h]))).trans ((rb3 r).trans ((rb2 r).trans (rb1 r (fun h => hr (by simp [h])))))
      obtain ⟨b5, stC, kb5, hstC, pcb5, hCpy5, hOth5, rb5⟩ :=
        babai_shr_cpy_at hw3 hacc (lenX - w4.wMuDigits) (by omega) (by omega) (lenX - w4.wMuDigits) 0 b4 (Nat.zero_add _)
          (by simpa only [IDX_W4_BABAI_ROUND, IDX_W4_BABAI_SHR_CPY] using pcb4)
          ((hpres4 .x18 (by decide)).trans h10_18) ((hpres4 .x20 (by decide)).trans h10_20)
          ((hpres4 .x7 (by decide)).trans h10_7) ((rb4 .x8 (by decide)).trans ((rb3 .x8).trans ((rb2 .x8).trans hb1_8)))
          (by rw [rb4_9, MachineState.getReg_x0]; decide)
      have hfr5 : ∀ addr, (∀ d < w2C.capacity w4, addr ≠ atOffset (w2C.pointer w4 (bkzHeap p k a b)) d) →
          addr ≠ w2C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w2C.pointer w4 (bkzHeap p k a b) - 8 →
          b5.getMem addr = s4.getMem addr := fun addr hd hl hs' => by
        rw [hOth5 addr (fun u _ hu2 => hd u (by change u < w4.w4WorkCap; omega)),
          show b4.getMem addr = b3.getMem addr from congrFun mb4 _,
          mb3_oth addr (by rw [hsgn2_a]; exact hs'), mb2_oth addr (by rw [hlen2_a]; exact hl),
          show b1.getMem addr = s4.getMem addr from congrFun (mb1.trans hm104) _]
      have hlen5 : b5.getMem (w2C.pointer w4 (bkzHeap p k a b) - 16) = BitVec.ofNat 64 (lenX - w4.wMuDigits) := by
        have hneD : ∀ u, 0 ≤ u → u < lenX - w4.wMuDigits → w2C.pointer w4 (bkzHeap p k a b) - 16 ≠ atOffset (w2C.pointer w4 (bkzHeap p k a b)) u := fun u _ hu => by
          rw [← w2C.length_address, w2C.word_digit]
          have h1 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
          have h2 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space (u + 2) (by change u + 2 < w4.w4WorkCap + 2; omega)
          intro h; have := congrArg BitVec.toNat h; omega
        have hne8 : w2C.pointer w4 (bkzHeap p k a b) - 16 ≠ w2C.pointer w4 (bkzHeap p k a b) - 8 := by
          rw [← w2C.length_address, ← w2C.sign_address]
          have h1 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
          have h2 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
          intro h; have := congrArg BitVec.toNat h; omega
        rw [hOth5 _ hneD, show b4.getMem _ = b3.getMem _ from congrFun mb4 _, mb3_oth _ (by rw [hsgn2_a]; exact hne8), ← hlen2_a, mb2_eq, hb1_8]
      have hsgn5 : b5.getMem (w2C.pointer w4 (bkzHeap p k a b) - 8) = s4.getMem (w1C.pointer w4 (bkzHeap p k a b) - 8) := by
        have hneD : ∀ u, 0 ≤ u → u < lenX - w4.wMuDigits → w2C.pointer w4 (bkzHeap p k a b) - 8 ≠ atOffset (w2C.pointer w4 (bkzHeap p k a b)) u := fun u _ hu => by
          rw [← w2C.sign_address, w2C.word_digit]
          have h1 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
          have h2 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space (u + 2) (by change u + 2 < w4.w4WorkCap + 2; omega)
          intro h; have := congrArg BitVec.toNat h; omega
        rw [hOth5 _ hneD, show b4.getMem _ = b3.getMem _ from congrFun mb4 _, ← hsgn2_a, mb3_eq, rb2 .x6, rb1 .x6 (by decide), h10_6]
      have hulen5 : Digit32Cell.usedLength b5 (w2C.pointer w4 (bkzHeap p k a b)) = lenX - w4.wMuDigits := by
        unfold Digit32Cell.usedLength; rw [hlen5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hws5 : Digit32Cell.words b5 (w2C.pointer w4 (bkzHeap p k a b)) =
          (Digit32Cell.words s4 (w1C.pointer w4 (bkzHeap p k a b))).drop w4.wMuDigits := by
        unfold Digit32Cell.words; rw [hulen5]
        apply List.ext_getElem
        · rw [LimbMemory.readWords_length, List.length_drop, LimbMemory.readWords_length]
        · intro u hu1 hu2
          rw [LimbMemory.readWords_length] at hu1
          rw [readWords_getElem_eq _ _ _ u hu1, hCpy5 u (Nat.zero_le _) hu1, List.getElem_drop,
            readWords_getElem_eq s4 _ lenX (w4.wMuDigits + u) (by omega), Nat.add_comm w4.wMuDigits u]
          have hne_w12 : ∀ a' < w2C.capacity w4 + 2, atOffset (w1C.pointer w4 (bkzHeap p k a b)) (u + w4.wMuDigits) ≠ w2C.wordAddress w4 (bkzHeap p k a b) a' := fun a' ha' => by
            rw [w1C.word_digit]
            exact w1C.words_apart w4 (bkzHeap p k a b) w2C (by change 1 < 16; decide) (by change 2 < 16; decide) (by decide) hacc.space _ a' (by change u + w4.wMuDigits + 2 < w4.w4WorkCap + 2; omega) ha'
          rw [show b4.getMem _ = b3.getMem _ from congrFun mb4 _, mb3_oth _ (by rw [hsgn2_a, ← w2C.sign_address]; exact hne_w12 1 (by change 1 < w4.w4WorkCap + 2; omega)),
            mb2_oth _ (by rw [hlen2_a, ← w2C.length_address]; exact hne_w12 0 (by change 0 < w4.w4WorkCap + 2; omega)),
            show b1.getMem _ = s4.getMem _ from congrFun (mb1.trans hm104) _]
      -- Canonicality: `lenX > w ≥ 1`, so `lenX ≥ 2`, so top limb of `w1C` is non-zero, hence top limb of `ws.drop w` is non-zero!
      have hws1_len : (Digit32Cell.words s4 (w1C.pointer w4 (bkzHeap p k a b))).length = lenX := LimbMemory.readWords_length _ _ _
      have htop_ne : (Digit32Cell.words b5 (w2C.pointer w4 (bkzHeap p k a b))).getLast? ≠ some 0#64 := by
        rw [hws5]
        have hdrop_len : ((Digit32Cell.words s4 (w1C.pointer w4 (bkzHeap p k a b))).drop w4.wMuDigits).length = lenX - w4.wMuDigits := by
          rw [List.length_drop, hws1_len]
        rcases hvc1.1.canonical with h0 | ⟨hne, hlast⟩
        · have := congrArg List.length h0; rw [hws1_len, List.length_singleton] at this; omega
        · rw [List.getLast?_eq_getElem?, hdrop_len, List.getElem?_eq_getElem (by omega), List.getElem_drop]
          rw [List.getLast?_eq_getElem?, hws1_len, List.getElem?_eq_getElem (by omega)] at hlast
          change some _ ≠ some 0#64 at hlast
          simpa only [show w4.wMuDigits + (lenX - w4.wMuDigits - 1) = lenX - 1 by omega] using hlast
      have hvalid5 : Digit32Cell.Valid b5 (w2C.pointer w4 (bkzHeap p k a b)) (w2C.capacity w4) :=
        { positive := by rw [hulen5]; omega
          fits := by rw [hulen5]; change lenX - w4.wMuDigits ≤ w4.w4WorkCap; omega
          signBit := by rw [hsgn5]; exact hvc1.1.signBit
          digits := fun x hx => hvc1.1.digits x (List.mem_of_mem_drop (hws5 ▸ hx))
          canonical := Or.inr ⟨by rw [← List.length_pos_iff, hws5, List.length_drop, hws1_len]; omega, htop_ne⟩ }
      have hval5 : Digit32Cell.value b5 (w2C.pointer w4 (bkzHeap p k a b)) = qTrunc := by
        unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign
        rw [hsgn5, hws5]; dsimp only [qTrunc]; rw [ite_eq_left hgt]; unfold Digit32Cell.sign; split_ifs <;> rfl
      refine ⟨b5, _, ((((kb1.trans kb2).trans kb3).trans kb4).trans kb5), by omega, pcb5,
        (rb5 .x5 (by decide)).trans ((hpres4 .x5 (by decide)).trans h10_5),
        (rb5 .x6 (by decide)).trans ((hpres4 .x6 (by decide)).trans h10_6),
        (rb5 .x7 (by decide)).trans ((hpres4 .x7 (by decide)).trans h10_7),
        (rb5 .x18 (by decide)).trans ((hpres4 .x18 (by decide)).trans h10_18),
        (rb5 .x29 (by decide)).trans ((hpres4 .x29 (by decide)).trans h10_29),
        (rb5 .x30 (by decide)).trans ((hpres4 .x30 (by decide)).trans h10_30), hvalid5, hval5, hfr5⟩
    · have hnot_b : ¬ (s9.getReg .x7).toNat < (s9.getReg .x5).toNat := by
        rw [r9_7, h9_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hgt
      rw [ite_eq_right hnot_b] at pc10
      obtain ⟨b1, kb1, pcb1, mb1, rb1_8, rb1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_SHR_ZERO; omega) .x8 .x0 (by decide) 1 (codeSlice_head z0) s10 pc10
      have hb1_20 : b1.getReg .x20 = w2C.pointer w4 (bkzHeap p k a b) := (rb1 .x20 (by decide)).trans h10_20
      have hlen2_a : b1.getReg .x20 + signExtend12 (-16) = w2C.pointer w4 (bkzHeap p k a b) - 16 := by
        rw [hb1_20, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
      obtain ⟨b2, kb2, pcb2, mb2_eq, mb2_oth, rb2⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_SHR_ZERO; omega) .x20 .x8 (-16) (codeSlice_head z1) b1 pcb1
        (by rw [hlen2_a]; exact hacc.w4AnyCell_length w2C (by change 2 < 16; decide))
      have hsgn2_a : b2.getReg .x20 + signExtend12 (-8) = w2C.pointer w4 (bkzHeap p k a b) - 8 := by
        rw [rb2 .x20, hb1_20, show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
      obtain ⟨b3, kb3, pcb3, mb3_eq, mb3_oth, rb3⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_SHR_ZERO; omega) .x20 .x0 (-8) (codeSlice_head z2) b2 pcb2
        (by rw [hsgn2_a]; exact hacc.w4AnyCell_sign w2C (by change 2 < 16; decide))
      have hd0_a : b3.getReg .x20 + signExtend12 0 = atOffset (w2C.pointer w4 (bkzHeap p k a b)) 0 := by
        rw [rb3 .x20, rb2 .x20, hb1_20, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; simp [atOffset]
      obtain ⟨b4, kb4, pcb4, mb4_eq, mb4_oth, rb4⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_SHR_ZERO; omega) .x20 .x0 0 (codeSlice_head z3) b3 pcb3
        (by rw [hd0_a]; exact hacc.w4AnyCell_digit w2C (by change 2 < 16; decide) 0 (by change 0 < w4.w4WorkCap; omega))
      have hfr4 : ∀ addr, (∀ d < w2C.capacity w4, addr ≠ atOffset (w2C.pointer w4 (bkzHeap p k a b)) d) →
          addr ≠ w2C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w2C.pointer w4 (bkzHeap p k a b) - 8 →
          b4.getMem addr = s4.getMem addr := fun addr hd hl hs' => by
        rw [mb4_oth addr (by rw [hd0_a]; exact hd 0 (by change 0 < w4.w4WorkCap; omega)),
          mb3_oth addr (by rw [hsgn2_a]; exact hs'), mb2_oth addr (by rw [hlen2_a]; exact hl),
          show b1.getMem addr = s4.getMem addr from congrFun (mb1.trans hm104) _]
      have hne016 : w2C.pointer w4 (bkzHeap p k a b) - 16 ≠ atOffset (w2C.pointer w4 (bkzHeap p k a b)) 0 := by
        rw [← w2C.length_address, w2C.word_digit]
        have h1 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
        have h2 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 2 (by change 2 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      have hne80 : w2C.pointer w4 (bkzHeap p k a b) - 8 ≠ atOffset (w2C.pointer w4 (bkzHeap p k a b)) 0 := by
        rw [← w2C.sign_address, w2C.word_digit]
        have h1 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
        have h2 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 2 (by change 2 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      have hne168 : w2C.pointer w4 (bkzHeap p k a b) - 16 ≠ w2C.pointer w4 (bkzHeap p k a b) - 8 := by
        rw [← w2C.length_address, ← w2C.sign_address]
        have h1 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
        have h2 := w2C.word_nat w4 (bkzHeap p k a b) (by change 2 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      have hlen4 : b4.getMem (w2C.pointer w4 (bkzHeap p k a b) - 16) = 1#64 := by
        rw [mb4_oth _ (by rw [hd0_a]; exact hne016), mb3_oth _ (by rw [hsgn2_a]; exact hne168), ← hlen2_a, mb2_eq, rb1_8, MachineState.getReg_x0]; decide
      have hsgn4 : b4.getMem (w2C.pointer w4 (bkzHeap p k a b) - 8) = 0#64 := by
        rw [mb4_oth _ (by rw [hd0_a]; exact hne80), ← hsgn2_a, mb3_eq, MachineState.getReg_x0]
      have hd0_4 : b4.getMem (atOffset (w2C.pointer w4 (bkzHeap p k a b)) 0) = 0#64 := by
        rw [← hd0_a, mb4_eq, MachineState.getReg_x0]
      have hws4 : Digit32Cell.words b4 (w2C.pointer w4 (bkzHeap p k a b)) = [0#64] := by
        have hu : Digit32Cell.usedLength b4 (w2C.pointer w4 (bkzHeap p k a b)) = 1 := by unfold Digit32Cell.usedLength; rw [hlen4]; decide
        unfold Digit32Cell.words; rw [hu]; simp only [MachineState.readWords]
        have : b4.getMem (w2C.pointer w4 (bkzHeap p k a b)) = 0#64 := by simpa [atOffset] using hd0_4
        rw [this]
      have hvalid4 : Digit32Cell.Valid b4 (w2C.pointer w4 (bkzHeap p k a b)) (w2C.capacity w4) :=
        { positive := by unfold Digit32Cell.usedLength; rw [hlen4]; decide
          fits := by unfold Digit32Cell.usedLength; rw [hlen4]; change 1 ≤ w4.w4WorkCap; omega
          signBit := Or.inl (by simpa using hsgn4)
          digits := by rw [hws4]; intro x hx; simp only [List.mem_singleton] at hx; subst hx; unfold Digit32.Digit Digit32.base; norm_num
          canonical := Or.inl hws4 }
      have hval4 : Digit32Cell.value b4 (w2C.pointer w4 (bkzHeap p k a b)) = qTrunc := by
        dsimp only [qTrunc]; rw [ite_eq_right hgt]
        unfold Digit32Cell.value Digit32Cell.signedValue; rw [hws4]; unfold Digit32Cell.sign; rw [hsgn4]; simp [Digit32.value]
      refine ⟨b4, 4, ((kb1.trans kb2).trans kb3).trans kb4, by omega, by simpa only [IDX_W4_BABAI_SHR_ZERO, IDX_W4_BABAI_SHR_ADJ] using pcb4,
        (rb4 .x5).trans ((rb3 .x5).trans ((rb2 .x5).trans ((rb1 .x5 (by decide)).trans h10_5))),
        (rb4 .x6).trans ((rb3 .x6).trans ((rb2 .x6).trans ((rb1 .x6 (by decide)).trans h10_6))),
        (rb4 .x7).trans ((rb3 .x7).trans ((rb2 .x7).trans ((rb1 .x7 (by decide)).trans h10_7))),
        (rb4 .x18).trans ((rb3 .x18).trans ((rb2 .x18).trans ((rb1 .x18 (by decide)).trans h10_18))),
        (rb4 .x29).trans ((rb3 .x29).trans ((rb2 .x29).trans ((rb1 .x29 (by decide)).trans h10_29))),
        (rb4 .x30).trans ((rb3 .x30).trans ((rb2 .x30).trans ((rb1 .x30 (by decide)).trans h10_30))), hvalid4, hval4, hfr4⟩
  obtain ⟨sA, stA, kA, hstA, pcA, hA_5, hA_6, hA_7, hA_18, hA_29, hA_30, hvalA, hivalA, hfrA⟩ := hToAdj
  have hrealA := cr4.realizes.of_outside_w4AnyCell hacc.space w2C (by change 2 < 16; decide) qTrunc hvalA hivalA hfrA
  have hcfA : ControlFrame s0 sA (bkzHeap p k a b) := fun slot' hsl =>
    (controlFrame_of_outside_w4AnyCell hacc.space w2C (by change 2 < 16; decide) hfrA slot' hsl).trans
      ((cr4.controls slot' hsl).trans (congrFun hm30 _))
  -- Step 4: `SHR_ADJ → LOW_CHK → (DEC_ONE?) → STORE_U`, using `digit32_fdiv_pow32`!
  have hfdiv := digit32_fdiv_pow32 hvc1.1 hmu1
  have hW1_eq_A : ∀ d < w4.w4WorkCap, sA.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) d) =
      s4.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) d) := fun d hd => by
    apply hfrA
    · intro u hu; change u < w4.w4WorkCap at hu; rw [w1C.word_digit, w2C.word_digit]
      exact w1C.words_apart w4 (bkzHeap p k a b) w2C (by change 1 < 16; decide) (by change 2 < 16; decide) (by decide) hacc.space (d + 2) (u + 2) (by change d + 2 < w4.w4WorkCap + 2; omega) (by change u + 2 < w4.w4WorkCap + 2; omega)
    · rw [w1C.word_digit, ← w2C.length_address]
      exact w1C.words_apart w4 (bkzHeap p k a b) w2C (by change 1 < 16; decide) (by change 2 < 16; decide) (by decide) hacc.space (d + 2) 0 (by change d + 2 < w4.w4WorkCap + 2; omega) (by change 0 < w4.w4WorkCap + 2; omega)
    · rw [w1C.word_digit, ← w2C.sign_address]
      exact w1C.words_apart w4 (bkzHeap p k a b) w2C (by change 1 < 16; decide) (by change 2 < 16; decide) (by decide) hacc.space (d + 2) 1 (by change d + 2 < w4.w4WorkCap + 2; omega) (by change 1 < w4.w4WorkCap + 2; omega)
  obtain ⟨s11, bs11, k11, hbs11, pc11, m11, r11⟩ := ex_bne_jal (regions := regs4)
    (by unfold IDX_W4_BABAI_SHR_ADJ; omega) (by unfold IDX_W4_BABAI_STORE_U; omega)
    .x6 .x0 (codeSlice_head a0) (codeSlice_head (codeSlice_tail a0)) sA pcA
  rcases hvc1.1.signBit with hsgn0 | hsgn1
  · -- Non-negative `X`: `x6 = 0` → jumps straight to `STORE_U`, and `qTrunc = X.fdiv 2^(32*w) = uVal i`!
    have heq0 : sA.getReg .x6 = sA.getReg .x0 := by rw [hA_6, hsgn0, MachineState.getReg_x0]; rfl
    rw [ite_eq_right (not_not.mpr heq0)] at pc11
    have hsgnF : Digit32Cell.sign s4 (w1C.pointer w4 (bkzHeap p k a b)) = false := by
      unfold Digit32Cell.sign; rw [hsgn0]; decide
    have hq_eq : qTrunc = uVal i := by
      rw [← hX_fdiv, ← hvc1.2]
      by_cases hgt : w4.wMuDigits < lenX
      · have h2 := hfdiv.2 hgt; simp only [hsgnF, Bool.false_eq_true, ↓reduceIte] at h2
        dsimp only [qTrunc]; rw [ite_eq_left hgt, ite_eq_right (by rw [hsgnF]; decide)]; exact h2.symm
      · have h1 := hfdiv.1 (by omega); simp only [hsgnF, Bool.false_eq_true, ↓reduceIte] at h1
        dsimp only [qTrunc]; rw [ite_eq_right hgt]; exact h1.symm
    have core11 := core0.of_w4_step ((r11 .x29).trans hA_29) ((r11 .x30).trans hA_30)
      (fun slot' hsl => (congrFun m11 _).trans (hcfA slot' hsl)) (hrealA.of_mem_eq m11)
    have hcAll := ((((((((k1.trans k2).trans k3).trans cr4.execution).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10
    refine ⟨s11, _, _, _, (hcAll.trans kA).trans k11, ?_, pc11, core11,
      fun c hc1 hc2 _ => ⟨fun hl => Or.inr (Or.inr hl), by simp only [updateW4Cells, W4AnyCell.ofW4, w1C, w2C, hc1, hc2, ↓reduceIte]⟩,
      Or.inr (Or.inl rfl), by simp only [updateW4Cells, W4AnyCell.ofW4, w1C, w2C, show (⟨.w4Work, 1⟩ : W4Cell) ≠ ⟨.w4Work, 2⟩ by decide, Bool.false_eq_true, ↓reduceIte, w4CellVal, w0C, w15C, prep0.work15_v, X],
      Or.inl rfl, by simp only [updateW4Cells, W4AnyCell.ofW4, w2C, ↓reduceIte, hq_eq]⟩
    clear hfdiv hW1_eq_A hq_eq hX_val; omega
  · -- Negative `X`: `x6 = 1` → compute `lim = min w lenX`, run `LOW_CHK`, and if any low limb ≠ 0 run `DEC_ONE`!
    have hne0 : sA.getReg .x6 ≠ sA.getReg .x0 := by rw [hA_6, hsgn1, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne0] at pc11
    have hsgnT : Digit32Cell.sign s4 (w1C.pointer w4 (bkzHeap p k a b)) = true := by
      unfold Digit32Cell.sign; rw [hsgn1]; decide
    obtain ⟨s12, k12, pc12, m12, r12_8, r12⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_SHR_ADJ; omega) .x8 .x7 .x0 (by decide) (codeSlice_head a1) s11 pc11
    obtain ⟨s13, bs13, k13, hbs13, pc13, m13, r13⟩ := ex_sltu_beq_jal (regions := regs4)
      (by unfold IDX_W4_BABAI_SHR_ADJ; omega) (by unfold IDX_W4_BABAI_LOW_LIM_OK; omega)
      .x8 .x5 (codeSlice_head a2) (codeSlice_head (codeSlice_tail a2)) (codeSlice_head (codeSlice_tail (codeSlice_tail a2))) s12 pc12
    have h12_8 : s12.getReg .x8 = BitVec.ofNat 64 w4.wMuDigits := by
      rw [r12_8, r11 .x7, hA_7, MachineState.getReg_x0, BitVec.add_zero]
    have h12_5 : s12.getReg .x5 = BitVec.ofNat 64 lenX := (r12 .x5 (by decide)).trans ((r11 .x5).trans hA_5)
    have hToLim : ∃ sL stL, Cps (w4Image w4 esc) regs4 s13 sL stL stL ∧ stL ≤ 1 ∧
        sL.pc = pcAt IDX_W4_BABAI_LOW_LIM_OK ∧ sL.mem = sA.mem ∧
        sL.getReg .x8 = BitVec.ofNat 64 (min w4.wMuDigits lenX) ∧
        sL.getReg .x18 = w1C.pointer w4 (bkzHeap p k a b) ∧
        sL.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sL.getReg .x30 = BitVec.ofNat 64 k := by
      by_cases hwl : w4.wMuDigits < lenX
      · have hlt : (s12.getReg .x8).toNat < (s12.getReg .x5).toNat := by
          rw [h12_8, h12_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hwl
        rw [ite_eq_left hlt] at pc13
        exact ⟨s13, 0, Cps.refl _ _ _, by decide, pc13, m13.trans (m12.trans m11),
          by rw [r13 .x8 (by decide), h12_8, Nat.min_eq_left (by omega)],
          (r13 .x18 (by decide)).trans ((r12 .x18 (by decide)).trans ((r11 .x18).trans hA_18)),
          (r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans ((r11 .x29).trans hA_29)),
          (r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans ((r11 .x30).trans hA_30))⟩
      · have hnot : ¬ (s12.getReg .x8).toNat < (s12.getReg .x5).toNat := by
          rw [h12_8, h12_5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hwl
        rw [ite_eq_right hnot] at pc13
        obtain ⟨l1, kl1, pcl1, ml1, rl1_8, rl1⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_SHR_ADJ; omega) .x8 .x5 .x0 (by decide) (codeSlice_head a3) s13 pc13
        exact ⟨l1, 1, kl1, le_rfl, by simpa only [IDX_W4_BABAI_SHR_ADJ, IDX_W4_BABAI_LOW_LIM_OK] using pcl1,
          ml1.trans (m13.trans (m12.trans m11)),
          by rw [rl1_8, r13 .x5 (by decide), h12_5, MachineState.getReg_x0, BitVec.add_zero, Nat.min_eq_right (by omega)],
          (rl1 .x18 (by decide)).trans ((r13 .x18 (by decide)).trans ((r12 .x18 (by decide)).trans ((r11 .x18).trans hA_18))),
          (rl1 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans ((r11 .x29).trans hA_29))),
          (rl1 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans ((r11 .x30).trans hA_30)))⟩
    obtain ⟨sL, stL, kL, hstL, pcL, hmLA, hL_8, hL_18, hL_29, hL_30⟩ := hToLim
    obtain ⟨s14, k14, pc14, m14, r14_9, r14⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_LOW_LIM_OK; omega) .x9 .x0 (by decide) 0 (codeSlice_head lo0) sL pcL
    obtain ⟨s15, stChk, k15, hstChk, hm1514, pc15, r15⟩ :=
      babai_low_chk_at hw3 hacc (min w4.wMuDigits lenX) (by omega) (by omega) (min w4.wMuDigits lenX) 0 s14 (Nat.zero_add _)
        (by simpa only [IDX_W4_BABAI_LOW_LIM_OK, IDX_W4_BABAI_LOW_CHK] using pc14)
        ((r14 .x18 (by decide)).trans hL_18) ((r14 .x8 (by decide)).trans hL_8) (by rw [r14_9, MachineState.getReg_x0]; decide)
    have hm15A : s15.mem = sA.mem := hm1514.trans (m14.trans hmLA)
    have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans hL_29)
    have h15_30 : s15.getReg .x30 = BitVec.ofNat 64 k := (r15 .x30 (by decide)).trans ((r14 .x30 (by decide)).trans hL_30)
    have hnz_iff : (∃ u, 0 ≤ u ∧ u < min w4.wMuDigits lenX ∧ s14.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) u) ≠ 0#64) ↔
        (∃ u < min w4.wMuDigits lenX, s4.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) u) ≠ 0#64) := by
      constructor
      · rintro ⟨u, _, hu, hne⟩; refine ⟨u, hu, ?_⟩
        rw [show s14.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) u) = sA.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) u) from congrFun (m14.trans hmLA) _, hW1_eq_A u (by omega)] at hne; exact hne
      · rintro ⟨u, hu, hne⟩; refine ⟨u, Nat.zero_le _, hu, ?_⟩
        rw [show s14.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) u) = sA.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) u) from congrFun (m14.trans hmLA) _, hW1_eq_A u (by omega)]; exact hne
    have hcTo15 := ((((((((((((((k1.trans k2).trans k3).trans cr4.execution).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans kA).trans k11).trans k12).trans k13).trans kL).trans k14
    by_cases hnz : ∃ u < min w4.wMuDigits lenX, s4.getMem (atOffset (w1C.pointer w4 (bkzHeap p k a b)) u) ≠ 0#64
    · -- `hasLoNz = true`: execute `DEC_ONE` (`w4Work[3] := w4Work[2] - w4Work[14]`, `w4Work[2] := w4Work[3]`)!
      rw [ite_eq_left (hnz_iff.mpr hnz)] at pc15
      have hq_dec : qTrunc - 1 = uVal i := by
        rw [← hX_fdiv, ← hvc1.2]
        by_cases hgt : w4.wMuDigits < lenX
        · have h2 := hfdiv.2 hgt; dsimp only at h2
          rw [ite_eq_left hsgnT, ite_eq_left hnz] at h2
          dsimp only [qTrunc]; rw [ite_eq_left hgt, ite_eq_left hsgnT]; exact h2.symm
        · have h1 := hfdiv.1 (by omega)
          rw [ite_eq_left ⟨hsgnT, hnz⟩] at h1
          dsimp only [qTrunc]; rw [ite_eq_right hgt, h1]; ring
      obtain ⟨d1', kd1, pcd1, md1, rd1_18, rd1⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_DEC_ONE; omega) .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2 hW2b d0 s15 pc15 h15_29
      obtain ⟨d2', kd2, pcd2, md2, rd2_19, rd2⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_DEC_ONE; omega) .x19 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 14 hW14b d1 d1' pcd1 ((rd1 .x29 (by decide)).trans h15_29)
      obtain ⟨d3', kd3, pcd3, md3, rd3_20, rd3⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_DEC_ONE; omega) .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 3 hW3b d2 d2' pcd2 ((rd2 .x29 (by decide)).trans ((rd1 .x29 (by decide)).trans h15_29))
      have hmd3 : d3'.mem = sA.mem := (md3.trans (md2.trans md1)).trans hm15A
      have hrealD3 := hrealA.of_mem_eq hmd3
      set lenQ := Digit32Cell.usedLength d3' (w2C.pointer w4 (bkzHeap p k a b))
      set len1 := Digit32Cell.usedLength d3' (w14C.pointer w4 (bkzHeap p k a b))
      have hlenQ_le : lenQ ≤ 34 := by
        have hv := hrealD3.w4CellValid ⟨.w4Work, 2⟩ (by change 2 < 16; decide) (Or.inl rfl)
        apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by decide)
        rw [hv.2]; simp only [updateW4Cells, W4AnyCell.ofW4, w2C, ↓reduceIte]
        have huB : |uVal i| < (2 : Int) ^ (32 * 32) := babaiU_abs_lt_pow32 (pAlloc := pAlloc) (by omega) hmu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed i
        have h32 : (2 : Int) ^ (32 * 32) + 1 ≤ (2 : Int) ^ (32 * 34) := by
          have : (2 : Int) ^ (32 * 32) + (2 : Int) ^ (32 * 32) ≤ (2 : Int) ^ (32 * 34) := by
            rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by decide)
          have : (1 : Int) ≤ (2 : Int) ^ (32 * 32) := one_le_pow₀ (by decide : (1 : Int) ≤ 2)
          linarith
        have hqeq : qTrunc = uVal i + 1 := by omega
        have habs1 : |uVal i + 1| ≤ |uVal i| + 1 := by simpa using abs_add_le (uVal i) 1
        rw [hqeq]; linarith
      have hlen1_le : len1 ≤ 1 := by
        have hv := hrealD3.w4CellValid ⟨.w4Work, 14⟩ (by change 14 < 16; decide) (Or.inr (Or.inr prep0.work14_l))
        apply digit32Cell_usedLength_le_of_abs_lt hv.1 le_rfl
        rw [hv.2]; simp only [updateW4Cells, W4AnyCell.ofW4, w1C, w2C, show (⟨.w4Work, 14⟩ : W4Cell) ≠ ⟨.w4Work, 2⟩ by decide,
          show (⟨.w4Work, 14⟩ : W4Cell) ≠ ⟨.w4Work, 1⟩ by decide, ↓reduceIte, prep0.work14_v]; norm_num
      obtain ⟨d4', cyD, crD4, hcyD⟩ := w4_call_add_sub (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3) true
        (by unfold IDX_W4_BABAI_DEC_ONE; omega) (codeSlice_head d3) d3' pcd3 hrealD3 hacc
        w2C w14C w3C (by change 2 < 16; decide) (Or.inl rfl) (by change 14 < 16; decide) (Or.inr (Or.inr prep0.work14_l)) (by change 3 < 16; decide)
        (by decide) (by decide)
        ((rd3 .x18 (by decide)).trans ((rd2 .x18 (by decide)).trans (rd1_18.trans (w4Work_ptr_eq w4 _ 2))))
        ((rd3 .x19 (by decide)).trans (rd2_19.trans (w4Work_ptr_eq w4 _ 14)))
        (rd3_20.trans (w4Work_ptr_eq w4 _ 3))
        lenQ len1 rfl rfl (by change max lenQ len1 + 1 ≤ w4.w4WorkCap; omega)
      have hd4_29 := (crD4.registers .x29 (by decide)).trans ((rd3 .x29 (by decide)).trans ((rd2 .x29 (by decide)).trans ((rd1 .x29 (by decide)).trans h15_29)))
      have hd4_30 := (crD4.registers .x30 (by decide)).trans ((rd3 .x30 (by decide)).trans ((rd2 .x30 (by decide)).trans ((rd1 .x30 (by decide)).trans h15_30)))
      obtain ⟨d5', kd5, pcd5, md5, rd5_18, rd5⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_DEC_ONE; omega) .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 3 hW3b d4 d4' (by rw [crD4.pc]; exact congrArg pcAt (by omega)) hd4_29
      obtain ⟨d6', kd6, pcd6, md6, rd6_20, rd6⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_DEC_ONE; omega) .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2 hW2b d5 d5' pcd5 ((rd5 .x29 (by decide)).trans hd4_29)
      have hrealD6 := crD4.realizes.of_mem_eq (md6.trans md5)
      set lenD3 := Digit32Cell.usedLength d6' (w3C.pointer w4 (bkzHeap p k a b))
      have hlenD3_le : lenD3 ≤ 32 := by
        have hv := hrealD6.w4CellValid ⟨.w4Work, 3⟩ (by change 3 < 16; decide) (Or.inl rfl)
        apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by decide)
        rw [hv.2]; simp only [updateW4Cells, W4AnyCell.ofW4, ↓reduceIte, w4CellVal, w2C, w14C, w1C, w3C,
          show (⟨.w4Work, 14⟩ : W4Cell) ≠ ⟨.w4Work, 2⟩ by decide, show (⟨.w4Work, 14⟩ : W4Cell) ≠ ⟨.w4Work, 1⟩ by decide, prep0.work14_v, hq_dec]
        exact babaiU_abs_lt_pow32 (by omega) hmu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed i
      obtain ⟨d7', crD7, _⟩ := w4_call_copy (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
        (by unfold IDX_W4_BABAI_DEC_ONE; omega) (codeSlice_head d6) d6' pcd6 hrealD6 hacc
        w3C w2C (by change 3 < 16; decide) (Or.inl rfl) (by change 2 < 16; decide) (by decide)
        ((rd6 .x18 (by decide)).trans (rd5_18.trans (w4Work_ptr_eq w4 _ 3))) (rd6_20.trans (w4Work_ptr_eq w4 _ 2))
        lenD3 rfl (by change lenD3 ≤ w4.w4WorkCap; omega)
      have hcfD7 : ControlFrame s0 d7' (bkzHeap p k a b) := fun slot' hsl =>
        (crD7.controls slot' hsl).trans ((congrFun (md6.trans md5) _).trans ((crD4.controls slot' hsl).trans ((congrFun hmd3 _).trans (hcfA slot' hsl))))
      have coreD7 := core0.of_w4_step
        ((crD7.registers .x29 (by decide)).trans ((rd6 .x29 (by decide)).trans ((rd5 .x29 (by decide)).trans hd4_29)))
        ((crD7.registers .x30 (by decide)).trans ((rd6 .x30 (by decide)).trans ((rd5 .x30 (by decide)).trans hd4_30)))
        hcfD7 crD7.realizes
      have hcFinal := (((((((hcTo15.trans k15).trans kd1).trans kd2).trans kd3).trans crD4.execution).trans kd5).trans kd6).trans crD7.execution
      refine ⟨d7', _, _, _, hcFinal, ?_, by rw [crD7.pc]; exact congrArg pcAt (by unfold IDX_W4_BABAI_DEC_ONE IDX_W4_BABAI_STORE_U; omega), coreD7,
        fun c hc1 hc2 hc3 => ⟨fun hl => Or.inr (Or.inr (Or.inr (Or.inr hl))), by simp only [updateW4Cells, W4AnyCell.ofW4, w1C, w2C, w3C, hc1, hc2, hc3, ↓reduceIte]⟩,
        Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp only [updateW4Cells, W4AnyCell.ofW4, w1C, w2C, w3C, show (⟨.w4Work, 1⟩ : W4Cell) ≠ ⟨.w4Work, 2⟩ by decide, show (⟨.w4Work, 1⟩ : W4Cell) ≠ ⟨.w4Work, 3⟩ by decide, Bool.false_eq_true, ↓reduceIte, w4CellVal, w0C, w15C, prep0.work15_v, X],
        Or.inl rfl, by simp only [updateW4Cells, W4AnyCell.ofW4, w1C, w2C, w3C, w14C, ↓reduceIte, w4CellVal, show (⟨.w4Work, 14⟩ : W4Cell) ≠ ⟨.w4Work, 2⟩ by decide, show (⟨.w4Work, 14⟩ : W4Cell) ≠ ⟨.w4Work, 1⟩ by decide, prep0.work14_v, hq_dec]⟩
      clear hfdiv hW1_eq_A hq_dec hX_val hnz hnz_iff; omega
    · -- `hasLoNz = false`: jumps directly to `STORE_U` without decrementing!
      rw [ite_eq_right (fun h => hnz (hnz_iff.mp h))] at pc15
      have hq_eq : qTrunc = uVal i := by
        rw [← hX_fdiv, ← hvc1.2]
        by_cases hgt : w4.wMuDigits < lenX
        · have h2 := hfdiv.2 hgt; dsimp only at h2
          rw [ite_eq_left hsgnT, ite_eq_right hnz] at h2
          dsimp only [qTrunc]; rw [ite_eq_left hgt, ite_eq_left hsgnT]; exact h2.symm
        · have h1 := hfdiv.1 (by omega)
          rw [ite_eq_right (fun h => hnz h.2)] at h1
          dsimp only [qTrunc]; rw [ite_eq_right hgt]; exact h1.symm
      have core15 := core0.of_w4_step h15_29 h15_30 (fun slot' hsl => (congrFun hm15A _).trans (hcfA slot' hsl)) (hrealA.of_mem_eq hm15A)
      refine ⟨s15, _, _, _, hcTo15.trans k15, ?_, pc15, core15,
        fun c hc1 hc2 _ => ⟨fun hl => Or.inr (Or.inr hl), by simp only [updateW4Cells, W4AnyCell.ofW4, w1C, w2C, hc1, hc2, ↓reduceIte]⟩,
        Or.inr (Or.inl rfl), by simp only [updateW4Cells, W4AnyCell.ofW4, w1C, w2C, show (⟨.w4Work, 1⟩ : W4Cell) ≠ ⟨.w4Work, 2⟩ by decide, Bool.false_eq_true, ↓reduceIte, w4CellVal, w0C, w15C, prep0.work15_v, X],
        Or.inl rfl, by simp only [updateW4Cells, W4AnyCell.ofW4, w2C, ↓reduceIte, hq_eq]⟩
      clear hfdiv hW1_eq_A hq_eq hX_val hnz hnz_iff; omega

/-! ## Section 5: Store `u_i`, Shift-Left, Remainder & Key Packing (`SHL_Z`, `SHL_C`, `PACK_LOOP`, `babai_store_rem_pack_at`) -/


end HermiteSVP.W4.ExecutionBabai
