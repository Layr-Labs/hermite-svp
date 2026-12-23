import Submission.W4.W4PrepMath

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionPrep

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32 Digit32Cell Digit32MemorySplice SignedMemory LimbMemory
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout
  HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
  HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3ControlBlocks
  HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.SlideDualBridge
  HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.SlideMath
  HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.ExecutionEscape HermiteSVP.W4.Log2DrawMath
  HermiteSVP.W4.FarkasVerifier HermiteSVP.W4.PolyBridge HermiteSVP.W4.CleanD
  HermiteSVP.W4.StrassenCertCheck


theorem prep_log_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bMat : Hex.Matrix Int k k} :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem r : Nat) (L0 : Nat → Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : r + rem = k + 1) →
      s.pc = pcAt IDX_W4_PREP_LOG_LOOP →
      s.getReg .x5 = BitVec.ofNat 64 r →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ i (hi : i < r),
        w4Words ⟨.w4LogW, i⟩ = BitVec.ofNat 64 (L0 i) ∧ L0 i < 2 ^ 46 ∧
        (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat i (by omega) : ℝ) / Real.log 2) - 2 < (L0 i : ℝ) ∧
        (L0 i : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat i (by omega) : ℝ) / Real.log 2)) →
      ∃ (t : State) (st cy : Nat) (L : Nat → Nat) (w4Words' : W4Word → Word),
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * 500 + 4 ∧ cy ≤ rem * 500 + 4 ∧
        t.pc = pcAt IDX_W4_PREP_LOG_DONE ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        (∀ w : W4Word, w.kind ≠ .w4LogW → w4Words' w = w4Words w) ∧
        (∀ i (hi : i ≤ k),
          w4Words' ⟨.w4LogW, i⟩ = BitVec.ofNat 64 (L i) ∧ L i < 2 ^ 46 ∧
          (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat i hi : ℝ) / Real.log 2) - 2 < (L i : ℝ) ∧
          (L i : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat i hi : ℝ) / Real.log 2)) := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLogBase : W4WordKind.w4LogW.toRegion.base w4 < 2 ^ 44 := hs.w4Region_base_lt_44 .w4LogW
  have hseg := (w4Segs_PREP w4 esc hw3).seg_PREP_LOG_LOOP
  unfold segW4_PREP_LOG_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg
  obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadCellPtrReg, len_w4SdArr, Nat.add_assoc] at c1 c2 c3 c4 c5
  induction rem with
  | zero =>
    intro r L0 s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc h5 core hL0
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_sltu_beq_jal (regions := regs4)
      (by unfold IDX_W4_PREP_LOG_LOOP; omega) (by unfold IDX_W4_PREP_LOG_DONE; omega)
      .x30 .x5 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0))
      (codeSlice_head (codeSlice_tail (codeSlice_tail c0))) s hpc
    have hlt : (s.getReg .x30).toNat < (s.getReg .x5).toNat := by
      rw [core.w3.reg30, h5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left hlt] at pc1
    exact ⟨s1, bs1, bs1, L0, w4Words, k1, by omega, by omega, pc1,
      core.of_w4_step ((r1 .x29 (by decide)).trans core.w3.reg29)
        ((r1 .x30 (by decide)).trans core.w3.reg30) (CellControl64.of_memory m1) (core.realizes.of_mem_eq m1),
      fun _ _ => rfl, fun i hi => hL0 i (by omega)⟩
  | succ rem' ih =>
    intro r L0 s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc h5 core hL0
    have hrk : r ≤ k := by omega
    obtain ⟨hind, _, hDetAll⟩ := core.det_info hs hk1 hkp hp hinput
    obtain ⟨hDetVal, hDetPos, _⟩ := hDetAll r hrk
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_sltu_beq_jal (regions := regs4)
      (by unfold IDX_W4_PREP_LOG_LOOP; omega) (by unfold IDX_W4_PREP_LOG_DONE; omega)
      .x30 .x5 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0))
      (codeSlice_head (codeSlice_tail (codeSlice_tail c0))) s hpc
    have hnotlt : ¬ (s.getReg .x30).toNat < (s.getReg .x5).toNat := by
      rw [core.w3.reg30, h5, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r1 .x29 (by decide)).trans core.w3.reg29
    have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (r1 .x30 (by decide)).trans core.w3.reg30
    have h1_5 : s1.getReg .x5 = BitVec.ofNat 64 r := (r1 .x5 (by decide)).trans h5
    obtain ⟨s2, k2, pc2, m2, r2_10, r2⟩ := ex_w4_loadCellPtrReg (regions := regs4)
      (by unfold IDX_W4_PREP_LOG_LOOP; omega) .x10 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
      Kind.determinant.base Kind.determinant.stride (by decide) (by decide) c1 s1 pc1 h1_29 h1_5
    obtain ⟨s3, k3, pc3, m3, r3_1, r3⟩ := ex_jal_x1 (regions := regs4)
      (by unfold IDX_W4_PREP_LOG_LOOP; omega) (by unfold IDX_W4_LOG2_SUB; omega) (codeSlice_head c2) s2 pc2
    have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
    let detC : W4AnyCell := W4AnyCell.ofBase ⟨.determinant, r⟩
    have h3_10 : s3.getReg .x10 = detC.pointer w4 (bkzHeap p k a b) :=
      (r3 .x10 (by decide)).trans (r2_10.trans (det_ptr_eq w4 _ _))
    have h3_1 : s3.getReg .x1 = pcAt (IDX_W4_PREP_LOG_LOOP + 19) := by
      simpa only [IDX_W4_PREP_LOG_LOOP] using r3_1
    have h3_real := core.realizes.of_mem_eq hm30
    obtain ⟨vc, veq⟩ := h3_real.cellValid_any detC (detCell_placed r (by omega)) trivial
    set ws := Digit32Cell.words s3 (detC.pointer w4 (bkzHeap p k a b))
    set lr := log2_16_words ws
    have hws_len : ws.length < 2 ^ 25 := by
      have h1 : ws.length = Digit32Cell.usedLength s3 (detC.pointer w4 (bkzHeap p k a b)) :=
        LimbMemory.readWords_length _ _ _
      have h2 := vc.fits; have h3 := detCell_cap_lt w4 r
      dsimp only [detC] at h1 h2; omega
    have hlr_lt : lr < 2 ^ 46 := log2_16_words_lt_bound ws hws_len
    have hdet_nat_pos : 0 < Hex.GramSchmidt.Int.gramDet bMat r hrk := gramDet_pos_all bMat hind r hrk
    have hws_val : Digit32.value ws = Hex.GramSchmidt.Int.gramDet bMat r hrk :=
      digit32Cell_pos_value_eq vc (veq.trans hDetVal) hdet_nat_pos
    have hlr_bnds := log2_16_words_bounds vc.digits vc.canonical (by rw [hws_val]; exact hdet_nat_pos)
    rw [hws_val] at hlr_bnds
    obtain ⟨s4, st4, cy4, k4, hst4, hcy4, pc4, m4, r4_10, r4⟩ := sub_log2_16_at (regions := regs4) hw3
      (by unfold IDX_W4_PREP_LOG_LOOP; omega) s3 pc3 h3_1 h3_real hacc detC (detCell_placed r (by omega)) trivial
      hDetPos (detCell_cap_lt w4 r) h3_10
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans h1_29))
    have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k :=
      (r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide) (by decide)).trans h1_30))
    have h4_5 : s4.getReg .x5 = BitVec.ofNat 64 r :=
      (r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans ((r2 .x5 (by decide) (by decide)).trans h1_5))
    have hc3' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_LOG_LOOP + (0 + (1 + (1 + (1 + (15 + 1))))))
        (w4SdArr .x10 .x5 (W4WordKind.w4LogW.toRegion.base w4)) := c3
    obtain ⟨s5, k5, pc5, hr5, cf5, r5⟩ := ex_w4_sd_arr_slice (regions := regs4)
      (by unfold IDX_W4_PREP_LOG_LOOP; omega) .x10 .x5 (by decide) (by decide) (by decide)
      .w4LogW (by change r < w4.bkzCfg.maxDim + 1; omega) hvLogBase (by omega)
      hc3' s4 pc4 h4_29 h4_5 (h3_real.of_mem_eq m4) hacc
    obtain ⟨s6, k6, pc6, m6, r6_5, r6⟩ := ex_addi (regions := regs4)
      (by unfold IDX_W4_PREP_LOG_LOOP; omega) .x5 .x5 (by decide) 1 (codeSlice_head c4) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7⟩ := ex_jal_x0 (regions := regs4)
      (by unfold IDX_W4_PREP_LOG_LOOP; omega) (by unfold IDX_W4_PREP_LOG_LOOP; omega) (codeSlice_head c5) s6 pc6
    have h7_5 : s7.getReg .x5 = BitVec.ofNat 64 (r + 1) := by
      rw [r7 .x5, r6_5, r5 .x5 (by decide) (by decide), h4_5, bv_add_one]
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r7 .x29).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide) (by decide)).trans h4_29))
    have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
      (r7 .x30).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide) (by decide)).trans h4_30))
    have hcf7 : ControlFrame s s7 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun (m7.trans m6) _).trans ((cf5 slot hsl).trans (congrFun (m4.trans hm30) _))
    have core7 := core.of_w4_step h7_29 h7_30 hcf7 (hr5.of_mem_eq (m7.trans m6))
    let L1 : Nat → Nat := fun i => if i = r then lr else L0 i
    obtain ⟨t, stR, cyR, L, w4W', cR, hstR, hcyR, pcR, coreR, hWothR, hLR⟩ :=
      ih (r + 1) L1 s7 live w3Live w4Live cells w3Cells w4Cells words w3Words _ (by omega) pc7 h7_5 core7
        (fun i hi => by
          by_cases hir : i = r
          · subst hir
            refine ⟨by simp [L1, r4_10, lr, ws], by simpa [L1] using hlr_lt,
              by simpa [L1, lr, ws] using hlr_bnds.1, by simpa [L1, lr, ws] using hlr_bnds.2⟩
          · have hprev := hL0 i (by omega)
            have hneW : (⟨.w4LogW, i⟩ : W4Word) ≠ ⟨.w4LogW, r⟩ := fun h => hir (by cases h; rfl)
            refine ⟨by simp only [L1, hir, hneW, ↓reduceIte]; exact hprev.1, by simpa [L1, hir] using hprev.2.1,
              by simpa [L1, hir] using hprev.2.2.1, by simpa [L1, hir] using hprev.2.2.2⟩)
    refine ⟨t, _, _, L, w4W', ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans cR,
      by omega, by omega, pcR, coreR,
      fun w hw => (hWothR w hw).trans (by simp [show w ≠ ⟨.w4LogW, r⟩ from fun h => hw (by rw [h])]), hLR⟩

theorem prep_argmin_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (L : Nat → Nat) (hL_lt : ∀ r ≤ k, L r < 2 ^ 46) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem r mBest : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      r + rem = k → 1 ≤ r → 1 ≤ mBest → mBest ≤ k →
      (∀ j, (1 ≤ j ∧ j < r) ∨ j = k → L mBest * j ≤ L j * mBest) →
      s.pc = pcAt IDX_W4_PREP_ARGMIN_LOOP →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x7 = BitVec.ofNat 64 mBest →
      s.getReg .x8 = BitVec.ofNat 64 (L mBest) →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ i ≤ k, w4Words ⟨.w4LogW, i⟩ = BitVec.ofNat 64 (L i)) →
      ∃ mStar t st cy,
        1 ≤ mStar ∧ mStar ≤ k ∧ (∀ j, 1 ≤ j → j ≤ k → L mStar * j ≤ L j * mStar) ∧
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * 24 + 4 ∧ cy ≤ rem * 28 + 4 ∧
        t.pc = pcAt IDX_W4_PREP_ARGMIN_DONE ∧ t.mem = s.mem ∧
        t.getReg .x7 = BitVec.ofNat 64 mStar ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLogBase : W4WordKind.w4LogW.toRegion.base w4 < 2 ^ 44 := hs.w4Region_base_lt_44 .w4LogW
  have sl := w4Segs_PREP w4 esc hw3
  have hseg := sl.seg_PREP_ARGMIN_LOOP; unfold segW4_PREP_ARGMIN_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, Nat.add_assoc] at c1 c2 c3 c4 c5 c6
  have hnseg := sl.seg_PREP_ARGMIN_NEXT; unfold segW4_PREP_ARGMIN_NEXT at hnseg
  obtain ⟨n0, h⟩ := codeSlice_w4Seq_cons hnseg; obtain ⟨n1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at n1
  induction rem with
  | zero =>
    intro r mBest s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hr1 hm1 hmk hmin hpc h5 h7 h8 core _
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) (by unfold IDX_W4_PREP_ARGMIN_DONE; omega)
      .x5 .x30 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnotlt : ¬ (s.getReg .x5).toNat < (s.getReg .x30).toNat := by
      rw [h5, core.w3.reg30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    exact ⟨mBest, s1, bs1, bs1, hm1, hmk, fun j hj1 hjk => hmin j (by omega),
      k1, by omega, by omega, pc1, m1, (r1 .x7).trans h7,
      core.of_w4_step ((r1 .x29).trans core.w3.reg29) ((r1 .x30).trans core.w3.reg30)
        (CellControl64.of_memory m1) (core.realizes.of_mem_eq m1)⟩
  | succ rem' ih =>
    intro r mBest s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hr1 hm1 hmk hmin hpc h5 h7 h8 core hLogW
    have hrk : r < k := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) (by unfold IDX_W4_PREP_ARGMIN_DONE; omega)
      .x5 .x30 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x5).toNat < (s.getReg .x30).toNat := by
      rw [h5, core.w3.reg30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hrk
    rw [ite_eq_left hlt] at pc1
    have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r1 .x29).trans core.w3.reg29
    have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (r1 .x30).trans core.w3.reg30
    have h1_5 : s1.getReg .x5 = BitVec.ofNat 64 r := (r1 .x5).trans h5
    have h1_7 : s1.getReg .x7 = BitVec.ofNat 64 mBest := (r1 .x7).trans h7
    have h1_8 : s1.getReg .x8 = BitVec.ofNat 64 (L mBest) := (r1 .x8).trans h8
    have hc1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_ARGMIN_LOOP + (0 + (1 + 1)))
        (w4LdArr .x9 .x5 (W4WordKind.w4LogW.toRegion.base w4)) := c1
    obtain ⟨s2, k2, pc2, m2, r2_9, r2⟩ := ex_w4_ld_arr_slice (regions := regs4)
      (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) .x9 .x5 (by decide) (by decide)
      .w4LogW (by change r < w4.bkzCfg.maxDim + 1; omega) hvLogBase (by omega)
      hc1' s1 pc1 h1_29 h1_5 (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, k3, pc3, m3, r3_10, r3⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) .x10 .x9 .x7 (by decide) (codeSlice_head c2) s2 pc2
    obtain ⟨s4, k4, pc4, m4, r4_11, r4⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) .x11 .x8 .x5 (by decide) (codeSlice_head c3) s3 pc3
    obtain ⟨s5, bs5, k5, hbs5, pc5, m5, r5⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) (by unfold IDX_W4_PREP_ARGMIN_NEXT; omega)
      .x10 .x11 (codeSlice_head c4) (codeSlice_head (codeSlice_tail c4)) s4 pc4
    have h4_10 : s4.getReg .x10 = BitVec.ofNat 64 (L r * mBest) := by
      rw [r4 .x10 (by decide), r3_10, r2_9, hLogW r (by omega), r2 .x7 (by decide) (by decide) (by decide), h1_7, ← BitVec.ofNat_mul]
    have h4_11 : s4.getReg .x11 = BitVec.ofNat 64 (L mBest * r) := by
      rw [r4_11, r3 .x8 (by decide), r2 .x8 (by decide) (by decide) (by decide), h1_8,
        r3 .x5 (by decide), r2 .x5 (by decide) (by decide) (by decide), h1_5, ← BitVec.ofNat_mul]
    have h5_5 : s5.getReg .x5 = BitVec.ofNat 64 r := (r5 .x5).trans ((r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans ((r2 .x5 (by decide) (by decide) (by decide)).trans h1_5)))
    have h5_7 : s5.getReg .x7 = BitVec.ofNat 64 mBest := (r5 .x7).trans ((r4 .x7 (by decide)).trans ((r3 .x7 (by decide)).trans ((r2 .x7 (by decide) (by decide) (by decide)).trans h1_7)))
    have h5_8 : s5.getReg .x8 = BitVec.ofNat 64 (L mBest) := (r5 .x8).trans ((r4 .x8 (by decide)).trans ((r3 .x8 (by decide)).trans ((r2 .x8 (by decide) (by decide) (by decide)).trans h1_8)))
    have h5_9 : s5.getReg .x9 = BitVec.ofNat 64 (L r) := (r5 .x9).trans ((r4 .x9 (by decide)).trans ((r3 .x9 (by decide)).trans (r2_9.trans (hLogW r (by omega)))))
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r5 .x29).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide) (by decide)).trans h1_29)))
    have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (r5 .x30).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide) (by decide) (by decide)).trans h1_30)))
    have hm50 : s5.mem = s.mem := m5.trans (m4.trans (m3.trans (m2.trans m1)))
    have hLr64 : L r * mBest < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (hL_lt r (by omega))) (show mBest ≤ 1024 by omega)) (by decide)
    have hLm64 : L mBest * r < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (hL_lt mBest hmk)) (show r ≤ 1024 by omega)) (by decide)
    set mBest' := if L r * mBest < L mBest * r then r else mBest
    have hToNext : ∃ sA stA, Cps (w4Image w4 esc) regs4 s5 sA stA stA ∧ stA ≤ 2 ∧
        sA.pc = pcAt IDX_W4_PREP_ARGMIN_NEXT ∧ sA.mem = s5.mem ∧
        sA.getReg .x5 = BitVec.ofNat 64 r ∧ sA.getReg .x7 = BitVec.ofNat 64 mBest' ∧
        sA.getReg .x8 = BitVec.ofNat 64 (L mBest') ∧
        sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
      by_cases hbetter : L r * mBest < L mBest * r
      · have hlt_c : (s4.getReg .x10).toNat < (s4.getReg .x11).toNat := by
          rw [h4_10, h4_11, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLr64, Nat.mod_eq_of_lt hLm64]; exact hbetter
        rw [ite_eq_left hlt_c] at pc5
        obtain ⟨a1, ka1, pca1, ma1, ra1_7, ra1⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) .x7 .x5 .x0 (by decide) (codeSlice_head c5) s5 pc5
        obtain ⟨a2, ka2, pca2, ma2, ra2_8, ra2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) .x8 .x9 .x0 (by decide) (codeSlice_head c6) a1 pca1
        refine ⟨a2, 2, ka1.trans ka2, le_rfl, by simpa only [IDX_W4_PREP_ARGMIN_LOOP, IDX_W4_PREP_ARGMIN_NEXT] using pca2,
          ma2.trans ma1, (ra2 .x5 (by decide)).trans ((ra1 .x5 (by decide)).trans h5_5), ?_, ?_,
          (ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans h5_29),
          (ra2 .x30 (by decide)).trans ((ra1 .x30 (by decide)).trans h5_30)⟩
        · rw [ra2 .x7 (by decide), ra1_7, h5_5, MachineState.getReg_x0, BitVec.add_zero]; simp [mBest', hbetter]
        · rw [ra2_8, ra1 .x9 (by decide), h5_9, MachineState.getReg_x0, BitVec.add_zero]; simp [mBest', hbetter]
      · have hnot_c : ¬ (s4.getReg .x10).toNat < (s4.getReg .x11).toNat := by
          rw [h4_10, h4_11, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLr64, Nat.mod_eq_of_lt hLm64]; exact hbetter
        rw [ite_eq_right hnot_c] at pc5
        exact ⟨s5, 0, Cps.refl _ _ _, by decide, pc5, rfl, h5_5, by simp [mBest', hbetter, h5_7],
          by simp [mBest', hbetter, h5_8], h5_29, h5_30⟩
    obtain ⟨sA, stA, kA, hstA, pcA, mA, hA_5, hA_7, hA_8, hA_29, hA_30⟩ := hToNext
    obtain ⟨sN1, kN1, pcN1, mN1, rN1_5, rN1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_NEXT; omega) .x5 .x5 (by decide) 1 (codeSlice_head n0) sA pcA
    obtain ⟨sN2, kN2, pcN2, mN2, rN2⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_NEXT; omega) (by unfold IDX_W4_PREP_ARGMIN_LOOP; omega) (codeSlice_head n1) sN1 pcN1
    have hmin' : ∀ j, (1 ≤ j ∧ j < r + 1) ∨ j = k → L mBest' * j ≤ L j * mBest' := by
      intro j hj
      dsimp only [mBest']; split_ifs with hbetter
      · by_cases hjr : j = r
        · subst hjr; exact le_rfl
        · have hprev := hmin j (by omega)
          have hmul : L r * mBest * j ≤ L mBest * r * j := Nat.mul_le_mul_right j hbetter.le
          have hmul2 : L mBest * j * r ≤ L j * mBest * r := Nat.mul_le_mul_right r hprev
          have hchain : L r * j * mBest ≤ L j * r * mBest := by linarith
          exact Nat.le_of_mul_le_mul_right hchain (by omega)
      · by_cases hjr : j = r
        · subst hjr; omega
        · exact hmin j (by omega)
    have hmN0 : sN2.mem = s.mem := mN2.trans (mN1.trans (mA.trans hm50))
    have coreN := core.of_w4_step ((rN2 .x29).trans ((rN1 .x29 (by decide)).trans hA_29))
      ((rN2 .x30).trans ((rN1 .x30 (by decide)).trans hA_30)) (CellControl64.of_memory hmN0) (core.realizes.of_mem_eq hmN0)
    obtain ⟨mStar, t, stR, cyR, hmS1, hmSk, hminS, cR, hstR, hcyR, pcR, mR, rR_7, coreR⟩ :=
      ih (r + 1) mBest' sN2 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words (by omega) (by omega)
        (by dsimp [mBest']; split_ifs <;> omega) (by dsimp [mBest']; split_ifs <;> omega) hmin' pcN2
        (by rw [rN2 .x5, rN1_5, hA_5, bv_add_one])
        ((rN2 .x7).trans ((rN1 .x7 (by decide)).trans hA_7))
        ((rN2 .x8).trans ((rN1 .x8 (by decide)).trans hA_8)) coreN hLogW
    exact ⟨mStar, t, _, _, hmS1, hmSk, hminS,
      ((((((k1.trans k2).trans k3).trans k4).trans k5).trans kA).trans (kN1.trans kN2)).trans cR,
      by omega, by omega, pcR, mR.trans hmN0, rR_7, coreR⟩

/-! ## Section 4: `PREP_DIFF_LOOP`, `PREP_GP_*`, & `PREP_GE_*` Execution -/

theorem prep_diff_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (L : Nat → Nat) (hL_lt : ∀ r ≤ k, L r < 2 ^ 46)
    (hL_diff : ∀ i < k, L i < L (i + 1) + 2 ^ 39) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let W : Nat → Nat := fun i => 2 ^ 40 + L (i + 1) - L i
    ∀ (rem i : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      i + rem = mStar →
      s.pc = pcAt IDX_W4_PREP_DIFF_LOOP →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 mStar →
      s.getReg .x8 = BitVec.ofNat 64 (2 ^ 40) →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ u < i, w4Words ⟨.w4LogW, u⟩ = BitVec.ofNat 64 (W u) ∧ w4Words ⟨.w4P, u⟩ = 0#64 ∧ w4Words ⟨.w4E, u⟩ = 0#64) →
      (∀ u, i ≤ u → u ≤ mStar → w4Words ⟨.w4LogW, u⟩ = BitVec.ofNat 64 (L u)) →
      ∃ t st cy w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * 65 + 4 ∧ cy ≤ rem * 65 + 4 ∧
        t.pc = pcAt IDX_W4_PREP_DIFF_DONE ∧
        t.getReg .x7 = BitVec.ofNat 64 mStar ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        (∀ w : W4Word, w.kind ≠ .w4LogW → w.kind ≠ .w4P → w.kind ≠ .w4E → w4Words' w = w4Words w) ∧
        (∀ u < mStar, w4Words' ⟨.w4LogW, u⟩ = BitVec.ofNat 64 (W u) ∧ w4Words' ⟨.w4P, u⟩ = 0#64 ∧ w4Words' ⟨.w4E, u⟩ = 0#64) := by
  intro regs4 W rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLog := hs.w4Region_base_lt_44 .w4LogW
  have hvP := hs.w4Region_base_lt_44 .w4P
  have hvE := hs.w4Region_base_lt_44 .w4E
  have hseg := (w4Segs_PREP w4 esc hw3).seg_PREP_DIFF_LOOP; unfold segW4_PREP_DIFF_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, len_w4SdArr, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  induction rem with
  | zero =>
    intro i s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc h5 h7 _ core hDone _
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_DIFF_LOOP; omega) (by unfold IDX_W4_PREP_DIFF_DONE; omega)
      .x5 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnotlt : ¬ (s.getReg .x5).toNat < (s.getReg .x7).toNat := by
      rw [h5, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    exact ⟨s1, bs1, bs1, w4Words, k1, by omega, by omega, pc1, (r1 .x7).trans h7,
      core.of_w4_step ((r1 .x29).trans core.w3.reg29) ((r1 .x30).trans core.w3.reg30)
        (CellControl64.of_memory m1) (core.realizes.of_mem_eq m1),
      fun _ _ _ _ => rfl, fun u hu => hDone u (by omega)⟩
  | succ rem' ih =>
    intro i s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc h5 h7 h8 core hDone hTodo
    have him : i < mStar := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_DIFF_LOOP; omega) (by unfold IDX_W4_PREP_DIFF_DONE; omega)
      .x5 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x5).toNat < (s.getReg .x7).toNat := by
      rw [h5, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact him
    rw [ite_eq_left hlt] at pc1
    have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r1 .x29).trans core.w3.reg29
    have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (r1 .x30).trans core.w3.reg30
    have h1_5 : s1.getReg .x5 = BitVec.ofNat 64 i := (r1 .x5).trans h5
    have h1_7 : s1.getReg .x7 = BitVec.ofNat 64 mStar := (r1 .x7).trans h7
    have h1_8 : s1.getReg .x8 = BitVec.ofNat 64 (2 ^ 40) := (r1 .x8).trans h8
    have hc1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_DIFF_LOOP + (0 + (1 + 1))) (w4LdArr .x9 .x5 (W4WordKind.w4LogW.toRegion.base w4)) := c1
    obtain ⟨s2, k2, pc2, m2, r2_9, r2⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega)
      .x9 .x5 (by decide) (by decide) .w4LogW (by change i < w4.bkzCfg.maxDim + 1; omega) hvLog (by omega)
      hc1' s1 pc1 h1_29 h1_5 (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, k3, pc3, m3, r3_10, r3⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega) .x10 .x5 (by decide) 1 (codeSlice_head c2) s2 pc2
    have h3_10 : s3.getReg .x10 = BitVec.ofNat 64 (i + 1) := by
      rw [r3_10, r2 .x5 (by decide) (by decide) (by decide), h1_5, bv_add_one]
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide) (by decide)).trans h1_29)
    have hc3' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_DIFF_LOOP + (0 + (1 + (1 + (11 + 1))))) (w4LdArr .x11 .x10 (W4WordKind.w4LogW.toRegion.base w4)) := c3
    obtain ⟨s4, k4, pc4, m4, r4_11, r4⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega)
      .x11 .x10 (by decide) (by decide) .w4LogW (by change i + 1 < w4.bkzCfg.maxDim + 1; omega) hvLog (by omega)
      hc3' s3 pc3 h3_29 h3_10 (core.realizes.of_mem_eq (m3.trans (m2.trans m1))) hacc
    obtain ⟨s5, k5, pc5, m5, r5_11, r5⟩ := ex_sub (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega) .x11 .x11 .x9 (by decide) (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_11, r6⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega) .x11 .x11 .x8 (by decide) (codeSlice_head c5) s5 pc5
    have h6_11 : s6.getReg .x11 = BitVec.ofNat 64 (W i) := by
      have hLi : L i < 2 ^ 46 := hL_lt i (by omega)
      have hLi1 : L (i + 1) < 2 ^ 46 := hL_lt (i + 1) (by omega)
      have hdl := hL_diff i (by omega)
      rw [r6_11, r5_11, r4_11, hTodo (i + 1) (by omega) (by omega),
        r4 .x9 (by decide) (by decide) (by decide), r3 .x9 (by decide), r2_9, hTodo i le_rfl (by omega),
        r5 .x8 (by decide), r4 .x8 (by decide) (by decide) (by decide), r3 .x8 (by decide), r2 .x8 (by decide) (by decide) (by decide), h1_8]
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-(BitVec.ofNat 64 (L i))),
          ← BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.sub_eq_add_neg,
          Nat.add_comm (L (i + 1)), bv_sub_ofNat (by omega) (by omega)]
    have h6_5 : s6.getReg .x5 = BitVec.ofNat 64 i :=
      (r6 .x5 (by decide)).trans ((r5 .x5 (by decide)).trans ((r4 .x5 (by decide) (by decide) (by decide)).trans ((r3 .x5 (by decide)).trans ((r2 .x5 (by decide) (by decide) (by decide)).trans h1_5))))
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide) (by decide) (by decide)).trans h3_29))
    have hm60 : s6.mem = s.mem := m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))
    have hc6' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_DIFF_LOOP + (0 + (1 + (1 + (11 + (0 + (1 + (11 + (0 + (1 + 1)))))))))) (w4SdArr .x11 .x5 (W4WordKind.w4LogW.toRegion.base w4)) := c6
    obtain ⟨s7, k7, pc7, hr7, cf7, r7⟩ := ex_w4_sd_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega)
      .x11 .x5 (by decide) (by decide) (by decide) .w4LogW (by change i < w4.bkzCfg.maxDim + 1; omega) hvLog (by omega)
      hc6' s6 pc6 h6_29 h6_5 (core.realizes.of_mem_eq hm60) hacc
    have hc7' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_DIFF_LOOP + (0 + (1 + (1 + (11 + (0 + (1 + (11 + (0 + (1 + (0 + (1 + 11)))))))))))) (w4SdArr .x0 .x5 (W4WordKind.w4P.toRegion.base w4)) := c7
    obtain ⟨s8, k8, pc8, hr8, cf8, r8⟩ := ex_w4_sd_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega)
      .x0 .x5 (by decide) (by decide) (by decide) .w4P (by change i < w4.bkzCfg.maxDim; omega) hvP (by omega)
      hc7' s7 pc7 ((r7 .x29 (by decide) (by decide)).trans h6_29) ((r7 .x5 (by decide) (by decide)).trans h6_5) hr7 hacc
    have hc8' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_DIFF_LOOP + (0 + (1 + (1 + (11 + (0 + (1 + (11 + (0 + (1 + (0 + (1 + (11 + 11))))))))))))) (w4SdArr .x0 .x5 (W4WordKind.w4E.toRegion.base w4)) := c8
    obtain ⟨s9, k9, pc9, hr9, cf9, r9⟩ := ex_w4_sd_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega)
      .x0 .x5 (by decide) (by decide) (by decide) .w4E (by change i < w4.bkzCfg.maxDim; omega) hvE (by omega)
      hc8' s8 pc8 ((r8 .x29 (by decide) (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h6_29))
      ((r8 .x5 (by decide) (by decide)).trans ((r7 .x5 (by decide) (by decide)).trans h6_5)) hr8 hacc
    obtain ⟨s10, k10, pc10, m10, r10_5, r10⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega) .x5 .x5 (by decide) 1 (codeSlice_head c9) s9 pc9
    obtain ⟨s11, k11, pc11, m11, r11⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_DIFF_LOOP; omega) (by unfold IDX_W4_PREP_DIFF_LOOP; omega) (codeSlice_head c10) s10 pc10
    have hpres : ∀ reg, reg ∉ [.x5, .x9, .x10, .x11, .x16, .x31] → s11.getReg reg = s1.getReg reg := fun reg hreg =>
      (r11 reg).trans ((r10 reg (fun h => hreg (by simp [h]))).trans ((r9 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
        ((r8 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans ((r7 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
          ((r6 reg (fun h => hreg (by simp [h]))).trans ((r5 reg (fun h => hreg (by simp [h]))).trans
            ((r4 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
              ((r3 reg (fun h => hreg (by simp [h]))).trans (r2 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])))))))))))
    have hcf11 : ControlFrame s s11 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun (m11.trans m10) _).trans ((cf9 slot hsl).trans ((cf8 slot hsl).trans ((cf7 slot hsl).trans (congrFun hm60 _))))
    have core11 := core.of_w4_step ((hpres .x29 (by decide)).trans h1_29) ((hpres .x30 (by decide)).trans h1_30) hcf11 (hr9.of_mem_eq (m11.trans m10))
    obtain ⟨t, stR, cyR, w4W', cR, hstR, hcyR, pcR, rR_7, coreR, hWothR, hDoneR⟩ :=
      ih (i + 1) s11 live w3Live w4Live cells w3Cells w4Cells words w3Words _ (by omega) pc11
        (by rw [r11 .x5, r10_5, r9 .x5 (by decide) (by decide), r8 .x5 (by decide) (by decide), r7 .x5 (by decide) (by decide), h6_5, bv_add_one])
        ((hpres .x7 (by decide)).trans h1_7) ((hpres .x8 (by decide)).trans h1_8) core11
        (fun u hu => by
          by_cases hui : u = i
          · subst hui; simp [h6_11, MachineState.getReg_x0]
          · have hprev := hDone u (by omega)
            have hneL : (⟨.w4LogW, u⟩ : W4Word) ≠ ⟨.w4LogW, i⟩ := fun h => hui (by cases h; rfl)
            have hneP : (⟨.w4P, u⟩ : W4Word) ≠ ⟨.w4P, i⟩ := fun h => hui (by cases h; rfl)
            have hneE : (⟨.w4E, u⟩ : W4Word) ≠ ⟨.w4E, i⟩ := fun h => hui (by cases h; rfl)
            simp [hneL, hneP, hneE, hprev.1, hprev.2.1, hprev.2.2])
        (fun u hu1 hu2 => by
          have hneL : (⟨.w4LogW, u⟩ : W4Word) ≠ ⟨.w4LogW, i⟩ := by intro h; cases h; omega
          simp [hneL, hTodo u (by omega) hu2])
    refine ⟨t, _, _, w4W', ((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans cR,
      by omega, by omega, pcR, rR_7, coreR, fun w hL hP hE => (hWothR w hL hP hE).trans (by
        simp [show w ≠ ⟨.w4E, i⟩ from fun h => hE (by rw [h]),
              show w ≠ ⟨.w4P, i⟩ from fun h => hP (by rw [h]),
              show w ≠ ⟨.w4LogW, i⟩ from fun h => hL (by rw [h])]), hDoneR⟩

private theorem prep_gp_inner_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (W : Nat → Nat) (pCur : Fin mStar → Nat)
    (hW_lo : ∀ u < mStar, 2 ^ 38 ≤ W u) (hW_hi : ∀ u < mStar, W u < 2 ^ 47)
    (hp_le : ∀ u : Fin mStar, pCur u ≤ 320) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let score : Fin mStar → Nat := fun u => W u.val - 131072 * pCur u
    ∀ (rem i bestIdx : Nat) (hbest : bestIdx < mStar) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      i + rem = mStar →
      (∀ u : Fin mStar, u.val < i → score u ≤ score ⟨bestIdx, hbest⟩) →
      s.pc = pcAt IDX_W4_PREP_GP_INNER →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x8 = BitVec.ofNat 64 bestIdx →
      s.getReg .x9 = BitVec.ofNat 64 (score ⟨bestIdx, hbest⟩) →
      s.getReg .x7 = BitVec.ofNat 64 mStar →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ u : Fin mStar, w4Words ⟨.w4LogW, u.val⟩ = BitVec.ofNat 64 (W u.val) ∧
        w4Words ⟨.w4P, u.val⟩ = BitVec.ofNat 64 (pCur u)) →
      ∃ (bestOut : Nat) (hbOut : bestOut < mStar) (t : State) (st : Nat),
        (∀ u : Fin mStar, score u ≤ score ⟨bestOut, hbOut⟩) ∧
        Cps (w4Image w4 esc) regs4 s t st st ∧ st ≤ rem * 34 + 4 ∧
        t.pc = pcAt IDX_W4_PREP_GP_UPD ∧ t.mem = s.mem ∧
        t.getReg .x8 = BitVec.ofNat 64 bestOut ∧
        t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x7 = BitVec.ofNat 64 mStar ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words := by
  intro regs4 score rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLog := hs.w4Region_base_lt_44 .w4LogW
  have hvP := hs.w4Region_base_lt_44 .w4P
  have sl := w4Segs_PREP w4 esc hw3
  have hseg := sl.seg_PREP_GP_INNER; unfold segW4_PREP_GP_INNER at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7
  have hnseg := sl.seg_PREP_GP_NEXT; unfold segW4_PREP_GP_NEXT at hnseg
  obtain ⟨n0, h⟩ := codeSlice_w4Seq_cons hnseg; obtain ⟨n1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at n1
  induction rem with
  | zero =>
    intro i bestIdx hbest s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hmax hpc h5 h8 _ h7 core _
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GP_INNER; omega) (by unfold IDX_W4_PREP_GP_UPD; omega)
      .x5 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnotlt : ¬ (s.getReg .x5).toNat < (s.getReg .x7).toNat := by
      rw [h5, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    exact ⟨bestIdx, hbest, s1, bs1, fun u => hmax u (by omega), k1, by omega, pc1, m1,
      (r1 .x8).trans h8, r1 .x6, (r1 .x7).trans h7,
      core.of_w4_step ((r1 .x29).trans core.w3.reg29) ((r1 .x30).trans core.w3.reg30)
        (CellControl64.of_memory m1) (core.realizes.of_mem_eq m1)⟩
  | succ rem' ih =>
    intro i bestIdx hbest s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hmax hpc h5 h8 h9 h7 core hArr
    have him : i < mStar := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GP_INNER; omega) (by unfold IDX_W4_PREP_GP_UPD; omega)
      .x5 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x5).toNat < (s.getReg .x7).toNat := by
      rw [h5, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact him
    rw [ite_eq_left hlt] at pc1
    have h1_29 := (r1 .x29).trans core.w3.reg29
    have h1_5 := (r1 .x5).trans h5
    have hc1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GP_INNER + (0 + (1 + 1))) (w4LdArr .x11 .x5 (W4WordKind.w4LogW.toRegion.base w4)) := c1
    obtain ⟨s2, k2, pc2, m2, r2_11, r2⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GP_INNER; omega)
      .x11 .x5 (by decide) (by decide) .w4LogW (by change i < w4.bkzCfg.maxDim + 1; omega) hvLog (by omega)
      hc1' s1 pc1 h1_29 h1_5 (core.realizes.of_mem_eq m1) hacc
    have hc2' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GP_INNER + (0 + (1 + (1 + 11)))) (w4LdArr .x12 .x5 (W4WordKind.w4P.toRegion.base w4)) := c2
    obtain ⟨s3, k3, pc3, m3, r3_12, r3⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GP_INNER; omega)
      .x12 .x5 (by decide) (by decide) .w4P (by change i < w4.bkzCfg.maxDim; omega) hvP (by omega)
      hc2' s2 pc2 ((r2 .x29 (by decide) (by decide) (by decide)).trans h1_29) ((r2 .x5 (by decide) (by decide) (by decide)).trans h1_5) (core.realizes.of_mem_eq (m2.trans m1)) hacc
    obtain ⟨s4, k4, pc4, m4, r4_12, r4⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_PREP_GP_INNER; omega) .x12 .x12 (by decide) 17#6 (codeSlice_head c3) s3 pc3
    obtain ⟨s5, k5, pc5, m5, r5_11, r5⟩ := ex_sub (regions := regs4) (by unfold IDX_W4_PREP_GP_INNER; omega) .x11 .x11 .x12 (by decide) (codeSlice_head c4) s4 pc4
    obtain ⟨s6, bs6, k6, hbs6, pc6, m6, r6⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GP_INNER; omega) (by unfold IDX_W4_PREP_GP_NEXT; omega)
      .x9 .x11 (codeSlice_head c5) (codeSlice_head (codeSlice_tail c5)) s5 pc5
    have hpres5 : ∀ reg, reg ∉ [.x11, .x12, .x16, .x31] → s5.getReg reg = s.getReg reg := fun reg hreg =>
      (r5 reg (fun h => hreg (by simp [h]))).trans ((r4 reg (fun h => hreg (by simp [h]))).trans
        ((r3 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
          ((r2 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans (r1 reg))))
    have h5_11 : s5.getReg .x11 = BitVec.ofNat 64 (score ⟨i, him⟩) := by
      have hp1 := hp_le ⟨i, him⟩; have hW1 := hW_lo i him; have hW2 := hW_hi i him
      rw [r5_11, r4 .x11 (by decide), r3 .x11 (by decide) (by decide) (by decide), r2_11, (hArr ⟨i, him⟩).1,
        r4_12, r3_12, (hArr ⟨i, him⟩).2, bv_shl17_ofNat (by omega)]
      dsimp only
      exact bv_sub_ofNat (by omega) (by omega)
    have h5_9 : s5.getReg .x9 = BitVec.ofNat 64 (score ⟨bestIdx, hbest⟩) := (hpres5 .x9 (by decide)).trans h9
    have hm60 : s6.mem = s.mem := m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))
    have hscB64 : score ⟨bestIdx, hbest⟩ < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans (hW_hi bestIdx hbest) (by norm_num))
    have hscI64 : score ⟨i, him⟩ < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans (hW_hi i him) (by norm_num))
    set better := score ⟨bestIdx, hbest⟩ < score ⟨i, him⟩
    set bestIdx' := if better then i else bestIdx
    have hbest' : bestIdx' < mStar := by dsimp [bestIdx']; split_ifs <;> omega
    have hToNext : ∃ sA stA, Cps (w4Image w4 esc) regs4 s6 sA stA stA ∧ stA ≤ 2 ∧
        sA.pc = pcAt IDX_W4_PREP_GP_NEXT ∧ sA.mem = s6.mem ∧
        sA.getReg .x5 = BitVec.ofNat 64 i ∧ sA.getReg .x6 = s.getReg .x6 ∧
        sA.getReg .x7 = BitVec.ofNat 64 mStar ∧ sA.getReg .x8 = BitVec.ofNat 64 bestIdx' ∧
        sA.getReg .x9 = BitVec.ofNat 64 (score ⟨bestIdx', hbest'⟩) ∧
        sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
      by_cases hb : better
      · have hlt_c : (s5.getReg .x9).toNat < (s5.getReg .x11).toNat := by
          rw [h5_9, h5_11, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscB64, Nat.mod_eq_of_lt hscI64]; exact hb
        rw [ite_eq_left hlt_c] at pc6
        obtain ⟨a1, ka1, pca1, ma1, ra1_9, ra1⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_GP_INNER; omega) .x9 .x11 .x0 (by decide) (codeSlice_head c6) s6 pc6
        obtain ⟨a2, ka2, pca2, ma2, ra2_8, ra2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_GP_INNER; omega) .x8 .x5 .x0 (by decide) (codeSlice_head c7) a1 pca1
        refine ⟨a2, 2, ka1.trans ka2, le_rfl, by simpa only [IDX_W4_PREP_GP_INNER, IDX_W4_PREP_GP_NEXT] using pca2,
          ma2.trans ma1,
          (ra2 .x5 (by decide)).trans ((ra1 .x5 (by decide)).trans ((r6 .x5).trans ((hpres5 .x5 (by decide)).trans h5))),
          (ra2 .x6 (by decide)).trans ((ra1 .x6 (by decide)).trans ((r6 .x6).trans (hpres5 .x6 (by decide)))),
          (ra2 .x7 (by decide)).trans ((ra1 .x7 (by decide)).trans ((r6 .x7).trans ((hpres5 .x7 (by decide)).trans h7))),
          ?_, ?_,
          (ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans ((r6 .x29).trans ((hpres5 .x29 (by decide)).trans core.w3.reg29))),
          (ra2 .x30 (by decide)).trans ((ra1 .x30 (by decide)).trans ((r6 .x30).trans ((hpres5 .x30 (by decide)).trans core.w3.reg30)))⟩
        · rw [ra2_8, ra1 .x5 (by decide), r6 .x5, hpres5 .x5 (by decide), h5, MachineState.getReg_x0, BitVec.add_zero]; simp [bestIdx', hb]
        · rw [ra2 .x9 (by decide), ra1_9, r6 .x11, h5_11, MachineState.getReg_x0, BitVec.add_zero]
          exact congrArg (BitVec.ofNat 64) (by congr 1; ext; simp [bestIdx', hb])
      · have hnot_c : ¬ (s5.getReg .x9).toNat < (s5.getReg .x11).toNat := by
          rw [h5_9, h5_11, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscB64, Nat.mod_eq_of_lt hscI64]; exact hb
        rw [ite_eq_right hnot_c] at pc6
        exact ⟨s6, 0, Cps.refl _ _ _, by decide, pc6, rfl,
          (r6 .x5).trans ((hpres5 .x5 (by decide)).trans h5),
          (r6 .x6).trans (hpres5 .x6 (by decide)),
          (r6 .x7).trans ((hpres5 .x7 (by decide)).trans h7),
          by rw [r6 .x8, hpres5 .x8 (by decide), h8]; simp [bestIdx', hb],
          by rw [r6 .x9, h5_9]; exact congrArg (BitVec.ofNat 64) (by congr 1; ext; simp [bestIdx', hb]),
          (r6 .x29).trans ((hpres5 .x29 (by decide)).trans core.w3.reg29),
          (r6 .x30).trans ((hpres5 .x30 (by decide)).trans core.w3.reg30)⟩
    obtain ⟨sA, stA, kA, hstA, pcA, mA, hA_5, hA_6, hA_7, hA_8, hA_9, hA_29, hA_30⟩ := hToNext
    obtain ⟨sN1, kN1, pcN1, mN1, rN1_5, rN1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GP_NEXT; omega) .x5 .x5 (by decide) 1 (codeSlice_head n0) sA pcA
    obtain ⟨sN2, kN2, pcN2, mN2, rN2⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_GP_NEXT; omega) (by unfold IDX_W4_PREP_GP_INNER; omega) (codeSlice_head n1) sN1 pcN1
    have hmax' : ∀ u : Fin mStar, u.val < i + 1 → score u ≤ score ⟨bestIdx', hbest'⟩ := by
      intro u hu
      have hbest_eq : score ⟨bestIdx', hbest'⟩ = if better then score ⟨i, him⟩ else score ⟨bestIdx, hbest⟩ := by
        by_cases hb : better
        · rw [ite_eq_left hb]; congr 1; ext; simp [bestIdx', hb]
        · rw [ite_eq_right hb]; congr 1; ext; simp [bestIdx', hb]
      rw [hbest_eq]
      by_cases hui : u.val = i
      · have : u = ⟨i, him⟩ := Fin.ext hui; subst this; split_ifs with hb <;> omega
      · have hp := hmax u (by omega); split_ifs with hb <;> omega
    have hmN0 : sN2.mem = s.mem := mN2.trans (mN1.trans (mA.trans hm60))
    have coreN := core.of_w4_step ((rN2 .x29).trans ((rN1 .x29 (by decide)).trans hA_29))
      ((rN2 .x30).trans ((rN1 .x30 (by decide)).trans hA_30)) (CellControl64.of_memory hmN0) (core.realizes.of_mem_eq hmN0)
    obtain ⟨bestOut, hbOut, t, stR, hmaxOut, cR, hstR, pcR, mR, rR_8, rR_6, rR_7, coreR⟩ :=
      ih (i + 1) bestIdx' hbest' sN2 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words (by omega) hmax' pcN2
        (by rw [rN2 .x5, rN1_5, hA_5, bv_add_one])
        ((rN2 .x8).trans ((rN1 .x8 (by decide)).trans hA_8))
        ((rN2 .x9).trans ((rN1 .x9 (by decide)).trans hA_9))
        ((rN2 .x7).trans ((rN1 .x7 (by decide)).trans hA_7)) coreN hArr
    exact ⟨bestOut, hbOut, t, _, hmaxOut,
      (((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans kA).trans (kN1.trans kN2)).trans cR,
      by omega, pcR, mR.trans hmN0, rR_8,
      rR_6.trans ((rN2 .x6).trans ((rN1 .x6 (by decide)).trans hA_6)), rR_7, coreR⟩

theorem prep_gp_outer_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (pp : W4PrepParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (W : Nat → Nat) (hW_lo : ∀ u < mStar, 2 ^ 38 ≤ W u) (hW_hi : ∀ u < mStar, W u < 2 ^ 47) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem : Nat) (pCur : Fin mStar → Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (∑ u : Fin mStar, pCur u) + rem = w4.bBits →
      (∀ i j : Fin mStar, 0 < pCur i → W j.val - 131072 * pCur j ≤ W i.val - 131072 * (pCur i - 1)) →
      s.pc = pcAt IDX_W4_PREP_GP_OUTER →
      s.getReg .x6 = BitVec.ofNat 64 rem →
      s.getReg .x7 = BitVec.ofNat 64 mStar →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ u : Fin mStar, w4Words ⟨.w4LogW, u.val⟩ = BitVec.ofNat 64 (W u.val) ∧
        w4Words ⟨.w4P, u.val⟩ = BitVec.ofNat 64 (pCur u)) →
      ∃ (pOut : Fin mStar → Nat) (t : State) (st : Nat) (w4Words' : W4Word → Word),
        (∑ u : Fin mStar, pOut u) = w4.bBits ∧
        (∀ i j : Fin mStar, 0 < pOut i → W j.val - 131072 * pOut j ≤ W i.val - 131072 * (pOut i - 1)) ∧
        Cps (w4Image w4 esc) regs4 s t st st ∧ st ≤ rem * (mStar * 34 + 62) + 4 ∧
        t.pc = pcAt IDX_W4_PREP_GP_DONE ∧ t.getReg .x7 = BitVec.ofNat 64 mStar ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        (∀ w : W4Word, w.kind ≠ .w4P → w4Words' w = w4Words w) ∧
        (∀ u : Fin mStar, w4Words' ⟨.w4P, u.val⟩ = BitVec.ofNat 64 (pOut u)) := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLog := hs.w4Region_base_lt_44 .w4LogW
  have hvP := hs.w4Region_base_lt_44 .w4P
  have sl := w4Segs_PREP w4 esc hw3
  have ho := sl.seg_PREP_GP_OUTER; unfold segW4_PREP_GP_OUTER at ho
  obtain ⟨o0, h⟩ := codeSlice_w4Seq_cons ho; obtain ⟨o1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨o2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨o3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨o4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨o5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨o6, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, Nat.add_assoc] at o1 o2 o3 o4 o5 o6
  have hu := sl.seg_PREP_GP_UPD; unfold segW4_PREP_GP_UPD at hu
  obtain ⟨u0, h⟩ := codeSlice_w4Seq_cons hu; obtain ⟨u1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨u2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨u3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨u4, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, len_w4SdArr, Nat.add_assoc] at u1 u2 u3 u4
  induction rem with
  | zero =>
    intro pCur s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hinv hpc h6 h7 core hArr
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bne_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GP_OUTER; omega) (by unfold IDX_W4_PREP_GP_DONE; omega)
      .x6 .x0 (codeSlice_head o0) (codeSlice_head (codeSlice_tail o0)) s hpc
    have heq0 : s.getReg .x6 = s.getReg .x0 := by rw [h6, MachineState.getReg_x0]
    rw [ite_eq_right (not_not.mpr heq0)] at pc1
    exact ⟨pCur, s1, bs1, w4Words, by omega, hinv, k1, by omega, pc1, (r1 .x7).trans h7,
      core.of_w4_step ((r1 .x29).trans core.w3.reg29) ((r1 .x30).trans core.w3.reg30)
        (CellControl64.of_memory m1) (core.realizes.of_mem_eq m1),
      fun _ _ => rfl, fun u => (hArr u).2⟩
  | succ rem' ih =>
    intro pCur s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hinv hpc h6 h7 core hArr
    have hp_le : ∀ u : Fin mStar, pCur u ≤ 320 := fun u => by
      have h1 : pCur u ≤ ∑ v : Fin mStar, pCur v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have := pp.hbBits_le; omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bne_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GP_OUTER; omega) (by unfold IDX_W4_PREP_GP_DONE; omega)
      .x6 .x0 (codeSlice_head o0) (codeSlice_head (codeSlice_tail o0)) s hpc
    have hne0 : s.getReg .x6 ≠ s.getReg .x0 := by
      rw [h6, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; have := pp.hbBits_le; omega
    rw [ite_eq_left hne0] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_8, r2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GP_OUTER; omega) .x8 .x0 (by decide) 0 (codeSlice_head o1) s1 pc1
    have h2_8 : s2.getReg .x8 = BitVec.ofNat 64 0 := by rw [r2_8, MachineState.getReg_x0]; decide
    have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r2 .x29 (by decide)).trans ((r1 .x29).trans core.w3.reg29)
    have ho2' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GP_OUTER + (0 + (1 + (1 + 1)))) (w4LdArr .x9 .x8 (W4WordKind.w4LogW.toRegion.base w4)) := o2
    obtain ⟨s3, k3, pc3, m3, r3_9, r3⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GP_OUTER; omega)
      .x9 .x8 (by decide) (by decide) .w4LogW (by change 0 < w4.bkzCfg.maxDim + 1; omega) hvLog (by decide)
      ho2' s2 pc2 h2_29 h2_8 (core.realizes.of_mem_eq (m2.trans m1)) hacc
    have ho3' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GP_OUTER + (0 + (1 + (1 + (0 + (1 + 11)))))) (w4LdArr .x10 .x8 (W4WordKind.w4P.toRegion.base w4)) := o3
    obtain ⟨s4, k4, pc4, m4, r4_10, r4⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GP_OUTER; omega)
      .x10 .x8 (by decide) (by decide) .w4P (by change 0 < w4.bkzCfg.maxDim; omega) hvP (by decide)
      ho3' s3 pc3 ((r3 .x29 (by decide) (by decide) (by decide)).trans h2_29) ((r3 .x8 (by decide) (by decide) (by decide)).trans h2_8)
      (core.realizes.of_mem_eq (m3.trans (m2.trans m1))) hacc
    obtain ⟨s5, k5, pc5, m5, r5_10, r5⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_PREP_GP_OUTER; omega) .x10 .x10 (by decide) 17#6 (codeSlice_head o4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_9, r6⟩ := ex_sub (regions := regs4) (by unfold IDX_W4_PREP_GP_OUTER; omega) .x9 .x9 .x10 (by decide) (codeSlice_head o5) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7_5, r7⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GP_OUTER; omega) .x5 .x0 (by decide) 1 (codeSlice_head o6) s6 pc6
    have hm70 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))
    have hpres7 : ∀ reg, reg ∉ [.x5, .x8, .x9, .x10, .x16, .x31] → s7.getReg reg = s.getReg reg := fun reg hreg =>
      (r7 reg (fun h => hreg (by simp [h]))).trans ((r6 reg (fun h => hreg (by simp [h]))).trans
        ((r5 reg (fun h => hreg (by simp [h]))).trans ((r4 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
          ((r3 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
            ((r2 reg (fun h => hreg (by simp [h]))).trans (r1 reg))))))
    have h7_9 : s7.getReg .x9 = BitVec.ofNat 64 (W 0 - 131072 * pCur ⟨0, hm1⟩) := by
      have hp0 := hp_le ⟨0, hm1⟩; have hW0 := hW_lo 0 hm1; have hW0h := hW_hi 0 hm1
      rw [r7 .x9 (by decide), r6_9, r5 .x9 (by decide), r4 .x9 (by decide) (by decide) (by decide), r3_9, (hArr ⟨0, hm1⟩).1,
        r5_10, r4_10, (hArr ⟨0, hm1⟩).2, bv_shl17_ofNat (by omega)]
      dsimp only
      exact bv_sub_ofNat (by omega) (by omega)
    have h7_8 : s7.getReg .x8 = BitVec.ofNat 64 0 :=
      (r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans ((r4 .x8 (by decide) (by decide) (by decide)).trans ((r3 .x8 (by decide) (by decide) (by decide)).trans h2_8))))
    have core7 := core.of_w4_step ((hpres7 .x29 (by decide)).trans core.w3.reg29) ((hpres7 .x30 (by decide)).trans core.w3.reg30)
      (CellControl64.of_memory hm70) (core.realizes.of_mem_eq hm70)
    obtain ⟨bestIdx, hbest, s8, st8, hmax, k8, hst8, pc8, m8, h8_8, h8_6, h8_7, core8⟩ :=
      prep_gp_inner_at hs hkp hp mStar hm1 hmk W pCur hW_lo hW_hi hp_le (mStar - 1) 1 0 hm1 s7
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words (by omega)
        (fun u hu => by have : u = ⟨0, hm1⟩ := Fin.ext (Nat.lt_one_iff.mp hu); subst this; exact le_rfl)
        (by simpa only [IDX_W4_PREP_GP_OUTER, IDX_W4_PREP_GP_INNER] using pc7)
        (by rw [r7_5, MachineState.getReg_x0]; decide) h7_8 h7_9 ((hpres7 .x7 (by decide)).trans h7) core7 hArr
    have hu0' : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GP_UPD (w4LdArr .x10 .x8 (W4WordKind.w4P.toRegion.base w4)) := u0
    obtain ⟨s9, k9, pc9, m9, r9_10, r9⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GP_UPD; omega)
      .x10 .x8 (by decide) (by decide) .w4P (by change bestIdx < w4.bkzCfg.maxDim; omega) hvP (by omega)
      hu0' s8 pc8 core8.w3.reg29 h8_8 core8.realizes hacc
    obtain ⟨s10, k10, pc10, m10, r10_10, r10⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GP_UPD; omega) .x10 .x10 (by decide) 1 (codeSlice_head u1) s9 pc9
    have h10_10 : s10.getReg .x10 = BitVec.ofNat 64 (pCur ⟨bestIdx, hbest⟩ + 1) := by
      rw [r10_10, r9_10, (hArr ⟨bestIdx, hbest⟩).2, bv_add_one]
    have hu2' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GP_UPD + (11 + 1)) (w4SdArr .x10 .x8 (W4WordKind.w4P.toRegion.base w4)) := u2
    obtain ⟨s11, k11, pc11, hr11, cf11, r11⟩ := ex_w4_sd_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GP_UPD; omega)
      .x10 .x8 (by decide) (by decide) (by decide) .w4P (by change bestIdx < w4.bkzCfg.maxDim; omega) hvP (by omega)
      hu2' s10 pc10 ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide) (by decide)).trans core8.w3.reg29))
      ((r10 .x8 (by decide)).trans ((r9 .x8 (by decide) (by decide) (by decide)).trans h8_8))
      (core8.realizes.of_mem_eq (m10.trans m9)) hacc
    obtain ⟨s12, k12, pc12, m12, r12_6, r12⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GP_UPD; omega) .x6 .x6 (by decide) (-1) (codeSlice_head u3) s11 pc11
    obtain ⟨s13, k13, pc13, m13, r13⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_GP_UPD; omega) (by unfold IDX_W4_PREP_GP_OUTER; omega) (codeSlice_head u4) s12 pc12
    have h13_6 : s13.getReg .x6 = BitVec.ofNat 64 rem' := by
      rw [r13 .x6, r12_6, r11 .x6 (by decide) (by decide), r10 .x6 (by decide), r9 .x6 (by decide) (by decide) (by decide),
        h8_6, hpres7 .x6 (by decide), h6, bv_sub_one (by omega) (by have := pp.hbBits_le; omega)]; simp
    have h13_7 : s13.getReg .x7 = BitVec.ofNat 64 mStar :=
      (r13 .x7).trans ((r12 .x7 (by decide)).trans ((r11 .x7 (by decide) (by decide)).trans ((r10 .x7 (by decide)).trans ((r9 .x7 (by decide) (by decide) (by decide)).trans h8_7))))
    have hcf13 : ControlFrame s s13 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun (m13.trans m12) _).trans ((cf11 slot hsl).trans (congrFun ((m10.trans m9).trans (m8.trans hm70)) _))
    have core13 := core.of_w4_step
      ((r13 .x29).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide) (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide) (by decide)).trans core8.w3.reg29)))))
      ((r13 .x30).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide) (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide) (by decide)).trans core8.w3.reg30)))))
      hcf13 (hr11.of_mem_eq (m13.trans m12))
    let pNext : Fin mStar → Nat := fun u => if u = ⟨bestIdx, hbest⟩ then pCur u + 1 else pCur u
    have hsumNext : (∑ u : Fin mStar, pNext u) = (∑ u : Fin mStar, pCur u) + 1 := by
      have hsub := Finset.add_sum_erase Finset.univ pNext (Finset.mem_univ ⟨bestIdx, hbest⟩)
      have hsub0 := Finset.add_sum_erase Finset.univ pCur (Finset.mem_univ ⟨bestIdx, hbest⟩)
      have heq : (∑ u ∈ Finset.univ.erase ⟨bestIdx, hbest⟩, pNext u) =
          ∑ u ∈ Finset.univ.erase ⟨bestIdx, hbest⟩, pCur u :=
        Finset.sum_congr rfl fun u hu => by simp [pNext, (Finset.mem_erase.mp hu).1]
      have hb : pNext ⟨bestIdx, hbest⟩ = pCur ⟨bestIdx, hbest⟩ + 1 := by simp [pNext]
      omega
    have hinvNext : ∀ i j : Fin mStar, 0 < pNext i → W j.val - 131072 * pNext j ≤ W i.val - 131072 * (pNext i - 1) := by
      intro i j hpi
      have hjle : W j.val - 131072 * pNext j ≤ W j.val - 131072 * pCur j := by
        dsimp only [pNext]; split_ifs <;> omega
      by_cases hib : i = ⟨bestIdx, hbest⟩
      · subst hib; have : pNext ⟨bestIdx, hbest⟩ - 1 = pCur ⟨bestIdx, hbest⟩ := by simp [pNext]
        rw [this]; exact le_trans hjle (hmax j)
      · have hp' : pNext i = pCur i := by simp [pNext, hib]
        rw [hp'] at hpi ⊢; exact le_trans hjle (hinv i j hpi)
    obtain ⟨pOut, t, stR, w4W', hsumOut, hinvOut, cR, hstR, pcR, rR_7, coreR, hWothR, hPOut⟩ :=
      ih pNext s13 live w3Live w4Live cells w3Cells w4Cells words w3Words _ (by omega) hinvNext pc13 h13_6 h13_7 core13
        (fun u => by
          by_cases hu : u = ⟨bestIdx, hbest⟩
          · subst hu; simp [pNext, h10_10, (hArr ⟨bestIdx, hbest⟩).1]
          · have hne : (⟨.w4P, u.val⟩ : W4Word) ≠ ⟨.w4P, bestIdx⟩ := fun h => hu (Fin.ext (by cases h; rfl))
            simp [pNext, hu, hne, (hArr u).1, (hArr u).2])
    refine ⟨pOut, t, _, w4W', hsumOut, hinvOut,
      ((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans k12).trans k13).trans cR,
      ?_, pcR, rR_7, coreR,
      fun w hw => (hWothR w hw).trans (by simp [show w ≠ ⟨.w4P, bestIdx⟩ from fun h => hw (by rw [h])]), hPOut⟩
    have hm1' : (mStar - 1) * 34 ≤ mStar * 34 := Nat.mul_le_mul_right 34 (by omega)
    have hmul : (rem' + 1) * (mStar * 34 + 62) = rem' * (mStar * 34 + 62) + (mStar * 34 + 62) := by ring
    omega

private theorem prep_ge_inner_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (W : Nat → Nat) (eCur : Fin mStar → Nat)
    (hW_hi : ∀ u < mStar, W u < 2 ^ 47) (he_le : ∀ u : Fin mStar, eCur u ≤ 384) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let score : Fin mStar → Nat := fun u => W u.val + 131072 * (eCur u + 1)
    ∀ (rem i bestIdx : Nat) (hbest : bestIdx < mStar) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      i + rem = mStar →
      (∀ u : Fin mStar, u.val < i → score ⟨bestIdx, hbest⟩ ≤ score u) →
      s.pc = pcAt IDX_W4_PREP_GE_INNER →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x8 = BitVec.ofNat 64 bestIdx →
      s.getReg .x9 = BitVec.ofNat 64 (score ⟨bestIdx, hbest⟩) →
      s.getReg .x7 = BitVec.ofNat 64 mStar →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ u : Fin mStar, w4Words ⟨.w4LogW, u.val⟩ = BitVec.ofNat 64 (W u.val) ∧
        w4Words ⟨.w4E, u.val⟩ = BitVec.ofNat 64 (eCur u)) →
      ∃ (bestOut : Nat) (hbOut : bestOut < mStar) (t : State) (st : Nat),
        (∀ u : Fin mStar, score ⟨bestOut, hbOut⟩ ≤ score u) ∧
        Cps (w4Image w4 esc) regs4 s t st st ∧ st ≤ rem * 35 + 4 ∧
        t.pc = pcAt IDX_W4_PREP_GE_UPD ∧ t.mem = s.mem ∧
        t.getReg .x8 = BitVec.ofNat 64 bestOut ∧
        t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x7 = BitVec.ofNat 64 mStar ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words := by
  intro regs4 score rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLog := hs.w4Region_base_lt_44 .w4LogW
  have hvE := hs.w4Region_base_lt_44 .w4E
  have sl := w4Segs_PREP w4 esc hw3
  have hseg := sl.seg_PREP_GE_INNER; unfold segW4_PREP_GE_INNER at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8
  have hnseg := sl.seg_PREP_GE_NEXT; unfold segW4_PREP_GE_NEXT at hnseg
  obtain ⟨n0, h⟩ := codeSlice_w4Seq_cons hnseg; obtain ⟨n1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at n1
  induction rem with
  | zero =>
    intro i bestIdx hbest s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hmin hpc h5 h8 _ h7 core _
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GE_INNER; omega) (by unfold IDX_W4_PREP_GE_UPD; omega)
      .x5 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnotlt : ¬ (s.getReg .x5).toNat < (s.getReg .x7).toNat := by
      rw [h5, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    exact ⟨bestIdx, hbest, s1, bs1, fun u => hmin u (by omega), k1, by omega, pc1, m1,
      (r1 .x8).trans h8, r1 .x6, (r1 .x7).trans h7,
      core.of_w4_step ((r1 .x29).trans core.w3.reg29) ((r1 .x30).trans core.w3.reg30)
        (CellControl64.of_memory m1) (core.realizes.of_mem_eq m1)⟩
  | succ rem' ih =>
    intro i bestIdx hbest s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hmin hpc h5 h8 h9 h7 core hArr
    have him : i < mStar := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GE_INNER; omega) (by unfold IDX_W4_PREP_GE_UPD; omega)
      .x5 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x5).toNat < (s.getReg .x7).toNat := by
      rw [h5, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact him
    rw [ite_eq_left hlt] at pc1
    have h1_29 := (r1 .x29).trans core.w3.reg29
    have h1_5 := (r1 .x5).trans h5
    have hc1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GE_INNER + (0 + (1 + 1))) (w4LdArr .x11 .x5 (W4WordKind.w4LogW.toRegion.base w4)) := c1
    obtain ⟨s2, k2, pc2, m2, r2_11, r2⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GE_INNER; omega)
      .x11 .x5 (by decide) (by decide) .w4LogW (by change i < w4.bkzCfg.maxDim + 1; omega) hvLog (by omega)
      hc1' s1 pc1 h1_29 h1_5 (core.realizes.of_mem_eq m1) hacc
    have hc2' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GE_INNER + (0 + (1 + (1 + 11)))) (w4LdArr .x12 .x5 (W4WordKind.w4E.toRegion.base w4)) := c2
    obtain ⟨s3, k3, pc3, m3, r3_12, r3⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GE_INNER; omega)
      .x12 .x5 (by decide) (by decide) .w4E (by change i < w4.bkzCfg.maxDim; omega) hvE (by omega)
      hc2' s2 pc2 ((r2 .x29 (by decide) (by decide) (by decide)).trans h1_29) ((r2 .x5 (by decide) (by decide) (by decide)).trans h1_5) (core.realizes.of_mem_eq (m2.trans m1)) hacc
    obtain ⟨s4, k4, pc4, m4, r4_12, r4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_INNER; omega) .x12 .x12 (by decide) 1 (codeSlice_head c3) s3 pc3
    obtain ⟨s5, k5, pc5, m5, r5_12, r5⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_PREP_GE_INNER; omega) .x12 .x12 (by decide) 17#6 (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_11, r6⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_GE_INNER; omega) .x11 .x11 .x12 (by decide) (codeSlice_head c5) s5 pc5
    obtain ⟨s7, bs7, k7, hbs7, pc7, m7, r7⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GE_INNER; omega) (by unfold IDX_W4_PREP_GE_NEXT; omega)
      .x11 .x9 (codeSlice_head c6) (codeSlice_head (codeSlice_tail c6)) s6 pc6
    have hpres6 : ∀ reg, reg ∉ [.x11, .x12, .x16, .x31] → s6.getReg reg = s.getReg reg := fun reg hreg =>
      (r6 reg (fun h => hreg (by simp [h]))).trans ((r5 reg (fun h => hreg (by simp [h]))).trans
        ((r4 reg (fun h => hreg (by simp [h]))).trans ((r3 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
          ((r2 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans (r1 reg)))))
    have h6_11 : s6.getReg .x11 = BitVec.ofNat 64 (score ⟨i, him⟩) := by
      have he1 := he_le ⟨i, him⟩
      rw [r6_11, r5 .x11 (by decide), r4 .x11 (by decide), r3 .x11 (by decide) (by decide) (by decide), r2_11, (hArr ⟨i, him⟩).1,
        r5_12, r4_12, r3_12, (hArr ⟨i, him⟩).2, bv_add_one, bv_shl17_ofNat (by omega), ← BitVec.ofNat_add]
    have h6_9 : s6.getReg .x9 = BitVec.ofNat 64 (score ⟨bestIdx, hbest⟩) := (hpres6 .x9 (by decide)).trans h9
    have hm70 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))
    have hscB64 : score ⟨bestIdx, hbest⟩ < 2 ^ 64 := by
      have hW := hW_hi bestIdx hbest; have he := he_le ⟨bestIdx, hbest⟩
      have h2 : 131072 * (eCur ⟨bestIdx, hbest⟩ + 1) ≤ 131072 * (384 + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right he 1)
      exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hW h2) (by norm_num)
    have hscI64 : score ⟨i, him⟩ < 2 ^ 64 := by
      have hW := hW_hi i him; have he := he_le ⟨i, him⟩
      have h2 : 131072 * (eCur ⟨i, him⟩ + 1) ≤ 131072 * (384 + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right he 1)
      exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hW h2) (by norm_num)
    set better := score ⟨i, him⟩ < score ⟨bestIdx, hbest⟩
    set bestIdx' := if better then i else bestIdx
    have hbest' : bestIdx' < mStar := by dsimp only [bestIdx']; split_ifs <;> omega
    have hToNext : ∃ sA stA, Cps (w4Image w4 esc) regs4 s7 sA stA stA ∧ stA ≤ 2 ∧
        sA.pc = pcAt IDX_W4_PREP_GE_NEXT ∧ sA.mem = s7.mem ∧
        sA.getReg .x5 = BitVec.ofNat 64 i ∧ sA.getReg .x6 = s.getReg .x6 ∧
        sA.getReg .x7 = BitVec.ofNat 64 mStar ∧ sA.getReg .x8 = BitVec.ofNat 64 bestIdx' ∧
        sA.getReg .x9 = BitVec.ofNat 64 (score ⟨bestIdx', hbest'⟩) ∧
        sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
      by_cases hb : better
      · have hlt_c : (s6.getReg .x11).toNat < (s6.getReg .x9).toNat := by
          rw [h6_11, h6_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscI64, Nat.mod_eq_of_lt hscB64]; exact hb
        rw [ite_eq_left hlt_c] at pc7
        obtain ⟨a1, ka1, pca1, ma1, ra1_9, ra1⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_GE_INNER; omega) .x9 .x11 .x0 (by decide) (codeSlice_head c7) s7 pc7
        obtain ⟨a2, ka2, pca2, ma2, ra2_8, ra2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_GE_INNER; omega) .x8 .x5 .x0 (by decide) (codeSlice_head c8) a1 pca1
        refine ⟨a2, 2, ka1.trans ka2, le_rfl, by simpa only [IDX_W4_PREP_GE_INNER, IDX_W4_PREP_GE_NEXT] using pca2,
          ma2.trans ma1,
          (ra2 .x5 (by decide)).trans ((ra1 .x5 (by decide)).trans ((r7 .x5).trans ((hpres6 .x5 (by decide)).trans h5))),
          (ra2 .x6 (by decide)).trans ((ra1 .x6 (by decide)).trans ((r7 .x6).trans (hpres6 .x6 (by decide)))),
          (ra2 .x7 (by decide)).trans ((ra1 .x7 (by decide)).trans ((r7 .x7).trans ((hpres6 .x7 (by decide)).trans h7))),
          ?_, ?_,
          (ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans ((r7 .x29).trans ((hpres6 .x29 (by decide)).trans core.w3.reg29))),
          (ra2 .x30 (by decide)).trans ((ra1 .x30 (by decide)).trans ((r7 .x30).trans ((hpres6 .x30 (by decide)).trans core.w3.reg30)))⟩
        · rw [ra2_8, ra1 .x5 (by decide), r7 .x5, hpres6 .x5 (by decide), h5, MachineState.getReg_x0, BitVec.add_zero]
          exact congrArg (BitVec.ofNat 64) (by dsimp only [bestIdx']; rw [if_pos hb])
        · rw [ra2 .x9 (by decide), ra1_9, r7 .x11, h6_11, MachineState.getReg_x0, BitVec.add_zero]
          exact congrArg (BitVec.ofNat 64) (congrArg score (Fin.ext (by dsimp only [bestIdx']; rw [if_pos hb])))
      · have hnot_c : ¬ (s6.getReg .x11).toNat < (s6.getReg .x9).toNat := by
          rw [h6_11, h6_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscI64, Nat.mod_eq_of_lt hscB64]; exact hb
        rw [ite_eq_right hnot_c] at pc7
        exact ⟨s7, 0, Cps.refl _ _ _, by decide, pc7, rfl,
          (r7 .x5).trans ((hpres6 .x5 (by decide)).trans h5),
          (r7 .x6).trans (hpres6 .x6 (by decide)),
          (r7 .x7).trans ((hpres6 .x7 (by decide)).trans h7),
          by rw [r7 .x8, hpres6 .x8 (by decide), h8]; exact congrArg (BitVec.ofNat 64) (by dsimp only [bestIdx']; rw [if_neg hb]),
          by rw [r7 .x9, h6_9]; exact congrArg (BitVec.ofNat 64) (congrArg score (Fin.ext (by dsimp only [bestIdx']; rw [if_neg hb]))),
          (r7 .x29).trans ((hpres6 .x29 (by decide)).trans core.w3.reg29),
          (r7 .x30).trans ((hpres6 .x30 (by decide)).trans core.w3.reg30)⟩
    obtain ⟨sA, stA, kA, hstA, pcA, mA, hA_5, hA_6, hA_7, hA_8, hA_9, hA_29, hA_30⟩ := hToNext
    obtain ⟨sN1, kN1, pcN1, mN1, rN1_5, rN1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_NEXT; omega) .x5 .x5 (by decide) 1 (codeSlice_head n0) sA pcA
    obtain ⟨sN2, kN2, pcN2, mN2, rN2⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_GE_NEXT; omega) (by unfold IDX_W4_PREP_GE_INNER; omega) (codeSlice_head n1) sN1 pcN1
    have hmin' : ∀ u : Fin mStar, u.val < i + 1 → score ⟨bestIdx', hbest'⟩ ≤ score u := by
      intro u hu
      have hbest_eq : score ⟨bestIdx', hbest'⟩ = if better then score ⟨i, him⟩ else score ⟨bestIdx, hbest⟩ := by
        by_cases hb : better
        · rw [if_pos hb]; exact congrArg score (Fin.ext (by dsimp only [bestIdx']; rw [if_pos hb]))
        · rw [if_neg hb]; exact congrArg score (Fin.ext (by dsimp only [bestIdx']; rw [if_neg hb]))
      rw [hbest_eq]
      by_cases hui : u.val = i
      · have : u = ⟨i, him⟩ := Fin.ext hui; subst this
        by_cases hb : better
        · rw [if_pos hb]
        · rw [if_neg hb]; exact Nat.le_of_not_lt hb
      · have hp := hmin u (by omega)
        by_cases hb : better
        · rw [if_pos hb]; exact le_trans (Nat.le_of_lt hb) hp
        · rw [if_neg hb]; exact hp
    have hmN0 : sN2.mem = s.mem := mN2.trans (mN1.trans (mA.trans hm70))
    have coreN := core.of_w4_step ((rN2 .x29).trans ((rN1 .x29 (by decide)).trans hA_29))
      ((rN2 .x30).trans ((rN1 .x30 (by decide)).trans hA_30)) (CellControl64.of_memory hmN0) (core.realizes.of_mem_eq hmN0)
    obtain ⟨bestOut, hbOut, t, stR, hminOut, cR, hstR, pcR, mR, rR_8, rR_6, rR_7, coreR⟩ :=
      ih (i + 1) bestIdx' hbest' sN2 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words (by omega) hmin' pcN2
        (by rw [rN2 .x5, rN1_5, hA_5, bv_add_one])
        ((rN2 .x8).trans ((rN1 .x8 (by decide)).trans hA_8))
        ((rN2 .x9).trans ((rN1 .x9 (by decide)).trans hA_9))
        ((rN2 .x7).trans ((rN1 .x7 (by decide)).trans hA_7)) coreN hArr
    exact ⟨bestOut, hbOut, t, _, hminOut,
      ((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans kA).trans (kN1.trans kN2)).trans cR,
      by omega, pcR, mR.trans hmN0, rR_8,
      rR_6.trans ((rN2 .x6).trans ((rN1 .x6 (by decide)).trans hA_6)), rR_7, coreR⟩

theorem prep_ge_outer_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (pp : W4PrepParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (W : Nat → Nat) (hW_hi : ∀ u < mStar, W u < 2 ^ 47) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem : Nat) (eCur : Fin mStar → Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (∑ u : Fin mStar, eCur u) + rem = w4.eBits →
      (∀ i j : Fin mStar, 0 < eCur i → W i.val + 131072 * eCur i ≤ W j.val + 131072 * (eCur j + 1)) →
      s.pc = pcAt IDX_W4_PREP_GE_OUTER →
      s.getReg .x6 = BitVec.ofNat 64 rem →
      s.getReg .x7 = BitVec.ofNat 64 mStar →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ u : Fin mStar, w4Words ⟨.w4LogW, u.val⟩ = BitVec.ofNat 64 (W u.val) ∧
        w4Words ⟨.w4E, u.val⟩ = BitVec.ofNat 64 (eCur u)) →
      ∃ (eOut : Fin mStar → Nat) (t : State) (st : Nat) (w4Words' : W4Word → Word),
        (∑ u : Fin mStar, eOut u) = w4.eBits ∧
        (∀ i j : Fin mStar, 0 < eOut i → W i.val + 131072 * eOut i ≤ W j.val + 131072 * (eOut j + 1)) ∧
        Cps (w4Image w4 esc) regs4 s t st st ∧ st ≤ rem * (mStar * 35 + 64) + 4 ∧
        t.pc = pcAt IDX_W4_PREP_GE_DONE ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        (∀ w : W4Word, w.kind ≠ .w4E → w4Words' w = w4Words w) ∧
        (∀ u : Fin mStar, w4Words' ⟨.w4E, u.val⟩ = BitVec.ofNat 64 (eOut u)) := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLog := hs.w4Region_base_lt_44 .w4LogW
  have hvE := hs.w4Region_base_lt_44 .w4E
  have sl := w4Segs_PREP w4 esc hw3
  have ho := sl.seg_PREP_GE_OUTER; unfold segW4_PREP_GE_OUTER at ho
  obtain ⟨o0, h⟩ := codeSlice_w4Seq_cons ho; obtain ⟨o1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨o2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨o3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨o4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨o5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨o6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨o7, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, Nat.add_assoc] at o1 o2 o3 o4 o5 o6 o7
  have hu := sl.seg_PREP_GE_UPD; unfold segW4_PREP_GE_UPD at hu
  obtain ⟨u0, h⟩ := codeSlice_w4Seq_cons hu; obtain ⟨u1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨u2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨u3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨u4, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, len_w4SdArr, Nat.add_assoc] at u1 u2 u3 u4
  induction rem with
  | zero =>
    intro eCur s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hinv hpc h6 _ core hArr
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bne_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GE_OUTER; omega) (by unfold IDX_W4_PREP_GE_DONE; omega)
      .x6 .x0 (codeSlice_head o0) (codeSlice_head (codeSlice_tail o0)) s hpc
    have heq0 : s.getReg .x6 = s.getReg .x0 := by rw [h6, MachineState.getReg_x0]
    rw [ite_eq_right (not_not.mpr heq0)] at pc1
    exact ⟨eCur, s1, bs1, w4Words, by omega, hinv, k1, by omega, pc1,
      core.of_w4_step ((r1 .x29).trans core.w3.reg29) ((r1 .x30).trans core.w3.reg30)
        (CellControl64.of_memory m1) (core.realizes.of_mem_eq m1),
      fun _ _ => rfl, fun u => (hArr u).2⟩
  | succ rem' ih =>
    intro eCur s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hinv hpc h6 h7 core hArr
    have he_le : ∀ u : Fin mStar, eCur u ≤ 384 := fun u => by
      have h1 : eCur u ≤ ∑ v : Fin mStar, eCur v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have := pp.heBits_le; omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bne_jal (regions := regs4)
      (by unfold IDX_W4_PREP_GE_OUTER; omega) (by unfold IDX_W4_PREP_GE_DONE; omega)
      .x6 .x0 (codeSlice_head o0) (codeSlice_head (codeSlice_tail o0)) s hpc
    have hne0 : s.getReg .x6 ≠ s.getReg .x0 := by
      rw [h6, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; have := pp.heBits_le; omega
    rw [ite_eq_left hne0] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_8, r2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_OUTER; omega) .x8 .x0 (by decide) 0 (codeSlice_head o1) s1 pc1
    have h2_8 : s2.getReg .x8 = BitVec.ofNat 64 0 := by rw [r2_8, MachineState.getReg_x0]; decide
    have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r2 .x29 (by decide)).trans ((r1 .x29).trans core.w3.reg29)
    have ho2' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GE_OUTER + (0 + (1 + (1 + 1)))) (w4LdArr .x9 .x8 (W4WordKind.w4LogW.toRegion.base w4)) := o2
    obtain ⟨s3, k3, pc3, m3, r3_9, r3⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GE_OUTER; omega)
      .x9 .x8 (by decide) (by decide) .w4LogW (by change 0 < w4.bkzCfg.maxDim + 1; omega) hvLog (by decide)
      ho2' s2 pc2 h2_29 h2_8 (core.realizes.of_mem_eq (m2.trans m1)) hacc
    have ho3' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GE_OUTER + (0 + (1 + (1 + (0 + (1 + 11)))))) (w4LdArr .x10 .x8 (W4WordKind.w4E.toRegion.base w4)) := o3
    obtain ⟨s4, k4, pc4, m4, r4_10, r4⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GE_OUTER; omega)
      .x10 .x8 (by decide) (by decide) .w4E (by change 0 < w4.bkzCfg.maxDim; omega) hvE (by decide)
      ho3' s3 pc3 ((r3 .x29 (by decide) (by decide) (by decide)).trans h2_29) ((r3 .x8 (by decide) (by decide) (by decide)).trans h2_8)
      (core.realizes.of_mem_eq (m3.trans (m2.trans m1))) hacc
    obtain ⟨s5, k5, pc5, m5, r5_10, r5⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_OUTER; omega) .x10 .x10 (by decide) 1 (codeSlice_head o4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_10, r6⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_PREP_GE_OUTER; omega) .x10 .x10 (by decide) 17#6 (codeSlice_head o5) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7_9, r7⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_GE_OUTER; omega) .x9 .x9 .x10 (by decide) (codeSlice_head o6) s6 pc6
    obtain ⟨s8, k8, pc8, m8, r8_5, r8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_OUTER; omega) .x5 .x0 (by decide) 1 (codeSlice_head o7) s7 pc7
    have hm80 : s8.mem = s.mem := m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))))
    have hpres8 : ∀ reg, reg ∉ [.x5, .x8, .x9, .x10, .x16, .x31] → s8.getReg reg = s.getReg reg := fun reg hreg =>
      (r8 reg (fun h => hreg (by simp [h]))).trans ((r7 reg (fun h => hreg (by simp [h]))).trans
        ((r6 reg (fun h => hreg (by simp [h]))).trans ((r5 reg (fun h => hreg (by simp [h]))).trans
          ((r4 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
            ((r3 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))).trans
              ((r2 reg (fun h => hreg (by simp [h]))).trans (r1 reg)))))))
    have h8_9 : s8.getReg .x9 = BitVec.ofNat 64 (W 0 + 131072 * (eCur ⟨0, hm1⟩ + 1)) := by
      have he0 := he_le ⟨0, hm1⟩
      rw [r8 .x9 (by decide), r7_9, r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide) (by decide) (by decide), r3_9, (hArr ⟨0, hm1⟩).1,
        r6_10, r5_10, r4_10, (hArr ⟨0, hm1⟩).2, bv_add_one, bv_shl17_ofNat (by omega), ← BitVec.ofNat_add]
    have h8_8 : s8.getReg .x8 = BitVec.ofNat 64 0 :=
      (r8 .x8 (by decide)).trans ((r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans ((r4 .x8 (by decide) (by decide) (by decide)).trans ((r3 .x8 (by decide) (by decide) (by decide)).trans h2_8)))))
    have core8 := core.of_w4_step ((hpres8 .x29 (by decide)).trans core.w3.reg29) ((hpres8 .x30 (by decide)).trans core.w3.reg30)
      (CellControl64.of_memory hm80) (core.realizes.of_mem_eq hm80)
    obtain ⟨bestIdx, hbest, s9, st9, hmin, k9, hst9, pc9, m9, h9_8, h9_6, h9_7, core9⟩ :=
      prep_ge_inner_at hs hkp hp mStar hm1 hmk W eCur hW_hi he_le (mStar - 1) 1 0 hm1 s8
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words (by omega)
        (fun u hu => by have : u = ⟨0, hm1⟩ := Fin.ext (Nat.lt_one_iff.mp hu); subst this; exact le_rfl)
        (by simpa only [IDX_W4_PREP_GE_OUTER, IDX_W4_PREP_GE_INNER] using pc8)
        (by rw [r8_5, MachineState.getReg_x0]; decide) h8_8 h8_9 ((hpres8 .x7 (by decide)).trans h7) core8 hArr
    have hu0' : CodeSlice (w4Image w4 esc) IDX_W4_PREP_GE_UPD (w4LdArr .x10 .x8 (W4WordKind.w4E.toRegion.base w4)) := u0
    obtain ⟨s10, k10, pc10, m10, r10_10, r10⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GE_UPD; omega)
      .x10 .x8 (by decide) (by decide) .w4E (by change bestIdx < w4.bkzCfg.maxDim; omega) hvE (by omega)
      hu0' s9 pc9 core9.w3.reg29 h9_8 core9.realizes hacc
    obtain ⟨s11, k11, pc11, m11, r11_10, r11⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_UPD; omega) .x10 .x10 (by decide) 1 (codeSlice_head u1) s10 pc10
    have h11_10 : s11.getReg .x10 = BitVec.ofNat 64 (eCur ⟨bestIdx, hbest⟩ + 1) := by
      rw [r11_10, r10_10, (hArr ⟨bestIdx, hbest⟩).2, bv_add_one]
    have hu2' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_GE_UPD + (11 + 1)) (w4SdArr .x10 .x8 (W4WordKind.w4E.toRegion.base w4)) := u2
    obtain ⟨s12, k12, pc12, hr12, cf12, r12⟩ := ex_w4_sd_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_GE_UPD; omega)
      .x10 .x8 (by decide) (by decide) (by decide) .w4E (by change bestIdx < w4.bkzCfg.maxDim; omega) hvE (by omega)
      hu2' s11 pc11 ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide) (by decide) (by decide)).trans core9.w3.reg29))
      ((r11 .x8 (by decide)).trans ((r10 .x8 (by decide) (by decide) (by decide)).trans h9_8))
      (core9.realizes.of_mem_eq (m11.trans m10)) hacc
    obtain ⟨s13, k13, pc13, m13, r13_6, r13⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_UPD; omega) .x6 .x6 (by decide) (-1) (codeSlice_head u3) s12 pc12
    obtain ⟨s14, k14, pc14, m14, r14⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_GE_UPD; omega) (by unfold IDX_W4_PREP_GE_OUTER; omega) (codeSlice_head u4) s13 pc13
    have h14_6 : s14.getReg .x6 = BitVec.ofNat 64 rem' := by
      rw [r14 .x6, r13_6, r12 .x6 (by decide) (by decide), r11 .x6 (by decide), r10 .x6 (by decide) (by decide) (by decide),
        h9_6, hpres8 .x6 (by decide), h6, bv_sub_one (by omega) (by have := pp.heBits_le; omega)]; simp
    have h14_7 : s14.getReg .x7 = BitVec.ofNat 64 mStar :=
      (r14 .x7).trans ((r13 .x7 (by decide)).trans ((r12 .x7 (by decide) (by decide)).trans ((r11 .x7 (by decide)).trans ((r10 .x7 (by decide) (by decide) (by decide)).trans h9_7))))
    have hcf14 : ControlFrame s s14 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun (m14.trans m13) _).trans ((cf12 slot hsl).trans (congrFun ((m11.trans m10).trans (m9.trans hm80)) _))
    have core14 := core.of_w4_step
      ((r14 .x29).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide) (by decide)).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide) (by decide) (by decide)).trans core9.w3.reg29)))))
      ((r14 .x30).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide) (by decide)).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide) (by decide) (by decide)).trans core9.w3.reg30)))))
      hcf14 (hr12.of_mem_eq (m14.trans m13))
    let eNext : Fin mStar → Nat := fun u => if u = ⟨bestIdx, hbest⟩ then eCur u + 1 else eCur u
    have hsumNext : (∑ u : Fin mStar, eNext u) = (∑ u : Fin mStar, eCur u) + 1 := by
      have hsub := Finset.add_sum_erase Finset.univ eNext (Finset.mem_univ ⟨bestIdx, hbest⟩)
      have hsub0 := Finset.add_sum_erase Finset.univ eCur (Finset.mem_univ ⟨bestIdx, hbest⟩)
      have heq : (∑ u ∈ Finset.univ.erase ⟨bestIdx, hbest⟩, eNext u) =
          ∑ u ∈ Finset.univ.erase ⟨bestIdx, hbest⟩, eCur u :=
        Finset.sum_congr rfl fun u hu => by simp [eNext, (Finset.mem_erase.mp hu).1]
      have hb : eNext ⟨bestIdx, hbest⟩ = eCur ⟨bestIdx, hbest⟩ + 1 := by simp [eNext]
      omega
    have hinvNext : ∀ i j : Fin mStar, 0 < eNext i → W i.val + 131072 * eNext i ≤ W j.val + 131072 * (eNext j + 1) := by
      intro i j hei
      have hjge : W j.val + 131072 * (eCur j + 1) ≤ W j.val + 131072 * (eNext j + 1) := by
        dsimp only [eNext]; split_ifs <;> omega
      by_cases hib : i = ⟨bestIdx, hbest⟩
      · subst hib; have : eNext ⟨bestIdx, hbest⟩ = eCur ⟨bestIdx, hbest⟩ + 1 := by simp [eNext]
        rw [this]; exact le_trans (hmin j) hjge
      · have he' : eNext i = eCur i := by simp [eNext, hib]
        rw [he'] at hei ⊢; exact le_trans (hinv i j hei) hjge
    obtain ⟨eOut, t, stR, w4W', hsumOut, hinvOut, cR, hstR, pcR, coreR, hWothR, hEOut⟩ :=
      ih eNext s14 live w3Live w4Live cells w3Cells w4Cells words w3Words _ (by omega) hinvNext pc14 h14_6 h14_7 core14
        (fun u => by
          by_cases hu : u = ⟨bestIdx, hbest⟩
          · subst hu; simp [eNext, h11_10, (hArr ⟨bestIdx, hbest⟩).1]
          · have hne : (⟨.w4E, u.val⟩ : W4Word) ≠ ⟨.w4E, bestIdx⟩ := fun h => hu (Fin.ext (by cases h; rfl))
            simp [eNext, hu, hne, (hArr u).1, (hArr u).2])
    refine ⟨eOut, t, _, w4W', hsumOut, hinvOut,
      (((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans k12).trans k13).trans k14).trans cR,
      ?_, pcR, coreR,
      fun w hw => (hWothR w hw).trans (by simp [show w ≠ ⟨.w4E, bestIdx⟩ from fun h => hw (by rw [h])]), hEOut⟩
    have hm1' : (mStar - 1) * 35 ≤ mStar * 35 := Nat.mul_le_mul_right 35 (by omega)
    have hmul : (rem' + 1) * (mStar * 35 + 64) = rem' * (mStar * 35 + 64) + (mStar * 35 + 64) := by ring
    omega

/-! ## Section 5: `PREP_HALF_*` & `PREP_MU_*` (`w4Work[14..15]` + `w4MuTilde`) Execution -/

private theorem prep_half_loop_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (pp : W4PrepParams w4 esc)
    (acc : W4Access w4 (w4Image w4 esc) regions heap) :
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 15⟩
    ∀ (rem i : Nat) (s : State),
      i + rem = w4.wMuDigits - 1 →
      s.pc = pcAt IDX_W4_PREP_HALF_LOOP →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x6 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 (w4.wMuDigits - 1) →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 7 + 2 ∧
        t.pc = pcAt IDX_W4_PREP_HALF_TOP ∧
        (∀ j, i ≤ j → j < w4.wMuDigits - 1 → t.getMem (atOffset (dstC.pointer w4 heap) j) = 0#64) ∧
        (∀ addr, (∀ j, i ≤ j → j < w4.wMuDigits - 1 → addr ≠ atOffset (dstC.pointer w4 heap) j) →
          t.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x6, .x8] → t.getReg r = s.getReg r) := by
  intro dstC rem
  have hseg := (w4Segs_PREP w4 esc hw3).seg_PREP_HALF_LOOP; unfold segW4_PREP_HALF_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5
  have hcap : w4.wMuDigits - 1 < dstC.capacity w4 := by
    have := pp.hwMu_cap; change w4.wMuDigits - 1 < w4.w4WorkCap; omega
  induction rem with
  | zero =>
    intro i s hsum hpc h20 h6 h7
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_PREP_HALF_LOOP; omega) (by unfold IDX_W4_PREP_HALF_TOP; omega)
      .x6 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnotlt : ¬ (s.getReg .x6).toNat < (s.getReg .x7).toNat := by
      have := pp.hwMu_le; rw [h6, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    exact ⟨s1, bs1, k1, by omega, pc1, fun _ h1 h2 => by omega, fun addr _ => congrFun m1 addr, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro i s hsum hpc h20 h6 h7
    have hilt : i < w4.wMuDigits - 1 := by omega
    have hmu64 := pp.hwMu_le
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_PREP_HALF_LOOP; omega) (by unfold IDX_W4_PREP_HALF_TOP; omega)
      .x6 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x6).toNat < (s.getReg .x7).toNat := by
      rw [h6, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hilt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_8, r2⟩ := ex_slli (regions := regions) (by unfold IDX_W4_PREP_HALF_LOOP; omega) .x8 .x6 (by decide) 3#6 (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_8, r3⟩ := ex_add (regions := regions) (by unfold IDX_W4_PREP_HALF_LOOP; omega) .x8 .x20 .x8 (by decide) (codeSlice_head c2) s2 pc2
    have h3_8 : s3.getReg .x8 = atOffset (dstC.pointer w4 heap) i := by
      rw [r3_8, r2 .x20 (by decide), r1 .x20, h20, r2_8, r1 .x6, h6]
      change dstC.pointer w4 heap + (BitVec.ofNat 64 i <<< (3 : BitVec 6).toNat) = dstC.pointer w4 heap + BitVec.ofNat 64 (8 * i)
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show (3 : BitVec 6).toNat = 3 by decide, show 2 ^ 3 = 8 by decide]; omega
    have hval3 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s3.getReg .x8 + signExtend12 0) := by
      rw [h3_8, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
      exact acc.w4AnyCell_digit dstC (by change 15 < 16; decide) i (by omega)
    obtain ⟨s4, k4, pc4, m4_eq, m4_oth, r4⟩ := ex_store_mem (regions := regions) (by unfold IDX_W4_PREP_HALF_LOOP; omega) .x8 .x0 0 (codeSlice_head c3) s3 pc3 hval3
    obtain ⟨s5, k5, pc5, m5, r5_6, r5⟩ := ex_addi (regions := regions) (by unfold IDX_W4_PREP_HALF_LOOP; omega) .x6 .x6 (by decide) 1 (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_PREP_HALF_LOOP; omega) (by unfold IDX_W4_PREP_HALF_LOOP; omega) (codeSlice_head c5) s5 pc5
    have hpres6 : ∀ r, r ∉ [.x6, .x8] → s6.getReg r = s.getReg r := fun r hr =>
      (r6 r).trans ((r5 r (fun h => hr (by simp [h]))).trans ((r4 r).trans ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r)))))
    obtain ⟨t, stR, cR, hstR, pcR, hZ, hOth, rR⟩ :=
      ih (i + 1) s6 (by omega) pc6 ((hpres6 .x20 (by decide)).trans h20)
        (by rw [r6 .x6, r5_6, r4 .x6, r3 .x6 (by decide), r2 .x6 (by decide), r1 .x6, h6, bv_add_one])
        ((hpres6 .x7 (by decide)).trans h7)
    have hm64 : s6.mem = s4.mem := m6.trans m5
    have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
    have haddr4 : s3.getReg .x8 + signExtend12 0 = atOffset (dstC.pointer w4 heap) i := by
      rw [h3_8, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    refine ⟨t, _, (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans cR, by omega, pcR, ?_, ?_, fun r hr => (rR r hr).trans (hpres6 r hr)⟩
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        have hne : ∀ u, j + 1 ≤ u → u < w4.wMuDigits - 1 → atOffset (dstC.pointer w4 heap) j ≠ atOffset (dstC.pointer w4 heap) u := by
          intro u hu1 hu2
          rw [dstC.word_digit, dstC.word_digit]
          have h1 := dstC.word_nat w4 heap (by change 15 < 16; decide) acc.space (j + 2) (by omega)
          have h2 := dstC.word_nat w4 heap (by change 15 < 16; decide) acc.space (u + 2) (by omega)
          intro heq; have := congrArg BitVec.toNat heq; omega
        rw [hOth _ hne, show s6.getMem _ = s4.getMem _ from congrFun hm64 _, ← haddr4, m4_eq, MachineState.getReg_x0]
      · exact hZ j (by omega) hj2
    · intro addr had
      rw [hOth addr (fun j hj1 hj2 => had j (by omega) hj2), show s6.getMem addr = s4.getMem addr from congrFun hm64 _,
        m4_oth addr (by rw [haddr4]; exact had i le_rfl hilt), show s3.getMem addr = s.getMem addr from congrFun hm30 _]

theorem prep_half_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (pp : W4PrepParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_PREP_GE_DONE) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∃ t st w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ 7 * w4.wMuDigits + 60 ∧
      t.pc = pcAt IDX_W4_PREP_MU_J_LOOP ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      w4Live' ⟨.w4Work, 14⟩ ∧ w4Cells' ⟨.w4Work, 14⟩ = 1 ∧
      w4Live' ⟨.w4Work, 15⟩ ∧ w4Cells' ⟨.w4Work, 15⟩ = (2 : Int) ^ (32 * w4.wMuDigits - 1) ∧
      (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 1⟩ → w4Words' w = w4Words w) ∧
      w4Words' ⟨.w4ZRaw, 1⟩ = 1#64 := by
  intro regs4
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hWb := w4Work_base16_lt_44 hs
  have hmu1 := pp.hwMu1; have hmu64 := pp.hwMu_le; have hmuCap := pp.hwMu_cap
  have hvZ1 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have sl := w4Segs_PREP w4 esc hw3
  have hd := sl.seg_PREP_GE_DONE; unfold segW4_PREP_GE_DONE at hd
  obtain ⟨d0, h⟩ := codeSlice_w4Seq_cons hd; obtain ⟨d1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d8, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadCellPtrConst, len_loadConst5, Nat.add_assoc] at d1 d2 d3 d4 d5 d6 d7 d8
  have ht := sl.seg_PREP_HALF_TOP; unfold segW4_PREP_HALF_TOP at ht
  obtain ⟨t0, h⟩ := codeSlice_w4Seq_cons ht; obtain ⟨t1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨t2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨t3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨t4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨t5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨t6, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4SdConst, Nat.add_assoc] at t1 t2 t3 t4 t5 t6
  -- Step 1: `w4Work[14] := 1` via `w4_call_set_small`
  have hW14b : W4Region.w4Work.base w4 + W4Region.w4Work.stride w4 * 14 + 16 < 2 ^ 44 := by
    have hlim := hs.region_limit_lt_44 .w4Work (by decide)
    have hsz : W4Region.w4Work.size w4 = W4Region.w4Work.stride w4 * 16 := rfl
    have hst : W4Region.w4Work.stride w4 = 16 + 8 * w4.w4WorkCap := rfl
    have hwpos := hs.w4_workCap_pos
    unfold W4Region.limit at hlim; rw [hsz] at hlim; omega
  have hW15b : W4Region.w4Work.base w4 + W4Region.w4Work.stride w4 * 15 + 16 < 2 ^ 44 := by
    have hlim := hs.region_limit_lt_44 .w4Work (by decide)
    have hsz : W4Region.w4Work.size w4 = W4Region.w4Work.stride w4 * 16 := rfl
    have hst : W4Region.w4Work.stride w4 = 16 + 8 * w4.w4WorkCap := rfl
    have hwpos := hs.w4_workCap_pos
    unfold W4Region.limit at hlim; rw [hsz] at hlim; omega
  obtain ⟨s1, k1, pc1, m1, r1_20, r1⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_PREP_GE_DONE; omega)
    .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 14 (by omega) d0 s0 hpc0 core0.w3.reg29
  obtain ⟨s2, k2, pc2, m2, r2_10, r2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_DONE; omega) .x10 .x0 (by decide) 1 (codeSlice_head d1) s1 pc1
  let c14 : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 14⟩
  have h2_20 : s2.getReg .x20 = c14.pointer w4 (bkzHeap p k a b) := (r2 .x20 (by decide)).trans (r1_20.trans (w4Work_ptr_eq w4 _ 14))
  have h2_10 : s2.getReg .x10 = 1#64 := by rw [r2_10, MachineState.getReg_x0]; decide
  obtain ⟨s3, cr3, _⟩ := w4_call_set_small (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
    hs.w4_workCap_pos w4.bkzCfg.capC_pos (by unfold IDX_W4_PREP_GE_DONE; omega)
    (codeSlice_head d2) s2 pc2 (core0.realizes.of_mem_eq (m2.trans m1)) hacc c14 (by change 14 < 16; decide) h2_20 (by rw [h2_10]; decide)
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (cr3.registers .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29))
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
    (cr3.registers .x30 (by decide)).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans core0.w3.reg30))
  -- Step 2: write `w4Work[15] := 2^{32*wMuDigits - 1}`
  obtain ⟨s4, k4, pc4, m4, r4_20, r4⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_PREP_GE_DONE; omega)
    .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 15 (by omega) d3
    s3 (by rw [cr3.pc]; exact congrArg pcAt (by omega)) h3_29
  obtain ⟨s5, k5, pc5, m5, r5_5, r5⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_PREP_GE_DONE; omega) .x5 (by decide) w4.wMuDigits (by omega) d4 s4 pc4
  let c15 : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 15⟩
  have h5_20 : s5.getReg .x20 = c15.pointer w4 (bkzHeap p k a b) := (r5 .x20 (by decide)).trans (r4_20.trans (w4Work_ptr_eq w4 _ 15))
  have hm16 : c15.pointer w4 (bkzHeap p k a b) + signExtend12 (-16) = c15.pointer w4 (bkzHeap p k a b) - 16 := by
    rw [show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ _).symm
  have hm8 : c15.pointer w4 (bkzHeap p k a b) + signExtend12 (-8) = c15.pointer w4 (bkzHeap p k a b) - 8 := by
    rw [show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ _).symm
  obtain ⟨s6, k6, pc6, m6_eq, m6_oth, r6⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_PREP_GE_DONE; omega)
    .x20 .x5 (-16) (codeSlice_head d5) s5 pc5 (by rw [h5_20, hm16]; exact hacc.w4AnyCell_length c15 (by change 15 < 16; decide))
  obtain ⟨s7, k7, pc7, m7_eq, m7_oth, r7⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_PREP_GE_DONE; omega)
    .x20 .x0 (-8) (codeSlice_head d6) s6 pc6 (by rw [r6 .x20, h5_20, hm8]; exact hacc.w4AnyCell_sign c15 (by change 15 < 16; decide))
  obtain ⟨s8, k8, pc8, m8, r8_6, r8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_DONE; omega) .x6 .x0 (by decide) 0 (codeSlice_head d7) s7 pc7
  obtain ⟨s9, k9, pc9, m9, r9_7, r9⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_GE_DONE; omega) .x7 .x5 (by decide) (-1) (codeSlice_head d8) s8 pc8
  have h9_20 : s9.getReg .x20 = c15.pointer w4 (bkzHeap p k a b) := (r9 .x20 (by decide)).trans ((r8 .x20 (by decide)).trans ((r7 .x20).trans ((r6 .x20).trans h5_20)))
  have h9_6 : s9.getReg .x6 = BitVec.ofNat 64 0 := by rw [r9 .x6 (by decide), r8_6, MachineState.getReg_x0]; decide
  have h9_7 : s9.getReg .x7 = BitVec.ofNat 64 (w4.wMuDigits - 1) := by
    rw [r9_7, r8 .x5 (by decide), r7 .x5, r6 .x5, r5_5, bv_sub_one hmu1 (by omega)]
  obtain ⟨s10, st10, k10, hst10, pc10, h10_Z, h10_Oth, r10⟩ :=
    prep_half_loop_at hw3 pp hacc (w4.wMuDigits - 1) 0 s9 (Nat.zero_add _)
      (by simpa only [IDX_W4_PREP_GE_DONE, IDX_W4_PREP_HALF_LOOP] using pc9) h9_20 h9_6 h9_7
  -- Execute `HALF_TOP`: store `2^31` at digit `wMuDigits - 1`
  obtain ⟨s11, k11, pc11, m11, r11_8, r11⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_PREP_HALF_TOP; omega) .x8 .x7 (by decide) 3#6 (codeSlice_head t0) s10 pc10
  obtain ⟨s12, k12, pc12, m12, r12_8, r12⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_HALF_TOP; omega) .x8 .x20 .x8 (by decide) (codeSlice_head t1) s11 pc11
  obtain ⟨s13, k13, pc13, m13, r13_9, r13⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_HALF_TOP; omega) .x9 .x0 (by decide) 1 (codeSlice_head t2) s12 pc12
  obtain ⟨s14, k14, pc14, m14, r14_9, r14⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_PREP_HALF_TOP; omega) .x9 .x9 (by decide) 31#6 (codeSlice_head t3) s13 pc13
  have h14_8 : s14.getReg .x8 = atOffset (c15.pointer w4 (bkzHeap p k a b)) (w4.wMuDigits - 1) := by
    rw [r14 .x8 (by decide), r13 .x8 (by decide), r12_8, r11 .x20 (by decide), r10 .x20 (by decide), h9_20,
      r11_8, r10 .x7 (by decide), h9_7]
    exact congrArg (c15.pointer w4 (bkzHeap p k a b) + ·) (by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show 2 ^ (3 % 2 ^ 6) = 8 by decide]; omega)
  have h14_9 : s14.getReg .x9 = BitVec.ofNat 64 (2 ^ 31) := by rw [r14_9, r13_9, MachineState.getReg_x0]; decide
  have hval14 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regs4 (s14.getReg .x8 + signExtend12 0) := by
    rw [h14_8, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    exact hacc.w4AnyCell_digit c15 (by change 15 < 16; decide) (w4.wMuDigits - 1) (by change w4.wMuDigits - 1 < w4.w4WorkCap; omega)
  obtain ⟨s15, k15, pc15, m15_eq, m15_oth, r15⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_PREP_HALF_TOP; omega) .x8 .x9 0 (codeSlice_head t4) s14 pc14 hval14
  -- Establish `W4Realizes` for `s15` via `of_outside_w4AnyCell`!
  have h15_frame : ∀ addr, (∀ i < c15.capacity w4, addr ≠ atOffset (c15.pointer w4 (bkzHeap p k a b)) i) →
      addr ≠ c15.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ c15.pointer w4 (bkzHeap p k a b) - 8 →
      s15.getMem addr = s3.getMem addr := by
    intro addr hd hl hsgn
    have h15' : s15.getMem addr = s14.getMem addr := m15_oth addr (by
      rw [h14_8, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
      exact hd (w4.wMuDigits - 1) (by change w4.wMuDigits - 1 < w4.w4WorkCap; omega))
    have h14' : s14.getMem addr = s10.getMem addr := congrFun (m14.trans (m13.trans (m12.trans m11))) addr
    have h10' : s10.getMem addr = s9.getMem addr := h10_Oth addr (fun j _ hj => hd j (by change j < w4.w4WorkCap; omega))
    have h9' : s9.getMem addr = s7.getMem addr := congrFun (m9.trans m8) addr
    have h7' : s7.getMem addr = s6.getMem addr := m7_oth addr (by rw [r6 .x20, h5_20, hm8]; exact hsgn)
    have h6' : s6.getMem addr = s5.getMem addr := m6_oth addr (by rw [h5_20, hm16]; exact hl)
    have h5' : s5.getMem addr = s3.getMem addr := congrFun (m5.trans m4) addr
    rw [h15', h14', h10', h9', h7', h6', h5']
  have h15_len : s15.getMem (c15.pointer w4 (bkzHeap p k a b) - 16) = BitVec.ofNat 64 w4.wMuDigits := by
    have hne_d : ∀ j < w4.wMuDigits, c15.pointer w4 (bkzHeap p k a b) - 16 ≠ atOffset (c15.pointer w4 (bkzHeap p k a b)) j := fun j hj => by
      rw [← c15.length_address, c15.word_digit]
      have h1 := c15.word_nat w4 (bkzHeap p k a b) (by change 15 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
      have h2 := c15.word_nat w4 (bkzHeap p k a b) (by change 15 < 16; decide) hacc.space (j + 2) (by change j + 2 < w4.w4WorkCap + 2; omega)
      intro heq; have := congrArg BitVec.toNat heq; omega
    have hne_s : c15.pointer w4 (bkzHeap p k a b) - 16 ≠ c15.pointer w4 (bkzHeap p k a b) - 8 := by
      rw [← c15.length_address, ← c15.sign_address]
      have h1 := c15.word_nat w4 (bkzHeap p k a b) (by change 15 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
      have h2 := c15.word_nat w4 (bkzHeap p k a b) (by change 15 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
      intro heq; have := congrArg BitVec.toNat heq; omega
    have hm14_10 : ∀ a, s14.getMem a = s10.getMem a := fun a => congrFun (m14.trans (m13.trans (m12.trans m11))) a
    have hm9_7 : ∀ a, s9.getMem a = s7.getMem a := fun a => congrFun (m9.trans m8) a
    rw [m15_oth _ (by rw [h14_8, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; exact hne_d _ (by omega)),
      hm14_10, h10_Oth _ (fun j _ hj => hne_d j (by omega)),
      hm9_7, m7_oth _ (by rw [r6 .x20, h5_20, hm8]; exact hne_s), ← hm16, ← h5_20, m6_eq, r5_5]
  have h15_sgn : s15.getMem (c15.pointer w4 (bkzHeap p k a b) - 8) = 0#64 := by
    have hne_d : ∀ j < w4.wMuDigits, c15.pointer w4 (bkzHeap p k a b) - 8 ≠ atOffset (c15.pointer w4 (bkzHeap p k a b)) j := fun j hj => by
      rw [← c15.sign_address, c15.word_digit]
      have h1 := c15.word_nat w4 (bkzHeap p k a b) (by change 15 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
      have h2 := c15.word_nat w4 (bkzHeap p k a b) (by change 15 < 16; decide) hacc.space (j + 2) (by change j + 2 < w4.w4WorkCap + 2; omega)
      intro heq; have := congrArg BitVec.toNat heq; omega
    have hm14_10 : ∀ a, s14.getMem a = s10.getMem a := fun a => congrFun (m14.trans (m13.trans (m12.trans m11))) a
    have hm9_7 : ∀ a, s9.getMem a = s7.getMem a := fun a => congrFun (m9.trans m8) a
    rw [m15_oth _ (by rw [h14_8, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; exact hne_d _ (by omega)),
      hm14_10, h10_Oth _ (fun j _ hj => hne_d j (by omega)),
      hm9_7, ← hm8, ← h5_20, ← r6 .x20, m7_eq, MachineState.getReg_x0]
  have h15_words : Digit32Cell.words s15 (c15.pointer w4 (bkzHeap p k a b)) =
      List.replicate (w4.wMuDigits - 1) (0#64) ++ [BitVec.ofNat 64 (2 ^ 31)] := by
    unfold Digit32Cell.words Digit32Cell.usedLength
    rw [h15_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [readWords_eq_ofFn s15 _ w4.wMuDigits (fun j => if j = w4.wMuDigits - 1 then BitVec.ofNat 64 (2 ^ 31) else 0#64)]
    · apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.length_map, List.length_range] at hj1
        rw [List.getElem_map, List.getElem_range]
        by_cases htop : j = w4.wMuDigits - 1
        · subst htop; rw [ite_eq_left rfl, List.getElem_append_right (by simp)]
          simp
        · rw [ite_eq_right htop, List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · intro j hj
      by_cases htop : j = w4.wMuDigits - 1
      · subst htop; rw [ite_eq_left rfl]
        have : atOffset (c15.pointer w4 (bkzHeap p k a b)) (w4.wMuDigits - 1) = s14.getReg .x8 + signExtend12 0 := by
          rw [h14_8, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
        rw [this, m15_eq, h14_9]
      · rw [ite_eq_right htop]
        have hne : atOffset (c15.pointer w4 (bkzHeap p k a b)) j ≠ s14.getReg .x8 + signExtend12 0 := by
          rw [h14_8, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero, c15.word_digit, c15.word_digit]
          have h1 := c15.word_nat w4 (bkzHeap p k a b) (by change 15 < 16; decide) hacc.space (j + 2) (by change j + 2 < w4.w4WorkCap + 2; omega)
          have h2 := c15.word_nat w4 (bkzHeap p k a b) (by change 15 < 16; decide) hacc.space (w4.wMuDigits - 1 + 2) (by change w4.wMuDigits - 1 + 2 < w4.w4WorkCap + 2; omega)
          intro heq; have := congrArg BitVec.toNat heq; omega
        have hm14_10 : ∀ a, s14.getMem a = s10.getMem a := fun a => congrFun (m14.trans (m13.trans (m12.trans m11))) a
        rw [m15_oth _ hne, hm14_10, h10_Z j (Nat.zero_le _) (by omega)]
  have h15_valid : Digit32Cell.Valid s15 (c15.pointer w4 (bkzHeap p k a b)) (c15.capacity w4) := by
    have hused : Digit32Cell.usedLength s15 (c15.pointer w4 (bkzHeap p k a b)) = w4.wMuDigits := by
      unfold Digit32Cell.usedLength; rw [h15_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by rw [hused]; omega, by rw [hused]; change w4.wMuDigits ≤ w4.w4WorkCap; omega, ?_, ?_, Or.inl (by simpa using h15_sgn)⟩
    · rw [h15_words]; intro w hw
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hw
      rcases hw with ⟨_, rfl⟩ | rfl <;> (unfold Digit32.Digit; decide)
    · rw [h15_words]; right
      exact ⟨by simp, by rw [List.getLast?_append_of_ne_nil _ (by simp)]; decide⟩
  have h15_val : Digit32Cell.value s15 (c15.pointer w4 (bkzHeap p k a b)) = (2 : Int) ^ (32 * w4.wMuDigits - 1) := by
    unfold Digit32Cell.value Digit32Cell.signedValue
    have h15_s : Digit32Cell.sign s15 (c15.pointer w4 (bkzHeap p k a b)) = false := by
      unfold Digit32Cell.sign; rw [h15_sgn]; decide
    rw [h15_s]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h15_words, digit32_value_replicate_zero_append]
    simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat,
      show 2 ^ 31 % 2 ^ 64 = 2 ^ 31 by norm_num]
    have : 2 ^ 31 * 2 ^ (32 * (w4.wMuDigits - 1)) = 2 ^ (32 * w4.wMuDigits - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    exact_mod_cast this
  have hreal15 := cr3.realizes.of_outside_w4AnyCell hacc.space c15 (by change 15 < 16; decide)
    ((2 : Int) ^ (32 * w4.wMuDigits - 1)) h15_valid h15_val h15_frame
  have hcf15_3 : ControlFrame s3 s15 (bkzHeap p k a b) :=
    controlFrame_of_outside_w4AnyCell hacc.space c15 (by change 15 < 16; decide) h15_frame
  -- Step 3: `w4ZRaw[1] := 1`
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r15 .x29).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans
      ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29).trans ((r6 .x29).trans
        ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29)))))))))))
  have h15_30 : s15.getReg .x30 = BitVec.ofNat 64 k :=
    (r15 .x30).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans
      ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30).trans ((r6 .x30).trans
        ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30)))))))))))
  obtain ⟨s16, k16, pc16, m16, r16_5, r16⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_HALF_TOP; omega) .x5 .x0 (by decide) 1 (codeSlice_head t5) s15 pc15
  have ht6' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_HALF_TOP + (0 + (1 + (0 + (1 + (0 + (1 + (0 + (1 + (0 + (1 + 1)))))))))))
      (w4SdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1)) := t6
  obtain ⟨s17, k17, pc17, hr17, cf17, r17⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_PREP_HALF_TOP; omega)
    .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1
    ht6' s16 pc16 ((r16 .x29 (by decide)).trans h15_29) (hreal15.of_mem_eq m16) hacc
  have hcf17 : ControlFrame s0 s17 (bkzHeap p k a b) := fun slot hsl =>
    (cf17 slot hsl).trans ((congrFun m16 _).trans ((hcf15_3 slot hsl).trans ((cr3.controls slot hsl).trans (congrFun (m2.trans m1) _))))
  have hc1 := ((((((k1.trans k2).trans cr3.execution).trans k4).trans k5).trans k6).trans k7).trans k8
  have hc2 := ((((((k9.trans k10).trans k11).trans k12).trans k13).trans k14).trans k15).trans (k16.trans k17)
  have hcAll := hc1.trans hc2
  refine ⟨s17, _, _, _, _, hcAll, by omega, by simpa only [IDX_W4_PREP_HALF_TOP, IDX_W4_PREP_MU_J_LOOP] using pc17,
    core0.of_w4_step ((r17 .x29 (by decide)).trans ((r16 .x29 (by decide)).trans h15_29))
      ((r17 .x30 (by decide)).trans ((r16 .x30 (by decide)).trans h15_30)) hcf17 hr17,
    Or.inr (Or.inl rfl), ?_, Or.inl rfl, ?_, fun w hw => by simp [hw], ?_⟩
  · have hne14 : (⟨.w4Work, 14⟩ : W4Cell) ≠ ⟨.w4Work, 15⟩ := by decide
    simp [updateW4Cells, c15, c14, W4AnyCell.ofW4, hne14, h2_10]
  · simp [updateW4Cells, c15, W4AnyCell.ofW4]
  · simp [r16_5, MachineState.getReg_x0]; decide


end HermiteSVP.W4.ExecutionPrep
