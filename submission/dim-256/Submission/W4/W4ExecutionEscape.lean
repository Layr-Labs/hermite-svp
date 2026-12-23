import Submission.W4.W4ExecutionSlide

/-!
# Wave-4 Pigeonhole Escape Execution (`Submission/W4/W4ExecutionEscape.lean`)

Verified RV64IM execution of the complete Wave-4 Pigeonhole Escape branch
(`IDX_W4_ESCAPE → IDX_W4_ESC_LOG_LOOP → IDX_W4_ESC_SCAN → IDX_W4_ESC_FOUND →
 IDX_W4_ESC_DISPATCH ↔ IDX_W4_SLIDE_CALL → IDX_W4_DONE_EXIT`):
1. `esc_log_loop_at`: computes `L[r] = log2_16_words (D_esc[r])` for ALL `r = 0..k` into `w4LogW[0..k]`
   with proved error bounds `65536 * log2(D_esc[r]) - 2 < L[r] ≤ 65536 * log2(D_esc[r])` and `L[r] < 2^46`.
2. `esc_scan_loop_at`: scans `r = 1..k-1` checking the exact overflow-free 64-bit inequality
   `L[r] * k + (escA + escB * r) * r * k < L[k] * r + escT2Log2 * r * k`; guaranteed by
   `w4_escape_exists_rStar` to hit `IDX_W4_ESC_FOUND` at some `r* ∈ [1, k)`.
3. `esc_tour_inner_at` & `esc_tours_loop_at`: runs `T₁ = esc.escTours1` tours of `betaLvl1` followed
   by `T₂ = esc.escTours - esc.escTours1` tours of `beta` on `[0..r*)` via `w4_slide_call_at` +
   `blkW4_entry_dispatch_at (state = 3)`, constructing `EscToursFromRel`.
4. `blkW4_escape_at`: master theorem landing at `IDX_W4_DONE_EXIT` with
   `HermiteShortVector gammaNum gammaDen basis (fun i => (bFinal.row ⟨0, hk1⟩)[i])`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionEscape

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32 Digit32Cell Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout
  HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
  HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3ControlBlocks
  HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.SlideDualBridge
  HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.SlideMath
  HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.Log2DrawMath

/-! ## Section 1: Cycle Cap & Compact Arithmetic Helpers -/

/-- Total cycle cap for `blkW4_escape_at` (`IDX_W4_ESCAPE → IDX_W4_DONE_EXIT`). -/
def w4EscapeCap (w4 : W4Config) (esc : W4EscParams) (maxDim ch0Node node1Top node1In node2 : Nat) : Nat :=
  esc.escTours * (maxDim * (w4SlideCallCap w4 maxDim ch0Node node1Top node1In node2 + 120) + 70) +
    maxDim * 560 + 800

private theorem bv_add_one {n : Nat} :
    BitVec.ofNat 64 n + signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (n + 1) := by
  rw [show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, ← BitVec.ofNat_add]

private theorem bv_sub_one {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  have hm1 : signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hm1, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

private theorem detCell_placed {w4 : W4Config} (r : Nat) (hr : r ≤ 1024) :
    (W4AnyCell.ofBase ⟨.determinant, r⟩).placed w4 := by
  unfold W4AnyCell.ofBase W4AnyCell.placed W3AnyCell.placed AnyCell.placed Cell.placed Kind.count
  dsimp only; omega

private theorem detCell_cap_lt (w4 : W4Config) (r : Nat) :
    (W4AnyCell.ofBase ⟨.determinant, r⟩).capacity w4 < 2 ^ 25 := by
  unfold W4AnyCell.ofBase W4AnyCell.capacity W3AnyCell.capacity AnyCell.capacity Kind.capacity
  dsimp only; decide

private theorem det_ptr_eq (w4 : W4Config) (heap r : Nat) :
    BitVec.ofNat 64 (heap + (Kind.determinant.base + Kind.determinant.stride * r) + 16) =
      (W4AnyCell.ofBase ⟨.determinant, r⟩).pointer w4 heap := by
  unfold W4AnyCell.ofBase W4AnyCell.pointer W3AnyCell.pointer AnyCell.pointer Cell.pointer Cell.offset
  dsimp only

private theorem w4Persist_placed {w4 : W4Config} (idx : Nat) (hi : idx < 32) :
    (⟨.w4Persist, idx⟩ : W4Word).placed w4 := by
  change idx < 32; exact hi

private theorem w4LogW_placed {w4 : W4Config} {r : Nat} (hr : r ≤ w4.bkzCfg.maxDim) :
    (⟨.w4LogW, r⟩ : W4Word).placed w4 := by
  change r < w4.bkzCfg.maxDim + 1; omega

private theorem log2SqStep_lt_bound : ∀ (c m f : Nat), log2SqStep c m f < (f + 1) * 2 ^ c
  | 0, _, f => by simp [log2SqStep]
  | j + 1, m, f => by
    unfold log2SqStep; dsimp only
    split_ifs
    · have h1 := log2SqStep_lt_bound j ((m * m) / 2 ^ 31) (2 * f)
      have h2 : (2 * f + 1) * 2 ^ j ≤ (f + 1) * 2 ^ (j + 1) := by
        rw [pow_succ, show (f + 1) * (2 ^ j * 2) = (2 * f + 2) * 2 ^ j by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have h1 := log2SqStep_lt_bound j ((m * m) / 2 ^ 31 / 2) (2 * f + 1)
      have h2 : (2 * f + 1 + 1) * 2 ^ j = (f + 1) * 2 ^ (j + 1) := by rw [pow_succ]; ring
      omega

private theorem log2_16_words_lt_bound (ws : List Word) (hlen : ws.length < 2 ^ 25) :
    log2_16_words ws < 2 ^ 46 := by
  unfold log2_16_words
  dsimp only
  set sh := (log2NormStep 32 (ws.getD (ws.length - 1) 0).toNat 0).2
  set m := if sh == 0 then (log2NormStep 32 (ws.getD (ws.length - 1) 0).toNat 0).1
           else (log2NormStep 32 (ws.getD (ws.length - 1) 0).toNat 0).1 |||
                ((if ws.length < 2 then 0 else (ws.getD (ws.length - 2) 0).toNat) / 2 ^ (32 - sh))
  have hsq : log2SqStep 16 m 0 < 65536 := by
    have h := log2SqStep_lt_bound 16 m 0; simpa using h
  have hip : 32 * ws.length - sh - 1 < 2 ^ 30 := by omega
  omega

private theorem digit32Cell_pos_value_eq {s : State} {ptr : Word} {cap : Nat} {n : Nat}
    (vc : Digit32Cell.Valid s ptr cap) (hval : Digit32Cell.value s ptr = (n : Int)) (hn : 0 < n) :
    Digit32.value (Digit32Cell.words s ptr) = n := by
  have hpos : 0 < Digit32Cell.value s ptr := by rw [hval]; exact_mod_cast hn
  have hs0 : s.getMem (ptr - 8) = 0 := by
    rcases vc.signBit with h0 | h1
    · exact h0
    · exfalso; unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign at hpos
      rw [h1] at hpos; simp at hpos; omega
  have heq : Digit32Cell.value s ptr = (Digit32.value (Digit32Cell.words s ptr) : Int) := by
    unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign; rw [hs0]; simp
  rw [heq] at hval
  exact Int.ofNat.inj hval

/-! ## Section 2: `ESC_LOG_LOOP` (`IDX_W4_ESC_LOG_LOOP → IDX_W4_ESC_LOG_DONE`) -/

private theorem esc_log_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bEsc : Hex.Matrix Int k k} :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem r : Nat) (L0 : Nat → Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : r + rem = k + 1) →
      s.pc = pcAt IDX_W4_ESC_LOG_LOOP →
      s.getReg .x5 = BitVec.ofNat 64 r →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bEsc s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ i (hi : i < r),
        w4Words ⟨.w4LogW, i⟩ = BitVec.ofNat 64 (L0 i) ∧
        L0 i < 2 ^ 46 ∧
        (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc i (by omega) : ℝ) / Real.log 2) - 2 < (L0 i : ℝ) ∧
        (L0 i : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc i (by omega) : ℝ) / Real.log 2)) →
      ∃ t st cy, ∃ (L : Nat → Nat), ∃ w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * 485 + 4 ∧ cy ≤ rem * 490 + 4 ∧
        t.pc = pcAt IDX_W4_ESC_LOG_DONE ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bEsc t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        (∀ w : W4Word, w.kind ≠ .w4LogW → w4Words' w = w4Words w) ∧
        (∀ i (hi : i ≤ k),
          w4Words' ⟨.w4LogW, i⟩ = BitVec.ofNat 64 (L i) ∧
          L i < 2 ^ 46 ∧
          (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc i hi : ℝ) / Real.log 2) - 2 < (L i : ℝ) ∧
          (L i : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc i hi : ℝ) / Real.log 2)) := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLogBase : W4WordKind.w4LogW.toRegion.base w4 < 2 ^ 44 :=
    hs.w4Region_base_lt_44 .w4LogW
  have hseg := (w4Segs_ESCAPE w4 esc hw3).seg_ESC_LOG_LOOP
  unfold segW4_ESC_LOG_LOOP at hseg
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
      (by unfold IDX_W4_ESC_LOG_LOOP; omega) (by unfold IDX_W4_ESC_LOG_DONE; omega)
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
      (by unfold IDX_W4_ESC_LOG_LOOP; omega) (by unfold IDX_W4_ESC_LOG_DONE; omega)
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
      (by unfold IDX_W4_ESC_LOG_LOOP; omega) .x10 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
      Kind.determinant.base Kind.determinant.stride (by decide) (by decide) c1 s1 pc1 h1_29 h1_5
    obtain ⟨s3, k3, pc3, m3, r3_1, r3⟩ := ex_jal_x1 (regions := regs4)
      (by unfold IDX_W4_ESC_LOG_LOOP; omega) (by unfold IDX_W4_LOG2_SUB; omega) (codeSlice_head c2) s2 pc2
    have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
    let detC : W4AnyCell := W4AnyCell.ofBase ⟨.determinant, r⟩
    have h3_10 : s3.getReg .x10 = detC.pointer w4 (bkzHeap p k a b) :=
      (r3 .x10 (by decide)).trans (r2_10.trans (det_ptr_eq w4 _ _))
    have h3_1 : s3.getReg .x1 = pcAt (IDX_W4_ESC_LOG_LOOP + 19) := by
      simpa only [IDX_W4_ESC_LOG_LOOP] using r3_1
    have h3_real := core.realizes.of_mem_eq hm30
    obtain ⟨vc, veq⟩ := h3_real.cellValid_any detC (detCell_placed r (by omega)) trivial
    set ws := Digit32Cell.words s3 (detC.pointer w4 (bkzHeap p k a b))
    set lr := log2_16_words ws
    have hws_len : ws.length < 2 ^ 25 := by
      have h1 : ws.length = Digit32Cell.usedLength s3 (detC.pointer w4 (bkzHeap p k a b)) :=
        LimbMemory.readWords_length _ _ _
      have h2 := vc.fits
      have h3 := detCell_cap_lt w4 r
      dsimp only [detC] at h1 h2
      omega
    have hlr_lt : lr < 2 ^ 46 := log2_16_words_lt_bound ws hws_len
    have hdet_nat_pos : 0 < Hex.GramSchmidt.Int.gramDet bEsc r hrk := gramDet_pos_all bEsc hind r hrk
    have hws_val : Digit32.value ws = Hex.GramSchmidt.Int.gramDet bEsc r hrk :=
      digit32Cell_pos_value_eq vc (veq.trans hDetVal) hdet_nat_pos
    have hlr_bnds := log2_16_words_bounds vc.digits vc.canonical (by rw [hws_val]; exact hdet_nat_pos)
    rw [hws_val] at hlr_bnds
    obtain ⟨s4, st4, cy4, k4, hst4, hcy4, pc4, m4, r4_10, r4⟩ := sub_log2_16_at (regions := regs4) hw3
      (by unfold IDX_W4_ESC_LOG_LOOP; omega) s3 pc3 h3_1 h3_real hacc detC (detCell_placed r (by omega)) trivial
      hDetPos (detCell_cap_lt w4 r) h3_10
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans h1_29))
    have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k :=
      (r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide) (by decide)).trans h1_30))
    have h4_5 : s4.getReg .x5 = BitVec.ofNat 64 r :=
      (r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans ((r2 .x5 (by decide) (by decide)).trans h1_5))
    have hc3' : CodeSlice (w4Image w4 esc) (IDX_W4_ESC_LOG_LOOP + (0 + (1 + (1 + (1 + (15 + 1))))))
        (w4SdArr .x10 .x5 (W4WordKind.w4LogW.toRegion.base w4)) := c3
    obtain ⟨s5, k5, pc5, hr5, cf5, r5⟩ := ex_w4_sd_arr_slice (regions := regs4)
      (by unfold IDX_W4_ESC_LOG_LOOP; omega) .x10 .x5 (by decide) (by decide) (by decide)
      .w4LogW (w4LogW_placed (by omega)) hvLogBase (by omega)
      hc3' s4 pc4
      h4_29 h4_5 (h3_real.of_mem_eq m4) hacc
    obtain ⟨s6, k6, pc6, m6, r6_5, r6⟩ := ex_addi (regions := regs4)
      (by unfold IDX_W4_ESC_LOG_LOOP; omega) .x5 .x5 (by decide) 1 (codeSlice_head c4) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7⟩ := ex_jal_x0 (regions := regs4)
      (by unfold IDX_W4_ESC_LOG_LOOP; omega) (by unfold IDX_W4_ESC_LOG_LOOP; omega) (codeSlice_head c5) s6 pc6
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
            refine ⟨by simp [L1, hir, hneW, hprev.1], by simpa [L1, hir] using hprev.2.1,
              by simpa [L1, hir] using hprev.2.2.1, by simpa [L1, hir] using hprev.2.2.2⟩)
    have hcStep := (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7
    refine ⟨t, _, _, L, w4W', hcStep.trans cR, ?_, ?_, pcR, coreR, fun w hw => ?_, hLR⟩
    · have : (rem' + 1) * 485 = rem' * 485 + 485 := by ring
      omega
    · have : (rem' + 1) * 490 = rem' * 490 + 490 := by ring
      omega
    · rw [hWothR w hw]
      have hneW : w ≠ ⟨.w4LogW, r⟩ := fun h => hw (by rw [h])
      simp [hneW]

/-! ## Section 3: `ESC_SCAN` (`IDX_W4_ESC_SCAN → IDX_W4_ESC_FOUND`) -/

private theorem esc_scan_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bEsc : Hex.Matrix Int k k} {L : Nat → Nat}
    (hL_lt : ∀ r, r ≤ k → L r < 2 ^ 46) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem r : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : r + rem = k) →
      1 ≤ r →
      (∃ r', r ≤ r' ∧ r' < k ∧
        L r' * k + (esc.escA + esc.escB * r') * r' * k < L k * r' + esc.escT2Log2 * r' * k) →
      s.pc = pcAt IDX_W4_ESC_SCAN →
      s.getReg .x5 = BitVec.ofNat 64 r →
      s.getReg .x7 = BitVec.ofNat 64 (L k) →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bEsc s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      (∀ i, i ≤ k → w4Words ⟨.w4LogW, i⟩ = BitVec.ofNat 64 (L i)) →
      ∃ rStar t st cy,
        1 ≤ rStar ∧ rStar < k ∧
        L rStar * k + (esc.escA + esc.escB * rStar) * rStar * k < L k * rStar + esc.escT2Log2 * rStar * k ∧
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * 52 ∧ cy ≤ rem * 58 ∧
        t.pc = pcAt IDX_W4_ESC_FOUND ∧ t.mem = s.mem ∧
        t.getReg .x5 = BitVec.ofNat 64 rStar ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bEsc t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLogBase : W4WordKind.w4LogW.toRegion.base w4 < 2 ^ 44 :=
    hs.w4Region_base_lt_44 .w4LogW
  have hseg := (w4Segs_ESCAPE w4 esc hw3).seg_ESC_SCAN
  unfold segW4_ESC_SCAN at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg
  obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c14, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c16, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, len_loadConst7, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
  induction rem with
  | zero =>
    intro r _ _ _ _ _ _ _ _ _ _ hsum _ hex
    obtain ⟨r', hr1, hr2, _⟩ := hex
    omega
  | succ rem' ih =>
    intro r s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hr1 hex hpc h5 h7 core hLogW
    have hrk : r < k := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_ESC_SCAN; omega) (by unfold IDX_W4_DONE_EXIT; omega)
      .x5 .x30 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt_rk : (s.getReg .x5).toNat < (s.getReg .x30).toNat := by
      rw [h5, core.w3.reg30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hrk
    rw [ite_eq_left hlt_rk] at pc1
    have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r1 .x29).trans core.w3.reg29
    have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (r1 .x30).trans core.w3.reg30
    have h1_5 : s1.getReg .x5 = BitVec.ofNat 64 r := (r1 .x5).trans h5
    have h1_7 : s1.getReg .x7 = BitVec.ofNat 64 (L k) := (r1 .x7).trans h7
    obtain ⟨s2, k2, pc2, m2, r2_8, r2⟩ := ex_w4_ld_arr_slice (regions := regs4)
      (by unfold IDX_W4_ESC_SCAN; omega) .x8 .x5 (by decide) (by decide)
      .w4LogW (w4LogW_placed (by omega)) hvLogBase (by omega)
      (by simpa only [W4WordKind.toRegion] using c1) s1 pc1 h1_29 h1_5 (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, k3, pc3, m3, r3_9, r3⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x9 .x8 .x30 (by decide) (codeSlice_head c2) s2 pc2
    obtain ⟨s4, k4, pc4, m4, r4_10, r4⟩ := ex_loadConst7 (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x10 (by decide) esc.escA (by have := sp.hescA_lt; omega) c3 s3 pc3
    obtain ⟨s5, k5, pc5, m5, r5_11, r5⟩ := ex_loadConst7 (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x11 (by decide) esc.escB (by have := sp.hescB_lt; omega) c4 s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_11, r6⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x11 .x11 .x5 (by decide) (codeSlice_head c5) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7_10, r7⟩ := ex_add (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x10 .x10 .x11 (by decide) (codeSlice_head c6) s6 pc6
    obtain ⟨s8, k8, pc8, m8, r8_12, r8⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x12 .x5 .x30 (by decide) (codeSlice_head c7) s7 pc7
    obtain ⟨s9, k9, pc9, m9, r9_10, r9⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x10 .x10 .x12 (by decide) (codeSlice_head c8) s8 pc8
    obtain ⟨s10, k10, pc10, m10, r10_9, r10⟩ := ex_add (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x9 .x9 .x10 (by decide) (codeSlice_head c9) s9 pc9
    obtain ⟨s11, k11, pc11, m11, r11_13, r11⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x13 .x7 .x5 (by decide) (codeSlice_head c10) s10 pc10
    obtain ⟨s12, k12, pc12, m12, r12_14, r12⟩ := ex_loadConst7 (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x14 (by decide) esc.escT2Log2 (by have := sp.hescT_lt; omega) c11 s11 pc11
    obtain ⟨s13, k13, pc13, m13, r13_14, r13⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x14 .x14 .x12 (by decide) (codeSlice_head c12) s12 pc12
    obtain ⟨s14, k14, pc14, m14, r14_13, r14⟩ := ex_add (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x13 .x13 .x14 (by decide) (codeSlice_head c13) s13 pc13
    obtain ⟨s15, bs15, k15, hbs15, pc15, m15, r15⟩ := ex_sltu_beq_jal (regions := regs4)
      (by unfold IDX_W4_ESC_SCAN; omega) (by unfold IDX_W4_ESC_FOUND; omega)
      .x9 .x13 (codeSlice_head c14) (codeSlice_head (codeSlice_tail c14))
      (codeSlice_head (codeSlice_tail (codeSlice_tail c14))) s14 pc14
    -- Register tracking across `s1..s14`
    have hpres_2_14 : ∀ reg, reg ∉ [.x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x31] → s14.getReg reg = s1.getReg reg := fun reg hreg =>
      (r14 reg (fun h => hreg (by simp [h]))).trans ((r13 reg (fun h => hreg (by simp [h]))).trans
        ((r12 reg (fun h => hreg (by simp [h]))).trans ((r11 reg (fun h => hreg (by simp [h]))).trans
          ((r10 reg (fun h => hreg (by simp [h]))).trans ((r9 reg (fun h => hreg (by simp [h]))).trans
            ((r8 reg (fun h => hreg (by simp [h]))).trans ((r7 reg (fun h => hreg (by simp [h]))).trans
              ((r6 reg (fun h => hreg (by simp [h]))).trans ((r5 reg (fun h => hreg (by simp [h]))).trans
                ((r4 reg (fun h => hreg (by simp [h]))).trans ((r3 reg (fun h => hreg (by simp [h]))).trans
                  (r2 reg (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h])) (fun h => hreg (by simp [h]))))))))))))))
    have h5_at : ∀ st_r, st_r = s5.getReg .x5 → st_r = BitVec.ofNat 64 r := fun _ heq =>
      heq.trans ((r5 .x5 (by decide)).trans ((r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans
        ((r2 .x5 (by decide) (by decide) (by decide)).trans h1_5))))
    have h3_9 : s3.getReg .x9 = BitVec.ofNat 64 (L r * k) := by
      rw [r3_9, r2_8, hLogW r (by omega), r2 .x30 (by decide) (by decide) (by decide), h1_30, ← BitVec.ofNat_mul]
    have h7_10 : s7.getReg .x10 = BitVec.ofNat 64 (esc.escA + esc.escB * r) := by
      rw [r7_10, r6 .x10 (by decide), r5 .x10 (by decide), r4_10, r6_11, r5_11, h5_at _ rfl,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    have h8_12 : s8.getReg .x12 = BitVec.ofNat 64 (r * k) := by
      rw [r8_12, r7 .x5 (by decide), r6 .x5 (by decide), h5_at _ rfl,
        r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide),
        r3 .x30 (by decide), r2 .x30 (by decide) (by decide) (by decide), h1_30, ← BitVec.ofNat_mul]
    set lhs := L r * k + (esc.escA + esc.escB * r) * r * k
    set rhs := L k * r + esc.escT2Log2 * r * k
    have h14_9 : s14.getReg .x9 = BitVec.ofNat 64 lhs := by
      rw [r14 .x9 (by decide), r13 .x9 (by decide), r12 .x9 (by decide), r11 .x9 (by decide),
        r10_9, r9 .x9 (by decide), r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide),
        r5 .x9 (by decide), r4 .x9 (by decide), h3_9, r9_10, r8 .x10 (by decide), h7_10, h8_12,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by dsimp [lhs]; ring)
    have h14_13 : s14.getReg .x13 = BitVec.ofNat 64 rhs := by
      rw [r14_13, r13 .x13 (by decide), r12 .x13 (by decide), r11_13,
        r10 .x7 (by decide), r9 .x7 (by decide), r8 .x7 (by decide), r7 .x7 (by decide),
        r6 .x7 (by decide), r5 .x7 (by decide), r4 .x7 (by decide), r3 .x7 (by decide),
        r2 .x7 (by decide) (by decide) (by decide), h1_7,
        r10 .x5 (by decide), r9 .x5 (by decide), r8 .x5 (by decide), r7 .x5 (by decide),
        r6 .x5 (by decide), h5_at _ rfl,
        r13_14, r12_14, r12 .x12 (by decide), r11 .x12 (by decide), r10 .x12 (by decide),
        r9 .x12 (by decide), h8_12, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by dsimp [rhs]; ring)
    have hlhs64 : lhs < 2 ^ 64 := by
      have h1 : L r < 2 ^ 46 := hL_lt r (by omega)
      have h2 : L r * k < 2 ^ 46 * 1024 := Nat.mul_lt_mul_of_le_of_lt (by omega) h1 (by omega) |> fun _ => by nlinarith
      have h3 : esc.escA + esc.escB * r < 2 ^ 31 := by
        have := sp.hescA_lt; have := sp.hescB_lt; nlinarith
      have h4 : (esc.escA + esc.escB * r) * r * k < 2 ^ 31 * 1024 * 1024 :=
        calc (esc.escA + esc.escB * r) * r * k
            ≤ (esc.escA + esc.escB * r) * 1024 * 1024 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
          _ < 2 ^ 31 * 1024 * 1024 := by nlinarith
      dsimp [lhs]; omega
    have hrhs64 : rhs < 2 ^ 64 := by
      have h1 : L k < 2 ^ 46 := hL_lt k le_rfl
      have h2 : L k * r < 2 ^ 46 * 1024 := by nlinarith
      have h3 : esc.escT2Log2 * r * k < 2 ^ 30 * 1024 * 1024 := by
        have ht := sp.hescT_lt
        calc esc.escT2Log2 * r * k
            ≤ esc.escT2Log2 * 1024 * 1024 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
          _ < 2 ^ 30 * 1024 * 1024 := by nlinarith
      dsimp [rhs]; omega
    have hm15 : s15.mem = s.mem :=
      m15.trans (m14.trans (m13.trans (m12.trans (m11.trans (m10.trans (m9.trans (m8.trans
        (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))))))))))
    have h15_5 : s15.getReg .x5 = BitVec.ofNat 64 r := (r15 .x5 (by decide)).trans ((hpres_2_14 .x5 (by decide)).trans h1_5)
    have h15_7 : s15.getReg .x7 = BitVec.ofNat 64 (L k) := (r15 .x7 (by decide)).trans ((hpres_2_14 .x7 (by decide)).trans h1_7)
    have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r15 .x29 (by decide)).trans ((hpres_2_14 .x29 (by decide)).trans h1_29)
    have h15_30 : s15.getReg .x30 = BitVec.ofNat 64 k := (r15 .x30 (by decide)).trans ((hpres_2_14 .x30 (by decide)).trans h1_30)
    have hc15 := (((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans k12).trans k13).trans k14).trans k15
    by_cases hhit : lhs < rhs
    · have hlt_c : (s14.getReg .x9).toNat < (s14.getReg .x13).toNat := by
        rw [h14_9, h14_13, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlhs64, Nat.mod_eq_of_lt hrhs64]; exact hhit
      rw [ite_eq_left hlt_c] at pc15
      exact ⟨r, s15, _, _, hr1, hrk, hhit, hc15, by omega, by omega, pc15, hm15, h15_5,
        core.of_w4_step h15_29 h15_30 (CellControl64.of_memory hm15) (core.realizes.of_mem_eq hm15)⟩
    · have hnot_c : ¬ (s14.getReg .x9).toNat < (s14.getReg .x13).toNat := by
        rw [h14_9, h14_13, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlhs64, Nat.mod_eq_of_lt hrhs64]; exact hhit
      rw [ite_eq_right hnot_c] at pc15
      obtain ⟨s16, k16, pc16, m16, r16_5, r16⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) .x5 .x5 (by decide) 1 (codeSlice_head c15) s15 pc15
      obtain ⟨s17, k17, pc17, m17, r17⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_ESC_SCAN; omega) (by unfold IDX_W4_ESC_SCAN; omega) (codeSlice_head c16) s16 pc16
      have hm17 : s17.mem = s.mem := m17.trans (m16.trans hm15)
      have h17_5 : s17.getReg .x5 = BitVec.ofNat 64 (r + 1) := by rw [r17 .x5, r16_5, h15_5, bv_add_one]
      have h17_7 : s17.getReg .x7 = BitVec.ofNat 64 (L k) := (r17 .x7).trans ((r16 .x7 (by decide)).trans h15_7)
      have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r17 .x29).trans ((r16 .x29 (by decide)).trans h15_29)
      have h17_30 : s17.getReg .x30 = BitVec.ofNat 64 k := (r17 .x30).trans ((r16 .x30 (by decide)).trans h15_30)
      have hex' : ∃ r', r + 1 ≤ r' ∧ r' < k ∧
          L r' * k + (esc.escA + esc.escB * r') * r' * k < L k * r' + esc.escT2Log2 * r' * k := by
        obtain ⟨r', h1, h2, h3⟩ := hex
        have hne : r' ≠ r := fun heq => by subst heq; exact hhit h3
        exact ⟨r', by omega, h2, h3⟩
      obtain ⟨rStar, t, stR, cyR, hrs1, hrsk, hScan, cR, hstR, hcyR, pcR, mR, r5R, coreR⟩ :=
        ih (r + 1) s17 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
          (by omega) (by omega) hex' pc17 h17_5 h17_7
          (core.of_w4_step h17_29 h17_30 (CellControl64.of_memory hm17) (core.realizes.of_mem_eq hm17)) hLogW
      exact ⟨rStar, t, _, _, hrs1, hrsk, hScan, (hc15.trans (k16.trans k17)).trans cR,
        by omega, by omega, pcR, mR.trans hm17, r5R, coreR⟩

/-! ## Section 4: `ESC_DISPATCH` Progressive Prefix Tours (`esc_tour_inner_at`, `esc_tours_loop_at`) -/

private theorem esc_tour_inner_at {maxDim S a b p k rStar tour : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (certs : W4SubSolverCerts w4)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hr2 : 2 ≤ rStar) (hrk : rStar < k)
    (htour_lt : tour < esc.escTours)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let bEff := if tour < esc.escTours1 then w4.bkzCfg.betaLvl1 else w4.bkzCfg.beta
    let callCap := w4SlideCallCap w4 maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2
    ∀ (rem pos : Nat) (bInit bCur : Hex.Matrix Int k k) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : pos + rem = rStar - 1) →
      EscTourPrefixRel rStar bEff (by omega) pos (by omega) bInit bCur →
      s.pc = pcAt IDX_W4_ESC_DISPATCH →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bCur s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64 →
      w4Words ⟨.w4Persist, 0⟩ = 3#64 →
      w4Words ⟨.w4Persist, 1⟩ = BitVec.ofNat 64 rStar →
      w4Words ⟨.w4Persist, 2⟩ = BitVec.ofNat 64 tour →
      w4Words ⟨.w4Persist, 3⟩ = BitVec.ofNat 64 pos →
      ∃ bOut t st cy live' w3Live' cells' w3Cells' words' w3Words' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (callCap + 115) + 65 ∧ cy ≤ rem * (callCap + 115) + 65 ∧
        t.pc = pcAt IDX_W4_ESC_DISPATCH ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bOut t
          live' w3Live' w4Live cells' w3Cells' w4Cells words' w3Words' w4Words' ∧
        w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64 ∧
        w4Words' ⟨.w4Persist, 0⟩ = 3#64 ∧
        w4Words' ⟨.w4Persist, 1⟩ = BitVec.ofNat 64 rStar ∧
        w4Words' ⟨.w4Persist, 2⟩ = BitVec.ofNat 64 (tour + 1) ∧
        w4Words' ⟨.w4Persist, 3⟩ = 0#64 ∧
        EscTourRel rStar bEff (by omega) bInit bOut := by
  intro regs4 bEff callCap rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hvP : ∀ i < 32, W4WordKind.w4Persist.toRegion.base w4 + 8 * i < 2 ^ 44 := fun i hi =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) i (w4Persist_placed i hi)
  have hToursLt33 : esc.escTours < 2 ^ 33 := by have := sp.hescTours_lt; omega
  have hTours1Lt33 : esc.escTours1 < 2 ^ 33 := by have := sp.hescT1_le; have := sp.hescTours_lt; omega
  have hBeta1Lt33 : w4.bkzCfg.betaLvl1 < 2 ^ 33 := by have := certs.hb1_lt32; omega
  have hBetaLt33 : w4.bkzCfg.beta < 2 ^ 33 := by have := certs.hβ90; omega
  have sl := w4Segs_ESCAPE w4 esc hw3
  have hd := sl.seg_ESC_DISPATCH; unfold segW4_ESC_DISPATCH at hd
  obtain ⟨d0, h⟩ := codeSlice_w4Seq_cons hd; obtain ⟨d1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d10, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst5, Nat.add_assoc] at d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  have hl := sl.seg_ESC_LAUNCH; unfold segW4_ESC_LAUNCH at hl
  obtain ⟨l0, h⟩ := codeSlice_w4Seq_cons hl; obtain ⟨l1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨l2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨l3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadConst5, Nat.add_assoc] at l1 l2 l3
  have hub := sl.seg_ESC_USE_BETA; unfold segW4_ESC_USE_BETA at hub
  obtain ⟨ub0, _⟩ := codeSlice_w4Seq_cons hub
  have hsb := sl.seg_ESC_SET_BOUNDS; unfold segW4_ESC_SET_BOUNDS at hsb
  obtain ⟨sb0, h⟩ := codeSlice_w4Seq_cons hsb; obtain ⟨sb1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨sb2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨sb3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at sb1 sb2 sb3
  have hok := sl.seg_ESC_STOP_OK; unfold segW4_ESC_STOP_OK at hok
  obtain ⟨ok0, h⟩ := codeSlice_w4Seq_cons hok; obtain ⟨ok1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨ok2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨ok3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4SdConst, Nat.add_assoc] at ok1 ok2 ok3
  induction rem with
  | zero =>
    intro pos bInit bCur s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hsum hpref hpc core hAct hW0 hW1 hW2 hW3
    have hpos_eq : pos = rStar - 1 := by omega
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x5 (by decide) .w4Persist 2 (w4Persist_placed 2 (by decide)) (hvP 2 (by decide))
      (by simpa only [W4WordKind.toRegion] using d0) s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega) .x6 (by decide) esc.escTours hToursLt33 d1 s1 pc1
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      (by unfold IDX_W4_DONE_EXIT; omega) .x5 .x6 (codeSlice_head d2) (codeSlice_head (codeSlice_tail d2)) s2 pc2
    have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 tour := (r2 .x5 (by decide)).trans (r1_5.trans hW2)
    have hlt_t : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [h2_5, r2_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact htour_lt
    rw [ite_eq_left hlt_t] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 tour := (r3 .x5).trans h2_5
    obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x7 (by decide) .w4Persist 3 (w4Persist_placed 3 (by decide)) (hvP 3 (by decide))
      (by simpa only [W4WordKind.toRegion] using d3) s3 pc3 h3_29 (core.realizes.of_mem_eq hm3) hacc
    obtain ⟨s5, k5, pc5, m5, r5_8, r5⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x8 (by decide) .w4Persist 1 (w4Persist_placed 1 (by decide)) (hvP 1 (by decide))
      (by simpa only [W4WordKind.toRegion] using d4) s4 pc4 ((r4 .x29 (by decide) (by decide)).trans h3_29) (core.realizes.of_mem_eq (m4.trans hm3)) hacc
    obtain ⟨s6, k6, pc6, m6, r6_9, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega) .x9 .x8 (by decide) (-1) (codeSlice_head d5) s5 pc5
    obtain ⟨s7, bs7, k7, hbs7, pc7, m7, r7⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      (by unfold IDX_W4_ESC_LAUNCH; omega) .x7 .x9 (codeSlice_head d6) (codeSlice_head (codeSlice_tail d6))
      (codeSlice_head (codeSlice_tail (codeSlice_tail d6))) s6 pc6
    have h6_7 : s6.getReg .x7 = BitVec.ofNat 64 pos := (r6 .x7 (by decide)).trans ((r5 .x7 (by decide) (by decide)).trans (r4_7.trans hW3))
    have h6_9 : s6.getReg .x9 = BitVec.ofNat 64 (rStar - 1) := by rw [r6_9, r5_8, hW1]; exact bv_sub_one (by omega) (by omega)
    have hnotlt : ¬ (s6.getReg .x7).toNat < (s6.getReg .x9).toNat := by
      rw [h6_7, h6_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc7
    have hm7 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans hm3)))
    have h7_5 : s7.getReg .x5 = BitVec.ofNat 64 tour :=
      (r7 .x5 (by decide)).trans ((r6 .x5 (by decide)).trans ((r5 .x5 (by decide) (by decide)).trans ((r4 .x5 (by decide) (by decide)).trans h3_5)))
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide) (by decide)).trans ((r4 .x29 (by decide) (by decide)).trans h3_29)))
    have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
      (r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide) (by decide)).trans ((r4 .x30 (by decide) (by decide)).trans h3_30)))
    obtain ⟨s8, k8, pc8, m8, r8_5, r8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega) .x5 .x5 (by decide) 1 (codeSlice_head d7) s7 pc7
    have h8_5 : s8.getReg .x5 = BitVec.ofNat 64 (tour + 1) := by rw [r8_5, h7_5, bv_add_one]
    have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r8 .x29 (by decide)).trans h7_29
    have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k := (r8 .x30 (by decide)).trans h7_30
    obtain ⟨s9, k9, pc9, hr9, cf9, r9⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x5 (by decide) .w4Persist 2 (w4Persist_placed 2 (by decide)) (hvP 2 (by decide))
      (by simpa only [W4WordKind.toRegion] using d8) s8 pc8 h8_29 (core.realizes.of_mem_eq (m8.trans hm7)) hacc
    obtain ⟨s10, k10, pc10, hr10, cf10, r10⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x0 (by decide) .w4Persist 3 (w4Persist_placed 3 (by decide)) (hvP 3 (by decide))
      (by simpa only [W4WordKind.toRegion] using d9) s9 pc9 ((r9 .x29 (by decide)).trans h8_29) hr9 hacc
    obtain ⟨s11, k11, pc11, m11, r11⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      (by unfold IDX_W4_ESC_DISPATCH; omega) (codeSlice_head d10) s10 pc10
    have hcf11 : ControlFrame s s11 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun m11 _).trans ((cf10 slot hsl).trans ((cf9 slot hsl).trans (congrFun (m8.trans hm7) _)))
    have htourRel : EscTourRel rStar bEff (by omega) bInit bCur := by
      unfold EscTourRel; subst hpos_eq; exact hpref
    exact ⟨bCur, s11, _, _, live, w3Live, cells, w3Cells, words, w3Words, _,
      (((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11,
      by omega, by omega, pc11,
      core.of_w4_step ((r11 .x29).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans h8_29)))
        ((r11 .x30).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans h8_30))) hcf11 (hr10.of_mem_eq m11),
      hAct, by simp [hW0], by simp [hW1], by simp [h8_5], by simp [MachineState.getReg_x0], htourRel⟩
  | succ rem' ih =>
    intro pos bInit bCur s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hsum hpref hpc core hAct hW0 hW1 hW2 hW3
    have hpos_lt : pos + 1 < rStar := by omega
    -- Step A: `ESC_DISPATCH` jumps to `ESC_LAUNCH`
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x5 (by decide) .w4Persist 2 (w4Persist_placed 2 (by decide)) (hvP 2 (by decide))
      (by simpa only [W4WordKind.toRegion] using d0) s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega) .x6 (by decide) esc.escTours hToursLt33 d1 s1 pc1
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      (by unfold IDX_W4_DONE_EXIT; omega) .x5 .x6 (codeSlice_head d2) (codeSlice_head (codeSlice_tail d2)) s2 pc2
    have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 tour := (r2 .x5 (by decide)).trans (r1_5.trans hW2)
    have hlt_t : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [h2_5, r2_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact htour_lt
    rw [ite_eq_left hlt_t] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 tour := (r3 .x5).trans h2_5
    obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x7 (by decide) .w4Persist 3 (w4Persist_placed 3 (by decide)) (hvP 3 (by decide))
      (by simpa only [W4WordKind.toRegion] using d3) s3 pc3 h3_29 (core.realizes.of_mem_eq hm3) hacc
    obtain ⟨s5, k5, pc5, m5, r5_8, r5⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x8 (by decide) .w4Persist 1 (w4Persist_placed 1 (by decide)) (hvP 1 (by decide))
      (by simpa only [W4WordKind.toRegion] using d4) s4 pc4 ((r4 .x29 (by decide) (by decide)).trans h3_29) (core.realizes.of_mem_eq (m4.trans hm3)) hacc
    obtain ⟨s6, k6, pc6, m6, r6_9, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega) .x9 .x8 (by decide) (-1) (codeSlice_head d5) s5 pc5
    obtain ⟨s7, bs7, k7, hbs7, pc7, m7, r7⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      (by unfold IDX_W4_ESC_LAUNCH; omega) .x7 .x9 (codeSlice_head d6) (codeSlice_head (codeSlice_tail d6))
      (codeSlice_head (codeSlice_tail (codeSlice_tail d6))) s6 pc6
    have h6_7 : s6.getReg .x7 = BitVec.ofNat 64 pos := (r6 .x7 (by decide)).trans ((r5 .x7 (by decide) (by decide)).trans (r4_7.trans hW3))
    have h6_8 : s6.getReg .x8 = BitVec.ofNat 64 rStar := (r6 .x8 (by decide)).trans (r5_8.trans hW1)
    have h6_9 : s6.getReg .x9 = BitVec.ofNat 64 (rStar - 1) := by rw [r6_9, r5_8, hW1]; exact bv_sub_one (by omega) (by omega)
    have hlt_pos : (s6.getReg .x7).toNat < (s6.getReg .x9).toNat := by
      rw [h6_7, h6_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left hlt_pos] at pc7
    have hm7 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans hm3)))
    have h7_5 : s7.getReg .x5 = BitVec.ofNat 64 tour :=
      (r7 .x5 (by decide)).trans ((r6 .x5 (by decide)).trans ((r5 .x5 (by decide) (by decide)).trans ((r4 .x5 (by decide) (by decide)).trans h3_5)))
    have h7_7 : s7.getReg .x7 = BitVec.ofNat 64 pos := (r7 .x7 (by decide)).trans h6_7
    have h7_8 : s7.getReg .x8 = BitVec.ofNat 64 rStar := (r7 .x8 (by decide)).trans h6_8
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide) (by decide)).trans ((r4 .x29 (by decide) (by decide)).trans h3_29)))
    have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
      (r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide) (by decide)).trans ((r4 .x30 (by decide) (by decide)).trans h3_30)))
    -- Step B: `ESC_LAUNCH` + (`ESC_USE_BETA`) → `ESC_SET_BOUNDS` with `x9 = bEff`
    obtain ⟨s8, k8, pc8, m8, r8_6, r8⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_ESC_LAUNCH; omega) .x6 (by decide) esc.escTours1 hTours1Lt33 l0 s7 pc7
    obtain ⟨s9, bs9, k9, hbs9, pc9, m9, r9⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_ESC_LAUNCH; omega)
      (by unfold IDX_W4_ESC_USE_BETA; omega) .x5 .x6 (codeSlice_head l1) (codeSlice_head (codeSlice_tail l1)) s8 pc8
    have h8_5 : s8.getReg .x5 = BitVec.ofNat 64 tour := (r8 .x5 (by decide)).trans h7_5
    have hToSB : ∃ sA stA, Cps (w4Image w4 esc) regs4 s9 sA stA stA ∧ stA ≤ 6 ∧
        sA.pc = pcAt IDX_W4_ESC_SET_BOUNDS ∧ sA.mem = s9.mem ∧
        sA.getReg .x7 = BitVec.ofNat 64 pos ∧ sA.getReg .x8 = BitVec.ofNat 64 rStar ∧
        sA.getReg .x9 = BitVec.ofNat 64 bEff ∧
        sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
      have h9_7 : s9.getReg .x7 = BitVec.ofNat 64 pos := (r9 .x7).trans ((r8 .x7 (by decide)).trans h7_7)
      have h9_8 : s9.getReg .x8 = BitVec.ofNat 64 rStar := (r9 .x8).trans ((r8 .x8 (by decide)).trans h7_8)
      have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r9 .x29).trans ((r8 .x29 (by decide)).trans h7_29)
      have h9_30 : s9.getReg .x30 = BitVec.ofNat 64 k := (r9 .x30).trans ((r8 .x30 (by decide)).trans h7_30)
      by_cases ht1 : tour < esc.escTours1
      · have hlt_1 : (s8.getReg .x5).toNat < (s8.getReg .x6).toNat := by
          rw [h8_5, r8_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact ht1
        rw [ite_eq_left hlt_1] at pc9
        obtain ⟨a1, ka1, pca1, ma1, ra1_9, ra1⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_ESC_LAUNCH; omega) .x9 (by decide) w4.bkzCfg.betaLvl1 hBeta1Lt33 l2 s9 pc9
        obtain ⟨a2, ka2, pca2, ma2, ra2⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_ESC_LAUNCH; omega) (by unfold IDX_W4_ESC_SET_BOUNDS; omega) (codeSlice_head l3) a1 pca1
        exact ⟨a2, 6, ka1.trans ka2, le_rfl, pca2, ma2.trans ma1,
          (ra2 .x7).trans ((ra1 .x7 (by decide)).trans h9_7),
          (ra2 .x8).trans ((ra1 .x8 (by decide)).trans h9_8),
          (ra2 .x9).trans (by rw [ra1_9]; simp [bEff, ht1]),
          (ra2 .x29).trans ((ra1 .x29 (by decide)).trans h9_29),
          (ra2 .x30).trans ((ra1 .x30 (by decide)).trans h9_30)⟩
      · have hnot_1 : ¬ (s8.getReg .x5).toNat < (s8.getReg .x6).toNat := by
          rw [h8_5, r8_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact ht1
        rw [ite_eq_right hnot_1] at pc9
        obtain ⟨a1, ka1, pca1, ma1, ra1_9, ra1⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_ESC_USE_BETA; omega) .x9 (by decide) w4.bkzCfg.beta hBetaLt33 ub0 s9 pc9
        exact ⟨a1, 5, ka1, by decide, by simpa only [IDX_W4_ESC_USE_BETA, IDX_W4_ESC_SET_BOUNDS] using pca1, ma1,
          (ra1 .x7 (by decide)).trans h9_7, (ra1 .x8 (by decide)).trans h9_8,
          by rw [ra1_9]; simp [bEff, ht1],
          (ra1 .x29 (by decide)).trans h9_29, (ra1 .x30 (by decide)).trans h9_30⟩
    obtain ⟨sA, stA, kA, hstA, pcA, mA, hA_7, hA_8, hA_9, hA_29, hA_30⟩ := hToSB
    -- Step C: `ESC_SET_BOUNDS` + `ESC_STOP_OK` → `IDX_W4_SLIDE_CALL`
    obtain ⟨u1, ku1, pcu1, mu1, ru1_21, ru1⟩ := ex_add (regions := regs4) (by unfold IDX_W4_ESC_SET_BOUNDS; omega) .x21 .x7 .x0 (by decide) (codeSlice_head sb0) sA pcA
    obtain ⟨u2, ku2, pcu2, mu2, ru2_22, ru2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_ESC_SET_BOUNDS; omega) .x22 .x7 .x9 (by decide) (codeSlice_head sb1) u1 pcu1
    obtain ⟨u3, bsu3, ku3, hbsu3, pcu3, mu3, ru3⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_ESC_SET_BOUNDS; omega)
      (by unfold IDX_W4_ESC_STOP_OK; omega) .x22 .x8 (codeSlice_head sb2) (codeSlice_head (codeSlice_tail sb2))
      (codeSlice_head (codeSlice_tail (codeSlice_tail sb2))) u2 pcu2
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 pos := by
      rw [ru2 .x21 (by decide), ru1_21, hA_7, MachineState.getReg_x0, BitVec.add_zero]
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 (pos + bEff) := by
      rw [ru2_22, ru1 .x7 (by decide), hA_7, ru1 .x9 (by decide), hA_9, ← BitVec.ofNat_add]
    have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 rStar := (ru2 .x8 (by decide)).trans ((ru1 .x8 (by decide)).trans hA_8)
    have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 pos := (ru2 .x7 (by decide)).trans ((ru1 .x7 (by decide)).trans hA_7)
    have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (ru2 .x29 (by decide)).trans ((ru1 .x29 (by decide)).trans hA_29)
    have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 k := (ru2 .x30 (by decide)).trans ((ru1 .x30 (by decide)).trans hA_30)
    have hbEff_le : bEff ≤ 96 := by dsimp [bEff]; split_ifs <;> have := certs.hb1_64 <;> have := certs.hβ90 <;> omega
    have hbEff_ge2 : 2 ≤ bEff := by dsimp [bEff]; split_ifs <;> have := certs.hb1_2 <;> have := certs.hβ2 <;> omega
    have hToOK : ∃ sB stB, Cps (w4Image w4 esc) regs4 u3 sB stB stB ∧ stB ≤ 1 ∧
        sB.pc = pcAt IDX_W4_ESC_STOP_OK ∧ sB.mem = u3.mem ∧
        sB.getReg .x7 = BitVec.ofNat 64 pos ∧
        sB.getReg .x21 = BitVec.ofNat 64 pos ∧
        sB.getReg .x22 = BitVec.ofNat 64 (min (pos + bEff) rStar) ∧
        sB.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sB.getReg .x30 = BitVec.ofNat 64 k := by
      by_cases hlt : pos + bEff < rStar
      · have hlt_c : (u2.getReg .x22).toNat < (u2.getReg .x8).toNat := by
          rw [hu2_22, hu2_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
        rw [ite_eq_left hlt_c] at pcu3
        exact ⟨u3, 0, Cps.refl _ _ _, by decide, pcu3, rfl,
          (ru3 .x7 (by decide)).trans hu2_7, (ru3 .x21 (by decide)).trans hu2_21,
          (ru3 .x22 (by decide)).trans (by rw [hu2_22, Nat.min_eq_left (by omega)]),
          (ru3 .x29 (by decide)).trans hu2_29, (ru3 .x30 (by decide)).trans hu2_30⟩
      · have hnot_c : ¬ (u2.getReg .x22).toNat < (u2.getReg .x8).toNat := by
          rw [hu2_22, hu2_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
        rw [ite_eq_right hnot_c] at pcu3
        obtain ⟨u4, ku4, pcu4, mu4, ru4_22, ru4⟩ := ex_add (regions := regs4) (by unfold IDX_W4_ESC_SET_BOUNDS; omega) .x22 .x8 .x0 (by decide) (codeSlice_head sb3) u3 pcu3
        exact ⟨u4, 1, ku4, le_rfl, by simpa only [IDX_W4_ESC_SET_BOUNDS, IDX_W4_ESC_STOP_OK] using pcu4, mu4,
          (ru4 .x7 (by decide)).trans ((ru3 .x7 (by decide)).trans hu2_7),
          (ru4 .x21 (by decide)).trans ((ru3 .x21 (by decide)).trans hu2_21),
          by rw [ru4_22, ru3 .x8 (by decide), hu2_8, MachineState.getReg_x0, BitVec.add_zero, Nat.min_eq_right (by omega)],
          (ru4 .x29 (by decide)).trans ((ru3 .x29 (by decide)).trans hu2_29),
          (ru4 .x30 (by decide)).trans ((ru3 .x30 (by decide)).trans hu2_30)⟩
    obtain ⟨sB, stB, kB, hstB, pcB, mB, hB_7, hB_21, hB_22, hB_29, hB_30⟩ := hToOK
    have hmB0 : sB.mem = s.mem := mB.trans (mu3.trans (mu2.trans (mu1.trans (mA.trans (m9.trans (m8.trans hm7))))))
    obtain ⟨v1, kv1, pcv1, mv1, rv1_23, rv1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_STOP_OK; omega) .x23 .x0 (by decide) 0 (codeSlice_head ok0) sB pcB
    obtain ⟨v2, kv2, pcv2, mv2, rv2_7, rv2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_STOP_OK; omega) .x7 .x7 (by decide) 1 (codeSlice_head ok1) v1 pcv1
    have hv2_7 : v2.getReg .x7 = BitVec.ofNat 64 (pos + 1) := by rw [rv2_7, rv1 .x7 (by decide), hB_7, bv_add_one]
    have hv2_29 : v2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (rv2 .x29 (by decide)).trans ((rv1 .x29 (by decide)).trans hB_29)
    have hv2_30 : v2.getReg .x30 = BitVec.ofNat 64 k := (rv2 .x30 (by decide)).trans ((rv1 .x30 (by decide)).trans hB_30)
    obtain ⟨v3, kv3, pcv3, hrv3, cfv3, rv3⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ESC_STOP_OK; omega)
      .x7 (by decide) .w4Persist 3 (w4Persist_placed 3 (by decide)) (hvP 3 (by decide))
      (by simpa only [W4WordKind.toRegion] using ok2) v2 pcv2 hv2_29 (core.realizes.of_mem_eq (mv2.trans (mv1.trans hmB0))) hacc
    obtain ⟨v4, kv4, pcv4, mv4, rv4⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_ESC_STOP_OK; omega)
      (by unfold IDX_W4_SLIDE_CALL; omega) (codeSlice_head ok3) v3 pcv3
    have hcfv4 : ControlFrame s v4 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun mv4 _).trans ((cfv3 slot hsl).trans (congrFun (mv2.trans (mv1.trans hmB0)) _))
    have coreV4 := core.of_w4_step ((rv4 .x29).trans ((rv3 .x29 (by decide)).trans hv2_29))
      ((rv4 .x30).trans ((rv3 .x30 (by decide)).trans hv2_30)) hcfv4 (hrv3.of_mem_eq mv4)
    have hv4_21 : v4.getReg .x21 = BitVec.ofNat 64 pos :=
      (rv4 .x21).trans ((rv3 .x21 (by decide)).trans ((rv2 .x21 (by decide)).trans ((rv1 .x21 (by decide)).trans hB_21)))
    have hv4_22 : v4.getReg .x22 = BitVec.ofNat 64 (min (pos + bEff) rStar) :=
      (rv4 .x22).trans ((rv3 .x22 (by decide)).trans ((rv2 .x22 (by decide)).trans ((rv1 .x22 (by decide)).trans hB_22)))
    have hv4_23 : v4.getReg .x23 = 0#64 := by
      rw [rv4 .x23, rv3 .x23 (by decide), rv2 .x23 (by decide), rv1_23, MachineState.getReg_x0]; decide
    -- Step D: Call `w4_slide_call_at (mode := false)` + `blkW4_entry_dispatch_at (state = 3)`!
    have hsB : min (pos + bEff) rStar - pos ≤ w4.bkzCfg.beta := by
      have : bEff ≤ w4.bkzCfg.beta := by dsimp [bEff]; split_ifs; exact certs.hb1_le; exact le_rfl
      omega
    obtain ⟨bNext, _, _, sCall, stCall, cyCall, lC, w3lC, cC, w3cC, wC, w3wC, kCall, hstCall, hcyCall,
        pcCall, coreCall, hCallAct, hrelCall, _⟩ :=
      w4_slide_call_at (mode := false) hs certs hk2 hkp hp (by omega) (by omega) hsB
        (hsB.trans sp.hβ_cfg_dual) basis hinput bCur v4 coreV4 pcv4 hv4_21 hv4_22 hv4_23 (fun _ => hAct)
    obtain ⟨sDisp, bsDisp, kDisp, hbsDisp, pcDisp, _, coreDisp⟩ :=
      (blkW4_entry_dispatch_at hs sp.hmin_lt hk1024 hkp hp coreCall pcCall 3
        (Or.inr (Or.inr rfl)) (by simp [hW0])).2.1 rfl
    have hstepRel : EscStepRel rStar bEff pos hpos_lt (by omega) bCur bNext :=
      escStepRel_of_w3SubRel (hβ := hbEff_ge2) hrelCall
        (fun v => (coreCall.w3.memLattice v).trans (core.w3.memLattice v).symm)
        (coreCall.w3.fullDet.trans core.w3.fullDet.symm)
    have hprefNext : EscTourPrefixRel rStar bEff (by omega) (pos + 1) (by omega) bInit bNext :=
      EscTourPrefixRel.step hpref hstepRel
    obtain ⟨bOut, t, stR, cyR, lR, w3lR, cR, w3cR, wR, w3wR, w4wR, kR, hstR, hcyR, pcR, coreR,
        hActR, hW0R, hW1R, hW2R, hW3R, hTourR⟩ :=
      ih (pos + 1) bInit bNext sDisp lC w3lC w4Live cC w3cC w4Cells wC w3wC _
        (by omega) hprefNext pcDisp coreDisp hCallAct
        (by simp [hW0]) (by simp [hW1]) (by simp [hW2]) (by simp [hv2_7])
    have hcPre := (((((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans kA).trans ku1).trans ku2).trans ku3).trans kB).trans kv1).trans kv2).trans (kv3.trans kv4)
    refine ⟨bOut, t, _, _, lR, w3lR, cR, w3cR, wR, w3wR, w4wR, ((hcPre.trans kCall).trans kDisp).trans kR,
      ?_, ?_, pcR, coreR, hActR, hW0R, hW1R, hW2R, hW3R, hTourR⟩
    · have : (rem' + 1) * (callCap + 115) = rem' * (callCap + 115) + (callCap + 115) := by ring
      omega
    · have : (rem' + 1) * (callCap + 115) = rem' * (callCap + 115) + (callCap + 115) := by ring
      omega

private theorem esc_tours_stage_at {maxDim S a b p k rStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (certs : W4SubSolverCerts w4)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hr2 : 2 ≤ rStar) (hrk : rStar < k)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) (stage1 : Bool) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let bEff := if stage1 then w4.bkzCfg.betaLvl1 else w4.bkzCfg.beta
    let callCap := w4SlideCallCap w4 maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2
    let tourCap := maxDim * (callCap + 120) + 70
    ∀ (rem tour done : Nat) (bInit bCur : Hex.Matrix Int k k) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (if stage1 then tour + rem ≤ esc.escTours1 else esc.escTours1 ≤ tour ∧ tour + rem ≤ esc.escTours) →
      EscToursFromRel rStar bEff (by omega) bInit bCur done →
      s.pc = pcAt IDX_W4_ESC_DISPATCH →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bCur s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64 →
      w4Words ⟨.w4Persist, 0⟩ = 3#64 →
      w4Words ⟨.w4Persist, 1⟩ = BitVec.ofNat 64 rStar →
      w4Words ⟨.w4Persist, 2⟩ = BitVec.ofNat 64 tour →
      w4Words ⟨.w4Persist, 3⟩ = 0#64 →
      ∃ bOut t st cy live' w3Live' cells' w3Cells' words' w3Words' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * tourCap ∧ cy ≤ rem * tourCap ∧
        t.pc = pcAt IDX_W4_ESC_DISPATCH ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bOut t
          live' w3Live' w4Live cells' w3Cells' w4Cells words' w3Words' w4Words' ∧
        w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64 ∧
        w4Words' ⟨.w4Persist, 0⟩ = 3#64 ∧
        w4Words' ⟨.w4Persist, 1⟩ = BitVec.ofNat 64 rStar ∧
        w4Words' ⟨.w4Persist, 2⟩ = BitVec.ofNat 64 (tour + rem) ∧
        w4Words' ⟨.w4Persist, 3⟩ = 0#64 ∧
        EscToursFromRel rStar bEff (by omega) bInit bOut (done + rem) := by
  intro regs4 bEff callCap tourCap rem
  induction rem with
  | zero =>
    intro tour done bInit bCur s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      _ hrel hpc core hAct hW0 hW1 hW2 hW3
    exact ⟨bCur, s, 0, 0, live, w3Live, cells, w3Cells, words, w3Words, w4Words,
      Cps.refl _ _ _, Nat.zero_le _, Nat.zero_le _, hpc, core, hAct, hW0, hW1, by simpa using hW2, hW3, by simpa using hrel⟩
  | succ rem' ih =>
    intro tour done bInit bCur s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      hbnd hrel hpc core hAct hW0 hW1 hW2 hW3
    have htour_lt : tour < esc.escTours := by
      cases stage1
      · simp at hbnd; omega
      · simp at hbnd; have := sp.hescT1_le; omega
    have hbEff_eq : (if tour < esc.escTours1 then w4.bkzCfg.betaLvl1 else w4.bkzCfg.beta) = bEff := by
      cases stage1
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbnd ⊢
        dsimp [bEff]; rw [ite_eq_right (by omega)]
      · simp only [↓reduceIte] at hbnd ⊢
        dsimp [bEff]; rw [ite_eq_left (by omega)]
    obtain ⟨b1, s1, st1, cy1, l1, w3l1, c1, w3c1, w1, w3w1, w4w1, k1, hst1, hcy1, pc1, core1,
        hAct1, hW0_1, hW1_1, hW2_1, hW3_1, hTour1⟩ :=
      esc_tour_inner_at hs sp certs hk2 hkp hp hr2 hrk htour_lt hinput (rStar - 1) 0 bCur bCur s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words (Nat.zero_add _)
        (EscTourPrefixRel.zero bCur) hpc core hAct hW0 hW1 hW2 hW3
    rw [hbEff_eq] at hTour1
    have hrel1 : EscToursFromRel rStar bEff (by omega) bInit b1 (done + 1) :=
      EscToursFromRel.step hrel hTour1
    have hbnd' : if stage1 then (tour + 1) + rem' ≤ esc.escTours1 else esc.escTours1 ≤ tour + 1 ∧ (tour + 1) + rem' ≤ esc.escTours := by
      cases stage1 <;> simp at hbnd ⊢ <;> omega
    obtain ⟨bOut, t, stR, cyR, lR, w3lR, cR, w3cR, wR, w3wR, w4wR, kR, hstR, hcyR, pcR, coreR,
        hActR, hW0R, hW1R, hW2R, hW3R, hRelR⟩ :=
      ih (tour + 1) (done + 1) bInit b1 s1 l1 w3l1 w4Live c1 w3c1 w4Cells w1 w3w1 w4w1
        hbnd' hrel1 pc1 core1 hAct1 hW0_1 hW1_1 hW2_1 hW3_1
    have hst1_le : st1 ≤ tourCap := by
      have hm : (rStar - 1) * (callCap + 115) ≤ maxDim * (callCap + 120) :=
        Nat.mul_le_mul (by omega) (by omega)
      dsimp only [tourCap, callCap] at hm ⊢; omega
    have hcy1_le : cy1 ≤ tourCap := by
      have hm : (rStar - 1) * (callCap + 115) ≤ maxDim * (callCap + 120) :=
        Nat.mul_le_mul (by omega) (by omega)
      dsimp only [tourCap, callCap] at hm ⊢; omega
    refine ⟨bOut, t, _, _, lR, w3lR, cR, w3cR, wR, w3wR, w4wR, k1.trans kR, ?_, ?_, pcR, coreR,
      hActR, hW0R, hW1R, by rw [hW2R]; exact congrArg (BitVec.ofNat 64) (by omega), hW3R,
      by rwa [show done + 1 + rem' = done + (rem' + 1) by omega] at hRelR⟩
    · have : (rem' + 1) * tourCap = rem' * tourCap + tourCap := by ring
      omega
    · have : (rem' + 1) * tourCap = rem' * tourCap + tourCap := by ring
      omega

/-! ## Section 5: Master Escape Theorem (`blkW4_escape_at`) -/

/-- **Master Wave-4 Escape Execution Theorem** (`IDX_W4_ESCAPE → IDX_W4_DONE_EXIT`):
from any fuel-exhausted Slide state at `IDX_W4_ESCAPE` with `W3P_ACTIVE = 1#64`,
computes `w4LogW[0..k]`, finds `r* ∈ [1, k)` via Weighted Pigeonhole (`w4_escape_exists_rStar`),
runs progressive Primal BKZ on `[0..r*)` if `2 ≤ r*`, and lands at `IDX_W4_DONE_EXIT` with a
certified `HermiteShortVector gammaNum gammaDen basis (fun i => (bFinal.row ⟨0, hk1⟩)[i])`! -/
theorem blkW4_escape_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {gammaNum gammaDen : Nat}
    (hs : W4SpaceOk maxDim w4 esc S a b) (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (certs : W4SubSolverCerts w4)
    (hkMin : w4.w4MinDim ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hdet : basis.det ≠ 0) (hinput : RiscvDimensionInput p basis)
    {bInit bEsc : Hex.Matrix Int k k} {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hindInit : bInit.independent)
    (hProgInit : ProgGenBkzRunRelW3 (by have := sp.hβ_64; have := sp.hβ_le_min; omega) certs.hb1_2 certs.hβ2
      (bkzFromBasis basis) bInit w4.bkzCfg.tours1 (w4.bkzCfg.tours - w4.bkzCfg.tours1))
    (hfullInit : Hex.GramSchmidt.Int.gramDet bEsc k le_rfl = Hex.GramSchmidt.Int.gramDet bInit k le_rfl)
    {dropP dropD : Nat → Nat}
    (hdropP : ∀ q (hq : q < w4QP k w4.w4SlideBeta),
      100 ^ dropP q * Hex.GramSchmidt.Int.gramDet bEsc (q * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega) ≤
      99 ^ dropP q * Hex.GramSchmidt.Int.gramDet bInit (q * w4.w4SlideBeta + 1)
        (by have := (lt_w4QP_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega))
    (hdropD : ∀ q (hq : q < w4QD k w4.w4SlideBeta),
      100 ^ dropD q * Hex.GramSchmidt.Int.gramDet bEsc ((q + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega) ≤
      99 ^ dropD q * Hex.GramSchmidt.Int.gramDet bInit ((q + 1) * w4.w4SlideBeta)
        (by have := (lt_w4QD_iff (by have := sp.hβ_64; have := sp.hβ_le_min; omega) (by have := sp.hβ_64; omega)).mp hq; omega))
    (hexhaust : w4.w4SlideFuel < 5 * (∑ q ∈ Finset.range (w4QP k w4.w4SlideBeta), dropP q) +
      7 * (∑ q ∈ Finset.range (w4QD k w4.w4SlideBeta), dropD q))
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bEsc s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_ESCAPE)
    (hAct0 : w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = 1#64) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let cap := w4EscapeCap w4 esc maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2
    ∃ (bFinal : Hex.Matrix Int k k) (t : State) (st cy : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word) (w4Words' : W4Word → Word),
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ cap ∧ cy ≤ cap ∧
      t.pc = pcAt IDX_W4_DONE_EXIT ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bFinal t
        live' w3Live' w4Live cells' w3Cells' w4Cells words' w3Words' w4Words' ∧
      HermiteShortVector gammaNum gammaDen basis (fun i => (bFinal.row ⟨0, by have := sp.hβ_64; have := sp.hβ_le_min; omega⟩)[i]) := by
  intro regs4 cap
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk2 : 2 ≤ k := by have := sp.hβ_64; have := sp.hβ_le_min; omega
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvLogBase : W4WordKind.w4LogW.toRegion.base w4 < 2 ^ 44 := hs.w4Region_base_lt_44 .w4LogW
  have hvP : ∀ i < 32, W4WordKind.w4Persist.toRegion.base w4 + 8 * i < 2 ^ 44 := fun i hi =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) i (w4Persist_placed i hi)
  obtain ⟨hindEsc, hlllEsc, _⟩ := core0.det_info hs (by omega) hkp hp hinput
  have sl := w4Segs_ESCAPE w4 esc hw3
  -- Step 1: `segW4_ESCAPE` (`x5 := 0`) + `esc_log_loop_at`
  have hs0 := sl.seg_ESCAPE; unfold segW4_ESCAPE at hs0
  obtain ⟨e0, _⟩ := codeSlice_w4Seq_cons hs0
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESCAPE; omega) .x5 .x0 (by decide) 0 (codeSlice_head e0) s0 hpc0
  have h1_5 : s1.getReg .x5 = 0#64 := by rw [r1_5, MachineState.getReg_x0]; decide
  have core1 := core0.of_w4_step ((r1 .x29 (by decide)).trans core0.w3.reg29)
    ((r1 .x30 (by decide)).trans core0.w3.reg30) (CellControl64.of_memory m1) (core0.realizes.of_mem_eq m1)
  obtain ⟨s2, st2, cy2, L, w4W2, k2, hst2, hcy2, pc2, core2, _, hL_all⟩ :=
    esc_log_loop_at hs (by omega) hkp hp hinput (k + 1) 0 (fun _ => 0) s1 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      (Nat.zero_add _) (by simpa only [IDX_W4_ESCAPE, IDX_W4_ESC_LOG_LOOP] using pc1) h1_5 core1 (fun _ h => by omega)
  -- Step 2: `segW4_ESC_LOG_DONE` + Weighted Pigeonhole `w4_escape_exists_rStar` + `esc_scan_loop_at`
  have hld := sl.seg_ESC_LOG_DONE; unfold segW4_ESC_LOG_DONE at hld
  obtain ⟨ld0, h⟩ := codeSlice_w4Seq_cons hld; obtain ⟨ld1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, Nat.add_assoc] at ld1
  obtain ⟨s3, k3, pc3, m3, r3_7, r3⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_ESC_LOG_DONE; omega)
    .x7 .x30 (by decide) (by decide) .w4LogW (w4LogW_placed hk_cfg) hvLogBase (by omega)
    (by simpa only [W4WordKind.toRegion] using ld0) s2 pc2 core2.w3.reg29 core2.w3.reg30 core2.realizes hacc
  obtain ⟨s4, k4, pc4, m4, r4_5, r4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_LOG_DONE; omega) .x5 .x0 (by decide) 1 (codeSlice_head ld1) s3 pc3
  have hm42 : s4.mem = s2.mem := m4.trans m3
  have h4_5 : s4.getReg .x5 = 1#64 := by rw [r4_5, MachineState.getReg_x0]; decide
  have h4_7 : s4.getReg .x7 = BitVec.ofNat 64 (L k) := (r4 .x7 (by decide)).trans (r3_7.trans (hL_all k le_rfl).1)
  have core4 := core2.of_w4_step
    ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide) (by decide) (by decide)).trans core2.w3.reg29))
    ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide) (by decide) (by decide)).trans core2.w3.reg30))
    (CellControl64.of_memory hm42) (core2.realizes.of_mem_eq hm42)
  have hex_rStar := w4_escape_exists_rStar_tight hk2 (by have := sp.hβ_64; omega)
    certs.hb1_2 certs.hβ2 certs.hb1_le (by have := certs.hβ90; omega) sp.hmu_anti
    (bkzFromBasis_independent basis hdet) hProgInit hindInit hindEsc
    hfullInit hdropP hdropD hexhaust L (fun r hr => (hL_all r hr).2.2.2) (hL_all k le_rfl).2.2.1 (sp.hEscFuel k hkMin hk_cfg)
  obtain ⟨rStar, s5, st5, cy5, hrs1, hrsk, hScan, k5, hst5, hcy5, pc5, _, h5_5, core5⟩ :=
    esc_scan_loop_at hs sp hk2 hkp hp (fun r hr => (hL_all r hr).2.1) (k - 1) 1 s4
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4W2 (by omega) le_rfl hex_rStar
      (by simpa only [IDX_W4_ESC_LOG_DONE, IDX_W4_ESC_SCAN] using pc4) h4_5 h4_7 core4 (fun i hi => (hL_all i hi).1)
  -- Step 3: `segW4_ESC_FOUND`: case split `rStar = 1` vs `2 ≤ rStar`
  have hfnd := sl.seg_ESC_FOUND; unfold segW4_ESC_FOUND at hfnd
  obtain ⟨f0, h⟩ := codeSlice_w4Seq_cons hfnd; obtain ⟨f1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨f2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨f3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨f4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨f5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨f6, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4SdConst, Nat.add_assoc] at f1 f2 f3 f4 f5 f6
  obtain ⟨s6, k6, pc6, m6, r6_8, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_FOUND; omega) .x8 .x0 (by decide) 1 (codeSlice_head f0) s5 pc5
  obtain ⟨s7, bs7, k7, hbs7, pc7, m7, r7⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ESC_FOUND; omega)
    (by unfold IDX_W4_DONE_EXIT; omega) .x5 .x8 (codeSlice_head f1) (codeSlice_head (codeSlice_tail f1)) s6 pc6
  have h6_5 : s6.getReg .x5 = BitVec.ofNat 64 rStar := (r6 .x5 (by decide)).trans h5_5
  have h6_8 : s6.getReg .x8 = 1#64 := by rw [r6_8, MachineState.getReg_x0]; decide
  have hm75 : s7.mem = s5.mem := m7.trans m6
  have h7_5 : s7.getReg .x5 = BitVec.ofNat 64 rStar := (r7 .x5).trans h6_5
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r7 .x29).trans ((r6 .x29 (by decide)).trans core5.w3.reg29)
  have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k := (r7 .x30).trans ((r6 .x30 (by decide)).trans core5.w3.reg30)
  have hcTo7 := (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7
  have hpre_st : 1 + st2 + 11 + 1 + st5 + 1 + bs7 ≤ maxDim * 560 + 600 := by
    have h1 : (k + 1) * 485 ≤ maxDim * 485 + 485 := by nlinarith
    have h2 : (k - 1) * 52 ≤ maxDim * 52 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpre_cy : 1 + cy2 + 11 + 1 + cy5 + 1 + bs7 ≤ maxDim * 560 + 600 := by
    have h1 : (k + 1) * 490 ≤ maxDim * 490 + 490 := by nlinarith
    have h2 : (k - 1) * 58 ≤ maxDim * 58 := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hrs_eq1 : rStar = 1
  · have heq1 : s6.getReg .x5 = s6.getReg .x8 := by rw [h6_5, h6_8, hrs_eq1]
    rw [ite_eq_right (not_not.mpr heq1)] at pc7
    have hHSV := esc_scan_to_hermiteShortVector (by omega) hrs1 hrsk certs.hb1_2 certs.hβ2 certs.hb1_le
      (by have := certs.hβ90; omega) sp.hmu_anti sp.hescT2_pos sp.hgammaDen sp.hgammaNum
      basis hdet bEsc bEsc hindEsc hlllEsc core0.w3.memLattice core0.w3.fullDet
      (L rStar) (L k) (hL_all rStar (by omega)).2.2.1 (hL_all k le_rfl).2.2.2 hScan
      (sp.hEscLin rStar hrs1 (lt_of_lt_of_le hrsk hk_cfg)) sp.hEscT (Or.inl ⟨hrs_eq1, rfl⟩)
    refine ⟨bEsc, s7, _, _, live, w3Live, cells, w3Cells, words, w3Words, w4W2, hcTo7, ?_, ?_, pc7,
      core5.of_w4_step h7_29 h7_30 (CellControl64.of_memory hm75) (core5.realizes.of_mem_eq hm75), hHSV⟩
    · unfold cap w4EscapeCap; omega
    · unfold cap w4EscapeCap; omega
  · have hr2 : 2 ≤ rStar := by omega
    have hne1 : s6.getReg .x5 ≠ s6.getReg .x8 := by
      rw [h6_5, h6_8]; intro h; have := congrArg BitVec.toNat h
      change (BitVec.ofNat 64 rStar).toNat = 1 at this
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
    rw [ite_eq_left hne1] at pc7
    obtain ⟨s8, k8, pc8, hr8, cf8, r8⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ESC_FOUND; omega)
      .x5 (by decide) .w4Persist 1 (w4Persist_placed 1 (by decide)) (hvP 1 (by decide))
      (by simpa only [W4WordKind.toRegion] using f2) s7 pc7 h7_29 (core5.realizes.of_mem_eq hm75) hacc
    obtain ⟨s9, k9, pc9, hr9, cf9, r9⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ESC_FOUND; omega)
      .x0 (by decide) .w4Persist 2 (w4Persist_placed 2 (by decide)) (hvP 2 (by decide))
      (by simpa only [W4WordKind.toRegion] using f3) s8 pc8 ((r8 .x29 (by decide)).trans h7_29) hr8 hacc
    obtain ⟨s10, k10, pc10, hr10, cf10, r10⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ESC_FOUND; omega)
      .x0 (by decide) .w4Persist 3 (w4Persist_placed 3 (by decide)) (hvP 3 (by decide))
      (by simpa only [W4WordKind.toRegion] using f4) s9 pc9 ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans h7_29)) hr9 hacc
    obtain ⟨s11, k11, pc11, m11, r11_8, r11⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ESC_FOUND; omega) .x8 .x0 (by decide) 3 (codeSlice_head f5) s10 pc10
    have h11_8 : s11.getReg .x8 = 3#64 := by rw [r11_8, MachineState.getReg_x0]; decide
    have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans h7_29)))
    have h11_30 : s11.getReg .x30 = BitVec.ofNat 64 k :=
      (r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans h7_30)))
    obtain ⟨s12, k12, pc12, hr12, cf12, r12⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ESC_FOUND; omega)
      .x8 (by decide) .w4Persist 0 (w4Persist_placed 0 (by decide)) (hvP 0 (by decide))
      (by simpa only [W4WordKind.toRegion] using f6) s11 pc11 h11_29 (hr10.of_mem_eq m11) hacc
    have hcf12 : ControlFrame s5 s12 (bkzHeap p k a b) := fun slot hsl =>
      (cf12 slot hsl).trans ((congrFun m11 _).trans ((cf10 slot hsl).trans ((cf9 slot hsl).trans ((cf8 slot hsl).trans (congrFun hm75 _)))))
    have core12 := core5.of_w4_step ((r12 .x29 (by decide)).trans h11_29) ((r12 .x30 (by decide)).trans h11_30) hcf12 hr12
    -- Step 4: Stage 1 (`esc.escTours1` tours of `betaLvl1`) + Stage 2 (`esc.escTours - esc.escTours1` tours of `beta`)!
    obtain ⟨bMid, s13, st13, cy13, l13, w3l13, c13, w3c13, w13, w3w13, w4w13, k13, hst13, hcy13, pc13, core13,
        hAct13, h13_W0, h13_W1, h13_W2, h13_W3, hRel1⟩ :=
      esc_tours_stage_at hs sp certs hk2 hkp hp hr2 hrsk hinput true esc.escTours1 0 0 bEsc bEsc s12
        live w3Live w4Live cells w3Cells w4Cells words w3Words _ (by simp)
        (EscToursFromRel.zero bEsc) (by simpa only [IDX_W4_ESC_FOUND, IDX_W4_ESC_DISPATCH] using pc12) core12
        hAct0 (by simp [h11_8]) (by simp [h7_5]) (by simp [MachineState.getReg_x0]) (by simp [MachineState.getReg_x0])
    obtain ⟨bFinal, s14, st14, cy14, l14, w3l14, c14, w3c14, w14, w3w14, w4w14, k14, hst14, hcy14, pc14, core14,
        _, _, _, h14_W2, _, hRel2⟩ :=
      esc_tours_stage_at hs sp certs hk2 hkp hp hr2 hrsk hinput false (esc.escTours - esc.escTours1) esc.escTours1 0 bMid bMid s13
        l13 w3l13 w4Live c13 w3c13 w4Cells w13 w3w13 w4w13 (by simp; have := sp.hescT1_le; omega)
        (EscToursFromRel.zero bMid) pc13 core13
        hAct13 h13_W0 h13_W1 (by simpa using h13_W2) h13_W3
    -- Step 5: Final `ESC_DISPATCH` check (`tour = esc.escTours`) jumps to `IDX_W4_DONE_EXIT`!
    have hd := sl.seg_ESC_DISPATCH; unfold segW4_ESC_DISPATCH at hd
    obtain ⟨d0, h⟩ := codeSlice_w4Seq_cons hd; obtain ⟨d1, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d2, _⟩ := codeSlice_w4Seq_cons h
    simp only [List.length_cons, List.length_nil, len_w4LdConst, len_loadConst5, Nat.add_assoc] at d1 d2
    obtain ⟨s15, k15, pc15, m15, r15_5, r15⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      .x5 (by decide) .w4Persist 2 (w4Persist_placed 2 (by decide)) (hvP 2 (by decide))
      (by simpa only [W4WordKind.toRegion] using d0) s14 pc14 core14.w3.reg29 core14.realizes hacc
    obtain ⟨s16, k16, pc16, m16, r16_6, r16⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega) .x6 (by decide) esc.escTours (by have := sp.hescTours_lt; omega) d1 s15 pc15
    obtain ⟨s17, bs17, k17, hbs17, pc17, m17, r17⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_ESC_DISPATCH; omega)
      (by unfold IDX_W4_DONE_EXIT; omega) .x5 .x6 (codeSlice_head d2) (codeSlice_head (codeSlice_tail d2)) s16 pc16
    have h16_5 : s16.getReg .x5 = BitVec.ofNat 64 esc.escTours := by
      rw [r16 .x5 (by decide), r15_5, h14_W2]
      exact congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le sp.hescT1_le)
    have hnotlt_end : ¬ (s16.getReg .x5).toNat < (s16.getReg .x6).toNat := by
      rw [h16_5, r16_6]; omega
    rw [ite_eq_right hnotlt_end] at pc17
    have hm17 : s17.mem = s14.mem := m17.trans (m16.trans m15)
    have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r17 .x29).trans ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide) (by decide)).trans core14.w3.reg29))
    have h17_30 : s17.getReg .x30 = BitVec.ofNat 64 k :=
      (r17 .x30).trans ((r16 .x30 (by decide)).trans ((r15 .x30 (by decide) (by decide)).trans core14.w3.reg30))
    simp only [Nat.zero_add] at hRel1 hRel2
    have hHSV := esc_scan_to_hermiteShortVector (by omega) hrs1 hrsk certs.hb1_2 certs.hβ2 certs.hb1_le
      (by have := certs.hβ90; omega) sp.hmu_anti sp.hescT2_pos sp.hgammaDen sp.hgammaNum
      basis hdet bEsc bFinal hindEsc hlllEsc core0.w3.memLattice core0.w3.fullDet
      (L rStar) (L k) (hL_all rStar (by omega)).2.2.1 (hL_all k le_rfl).2.2.2 hScan
      (sp.hEscLin rStar hrs1 (lt_of_lt_of_le hrsk hk_cfg)) sp.hEscT (Or.inr ⟨hr2, bMid, hRel1, hRel2⟩)
    set tourCap := maxDim * (w4SlideCallCap w4 maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 + 120) + 70
    have hsumT : esc.escTours1 * tourCap + (esc.escTours - esc.escTours1) * tourCap = esc.escTours * tourCap := by
      rw [← Nat.add_mul, Nat.add_sub_of_le sp.hescT1_le]
    refine ⟨bFinal, s17, _, _, l14, w3l14, c14, w3c14, w14, w3w14, w4w14,
      ((((((((hcTo7.trans k8).trans k9).trans k10).trans k11).trans k12).trans k13).trans k14).trans k15).trans (k16.trans k17),
      ?_, ?_, pc17,
      core14.of_w4_step h17_29 h17_30 (CellControl64.of_memory hm17) (core14.realizes.of_mem_eq hm17), hHSV⟩
    · unfold cap w4EscapeCap; dsimp only [tourCap] at hsumT hst13 hst14; omega
    · unfold cap w4EscapeCap; dsimp only [tourCap] at hsumT hcy13 hcy14; omega

end HermiteSVP.W4.ExecutionEscape

#print axioms HermiteSVP.W4.ExecutionEscape.blkW4_escape_at
