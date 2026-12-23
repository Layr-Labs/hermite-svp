import Submission.W4.W4Macros
import Submission.W4Math.W4Log2DrawMath

/-!
# Wave-4 Leaf Subroutine Execution Proofs (`Submission/W4/W4Leaves.lean`)

Verified execution theorems for all three Wave-4 pure/randomized leaf subroutines in
`blkW4_CELL_EQ_SUB`:
1. `sub_cell_eq_at` (`IDX_W4_CELL_EQ_SUB`): exact `Digit32Cell` equality for positive cells,
   `≤ 14 + 10 * lenA` cycles, preserving `x2..x9, x18..x30`.
2. `sub_log2_16_at` (`IDX_W4_LOG2_SUB`): exact 32-bit squaring `log2_16_words` for positive cells,
   `≤ 450` cycles, preserving `x2..x9, x17..x30`.
3. `sub_draw_seed_at` (`IDX_W4_DRAW_SEED_SUB`): `RandCps` matching `drawSeed6 w4.eBits` in
   exactly `139` cycles, updating `w4QueryBuf[5..10]` and preserving `x29, x30`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.Leaves

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32 Digit32Cell Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.W3LiveState
open HermiteSVP.Bkz.W3Macros
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
open HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
open HermiteSVP.W4.Log2DrawMath
open OracleComp ENNReal

/-! ## Section 1: `CELL_EQ_SUB` Execution Proof -/

private theorem ex_load_cell_mem {ext : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0) (off : BitVec 12)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (hvalid : NormalizedQuotientSafety.ReadWrite ext regions (s.getReg baseReg + signExtend12 off)) :
    ∃ t, Cps ext regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getMem (s.getReg baseReg + signExtend12 off) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hc := load_step_at (whole := ext) (regions := regions) hb rd baseReg off hcode s hpc hvalid
  refine ⟨_, hc, ?_, by simp [execInstrBr], ?_, fun r hne => by
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]

private theorem signExtend12_zero : signExtend12 (0 : BitVec 12) = 0#64 := rfl
private theorem signExtend12_neg16 : signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) := by decide
private theorem signExtend12_neg8 : signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) := by decide
private theorem add_neg16 (p : Word) : p + (-16 : BitVec 64) = p - 16 := (BitVec.sub_eq_add_neg p 16).symm
private theorem add_neg8 (p : Word) : p + (-8 : BitVec 64) = p - 8 := (BitVec.sub_eq_add_neg p 8).symm
private theorem ofNat_toNat_self (w : Word) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem ex_cellEq_ret {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    (hw3 : w4.bkzCfg.w3Mode = true) (yes : Bool) (retIdx : Nat) (hret : retIdx < 2 ^ 18)
    (s : State)
    (hpc : s.pc = pcAt (if yes then IDX_W4_CELL_EQ_YES else IDX_W4_CELL_EQ_NO))
    (hx1 : s.getReg .x1 = pcAt retIdx) :
    ∃ t, Cps (w4Image w4 esc) regions s t 2 2 ∧ t.pc = pcAt retIdx ∧ t.mem = s.mem ∧
      t.getReg .x10 = (if yes then 1#64 else 0#64) ∧
      (∀ r, r ≠ .x10 → t.getReg r = s.getReg r) := by
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  cases yes
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    have hseg := sl.seg_CELL_EQ_NO
    unfold segW4_CELL_EQ_NO at hseg
    obtain ⟨h0, h1⟩ := codeSlice_w4Seq_cons hseg
    obtain ⟨h1', _⟩ := codeSlice_w4Seq_cons h1
    simp only [List.length_cons, List.length_nil] at h1'
    obtain ⟨s1, c1, pc1, m1, r1_10, r1_oth⟩ := ex_addi (by unfold IDX_W4_CELL_EQ_NO; omega) .x10 .x0 (by decide) 0
      (codeSlice_head h0) s hpc
    obtain ⟨s2, c2, pc2, m2, r2_oth⟩ := ex_jalr_x1 (by unfold IDX_W4_CELL_EQ_NO; omega) (by omega)
      (codeSlice_head h1') s1 pc1 ((r1_oth .x1 (by decide)).trans hx1)
    refine ⟨s2, c1.trans c2, pc2, m2.trans m1, ?_, fun r hr => (r2_oth r).trans (r1_oth r hr)⟩
    rw [r2_oth .x10, r1_10, MachineState.getReg_x0]; decide
  · simp only [↓reduceIte] at hpc ⊢
    have hseg := sl.seg_CELL_EQ_YES
    unfold segW4_CELL_EQ_YES at hseg
    obtain ⟨h0, h1⟩ := codeSlice_w4Seq_cons hseg
    obtain ⟨h1', _⟩ := codeSlice_w4Seq_cons h1
    simp only [List.length_cons, List.length_nil] at h1'
    obtain ⟨s1, c1, pc1, m1, r1_10, r1_oth⟩ := ex_addi (by unfold IDX_W4_CELL_EQ_YES; omega) .x10 .x0 (by decide) 1
      (codeSlice_head h0) s hpc
    obtain ⟨s2, c2, pc2, m2, r2_oth⟩ := ex_jalr_x1 (by unfold IDX_W4_CELL_EQ_YES; omega) (by omega)
      (codeSlice_head h1') s1 pc1 ((r1_oth .x1 (by decide)).trans hx1)
    refine ⟨s2, c1.trans c2, pc2, m2.trans m1, ?_, fun r hr => (r2_oth r).trans (r1_oth r hr)⟩
    rw [r2_oth .x10, r1_10, MachineState.getReg_x0]; decide

private theorem cellEq_loop_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    {heap retIdx : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (hret : retIdx < 2 ^ 18)
    (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (cA cB : W4AnyCell) (hpA : cA.placed w4) (hpB : cB.placed w4)
    (len : Nat) (hlenA : len ≤ cA.capacity w4) (hlenB : len ≤ cB.capacity w4) (hlen_lt : len < 2 ^ 60) :
    ∀ (rem i : Nat) (s : State),
      i + rem = len →
      s.pc = pcAt IDX_W4_CELL_EQ_LOOP →
      s.getReg .x1 = pcAt retIdx →
      s.getReg .x11 = BitVec.ofNat 64 len →
      s.getReg .x12 = BitVec.ofNat 64 i →
      s.getReg .x18 = cA.pointer w4 heap →
      s.getReg .x19 = cB.pointer w4 heap →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ 11 * rem + 4 ∧
        t.pc = pcAt retIdx ∧ t.mem = s.mem ∧
        t.getReg .x10 = (if ∀ j, i ≤ j → j < len → s.getMem (atOffset (cA.pointer w4 heap) j) =
            s.getMem (atOffset (cB.pointer w4 heap) j) then 1#64 else 0#64) ∧
        (∀ r, r ∉ [.x10, .x12, .x13, .x14] → t.getReg r = s.getReg r) := by
  intro rem
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hseg := sl.seg_CELL_EQ_LOOP
  unfold segW4_CELL_EQ_LOOP at hseg
  obtain ⟨h0, h1⟩ := codeSlice_w4Seq_cons hseg
  obtain ⟨h2, h3⟩ := codeSlice_w4Seq_cons h1
  obtain ⟨h4, h5⟩ := codeSlice_w4Seq_cons h3
  obtain ⟨h6, h7⟩ := codeSlice_w4Seq_cons h5
  obtain ⟨h8, h9⟩ := codeSlice_w4Seq_cons h7
  obtain ⟨h10, h11⟩ := codeSlice_w4Seq_cons h9
  obtain ⟨h12, h13⟩ := codeSlice_w4Seq_cons h11
  obtain ⟨h14, h15⟩ := codeSlice_w4Seq_cons h13
  obtain ⟨h16, _⟩ := codeSlice_w4Seq_cons h15
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at h2 h4 h6 h8 h10 h12 h14 h16
  induction rem with
  | zero =>
    intro i s hsum hpc hx1 hx11 hx12 hx18 hx19
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1_oth⟩ := ex_bltu_jal (by unfold IDX_W4_CELL_EQ_LOOP; omega)
      (by unfold IDX_W4_CELL_EQ_YES; omega) .x12 .x11 (codeSlice_head h0) (codeSlice_head (codeSlice_tail h0)) s hpc
    have hnotlt : ¬ (s.getReg .x12).toNat < (s.getReg .x11).toNat := by
      rw [hx12, hx11, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [ite_eq_right hnotlt] at pc1
    obtain ⟨s2, c2, pc2, m2, r2_10, r2_oth⟩ := ex_cellEq_ret hw3 true retIdx hret s1 pc1 ((r1_oth .x1).trans hx1)
    refine ⟨s2, bs1 + 2, c1.trans c2, by omega, pc2, m2.trans m1, ?_, fun r hr => ?_⟩
    · have hall : ∀ j, i ≤ j → j < len → s.getMem (atOffset (cA.pointer w4 heap) j) =
          s.getMem (atOffset (cB.pointer w4 heap) j) := fun j h1 h2 => by omega
      rw [ite_eq_left hall]; exact r2_10
    · have hne10 : r ≠ .x10 := fun h => hr (by simp [h])
      exact (r2_oth r hne10).trans (r1_oth r)
  | succ rem' ih =>
    intro i s hsum hpc hx1 hx11 hx12 hx18 hx19
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1_oth⟩ := ex_bltu_jal (by unfold IDX_W4_CELL_EQ_LOOP; omega)
      (by unfold IDX_W4_CELL_EQ_YES; omega) .x12 .x11 (codeSlice_head h0) (codeSlice_head (codeSlice_tail h0)) s hpc
    have hlt : (s.getReg .x12).toNat < (s.getReg .x11).toNat := by
      rw [hx12, hx11, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, c2, pc2, m2, r2_13, r2_oth⟩ := ex_slli (by unfold IDX_W4_CELL_EQ_LOOP; omega) .x13 .x12 (by decide) 3#6
      (codeSlice_head h2) s1 pc1
    have h13_val : s2.getReg .x13 = BitVec.ofNat 64 (8 * i) := by
      rw [r2_13, r1_oth .x12, hx12]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have h8 : 2 ^ (3 % 2 ^ 6) = 8 := by decide
      rw [h8]; omega
    obtain ⟨s3, c3, pc3, m3, r3_14, r3_oth⟩ := ex_add (by unfold IDX_W4_CELL_EQ_LOOP; omega) .x14 .x18 .x13 (by decide)
      (codeSlice_head h4) s2 pc2
    have h3_14 : s3.getReg .x14 = atOffset (cA.pointer w4 heap) i := by
      rw [r3_14, r2_oth .x18 (by decide), r1_oth .x18, hx18, h13_val]; rfl
    have hvalidA : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s3.getReg .x14 + signExtend12 0) := by
      rw [h3_14, signExtend12_zero, BitVec.add_zero]
      exact acc.w4AnyCell_digit cA hpA i (by omega)
    obtain ⟨s4, c4, pc4, m4, r4_10, r4_oth⟩ := ex_load_cell_mem (by unfold IDX_W4_CELL_EQ_LOOP; omega) .x10 .x14 (by decide) 0
      (codeSlice_head h6) s3 pc3 hvalidA
    have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
    have h4_10 : s4.getReg .x10 = s.getMem (atOffset (cA.pointer w4 heap) i) := by
      rw [r4_10, h3_14, signExtend12_zero, BitVec.add_zero]; exact congrFun hm30 _
    obtain ⟨s5, c5, pc5, m5, r5_14, r5_oth⟩ := ex_add (by unfold IDX_W4_CELL_EQ_LOOP; omega) .x14 .x19 .x13 (by decide)
      (codeSlice_head h8) s4 pc4
    have h5_14 : s5.getReg .x14 = atOffset (cB.pointer w4 heap) i := by
      rw [r5_14, r4_oth .x19 (by decide), r3_oth .x19 (by decide), r2_oth .x19 (by decide), r1_oth .x19, hx19,
        r4_oth .x13 (by decide), r3_oth .x13 (by decide), h13_val]; rfl
    have hvalidB : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s5.getReg .x14 + signExtend12 0) := by
      rw [h5_14, signExtend12_zero, BitVec.add_zero]
      exact acc.w4AnyCell_digit cB hpB i (by omega)
    obtain ⟨s6, c6, pc6, m6, r6_13, r6_oth⟩ := ex_load_cell_mem (by unfold IDX_W4_CELL_EQ_LOOP; omega) .x13 .x14 (by decide) 0
      (codeSlice_head h10) s5 pc5 hvalidB
    have hm50 : s5.mem = s.mem := m5.trans (m4.trans hm30)
    have h6_13 : s6.getReg .x13 = s.getMem (atOffset (cB.pointer w4 heap) i) := by
      rw [r6_13, h5_14, signExtend12_zero, BitVec.add_zero]; exact congrFun hm50 _
    have h6_10 : s6.getReg .x10 = s.getMem (atOffset (cA.pointer w4 heap) i) := by
      rw [r6_oth .x10 (by decide), r5_oth .x10 (by decide), h4_10]
    obtain ⟨s7, bs7, c7, hbs7, pc7, m7, r7_oth⟩ := ex_beq_jal (by unfold IDX_W4_CELL_EQ_LOOP; omega)
      (by unfold IDX_W4_CELL_EQ_NO; omega) .x10 .x13 (codeSlice_head h12) (codeSlice_head (codeSlice_tail h12)) s6 pc6
    have hc_to7 := (((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7
    have hm70 : s7.mem = s.mem := m7.trans (m6.trans hm50)
    have hpres7 : ∀ r, r ∉ [.x10, .x12, .x13, .x14] → s7.getReg r = s.getReg r := by
      intro r hr
      have h10 : r ≠ .x10 := fun h => hr (by simp [h])
      have h13 : r ≠ .x13 := fun h => hr (by simp [h])
      have h14 : r ≠ .x14 := fun h => hr (by simp [h])
      exact (r7_oth r).trans ((r6_oth r h13).trans ((r5_oth r h14).trans ((r4_oth r h10).trans
        ((r3_oth r h14).trans ((r2_oth r h13).trans (r1_oth r))))))
    by_cases hcur : s.getMem (atOffset (cA.pointer w4 heap) i) = s.getMem (atOffset (cB.pointer w4 heap) i)
    · have hcur_reg : s6.getReg .x10 = s6.getReg .x13 := by rw [h6_10, h6_13, hcur]
      rw [ite_eq_left hcur_reg] at pc7
      obtain ⟨s8, c8, pc8, m8, r8_12, r8_oth⟩ := ex_addi (by unfold IDX_W4_CELL_EQ_LOOP; omega) .x12 .x12 (by decide) 1
        (codeSlice_head h14) s7 pc7
      obtain ⟨s9, c9, pc9, m9, r9_oth⟩ := ex_jal_x0 (by unfold IDX_W4_CELL_EQ_LOOP; omega)
        (by unfold IDX_W4_CELL_EQ_LOOP; omega) (codeSlice_head h16) s8 pc8
      have h9_12 : s9.getReg .x12 = BitVec.ofNat 64 (i + 1) := by
        rw [r9_oth .x12, r8_12, r7_oth .x12, r6_oth .x12 (by decide), r5_oth .x12 (by decide),
          r4_oth .x12 (by decide), r3_oth .x12 (by decide), r2_oth .x12 (by decide), r1_oth .x12, hx12]
        rw [show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, ← BitVec.ofNat_add]
      have hm90 : s9.mem = s.mem := m9.trans (m8.trans hm70)
      have hpres9 : ∀ r, r ∉ [.x10, .x12, .x13, .x14] → s9.getReg r = s.getReg r := fun r hr =>
        (r9_oth r).trans ((r8_oth r (fun h => hr (by simp [h]))).trans (hpres7 r hr))
      obtain ⟨t, stRec, cRec, hstRec, pcRec, mRec, rRec_10, rRec_oth⟩ := ih (i + 1) s9 (by omega) pc9
        ((hpres9 .x1 (by decide)).trans hx1) ((hpres9 .x11 (by decide)).trans hx11) h9_12
        ((hpres9 .x18 (by decide)).trans hx18) ((hpres9 .x19 (by decide)).trans hx19)
      refine ⟨t, bs1 + 1 + 1 + 1 + 1 + 1 + bs7 + 1 + 1 + stRec, ((hc_to7.trans c8).trans c9).trans cRec,
        by omega, pcRec, mRec.trans hm90, ?_, fun r hr => (rRec_oth r hr).trans (hpres9 r hr)⟩
      rw [rRec_10]
      have hiff : (∀ j, i + 1 ≤ j → j < len → s9.getMem (atOffset (cA.pointer w4 heap) j) =
            s9.getMem (atOffset (cB.pointer w4 heap) j)) ↔
          (∀ j, i ≤ j → j < len → s.getMem (atOffset (cA.pointer w4 heap) j) =
            s.getMem (atOffset (cB.pointer w4 heap) j)) := by
        simp only [MachineState.getMem, hm90]
        constructor
        · intro h j hj1 hj2; by_cases hij : j = i
          · subst hij; exact hcur
          · exact h j (by omega) hj2
        · intro h j hj1 hj2; exact h j (by omega) hj2
      by_cases hP : ∀ j, i ≤ j → j < len → s.getMem (atOffset (cA.pointer w4 heap) j) =
          s.getMem (atOffset (cB.pointer w4 heap) j)
      · rw [ite_eq_left (hiff.mpr hP), ite_eq_left hP]
      · rw [ite_eq_right (fun h => hP (hiff.mp h)), ite_eq_right hP]
    · have hcur_ne : s6.getReg .x10 ≠ s6.getReg .x13 := by rw [h6_10, h6_13]; exact hcur
      rw [ite_eq_right hcur_ne] at pc7
      obtain ⟨s8, c8, pc8, m8, r8_10, r8_oth⟩ := ex_cellEq_ret hw3 false retIdx hret s7 pc7
        ((hpres7 .x1 (by decide)).trans hx1)
      refine ⟨s8, bs1 + 1 + 1 + 1 + 1 + 1 + bs7 + 2, hc_to7.trans c8, by omega, pc8, m8.trans hm70, ?_,
        fun r hr => (r8_oth r (fun h => hr (by simp [h]))).trans (hpres7 r hr)⟩
      have hnotall : ¬ ∀ j, i ≤ j → j < len → s.getMem (atOffset (cA.pointer w4 heap) j) =
          s.getMem (atOffset (cB.pointer w4 heap) j) := fun h => hcur (h i le_rfl (by omega))
      rw [ite_eq_right hnotall]; exact r8_10

/-- Master execution theorem for `CELL_EQ_SUB` (`IDX_W4_CELL_EQ_SUB`):
checks exact value equality of two live positive `Digit32Cell`s at `x18, x19`, returning
`x10 = 1` iff equal (`0` otherwise), preserving `x2..x9, x18..x30`, in `≤ 14 + 11 * lenA` cycles! -/
theorem sub_cell_eq_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    {heap retIdx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hw3 : w4.bkzCfg.w3Mode = true) (hret : retIdx < 2 ^ 18)
    (s : State) (hpc : s.pc = pcAt IDX_W4_CELL_EQ_SUB) (hx1 : s.getReg .x1 = pcAt retIdx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (cA cB : W4AnyCell) (hpA : cA.placed w4) (hlA : W4IsLive live w3Live w4Live cA)
    (hpB : cB.placed w4) (hlB : W4IsLive live w3Live w4Live cB)
    (hposA : 0 < w4CellVal cells w3Cells w4Cells cA) (hposB : 0 < w4CellVal cells w3Cells w4Cells cB)
    (hcapA : cA.capacity w4 < 2 ^ 60)
    (hx18 : s.getReg .x18 = cA.pointer w4 heap) (hx19 : s.getReg .x19 = cB.pointer w4 heap) :
    ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧
      st ≤ 14 + 11 * Digit32Cell.usedLength s (cA.pointer w4 heap) ∧
      t.pc = pcAt retIdx ∧ t.mem = s.mem ∧
      t.getReg .x10 = (if w4CellVal cells w3Cells w4Cells cA = w4CellVal cells w3Cells w4Cells cB then 1#64 else 0#64) ∧
      (∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14] → t.getReg r = s.getReg r) := by
  have ⟨vA, veqA⟩ := realizes.cellValid_any cA hpA hlA
  have ⟨vB, veqB⟩ := realizes.cellValid_any cB hpB hlB
  have hiff := digit32Cell_pos_eq_iff vA vB (veqA ▸ hposA) (veqB ▸ hposB)
  rw [veqA, veqB] at hiff
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hseg := sl.seg_CELL_EQ_SUB
  unfold segW4_CELL_EQ_SUB at hseg
  obtain ⟨h0, h1⟩ := codeSlice_w4Seq_cons hseg
  obtain ⟨h2, h3⟩ := codeSlice_w4Seq_cons h1
  obtain ⟨h4, h5⟩ := codeSlice_w4Seq_cons h3
  obtain ⟨h6, h7⟩ := codeSlice_w4Seq_cons h5
  obtain ⟨h8, h9⟩ := codeSlice_w4Seq_cons h7
  obtain ⟨h10, h11⟩ := codeSlice_w4Seq_cons h9
  obtain ⟨h12, _⟩ := codeSlice_w4Seq_cons h11
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at h2 h4 h6 h8 h10 h12
  have hvalA16 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s.getReg .x18 + signExtend12 (-16)) := by
    rw [hx18, signExtend12_neg16, add_neg16]; exact acc.w4AnyCell_length cA hpA
  obtain ⟨s1, c1, pc1, m1, r1_11, r1_oth⟩ := ex_load_cell_mem (by unfold IDX_W4_CELL_EQ_SUB; omega)
    .x11 .x18 (by decide) (-16) (codeSlice_head h0) s hpc hvalA16
  have h1_11 : s1.getReg .x11 = s.getMem (cA.pointer w4 heap - 16) := by
    rw [r1_11, hx18, signExtend12_neg16, add_neg16]
  have hvalB16 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s1.getReg .x19 + signExtend12 (-16)) := by
    rw [r1_oth .x19 (by decide), hx19, signExtend12_neg16, add_neg16]; exact acc.w4AnyCell_length cB hpB
  obtain ⟨s2, c2, pc2, m2, r2_12, r2_oth⟩ := ex_load_cell_mem (by unfold IDX_W4_CELL_EQ_SUB; omega)
    .x12 .x19 (by decide) (-16) (codeSlice_head h2) s1 pc1 hvalB16
  have h2_12 : s2.getReg .x12 = s.getMem (cB.pointer w4 heap - 16) := by
    rw [r2_12, r1_oth .x19 (by decide), hx19, signExtend12_neg16, add_neg16]; exact congrFun m1 _
  have h2_11 : s2.getReg .x11 = s.getMem (cA.pointer w4 heap - 16) := (r2_oth .x11 (by decide)).trans h1_11
  obtain ⟨s3, bs3, c3, hbs3, pc3, m3, r3_oth⟩ := ex_beq_jal (by unfold IDX_W4_CELL_EQ_SUB; omega)
    (by unfold IDX_W4_CELL_EQ_NO; omega) .x11 .x12 (codeSlice_head h4) (codeSlice_head (codeSlice_tail h4)) s2 pc2
  have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
  have hpres3 : ∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14] → s3.getReg r = s.getReg r := fun r hr =>
    (r3_oth r).trans ((r2_oth r (fun h => hr (by simp [h]))).trans (r1_oth r (fun h => hr (by simp [h]))))
  by_cases hlen_eq : s.getMem (cA.pointer w4 heap - 16) = s.getMem (cB.pointer w4 heap - 16)
  · rw [ite_eq_left (by rw [h2_11, h2_12, hlen_eq])] at pc3
    have hvalA8 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s3.getReg .x18 + signExtend12 (-8)) := by
      rw [hpres3 .x18 (by decide), hx18, signExtend12_neg8, add_neg8]; exact acc.w4AnyCell_sign cA hpA
    obtain ⟨s4, c4, pc4, m4, r4_13, r4_oth⟩ := ex_load_cell_mem (by unfold IDX_W4_CELL_EQ_SUB; omega)
      .x13 .x18 (by decide) (-8) (codeSlice_head h6) s3 pc3 hvalA8
    have h4_13 : s4.getReg .x13 = s.getMem (cA.pointer w4 heap - 8) := by
      rw [r4_13, hpres3 .x18 (by decide), hx18, signExtend12_neg8, add_neg8]; exact congrFun hm30 _
    have hvalB8 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s4.getReg .x19 + signExtend12 (-8)) := by
      rw [r4_oth .x19 (by decide), hpres3 .x19 (by decide), hx19, signExtend12_neg8, add_neg8]; exact acc.w4AnyCell_sign cB hpB
    obtain ⟨s5, c5, pc5, m5, r5_14, r5_oth⟩ := ex_load_cell_mem (by unfold IDX_W4_CELL_EQ_SUB; omega)
      .x14 .x19 (by decide) (-8) (codeSlice_head h8) s4 pc4 hvalB8
    have h5_14 : s5.getReg .x14 = s.getMem (cB.pointer w4 heap - 8) := by
      rw [r5_14, r4_oth .x19 (by decide), hpres3 .x19 (by decide), hx19, signExtend12_neg8, add_neg8]
      exact congrFun (m4.trans hm30) _
    have h5_13 : s5.getReg .x13 = s.getMem (cA.pointer w4 heap - 8) := (r5_oth .x13 (by decide)).trans h4_13
    obtain ⟨s6, bs6, c6, hbs6, pc6, m6, r6_oth⟩ := ex_beq_jal (by unfold IDX_W4_CELL_EQ_SUB; omega)
      (by unfold IDX_W4_CELL_EQ_NO; omega) .x13 .x14 (codeSlice_head h10) (codeSlice_head (codeSlice_tail h10)) s5 pc5
    have hm60 : s6.mem = s.mem := m6.trans (m5.trans (m4.trans hm30))
    have hpres6 : ∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14] → s6.getReg r = s.getReg r := fun r hr =>
      (r6_oth r).trans ((r5_oth r (fun h => hr (by simp [h]))).trans ((r4_oth r (fun h => hr (by simp [h]))).trans (hpres3 r hr)))
    by_cases hsgn_eq : s.getMem (cA.pointer w4 heap - 8) = s.getMem (cB.pointer w4 heap - 8)
    · rw [ite_eq_left (by rw [h5_13, h5_14, hsgn_eq])] at pc6
      obtain ⟨s7, c7, pc7, m7, r7_12, r7_oth⟩ := ex_addi (by unfold IDX_W4_CELL_EQ_SUB; omega) .x12 .x0 (by decide) 0
        (codeSlice_head h12) s6 pc6
      have hm70 : s7.mem = s.mem := m7.trans hm60
      have h7_11 : s7.getReg .x11 = BitVec.ofNat 64 (Digit32Cell.usedLength s (cA.pointer w4 heap)) := by
        rw [r7_oth .x11 (by decide), r6_oth .x11, r5_oth .x11 (by decide), r4_oth .x11 (by decide),
          r3_oth .x11, h2_11]
        exact (ofNat_toNat_self _).symm
      have h7_12 : s7.getReg .x12 = BitVec.ofNat 64 0 := by rw [r7_12, MachineState.getReg_x0]; decide
      have hlenB_eq : Digit32Cell.usedLength s (cA.pointer w4 heap) = Digit32Cell.usedLength s (cB.pointer w4 heap) :=
        congrArg BitVec.toNat hlen_eq
      have hpres7 : ∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14] → s7.getReg r = s.getReg r := fun r hr =>
        (r7_oth r (fun h => hr (by simp [h]))).trans (hpres6 r hr)
      obtain ⟨t, stL, cL, hstL, pcL, mL, rL_10, rL_oth⟩ := cellEq_loop_at hw3 hret acc cA cB hpA hpB
        (Digit32Cell.usedLength s (cA.pointer w4 heap)) vA.fits (hlenB_eq ▸ vB.fits) (lt_of_le_of_lt vA.fits hcapA)
        (Digit32Cell.usedLength s (cA.pointer w4 heap)) 0 s7 (Nat.zero_add _)
        (by simpa only [IDX_W4_CELL_EQ_SUB, IDX_W4_CELL_EQ_LOOP] using pc7)
        ((hpres7 .x1 (by decide)).trans hx1) h7_11 h7_12
        ((hpres7 .x18 (by decide)).trans hx18) ((hpres7 .x19 (by decide)).trans hx19)
      refine ⟨t, 1 + 1 + bs3 + 1 + 1 + bs6 + 1 + stL, ((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans cL,
        by omega, pcL, mL.trans hm70, ?_, fun r hr => (rL_oth r (by
          intro h; apply hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with rfl | rfl | rfl | rfl <;> simp)).trans (hpres7 r hr)⟩
      rw [rL_10]
      have hcond_iff : (∀ j, 0 ≤ j → j < Digit32Cell.usedLength s (cA.pointer w4 heap) →
            s7.getMem (atOffset (cA.pointer w4 heap) j) = s7.getMem (atOffset (cB.pointer w4 heap) j)) ↔
          w4CellVal cells w3Cells w4Cells cA = w4CellVal cells w3Cells w4Cells cB := by
        rw [hiff]
        simp only [MachineState.getMem, hm70, Nat.zero_le, forall_const]
        exact ⟨fun h => ⟨hlen_eq, hsgn_eq, h⟩, fun h => h.2.2⟩
      by_cases heq : w4CellVal cells w3Cells w4Cells cA = w4CellVal cells w3Cells w4Cells cB
      · rw [ite_eq_left (hcond_iff.mpr heq), ite_eq_left heq]
      · rw [ite_eq_right (fun h => heq (hcond_iff.mp h)), ite_eq_right heq]
    · rw [ite_eq_right (by rw [h5_13, h5_14]; exact hsgn_eq)] at pc6
      obtain ⟨s7, c7, pc7, m7, r7_10, r7_oth⟩ := ex_cellEq_ret hw3 false retIdx hret s6 pc6
        ((hpres6 .x1 (by decide)).trans hx1)
      refine ⟨s7, 1 + 1 + bs3 + 1 + 1 + bs6 + 2, (((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7,
        by omega, pc7, m7.trans hm60, ?_, fun r hr => (r7_oth r (fun h => hr (by simp [h]))).trans (hpres6 r hr)⟩
      have hne : w4CellVal cells w3Cells w4Cells cA ≠ w4CellVal cells w3Cells w4Cells cB :=
        fun h => hsgn_eq (hiff.mp h).2.1
      rw [ite_eq_right hne]; exact r7_10
  · rw [ite_eq_right (by rw [h2_11, h2_12]; exact hlen_eq)] at pc3
    obtain ⟨s4, c4, pc4, m4, r4_10, r4_oth⟩ := ex_cellEq_ret hw3 false retIdx hret s3 pc3
      ((hpres3 .x1 (by decide)).trans hx1)
    refine ⟨s4, 1 + 1 + bs3 + 2, ((c1.trans c2).trans c3).trans c4, by omega, pc4, m4.trans hm30, ?_,
      fun r hr => (r4_oth r (fun h => hr (by simp [h]))).trans (hpres3 r hr)⟩
    have hne : w4CellVal cells w3Cells w4Cells cA ≠ w4CellVal cells w3Cells w4Cells cB :=
      fun h => hlen_eq (hiff.mp h).1
    rw [ite_eq_right hne]; exact r4_10

/-! ## Section 2: `LOG2_SUB` Execution Proof -/

private theorem log2_norm_loop_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    (hw3 : w4.bkzCfg.w3Mode = true) :
    ∀ (fuel m sh : Nat) (s : State),
      0 < m → m < 2 ^ 32 → m * 2 ^ fuel ≥ 2 ^ 31 → sh + fuel ≤ 64 →
      s.pc = pcAt IDX_W4_LOG2_NORM →
      s.getReg .x12 = BitVec.ofNat 64 m →
      s.getReg .x15 = BitVec.ofNat 64 sh →
      s.getReg .x16 = BitVec.ofNat 64 (2 ^ 31) →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ 5 * fuel + 2 ∧
        t.pc = pcAt IDX_W4_LOG2_NORM_DONE ∧ t.mem = s.mem ∧
        t.getReg .x12 = BitVec.ofNat 64 (log2NormStep fuel m sh).1 ∧
        t.getReg .x15 = BitVec.ofNat 64 (log2NormStep fuel m sh).2 ∧
        (∀ r, r ∉ [.x12, .x15] → t.getReg r = s.getReg r) := by
  intro fuel
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hseg := sl.seg_LOG2_NORM
  unfold segW4_LOG2_NORM at hseg
  obtain ⟨h0, h1⟩ := codeSlice_w4Seq_cons hseg
  obtain ⟨h2, h3⟩ := codeSlice_w4Seq_cons h1
  obtain ⟨h4, h5⟩ := codeSlice_w4Seq_cons h3
  obtain ⟨h6, _⟩ := codeSlice_w4Seq_cons h5
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at h2 h4 h6
  induction fuel with
  | zero =>
    intro m sh s _ hm32 hge _ hpc hx12 hx15 hx16
    simp only [Nat.pow_zero, Nat.mul_one] at hge
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1_oth⟩ := ex_bltu_jal (by unfold IDX_W4_LOG2_NORM; omega)
      (by unfold IDX_W4_LOG2_NORM_DONE; omega) .x12 .x16 (codeSlice_head h0) (codeSlice_head (codeSlice_tail h0)) s hpc
    have hnotlt : ¬ (s.getReg .x12).toNat < (s.getReg .x16).toNat := by
      rw [hx12, hx16, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [ite_eq_right hnotlt] at pc1
    exact ⟨s1, bs1, c1, by omega, pc1, m1, (r1_oth .x12).trans hx12, (r1_oth .x15).trans hx15, fun r _ => r1_oth r⟩
  | succ f ih =>
    intro m sh s hm0 hm32 hge hshf hpc hx12 hx15 hx16
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1_oth⟩ := ex_bltu_jal (by unfold IDX_W4_LOG2_NORM; omega)
      (by unfold IDX_W4_LOG2_NORM_DONE; omega) .x12 .x16 (codeSlice_head h0) (codeSlice_head (codeSlice_tail h0)) s hpc
    unfold log2NormStep
    by_cases h31 : 2 ^ 31 ≤ m
    · rw [ite_eq_left h31]
      have hnotlt : ¬ (s.getReg .x12).toNat < (s.getReg .x16).toNat := by
        rw [hx12, hx16, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      rw [ite_eq_right hnotlt] at pc1
      exact ⟨s1, bs1, c1, by omega, pc1, m1, (r1_oth .x12).trans hx12, (r1_oth .x15).trans hx15, fun r _ => r1_oth r⟩
    · rw [ite_eq_right h31]
      have hlt : (s.getReg .x12).toNat < (s.getReg .x16).toNat := by
        rw [hx12, hx16, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      rw [ite_eq_left hlt] at pc1
      obtain ⟨s2, c2, pc2, m2, r2_12, r2_oth⟩ := ex_slli (by unfold IDX_W4_LOG2_NORM; omega) .x12 .x12 (by decide) 1#6
        (codeSlice_head h2) s1 pc1
      obtain ⟨s3, c3, pc3, m3, r3_15, r3_oth⟩ := ex_addi (by unfold IDX_W4_LOG2_NORM; omega) .x15 .x15 (by decide) 1
        (codeSlice_head h4) s2 pc2
      obtain ⟨s4, c4, pc4, m4, r4_oth⟩ := ex_jal_x0 (by unfold IDX_W4_LOG2_NORM; omega)
        (by unfold IDX_W4_LOG2_NORM; omega) (codeSlice_head h6) s3 pc3
      have h4_12 : s4.getReg .x12 = BitVec.ofNat 64 (2 * m) := by
        rw [r4_oth .x12, r3_oth .x12 (by decide), r2_12, r1_oth .x12, hx12]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        have h2 : 2 ^ (1 % 2 ^ 6) = 2 := by decide
        rw [h2]; omega
      have h4_15 : s4.getReg .x15 = BitVec.ofNat 64 (sh + 1) := by
        rw [r4_oth .x15, r3_15, r2_oth .x15 (by decide), r1_oth .x15, hx15,
          show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, ← BitVec.ofNat_add]
      have h4_16 : s4.getReg .x16 = BitVec.ofNat 64 (2 ^ 31) := by
        rw [r4_oth .x16, r3_oth .x16 (by decide), r2_oth .x16 (by decide), r1_oth .x16, hx16]
      have hge' : 2 * m * 2 ^ f ≥ 2 ^ 31 := by
        have : 2 * m * 2 ^ f = m * 2 ^ (f + 1) := by rw [pow_succ]; ring
        omega
      obtain ⟨t, stR, cR, hstR, pcR, mR, rR_12, rR_15, rR_oth⟩ := ih (2 * m) (sh + 1) s4
        (by omega) (by omega) hge' (by omega) pc4 h4_12 h4_15 h4_16
      refine ⟨t, bs1 + 1 + 1 + 1 + stR, (((c1.trans c2).trans c3).trans c4).trans cR, by omega, pcR,
        mR.trans (m4.trans (m3.trans (m2.trans m1))), rR_12, rR_15, fun r hr => ?_⟩
      have h12 : r ≠ .x12 := fun h => hr (by simp [h])
      have h15 : r ≠ .x15 := fun h => hr (by simp [h])
      exact (rR_oth r hr).trans ((r4_oth r).trans ((r3_oth r h15).trans ((r2_oth r h12).trans (r1_oth r))))

private theorem log2_sq_loop_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    (hw3 : w4.bkzCfg.w3Mode = true) :
    ∀ (cnt m frac : Nat) (s : State),
      2 ^ 31 ≤ m → m < 2 ^ 32 → (frac + 1) * 2 ^ cnt < 2 ^ 32 →
      s.pc = pcAt IDX_W4_LOG2_SQ_LOOP →
      s.getReg .x12 = BitVec.ofNat 64 m →
      s.getReg .x14 = BitVec.ofNat 64 frac →
      s.getReg .x15 = BitVec.ofNat 64 cnt →
      s.getReg .x16 = BitVec.ofNat 64 (2 ^ 32) →
      ∃ t st cy, Cps (w4Image w4 esc) regions s t st cy ∧ st ≤ 13 * cnt + 2 ∧ cy ≤ 14 * cnt + 2 ∧
        t.pc = pcAt IDX_W4_LOG2_SQ_DONE ∧ t.mem = s.mem ∧
        t.getReg .x14 = BitVec.ofNat 64 (log2SqStep cnt m frac) ∧
        (∀ r, r ∉ [.x12, .x14, .x15, .x31] → t.getReg r = s.getReg r) := by
  intro cnt
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hsegL := sl.seg_LOG2_SQ_LOOP
  unfold segW4_LOG2_SQ_LOOP at hsegL
  obtain ⟨h0, h1⟩ := codeSlice_w4Seq_cons hsegL
  obtain ⟨h2, h3⟩ := codeSlice_w4Seq_cons h1
  obtain ⟨h4, h5⟩ := codeSlice_w4Seq_cons h3
  obtain ⟨h6, h7⟩ := codeSlice_w4Seq_cons h5
  obtain ⟨h8, h9⟩ := codeSlice_w4Seq_cons h7
  obtain ⟨h10, h11⟩ := codeSlice_w4Seq_cons h9
  obtain ⟨h12, _⟩ := codeSlice_w4Seq_cons h11
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at h2 h4 h6 h8 h10 h12
  have hsegB := sl.seg_LOG2_SQ_BIT0
  unfold segW4_LOG2_SQ_BIT0 at hsegB
  obtain ⟨hb0, hb1⟩ := codeSlice_w4Seq_cons hsegB
  obtain ⟨hb2, _⟩ := codeSlice_w4Seq_cons hb1
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at hb2
  induction cnt with
  | zero =>
    intro m frac s _ _ _ hpc _ hx14 hx15 _
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1_oth⟩ := ex_bne_jal (by unfold IDX_W4_LOG2_SQ_LOOP; omega)
      (by unfold IDX_W4_LOG2_SQ_DONE; omega) .x15 .x0 (codeSlice_head h0) (codeSlice_head (codeSlice_tail h0)) s hpc
    have heq0 : s.getReg .x15 = s.getReg .x0 := by rw [hx15]; rfl
    rw [ite_eq_right (not_not.mpr heq0)] at pc1
    exact ⟨s1, bs1, bs1, c1, by omega, by omega, pc1, m1, (r1_oth .x14).trans hx14, fun r _ => r1_oth r⟩
  | succ c ih =>
    intro m frac s hm1 hm2 hfrac hpc hx12 hx14 hx15 hx16
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1_oth⟩ := ex_bne_jal (by unfold IDX_W4_LOG2_SQ_LOOP; omega)
      (by unfold IDX_W4_LOG2_SQ_DONE; omega) .x15 .x0 (codeSlice_head h0) (codeSlice_head (codeSlice_tail h0)) s hpc
    have hne0 : s.getReg .x15 ≠ s.getReg .x0 := by
      rw [hx15]; intro h; have := congrArg BitVec.toNat h
      have hc_lt : c + 1 < 2 ^ 64 := by
        have h1 : 2 ^ (c + 1) < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos frac)) hfrac
        have h2 : c + 1 < 2 ^ (c + 1) := Nat.lt_two_pow_self
        omega
      simp only [BitVec.toNat_ofNat, MachineState.getReg_x0, BitVec.toNat_zero, Nat.mod_eq_of_lt hc_lt] at this
      omega
    rw [ite_eq_left hne0] at pc1
    obtain ⟨s2, c2, pc2, m2, r2_12, r2_oth⟩ := ex_mul (by unfold IDX_W4_LOG2_SQ_LOOP; omega) .x12 .x12 .x12 (by decide)
      (codeSlice_head h2) s1 pc1
    obtain ⟨s3, c3, pc3, m3, r3_12, r3_oth⟩ := ex_srli (by unfold IDX_W4_LOG2_SQ_LOOP; omega) .x12 .x12 (by decide) 31#6
      (codeSlice_head h4) s2 pc2
    set m' := (m * m) / 2 ^ 31
    have h3_12 : s3.getReg .x12 = BitVec.ofNat 64 m' := by
      rw [r3_12, r2_12, r1_oth .x12, hx12, ← BitVec.ofNat_mul]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have hmm : m * m < 2 ^ 64 := lt_of_lt_of_le (Nat.mul_lt_mul'' hm2 hm2) (by decide)
      rw [Nat.mod_eq_of_lt hmm, Nat.shiftRight_eq_div_pow, show 31 % 2 ^ 6 = 31 by decide]
      exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hmm)).symm
    obtain ⟨s4, c4, pc4, m4, r4_14, r4_oth⟩ := ex_slli (by unfold IDX_W4_LOG2_SQ_LOOP; omega) .x14 .x14 (by decide) 1#6
      (codeSlice_head h6) s3 pc3
    have h4_14 : s4.getReg .x14 = BitVec.ofNat 64 (2 * frac) := by
      rw [r4_14, r3_oth .x14 (by decide), r2_oth .x14 (by decide), r1_oth .x14, hx14]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have h2 : 2 ^ (1 % 2 ^ 6) = 2 := by decide
      have hf64 : 2 * frac < 2 ^ 64 := by
        have hfc : frac + 1 < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) hfrac
        omega
      rw [h2]; omega
    obtain ⟨s5, bs5, c5, hbs5, pc5, m5, r5_oth⟩ := ex_sltu_beq_jal (by unfold IDX_W4_LOG2_SQ_LOOP; omega)
      (by unfold IDX_W4_LOG2_SQ_BIT0; omega) .x12 .x16
      (codeSlice_head h8) (codeSlice_head (codeSlice_tail h8)) (codeSlice_head (codeSlice_tail (codeSlice_tail h8))) s4 pc4
    have h4_12 : s4.getReg .x12 = BitVec.ofNat 64 m' := (r4_oth .x12 (by decide)).trans h3_12
    have h4_16 : s4.getReg .x16 = BitVec.ofNat 64 (2 ^ 32) :=
      (r4_oth .x16 (by decide)).trans ((r3_oth .x16 (by decide)).trans ((r2_oth .x16 (by decide)).trans ((r1_oth .x16).trans hx16)))
    have hm'_ge : 2 ^ 31 ≤ m' := (Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.mul_le_mul hm1 hm1)
    have hm'_lt : m' < 2 ^ 33 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (lt_of_lt_of_le (Nat.mul_lt_mul'' hm2 hm2) (by decide))
    have hcond_iff : (s4.getReg .x12).toNat < (s4.getReg .x16).toNat ↔ m' < 2 ^ 32 := by
      rw [h4_12, h4_16, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hpres5 : ∀ r, r ∉ [.x12, .x14, .x15, .x31] → s5.getReg r = s.getReg r := fun r hr =>
      (r5_oth r (fun h => hr (by simp [h]))).trans ((r4_oth r (fun h => hr (by simp [h]))).trans
        ((r3_oth r (fun h => hr (by simp [h]))).trans ((r2_oth r (fun h => hr (by simp [h]))).trans (r1_oth r))))
    have hm50 : s5.mem = s.mem := m5.trans (m4.trans (m3.trans (m2.trans m1)))
    have h5_15 : s5.getReg .x15 = BitVec.ofNat 64 (c + 1) :=
      (r5_oth .x15 (by decide)).trans ((r4_oth .x15 (by decide)).trans ((r3_oth .x15 (by decide)).trans
        ((r2_oth .x15 (by decide)).trans ((r1_oth .x15).trans hx15))))
    -- Helper from `IDX_W4_LOG2_SQ_BIT0` to `IDX_W4_LOG2_SQ_LOOP` + `ih`:
    have hfinish : ∀ (mNext fNext : Nat) (sB : State),
        2 ^ 31 ≤ mNext → mNext < 2 ^ 32 → (fNext + 1) * 2 ^ c < 2 ^ 32 →
        sB.pc = pcAt IDX_W4_LOG2_SQ_BIT0 →
        sB.mem = s.mem →
        sB.getReg .x12 = BitVec.ofNat 64 mNext →
        sB.getReg .x14 = BitVec.ofNat 64 fNext →
        sB.getReg .x15 = BitVec.ofNat 64 (c + 1) →
        (∀ r, r ∉ [.x12, .x14, .x15, .x31] → sB.getReg r = s.getReg r) →
        ∃ t st' cy', Cps (w4Image w4 esc) regions sB t st' cy' ∧
          st' ≤ 13 * c + 4 ∧ cy' ≤ 14 * c + 4 ∧
          t.pc = pcAt IDX_W4_LOG2_SQ_DONE ∧ t.mem = s.mem ∧
          t.getReg .x14 = BitVec.ofNat 64 (log2SqStep c mNext fNext) ∧
          (∀ r, r ∉ [.x12, .x14, .x15, .x31] → t.getReg r = s.getReg r) := by
      intro mNext fNext sB hmn1 hmn2 hfN hpcB hmB hB12 hB14 hB15 hBpres
      obtain ⟨s8, c8, pc8, m8, r8_15, r8_oth⟩ := ex_addi (by unfold IDX_W4_LOG2_SQ_BIT0; omega) .x15 .x15 (by decide) (-1)
        (codeSlice_head hb0) sB hpcB
      obtain ⟨s9, c9, pc9, m9, r9_oth⟩ := ex_jal_x0 (by unfold IDX_W4_LOG2_SQ_BIT0; omega)
        (by unfold IDX_W4_LOG2_SQ_LOOP; omega) (codeSlice_head hb2) s8 pc8
      have h9_15 : s9.getReg .x15 = BitVec.ofNat 64 c := by
        rw [r9_oth .x15, r8_15, hB15]
        apply BitVec.eq_of_toNat_eq
        rw [show signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) by decide, ← BitVec.ofNat_add]
        simp only [BitVec.toNat_ofNat]
        have hc64 : c + 1 < 2 ^ 64 := by
          have h1 : 2 ^ c < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos fNext)) hfN
          have h2 : c < 2 ^ c := Nat.lt_two_pow_self
          omega
        omega
      obtain ⟨t, stR, cyR, cR, hstR, hcyR, pcR, mR, rR_14, rR_oth⟩ := ih mNext fNext s9 hmn1 hmn2 hfN pc9
        ((r9_oth .x12).trans ((r8_oth .x12 (by decide)).trans hB12))
        ((r9_oth .x14).trans ((r8_oth .x14 (by decide)).trans hB14))
        h9_15 ((r9_oth .x16).trans ((r8_oth .x16 (by decide)).trans ((hBpres .x16 (by decide)).trans hx16)))
      exact ⟨t, 1 + 1 + stR, 1 + 1 + cyR, (c8.trans c9).trans cR, by omega, by omega, pcR,
        mR.trans (m9.trans (m8.trans hmB)), rR_14,
        fun r hr => (rR_oth r hr).trans ((r9_oth r).trans ((r8_oth r (fun h => hr (by simp [h]))).trans (hBpres r hr)))⟩
    unfold log2SqStep; dsimp only
    by_cases hlt : m' < 2 ^ 32
    · rw [ite_eq_left hlt]
      rw [ite_eq_left (hcond_iff.mpr hlt)] at pc5
      obtain ⟨t, st', cy', c', hst', hcy', pc', m', r14', roth'⟩ := hfinish m' (2 * frac) s5 hm'_ge hlt
        (by
          have hle : (2 * frac + 1) * 2 ^ c ≤ (frac + 1) * 2 ^ (c + 1) := by
            rw [pow_succ, show (frac + 1) * (2 ^ c * 2) = (2 * frac + 2) * 2 ^ c by ring]
            exact Nat.mul_le_mul_right _ (by omega)
          omega) pc5 hm50
        ((r5_oth .x12 (by decide)).trans h4_12) ((r5_oth .x14 (by decide)).trans h4_14) h5_15 hpres5
      exact ⟨t, bs1 + 1 + 1 + 1 + bs5 + st', bs1 + 2 + 1 + 1 + bs5 + cy',
        ((((c1.trans c2).trans c3).trans c4).trans c5).trans c', by omega, by omega, pc', m', r14', roth'⟩
    · rw [ite_eq_right hlt]
      rw [ite_eq_right (fun h => hlt (hcond_iff.mp h))] at pc5
      obtain ⟨s6, c6, pc6, m6, r6_14, r6_oth⟩ := ex_addi (by unfold IDX_W4_LOG2_SQ_LOOP; omega) .x14 .x14 (by decide) 1
        (codeSlice_head h10) s5 pc5
      obtain ⟨s7, c7, pc7, m7, r7_12, r7_oth⟩ := ex_srli (by unfold IDX_W4_LOG2_SQ_LOOP; omega) .x12 .x12 (by decide) 1#6
        (codeSlice_head h12) s6 pc6
      have h7_12 : s7.getReg .x12 = BitVec.ofNat 64 (m' / 2) := by
        rw [r7_12, r6_oth .x12 (by decide), r5_oth .x12 (by decide), h4_12]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        rw [Nat.shiftRight_eq_div_pow, show 1 % 2 ^ 6 = 1 by decide]; omega
      have h7_14 : s7.getReg .x14 = BitVec.ofNat 64 (2 * frac + 1) := by
        rw [r7_oth .x14 (by decide), r6_14, r5_oth .x14 (by decide), h4_14,
          show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, ← BitVec.ofNat_add]
      obtain ⟨t, st', cy', c', hst', hcy', pc', m', r14', roth'⟩ := hfinish (m' / 2) (2 * frac + 1) s7
        (by omega) (by omega) (by
          have heq : (2 * frac + 1 + 1) * 2 ^ c = (frac + 1) * 2 ^ (c + 1) := by rw [pow_succ]; ring
          omega)
        (by simpa only [IDX_W4_LOG2_SQ_LOOP, IDX_W4_LOG2_SQ_BIT0] using pc7)
        (m7.trans (m6.trans hm50)) h7_12 h7_14
        ((r7_oth .x15 (by decide)).trans ((r6_oth .x15 (by decide)).trans h5_15))
        (fun r hr => (r7_oth r (fun h => hr (by simp [h]))).trans ((r6_oth r (fun h => hr (by simp [h]))).trans (hpres5 r hr)))
      exact ⟨t, bs1 + 1 + 1 + 1 + bs5 + 1 + 1 + st', bs1 + 2 + 1 + 1 + bs5 + 1 + 1 + cy',
        ((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c',
        by omega, by omega, pc', m', r14', roth'⟩

private theorem log2_seg1_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    {heap : Nat} (hw3 : w4.bkzCfg.w3Mode = true)
    (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (c : W4AnyCell) (hp : c.placed w4)
    (s : State) (hpc : s.pc = pcAt IDX_W4_LOG2_SUB) (hx10 : s.getReg .x10 = c.pointer w4 heap)
    (vc : Digit32Cell.Valid s (c.pointer w4 heap) (c.capacity w4))
    (hlen_lt : Digit32Cell.usedLength s (c.pointer w4 heap) < 2 ^ 25)
    (hi lo : Nat)
    (hhi_mem : BitVec.ofNat 64 hi = s.getMem (atOffset (c.pointer w4 heap) (Digit32Cell.usedLength s (c.pointer w4 heap) - 1)))
    (hlo_lt2 : Digit32Cell.usedLength s (c.pointer w4 heap) < 2 → lo = 0)
    (hlo_ge2 : 2 ≤ Digit32Cell.usedLength s (c.pointer w4 heap) →
      BitVec.ofNat 64 lo = s.getMem (atOffset (c.pointer w4 heap) (Digit32Cell.usedLength s (c.pointer w4 heap) - 2))) :
    ∃ s9 st9, Cps (w4Image w4 esc) regions s s9 st9 st9 ∧ st9 ≤ 11 ∧
      s9.pc = pcAt IDX_W4_LOG2_NO_LO ∧ s9.mem = s.mem ∧
      s9.getReg .x11 = BitVec.ofNat 64 (Digit32Cell.usedLength s (c.pointer w4 heap)) ∧
      s9.getReg .x13 = BitVec.ofNat 64 hi ∧
      s9.getReg .x14 = BitVec.ofNat 64 lo ∧
      (∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → s9.getReg r = s.getReg r) := by
  set ptr := c.pointer w4 heap
  set len := Digit32Cell.usedLength s ptr
  have hlen1 : 1 ≤ len := vc.positive
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hs0 := sl.seg_LOG2_SUB
  unfold segW4_LOG2_SUB at hs0
  obtain ⟨a0, a1⟩ := codeSlice_w4Seq_cons hs0
  obtain ⟨a2, a3⟩ := codeSlice_w4Seq_cons a1
  obtain ⟨a4, a5⟩ := codeSlice_w4Seq_cons a3
  obtain ⟨a6, a7⟩ := codeSlice_w4Seq_cons a5
  obtain ⟨a8, a9⟩ := codeSlice_w4Seq_cons a7
  obtain ⟨a10, a11⟩ := codeSlice_w4Seq_cons a9
  obtain ⟨a12, a13⟩ := codeSlice_w4Seq_cons a11
  obtain ⟨a14, a15⟩ := codeSlice_w4Seq_cons a13
  obtain ⟨a16, _⟩ := codeSlice_w4Seq_cons a15
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at a2 a4 a6 a8 a10 a12 a14 a16
  obtain ⟨s1, c1, pc1, m1, r1_11, r1_oth⟩ := ex_load_cell_mem (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega)
    .x11 .x10 (by decide) (-16) (codeSlice_head a0) s hpc (by rw [hx10, signExtend12_neg16, add_neg16]; exact acc.w4AnyCell_length c hp)
  have h1_11 : s1.getReg .x11 = BitVec.ofNat 64 len := by
    rw [r1_11, hx10, signExtend12_neg16, add_neg16]; exact (ofNat_toNat_self _).symm
  obtain ⟨s2, c2, pc2, m2, r2_12, r2_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega) .x12 .x11 (by decide) (-1)
    (codeSlice_head a2) s1 pc1
  have h2_12 : s2.getReg .x12 = BitVec.ofNat 64 (len - 1) := by
    rw [r2_12, h1_11, show signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) by decide, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨s3, c3, pc3, m3, r3_12, r3_oth⟩ := ex_slli (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega) .x12 .x12 (by decide) 3#6
    (codeSlice_head a4) s2 pc2
  have h3_12 : s3.getReg .x12 = BitVec.ofNat 64 (8 * (len - 1)) := by
    rw [r3_12, h2_12]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h8 : 2 ^ (3 % 2 ^ 6) = 8 := by decide
    rw [h8]; omega
  obtain ⟨s4, c4, pc4, m4, r4_12, r4_oth⟩ := ex_add (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega) .x12 .x10 .x12 (by decide)
    (codeSlice_head a6) s3 pc3
  have h4_12 : s4.getReg .x12 = atOffset ptr (len - 1) := by
    rw [r4_12, r3_oth .x10 (by decide), r2_oth .x10 (by decide), r1_oth .x10 (by decide), hx10, h3_12]; rfl
  have hm40 : s4.mem = s.mem := m4.trans (m3.trans (m2.trans m1))
  obtain ⟨s5, c5, pc5, m5, r5_13, r5_oth⟩ := ex_load_cell_mem (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega)
    .x13 .x12 (by decide) 0 (codeSlice_head a8) s4 pc4
    (by rw [h4_12, signExtend12_zero, BitVec.add_zero]; exact acc.w4AnyCell_digit c hp (len - 1) (by have := vc.fits; omega))
  have h5_13 : s5.getReg .x13 = BitVec.ofNat 64 hi := by
    rw [r5_13, h4_12, signExtend12_zero, BitVec.add_zero]
    change s4.mem (atOffset ptr (len - 1)) = BitVec.ofNat 64 hi
    rw [hm40]; exact hhi_mem.symm
  obtain ⟨s6, c6, pc6, m6, r6_14, r6_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega) .x14 .x0 (by decide) 0
    (codeSlice_head a10) s5 pc5
  obtain ⟨s7, c7, pc7, m7, r7_15, r7_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega) .x15 .x0 (by decide) 2
    (codeSlice_head a12) s6 pc6
  obtain ⟨s8, bs8, c8, hbs8, pc8, m8, r8_oth⟩ := ex_sltu_beq_jal (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega)
    (by unfold IDX_W4_LOG2_NO_LO; omega) .x11 .x15
    (codeSlice_head a14) (codeSlice_head (codeSlice_tail a14)) (codeSlice_head (codeSlice_tail (codeSlice_tail a14))) s7 pc7
  have hc_to8 := ((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8
  have hm80 : s8.mem = s.mem := m8.trans (m7.trans (m6.trans (m5.trans hm40)))
  have h7_11 : s7.getReg .x11 = BitVec.ofNat 64 len :=
    (r7_oth .x11 (by decide)).trans ((r6_oth .x11 (by decide)).trans ((r5_oth .x11 (by decide)).trans
      ((r4_oth .x11 (by decide)).trans ((r3_oth .x11 (by decide)).trans ((r2_oth .x11 (by decide)).trans h1_11)))))
  have h7_15 : s7.getReg .x15 = 2#64 := by rw [r7_15, MachineState.getReg_x0]; decide
  have hlt2_iff : (s7.getReg .x11).toNat < (s7.getReg .x15).toNat ↔ len < 2 := by
    rw [h7_11, h7_15, BitVec.toNat_ofNat]; change len % 2 ^ 64 < 2 ↔ len < 2; omega
  have hpres8 : ∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → s8.getReg r = s.getReg r := fun r hr =>
    (r8_oth r (fun h => hr (by simp [h]))).trans ((r7_oth r (fun h => hr (by simp [h]))).trans
      ((r6_oth r (fun h => hr (by simp [h]))).trans ((r5_oth r (fun h => hr (by simp [h]))).trans
        ((r4_oth r (fun h => hr (by simp [h]))).trans ((r3_oth r (fun h => hr (by simp [h]))).trans
          ((r2_oth r (fun h => hr (by simp [h]))).trans (r1_oth r (fun h => hr (by simp [h])))))))))
  have h8_11 : s8.getReg .x11 = BitVec.ofNat 64 len := (r8_oth .x11 (by decide)).trans h7_11
  have h8_13 : s8.getReg .x13 = BitVec.ofNat 64 hi :=
    (r8_oth .x13 (by decide)).trans ((r7_oth .x13 (by decide)).trans ((r6_oth .x13 (by decide)).trans h5_13))
  have h8_12 : s8.getReg .x12 = atOffset ptr (len - 1) :=
    (r8_oth .x12 (by decide)).trans ((r7_oth .x12 (by decide)).trans ((r6_oth .x12 (by decide)).trans
      ((r5_oth .x12 (by decide)).trans h4_12)))
  by_cases hlt2 : len < 2
  · rw [ite_eq_left (hlt2_iff.mpr hlt2)] at pc8
    refine ⟨s8, 1 + 1 + 1 + 1 + 1 + 1 + 1 + bs8, hc_to8, by omega, pc8, hm80, h8_11, h8_13, ?_, hpres8⟩
    rw [r8_oth .x14 (by decide), r7_oth .x14 (by decide), r6_14, MachineState.getReg_x0, hlo_lt2 hlt2]; decide
  · rw [ite_eq_right (fun h => hlt2 (hlt2_iff.mp h))] at pc8
    have hge2 : 2 ≤ len := by omega
    have haddr_lo : s8.getReg .x12 + signExtend12 (-8) = atOffset ptr (len - 2) := by
      rw [h8_12, signExtend12_neg8]; unfold atOffset
      have heq : BitVec.ofNat 64 (8 * (len - 1)) + (-8 : BitVec 64) = BitVec.ofNat 64 (8 * (len - 2)) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (-8 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8) by decide, ← BitVec.ofNat_add]
        simp only [BitVec.toNat_ofNat]; omega
      rw [BitVec.add_assoc, heq]
    obtain ⟨s9, c9, pc9, m9, r9_14, r9_oth⟩ := ex_load_cell_mem (regions := regions) (by unfold IDX_W4_LOG2_SUB; omega)
      .x14 .x12 (by decide) (-8) (codeSlice_head a16) s8 pc8
      (by rw [haddr_lo]; exact acc.w4AnyCell_digit c hp (len - 2) (by have := vc.fits; omega))
    refine ⟨s9, 1 + 1 + 1 + 1 + 1 + 1 + 1 + bs8 + 1, hc_to8.trans c9, by omega,
      (by simpa only [IDX_W4_LOG2_SUB, IDX_W4_LOG2_NO_LO] using pc9),
      m9.trans hm80, (r9_oth .x11 (by decide)).trans h8_11, (r9_oth .x13 (by decide)).trans h8_13, ?_,
      fun r hr => (r9_oth r (fun h => hr (by simp [h]))).trans (hpres8 r hr)⟩
    rw [r9_14, haddr_lo]; change s8.mem (atOffset ptr (len - 2)) = BitVec.ofNat 64 lo
    rw [hm80]; exact (hlo_ge2 hge2).symm

private theorem log2_seg2_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    (hw3 : w4.bkzCfg.w3Mode = true) (len hi lo n32 : Nat)
    (hhi_pos : 0 < hi) (hhi_lt : hi < 2 ^ 32) (hn32 : n32 = 32)
    (s9 : State) (pc9 : s9.pc = pcAt IDX_W4_LOG2_NO_LO)
    (h9_11 : s9.getReg .x11 = BitVec.ofNat 64 len)
    (h9_13 : s9.getReg .x13 = BitVec.ofNat 64 hi)
    (h9_14 : s9.getReg .x14 = BitVec.ofNat 64 lo) :
    ∃ s14 st14, Cps (w4Image w4 esc) regions s9 s14 st14 st14 ∧ st14 ≤ 166 ∧
      s14.pc = pcAt IDX_W4_LOG2_NORM_DONE ∧ s14.mem = s9.mem ∧
      s14.getReg .x11 = BitVec.ofNat 64 len ∧
      s14.getReg .x12 = BitVec.ofNat 64 (log2NormStep n32 hi 0).1 ∧
      s14.getReg .x14 = BitVec.ofNat 64 lo ∧
      s14.getReg .x15 = BitVec.ofNat 64 (log2NormStep n32 hi 0).2 ∧
      (∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → s14.getReg r = s9.getReg r) := by
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hs1 := sl.seg_LOG2_NO_LO
  unfold segW4_LOG2_NO_LO at hs1
  obtain ⟨b0, b1⟩ := codeSlice_w4Seq_cons hs1
  obtain ⟨b2, b3⟩ := codeSlice_w4Seq_cons b1
  obtain ⟨b4, b5⟩ := codeSlice_w4Seq_cons b3
  obtain ⟨b6, _⟩ := codeSlice_w4Seq_cons b5
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at b2 b4 b6
  obtain ⟨s10, c10, pc10, m10, r10_15, r10_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_NO_LO; omega) .x15 .x0 (by decide) 0 (codeSlice_head b0) s9 pc9
  obtain ⟨s11, c11, pc11, m11, r11_16, r11_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_NO_LO; omega) .x16 .x0 (by decide) 1 (codeSlice_head b2) s10 pc10
  obtain ⟨s12, c12, pc12, m12, r12_16, r12_oth⟩ := ex_slli (regions := regions) (by unfold IDX_W4_LOG2_NO_LO; omega) .x16 .x16 (by decide) 31#6 (codeSlice_head b4) s11 pc11
  obtain ⟨s13, c13, pc13, m13, r13_12, r13_oth⟩ := ex_add (regions := regions) (by unfold IDX_W4_LOG2_NO_LO; omega) .x12 .x13 .x0 (by decide) (codeSlice_head b6) s12 pc12
  have h13_12 : s13.getReg .x12 = BitVec.ofNat 64 hi := by
    rw [r13_12, r12_oth .x13 (by decide), r11_oth .x13 (by decide), r10_oth .x13 (by decide), h9_13]; simp [MachineState.getReg_x0]
  have h13_15 : s13.getReg .x15 = BitVec.ofNat 64 0 := by
    rw [r13_oth .x15 (by decide), r12_oth .x15 (by decide), r11_oth .x15 (by decide), r10_15, MachineState.getReg_x0]; decide
  have h13_16 : s13.getReg .x16 = BitVec.ofNat 64 (2 ^ 31) := by
    rw [r13_oth .x16 (by decide), r12_16, r11_16, MachineState.getReg_x0]; decide
  have hge31 : hi * 2 ^ n32 ≥ 2 ^ 31 := by
    rw [hn32]; have := Nat.mul_le_mul_right (2 ^ 32) hhi_pos; omega
  obtain ⟨s14, st14, c14, hst14, pc14, m14, r14_12, r14_15, r14_oth⟩ :=
    log2_norm_loop_at (esc := esc) (regions := regions) hw3 n32 hi 0 s13
      hhi_pos hhi_lt hge31 (by omega) (by simpa only [IDX_W4_LOG2_NO_LO, IDX_W4_LOG2_NORM] using pc13) h13_12 h13_15 h13_16
  refine ⟨s14, 1 + 1 + 1 + 1 + st14, (((c10.trans c11).trans c12).trans c13).trans c14, by omega, pc14,
    m14.trans (m13.trans (m12.trans (m11.trans m10))),
    (r14_oth .x11 (by decide)).trans ((r13_oth .x11 (by decide)).trans ((r12_oth .x11 (by decide)).trans ((r11_oth .x11 (by decide)).trans ((r10_oth .x11 (by decide)).trans h9_11)))),
    r14_12,
    (r14_oth .x14 (by decide)).trans ((r13_oth .x14 (by decide)).trans ((r12_oth .x14 (by decide)).trans ((r11_oth .x14 (by decide)).trans ((r10_oth .x14 (by decide)).trans h9_14)))),
    r14_15, fun r hr => ?_⟩
  have hr12 : r ∉ [.x12, .x15] := by
    intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp
  exact (r14_oth r hr12).trans ((r13_oth r (fun h => hr (by simp [h]))).trans
    ((r12_oth r (fun h => hr (by simp [h]))).trans ((r11_oth r (fun h => hr (by simp [h]))).trans (r10_oth r (fun h => hr (by simp [h]))))))

private theorem log2_seg3_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    (hw3 : w4.bkzCfg.w3Mode = true) (len m0 lo sh : Nat)
    (hm0_lt : m0 < 2 ^ 32) (hlo_lt : lo < 2 ^ 32) (hsh_le : sh ≤ 31)
    (s14 : State) (pc14 : s14.pc = pcAt IDX_W4_LOG2_NORM_DONE)
    (h14_11 : s14.getReg .x11 = BitVec.ofNat 64 len)
    (r14_12 : s14.getReg .x12 = BitVec.ofNat 64 m0)
    (h14_14 : s14.getReg .x14 = BitVec.ofNat 64 lo)
    (r14_15 : s14.getReg .x15 = BitVec.ofNat 64 sh) :
    ∃ s15 st15, Cps (w4Image w4 esc) regions s14 s15 st15 st15 ∧ st15 ≤ 6 ∧
      s15.pc = pcAt IDX_W4_LOG2_NO_MERGE ∧ s15.mem = s14.mem ∧
      s15.getReg .x11 = BitVec.ofNat 64 len ∧
      s15.getReg .x12 = BitVec.ofNat 64 (if sh == 0 then m0 else m0 ||| (lo / 2 ^ (32 - sh))) ∧
      s15.getReg .x15 = BitVec.ofNat 64 sh ∧
      (∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → s15.getReg r = s14.getReg r) := by
  set m := if sh == 0 then m0 else m0 ||| (lo / 2 ^ (32 - sh))
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hs2 := sl.seg_LOG2_NORM_DONE
  unfold segW4_LOG2_NORM_DONE at hs2
  obtain ⟨d0, d1⟩ := codeSlice_w4Seq_cons hs2
  obtain ⟨d2, d3⟩ := codeSlice_w4Seq_cons d1
  obtain ⟨d4, d5⟩ := codeSlice_w4Seq_cons d3
  obtain ⟨d6, d7⟩ := codeSlice_w4Seq_cons d5
  obtain ⟨d8, _⟩ := codeSlice_w4Seq_cons d7
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at d2 d4 d6 d8
  obtain ⟨t1, bs1, ct1, hbs1, pct1, mt1, rt1_oth⟩ := ex_bne_jal (regions := regions) (by unfold IDX_W4_LOG2_NORM_DONE; omega)
    (by unfold IDX_W4_LOG2_NO_MERGE; omega) .x15 .x0 (codeSlice_head d0) (codeSlice_head (codeSlice_tail d0)) s14 pc14
  by_cases hsh0 : sh = 0
  · have heq : s14.getReg .x15 = s14.getReg .x0 := by rw [r14_15, hsh0]; rfl
    rw [ite_eq_right (not_not.mpr heq)] at pct1
    refine ⟨t1, bs1, ct1, by omega, pct1, mt1, (rt1_oth .x11).trans h14_11, ?_,
      (rt1_oth .x15).trans r14_15, fun r _ => rt1_oth r⟩
    rw [rt1_oth .x12, r14_12]; simp [m, hsh0]
  · have hne0 : s14.getReg .x15 ≠ s14.getReg .x0 := by
      rw [r14_15]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, MachineState.getReg_x0] at this; omega
    rw [ite_eq_left hne0] at pct1
    obtain ⟨t2, ct2, pct2, mt2, rt2_31, rt2_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_NORM_DONE; omega) .x31 .x0 (by decide) 32 (codeSlice_head d2) t1 pct1
    obtain ⟨t3, ct3, pct3, mt3, rt3_31, rt3_oth⟩ := ex_sub (regions := regions) (by unfold IDX_W4_LOG2_NORM_DONE; omega) .x31 .x31 .x15 (by decide) (codeSlice_head d4) t2 pct2
    have ht3_31 : t3.getReg .x31 = BitVec.ofNat 64 (32 - sh) := by
      rw [rt3_31, rt2_31, MachineState.getReg_x0, rt2_oth .x15 (by decide), rt1_oth .x15, r14_15]
      apply BitVec.eq_of_toNat_eq
      rw [show (0#64 + signExtend12 (32 : BitVec 12)) = BitVec.ofNat 64 32 by decide]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    obtain ⟨t4, ct4, pct4, mt4, rt4_14, rt4_oth⟩ := ex_srl (regions := regions) (by unfold IDX_W4_LOG2_NORM_DONE; omega) .x14 .x14 .x31 (by decide) (codeSlice_head d6) t3 pct3
    have ht4_14 : t4.getReg .x14 = BitVec.ofNat 64 (lo / 2 ^ (32 - sh)) := by
      rw [rt4_14, rt3_oth .x14 (by decide), rt2_oth .x14 (by decide), rt1_oth .x14, h14_14, ht3_31]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      have hmod32 : (32 - sh) % 2 ^ 64 % 64 = 32 - sh := by omega
      have hlo64 : lo % 2 ^ 64 = lo := Nat.mod_eq_of_lt (by omega)
      rw [hmod32, hlo64]
      exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).symm
    obtain ⟨t5, ct5, pct5, mt5, rt5_12, rt5_oth⟩ := ex_or (regions := regions) (by unfold IDX_W4_LOG2_NORM_DONE; omega) .x12 .x12 .x14 (by decide) (codeSlice_head d8) t4 pct4
    have ht5_12 : t5.getReg .x12 = BitVec.ofNat 64 m := by
      rw [rt5_12, rt4_oth .x12 (by decide), rt3_oth .x12 (by decide), rt2_oth .x12 (by decide), rt1_oth .x12, r14_12, ht4_14]
      simp only [m, beq_iff_eq, hsh0, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
      have h1 : m0 % 2 ^ 64 = m0 := Nat.mod_eq_of_lt (by omega)
      have h2 : lo / 2 ^ (32 - sh) % 2 ^ 64 = lo / 2 ^ (32 - sh) := Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
      have h3 : (m0 ||| lo / 2 ^ (32 - sh)) % 2 ^ 64 = m0 ||| lo / 2 ^ (32 - sh) :=
        Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)))
      rw [h1, h2, h3]
    refine ⟨t5, bs1 + 1 + 1 + 1 + 1, (((ct1.trans ct2).trans ct3).trans ct4).trans ct5, by omega,
      (by simpa only [IDX_W4_LOG2_NORM_DONE, IDX_W4_LOG2_NO_MERGE] using pct5),
      mt5.trans (mt4.trans (mt3.trans (mt2.trans mt1))),
      (rt5_oth .x11 (by decide)).trans ((rt4_oth .x11 (by decide)).trans ((rt3_oth .x11 (by decide)).trans ((rt2_oth .x11 (by decide)).trans ((rt1_oth .x11).trans h14_11)))),
      ht5_12,
      (rt5_oth .x15 (by decide)).trans ((rt4_oth .x15 (by decide)).trans ((rt3_oth .x15 (by decide)).trans ((rt2_oth .x15 (by decide)).trans ((rt1_oth .x15).trans r14_15)))),
      fun r hr => (rt5_oth r (fun h => hr (by simp [h]))).trans ((rt4_oth r (fun h => hr (by simp [h]))).trans
        ((rt3_oth r (fun h => hr (by simp [h]))).trans ((rt2_oth r (fun h => hr (by simp [h]))).trans (rt1_oth r))))⟩

private theorem log2SqStep_lt_bound : ∀ (k a f : Nat), log2SqStep k a f < (f + 1) * 2 ^ k
  | 0, _, f => by simp [log2SqStep]
  | j + 1, a, f => by
    unfold log2SqStep; dsimp only
    split_ifs
    · have h1 := log2SqStep_lt_bound j ((a * a) / 2 ^ 31) (2 * f)
      have h2 : (2 * f + 1) * 2 ^ j ≤ (f + 1) * 2 ^ (j + 1) := by
        rw [pow_succ, show (f + 1) * (2 ^ j * 2) = (2 * f + 2) * 2 ^ j by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have h1 := log2SqStep_lt_bound j ((a * a) / 2 ^ 31 / 2) (2 * f + 1)
      have h2 : (2 * f + 1 + 1) * 2 ^ j = (f + 1) * 2 ^ (j + 1) := by rw [pow_succ]; ring
      omega

private theorem log2_seg4_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    {retIdx : Nat} (hw3 : w4.bkzCfg.w3Mode = true) (hret : retIdx < 2 ^ 18)
    (len m sh n16 : Nat) (hlen1 : 1 ≤ len) (hlen_lt : len < 2 ^ 25) (hsh_le : sh ≤ 31)
    (hm_ge : 2 ^ 31 ≤ m) (hm_lt : m < 2 ^ 32) (hn16 : n16 = 16)
    (s15 : State) (pc15 : s15.pc = pcAt IDX_W4_LOG2_NO_MERGE) (hx1 : s15.getReg .x1 = pcAt retIdx)
    (h15_11 : s15.getReg .x11 = BitVec.ofNat 64 len)
    (h15_12 : s15.getReg .x12 = BitVec.ofNat 64 m)
    (h15_15 : s15.getReg .x15 = BitVec.ofNat 64 sh) :
    ∃ s26 st26 cy26, Cps (w4Image w4 esc) regions s15 s26 st26 cy26 ∧ st26 ≤ 230 ∧ cy26 ≤ 250 ∧
      s26.pc = pcAt retIdx ∧ s26.mem = s15.mem ∧
      s26.getReg .x10 = BitVec.ofNat 64 ((32 * len - sh - 1) * 65536 + log2SqStep n16 m 0) ∧
      (∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → s26.getReg r = s15.getReg r) := by
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hs3 := sl.seg_LOG2_NO_MERGE
  unfold segW4_LOG2_NO_MERGE at hs3
  obtain ⟨e0, e1⟩ := codeSlice_w4Seq_cons hs3
  obtain ⟨e2, e3⟩ := codeSlice_w4Seq_cons e1
  obtain ⟨e4, e5⟩ := codeSlice_w4Seq_cons e3
  obtain ⟨e6, e7⟩ := codeSlice_w4Seq_cons e5
  obtain ⟨e8, e9⟩ := codeSlice_w4Seq_cons e7
  obtain ⟨e10, e11⟩ := codeSlice_w4Seq_cons e9
  obtain ⟨e12, _⟩ := codeSlice_w4Seq_cons e11
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at e2 e4 e6 e8 e10 e12
  obtain ⟨s16, c16, pc16, m16, r16_11, r16_oth⟩ := ex_slli (regions := regions) (by unfold IDX_W4_LOG2_NO_MERGE; omega) .x11 .x11 (by decide) 5#6 (codeSlice_head e0) s15 pc15
  obtain ⟨s17, c17, pc17, m17, r17_11, r17_oth⟩ := ex_sub (regions := regions) (by unfold IDX_W4_LOG2_NO_MERGE; omega) .x11 .x11 .x15 (by decide) (codeSlice_head e2) s16 pc16
  obtain ⟨s18, c18, pc18, m18, r18_11, r18_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_NO_MERGE; omega) .x11 .x11 (by decide) (-1) (codeSlice_head e4) s17 pc17
  set intPart := 32 * len - sh - 1
  have h18_11 : s18.getReg .x11 = BitVec.ofNat 64 intPart := by
    have h16_11 : s16.getReg .x11 = BitVec.ofNat 64 (32 * len) := by
      rw [r16_11, h15_11]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show 2 ^ (5 % 2 ^ 6) = 32 by decide]; omega
    have h17_11 : s17.getReg .x11 = BitVec.ofNat 64 (32 * len - sh) := by
      rw [r17_11, h16_11, r16_oth .x15 (by decide), h15_15]
      symm; rw [BitVec.eq_sub_iff_add_eq, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
    rw [r18_11, h17_11, show signExtend12 (-1 : BitVec 12) = -(BitVec.ofNat 64 1) by decide,
      ← BitVec.sub_eq_add_neg]
    symm; rw [BitVec.eq_sub_iff_add_eq, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only [intPart]; omega)
  obtain ⟨s19, c19, pc19, m19, r19_14, r19_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_NO_MERGE; omega) .x14 .x0 (by decide) 0 (codeSlice_head e6) s18 pc18
  obtain ⟨s20, c20, pc20, m20, r20_15, r20_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_NO_MERGE; omega) .x15 .x0 (by decide) 16 (codeSlice_head e8) s19 pc19
  obtain ⟨s21, c21, pc21, m21, r21_16, r21_oth⟩ := ex_addi (regions := regions) (by unfold IDX_W4_LOG2_NO_MERGE; omega) .x16 .x0 (by decide) 1 (codeSlice_head e10) s20 pc20
  obtain ⟨s22, c22, pc22, m22, r22_16, r22_oth⟩ := ex_slli (regions := regions) (by unfold IDX_W4_LOG2_NO_MERGE; omega) .x16 .x16 (by decide) 32#6 (codeSlice_head e12) s21 pc21
  have h22_11 : s22.getReg .x11 = BitVec.ofNat 64 intPart :=
    (r22_oth .x11 (by decide)).trans ((r21_oth .x11 (by decide)).trans ((r20_oth .x11 (by decide)).trans ((r19_oth .x11 (by decide)).trans h18_11)))
  have h22_12 : s22.getReg .x12 = BitVec.ofNat 64 m :=
    (r22_oth .x12 (by decide)).trans ((r21_oth .x12 (by decide)).trans ((r20_oth .x12 (by decide)).trans ((r19_oth .x12 (by decide)).trans
      ((r18_oth .x12 (by decide)).trans ((r17_oth .x12 (by decide)).trans ((r16_oth .x12 (by decide)).trans h15_12))))))
  have h22_14 : s22.getReg .x14 = BitVec.ofNat 64 0 := by
    rw [r22_oth .x14 (by decide), r21_oth .x14 (by decide), r20_oth .x14 (by decide), r19_14, MachineState.getReg_x0]; decide
  have h22_15 : s22.getReg .x15 = BitVec.ofNat 64 n16 := by
    rw [hn16, r22_oth .x15 (by decide), r21_oth .x15 (by decide), r20_15, MachineState.getReg_x0]; decide
  have h22_16 : s22.getReg .x16 = BitVec.ofNat 64 (2 ^ 32) := by
    rw [r22_16, r21_16, MachineState.getReg_x0]; decide
  obtain ⟨s23, st23, cy23, c23, hst23, hcy23, pc23, m23, r23_14, r23_oth⟩ :=
    log2_sq_loop_at (esc := esc) (regions := regions) hw3 n16 m 0 s22
      hm_ge hm_lt (by rw [hn16]; decide) (by simpa only [IDX_W4_LOG2_NO_MERGE, IDX_W4_LOG2_SQ_LOOP] using pc22) h22_12 h22_14 h22_15 h22_16
  have hs4 := sl.seg_LOG2_SQ_DONE
  unfold segW4_LOG2_SQ_DONE at hs4
  obtain ⟨f0, f1⟩ := codeSlice_w4Seq_cons hs4
  obtain ⟨f2, f3⟩ := codeSlice_w4Seq_cons f1
  obtain ⟨f4, _⟩ := codeSlice_w4Seq_cons f3
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at f2 f4
  obtain ⟨s24, c24, pc24, m24, r24_11, r24_oth⟩ := ex_slli (regions := regions) (by unfold IDX_W4_LOG2_SQ_DONE; omega) .x11 .x11 (by decide) 16#6 (codeSlice_head f0) s23 pc23
  obtain ⟨s25, c25, pc25, m25, r25_10, r25_oth⟩ := ex_or (regions := regions) (by unfold IDX_W4_LOG2_SQ_DONE; omega) .x10 .x11 .x14 (by decide) (codeSlice_head f2) s24 pc24
  have hpres23 : ∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → s23.getReg r = s15.getReg r := fun r hr =>
    (r23_oth r (by
      intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl <;> simp)).trans ((r22_oth r (fun h => hr (by simp [h]))).trans
      ((r21_oth r (fun h => hr (by simp [h]))).trans ((r20_oth r (fun h => hr (by simp [h]))).trans
        ((r19_oth r (fun h => hr (by simp [h]))).trans ((r18_oth r (fun h => hr (by simp [h]))).trans
          ((r17_oth r (fun h => hr (by simp [h]))).trans (r16_oth r (fun h => hr (by simp [h])))))))))
  obtain ⟨s26, c26, pc26, m26, r26_oth⟩ := ex_jalr_x1 (regions := regions) (by unfold IDX_W4_LOG2_SQ_DONE; omega) (by omega)
    (codeSlice_head f4) s25 pc25 ((r25_oth .x1 (by decide)).trans ((r24_oth .x1 (by decide)).trans ((hpres23 .x1 (by decide)).trans hx1)))
  set frac := log2SqStep n16 m 0
  have hfrac_lt : frac < 65536 := by
    have h1 := log2SqStep_lt_bound n16 m 0
    have h2 : (0 + 1) * 2 ^ n16 = 65536 := by rw [hn16]; decide
    omega
  have h26_10 : s26.getReg .x10 = BitVec.ofNat 64 (intPart * 65536 + frac) := by
    rw [r26_oth .x10, r25_10, r24_11, r23_oth .x11 (by decide), h22_11, r24_oth .x14 (by decide), r23_14]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h65 : 2 ^ (16 % 2 ^ 6) = 65536 := by decide
    have hip_lt : intPart < 2 ^ 31 := by omega
    rw [h65, Nat.mod_eq_of_lt (by omega : intPart < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : intPart * 65536 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : frac < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : intPart * 65536 + frac < 2 ^ 64)]
    have h16 : (2 ^ 16 : Nat) = 65536 := rfl
    rw [← h16]
    exact nat_or_eq_add_of_lt intPart frac 16 hfrac_lt
  exact ⟨s26, _, _,
    (((((((c16.trans c17).trans c18).trans c19).trans c20).trans c21).trans c22).trans c23).trans ((c24.trans c25).trans c26),
    by omega, by omega, pc26,
    m26.trans (m25.trans (m24.trans (m23.trans (m22.trans (m21.trans (m20.trans (m19.trans (m18.trans (m17.trans m16))))))))),
    h26_10,
    fun r hr => (r26_oth r).trans ((r25_oth r (fun h => hr (by simp [h]))).trans ((r24_oth r (fun h => hr (by simp [h]))).trans (hpres23 r hr)))⟩

/-- Master execution theorem for `LOG2_SUB` (`IDX_W4_LOG2_SUB`):
computes `log2_16_words (Digit32Cell.words s ptr)` into `x10` in `≤ 450` cycles,
preserving `x2..x9, x17..x30` and `t.mem = s.mem`! -/
theorem sub_log2_16_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    {heap retIdx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hw3 : w4.bkzCfg.w3Mode = true) (hret : retIdx < 2 ^ 18)
    (s : State) (hpc : s.pc = pcAt IDX_W4_LOG2_SUB) (hx1 : s.getReg .x1 = pcAt retIdx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (c : W4AnyCell) (hp : c.placed w4) (hl : W4IsLive live w3Live w4Live c)
    (hpos : 0 < w4CellVal cells w3Cells w4Cells c) (hcap : c.capacity w4 < 2 ^ 25)
    (hx10 : s.getReg .x10 = c.pointer w4 heap) :
    ∃ t st cy, Cps (w4Image w4 esc) regions s t st cy ∧ st ≤ 450 ∧ cy ≤ 450 ∧
      t.pc = pcAt retIdx ∧ t.mem = s.mem ∧
      t.getReg .x10 = BitVec.ofNat 64 (log2_16_words (Digit32Cell.words s (c.pointer w4 heap))) ∧
      (∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → t.getReg r = s.getReg r) := by
  have ⟨vc, veq⟩ := realizes.cellValid_any c hp hl
  set ptr := c.pointer w4 heap
  obtain ⟨ws, hws_def⟩ : ∃ ws, ws = Digit32Cell.words s ptr := ⟨_, rfl⟩
  rw [← hws_def]
  set len := Digit32Cell.usedLength s ptr
  have hws_len : ws.length = len := by rw [hws_def]; exact LimbMemory.readWords_length s ptr len
  have hlen1 : 1 ≤ len := vc.positive
  have hlen_lt : len < 2 ^ 25 := lt_of_le_of_lt vc.fits hcap
  have hval_pos : 0 < Digit32.value ws := by
    have hpos' : 0 < Digit32Cell.value s ptr := veq ▸ hpos
    unfold Digit32Cell.value Digit32Cell.signedValue at hpos'
    rw [hws_def]
    change 0 < Digit32.value (Digit32Cell.words s ptr)
    split_ifs at hpos' <;> omega
  have hlast : ws.getLast? ≠ some 0 := by
    rcases vc.canonical with h0 | ⟨_, hl⟩
    · rw [← hws_def] at h0; rw [h0] at hval_pos; simp [Digit32.value] at hval_pos
    · rwa [← hws_def] at hl
  have hhi_mem : ws.getD (len - 1) 0 = s.getMem (atOffset ptr (len - 1)) := by
    rw [hws_def]
    have hlt : len - 1 < (Digit32Cell.words s ptr).length := by rw [← hws_def]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact readWords_getElem_eq s ptr len (len - 1) (by omega)
  have hlo_mem : ∀ h2 : 2 ≤ len, ws.getD (len - 2) 0 = s.getMem (atOffset ptr (len - 2)) := fun h2 => by
    rw [hws_def]
    have hlt : len - 2 < (Digit32Cell.words s ptr).length := by rw [← hws_def]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact readWords_getElem_eq s ptr len (len - 2) (by omega)
  set hi := (ws.getD (len - 1) 0).toNat
  set lo := if len < 2 then 0 else (ws.getD (len - 2) 0).toNat
  have hhi_pos : 0 < hi := by
    have hgl : ws.getLast? = some (ws.getD (len - 1) 0) := by
      rw [List.getLast?_eq_getElem?, hws_len]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : len - 1 < ws.length)]
    rw [hgl] at hlast
    have hne0 : ws.getD (len - 1) 0 ≠ 0 := fun h => hlast (congrArg some h)
    have : hi ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
    omega
  have hhi_lt : hi < 2 ^ 32 := vc.digits _ (by
    have hlt : len - 1 < ws.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [← hws_def]; exact List.getElem_mem hlt)
  have hlo_lt : lo < 2 ^ 32 := by
    simp only [lo]; split_ifs with h2
    · decide
    · exact vc.digits _ (by
        have hlt : len - 2 < ws.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [← hws_def]; exact List.getElem_mem hlt)
  obtain ⟨n32, hn32⟩ : ∃ n : Nat, n = 32 := ⟨32, rfl⟩
  obtain ⟨n16, hn16⟩ : ∃ n : Nat, n = 16 := ⟨16, rfl⟩
  have hge31 : hi * 2 ^ n32 ≥ 2 ^ 31 := by
    rw [hn32]; have := Nat.mul_le_mul_right (2 ^ 32) hhi_pos; omega
  have hnormSpec := log2NormStep_spec n32 hi 0 hhi_pos hhi_lt hge31
  set m0 := (log2NormStep n32 hi 0).1
  set sh := (log2NormStep n32 hi 0).2
  have hm0_ge : 2 ^ 31 ≤ m0 := hnormSpec.1
  have hm0_lt : m0 < 2 ^ 32 := hnormSpec.2.1
  have hsh_le : sh ≤ 31 := by have := hnormSpec.2.2.2.1; omega
  set m := if sh == 0 then m0 else m0 ||| (lo / 2 ^ (32 - sh))
  have hm_ge : 2 ^ 31 ≤ m := by
    simp only [m]; split_ifs with h0
    · exact hm0_ge
    · have hsh_ne : sh ≠ 0 := by simpa using h0
      have hm0_eq : m0 = hi * 2 ^ sh := by simpa using hnormSpec.2.2.2.2
      have hlo_sh : lo / 2 ^ (32 - sh) < 2 ^ sh := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show sh + (32 - sh) = 32 by omega]; exact hlo_lt
      rw [hm0_eq, nat_or_eq_add_of_lt hi _ sh hlo_sh]
      exact le_trans (hm0_eq ▸ hm0_ge) (Nat.le_add_right _ _)
  have hm_lt : m < 2 ^ 32 := by
    simp only [m]; split_ifs with h0
    · exact hm0_lt
    · exact Nat.or_lt_two_pow hm0_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hlo_lt)
  obtain ⟨s9, st9, c9, hst9, pc9, hm9, h9_11, h9_13, h9_14, hpres9⟩ :=
    log2_seg1_at hw3 acc c hp s hpc hx10 vc hlen_lt hi lo
      ((ofNat_toNat_self _).trans hhi_mem)
      (fun h => by
        have h' : len < 2 := h
        simp only [lo, h', ↓reduceIte])
      (fun h => by
        have h' : 2 ≤ len := h
        have hnot : ¬ len < 2 := by omega
        simp only [lo, hnot, ↓reduceIte]
        exact (ofNat_toNat_self _).trans (hlo_mem h'))
  obtain ⟨s14, st14, c14, hst14, pc14, hm14, h14_11, h14_12, h14_14, h14_15, hpres14⟩ :=
    log2_seg2_at (esc := esc) (regions := regions) hw3 len hi lo n32 hhi_pos hhi_lt hn32 s9 pc9 h9_11 h9_13 h9_14
  obtain ⟨s15, st15, c15, hst15, pc15, hm15, h15_11, h15_12, h15_15, hpres15⟩ :=
    log2_seg3_at (esc := esc) (regions := regions) hw3 len m0 lo sh hm0_lt hlo_lt hsh_le s14 pc14 h14_11 h14_12 h14_14 h14_15
  obtain ⟨s26, st26, cy26, c26, hst26, hcy26, pc26, hm26, h26_10, hpres26⟩ :=
    log2_seg4_at (esc := esc) (regions := regions) hw3 hret len m sh n16 hlen1 hlen_lt hsh_le hm_ge hm_lt hn16 s15 pc15
      ((hpres15 .x1 (by decide)).trans ((hpres14 .x1 (by decide)).trans ((hpres9 .x1 (by decide)).trans hx1)))
      h15_11 h15_12 h15_15
  have hdef : log2_16_words ws = (32 * len - sh - 1) * 65536 + log2SqStep n16 m 0 := by
    have haux : ∀ (w : List Word) (l h lo' c32 c16 m0' sh' m' f' : Nat),
        w.length = l → 0 < l → c32 = 32 → c16 = 16 →
        (w.getD (l - 1) 0).toNat = h →
        (if l < 2 then 0 else (w.getD (l - 2) 0).toNat) = lo' →
        log2NormStep c32 h 0 = (m0', sh') →
        (if sh' == 0 then m0' else m0' ||| (lo' / 2 ^ (32 - sh'))) = m' →
        log2SqStep c16 m' 0 = f' →
        log2_16_words w = (32 * l - sh' - 1) * 65536 + f' := by
      intro w l h lo' c32 c16 m0' sh' m' f' hl _ hc32 hc16 hh hlo' hn hm' hf'
      unfold log2_16_words
      dsimp only
      rw [hl, hh, hlo', show log2NormStep 32 h 0 = (m0', sh') from hc32 ▸ hn]; dsimp only
      rw [hm', show log2SqStep 16 m' 0 = f' from hc16 ▸ hf']
    exact haux ws len hi lo n32 n16 m0 sh m (log2SqStep n16 m 0) hws_len (by omega) hn32 hn16 rfl rfl (Prod.mk.eta.symm) rfl rfl
  rw [← hdef] at h26_10
  exact ⟨s26, st9 + st14 + st15 + st26, st9 + st14 + st15 + cy26,
    ((c9.trans c14).trans c15).trans c26, by omega, by omega, pc26,
    hm26.trans (hm15.trans (hm14.trans hm9)), h26_10,
    fun r hr => (hpres26 r hr).trans ((hpres15 r hr).trans ((hpres14 r hr).trans (hpres9 r hr)))⟩

/-! ## Section 3: `DRAW_SEED_SUB` Randomized Execution Proof (`RandCps`) -/

private theorem runBlock_only_x11_aux :
    ∀ (code : List Instr),
      (∀ i ∈ code, match i with
        | .ADDI .x11 rs _ => rs = .x0 ∨ rs = .x11
        | .SLLI .x11 .x11 _ => True
        | _ => False) →
      ∀ (st : State),
        (runBlock code st).mem = st.mem ∧
        (∀ r, r ≠ .x11 → (runBlock code st).getReg r = st.getReg r) ∧
        (∀ v, runBlock code (st.setReg .x10 v) = (runBlock code st).setReg .x10 v)
  | [], _, st => ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  | i :: rest, hall, st => by
    have hi := hall i List.mem_cons_self
    have hrest : ∀ j ∈ rest, match j with
        | .ADDI .x11 rs _ => rs = .x0 ∨ rs = .x11
        | .SLLI .x11 .x11 _ => True
        | _ => False := fun j hj => hall j (List.mem_cons_of_mem _ hj)
    have hstep : (execInstrBr st i).mem = st.mem ∧
        (∀ r, r ≠ .x11 → (execInstrBr st i).getReg r = st.getReg r) ∧
        (∀ v, execInstrBr (st.setReg .x10 v) i = (execInstrBr st i).setReg .x10 v) := by
      cases i with
      | ADDI rd rs imm =>
        cases rd <;> try exact False.elim hi
        refine ⟨rfl, fun r hr => by simp [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm], fun v => ?_⟩
        have hrs_ne : rs ≠ .x10 := by rcases hi with rfl | rfl <;> decide
        have hget : (st.setReg .x10 v).getReg rs = st.getReg rs :=
          MachineState.getReg_setReg_ne _ _ _ _ hrs_ne.symm
        cases st with
        | mk regs mem code pc committed publicValues privateInput inputBufBase =>
          simp only [execInstrBr]
          rw [hget]
          simp only [MachineState.setPC, MachineState.setReg, MachineState.mk.injEq, and_true, true_and]
          funext r
          by_cases h11 : r = .x11 <;> by_cases h10 : r = .x10
          · subst h11; exact absurd h10 (by decide)
          · subst h11; simp [show Reg.x11 ≠ .x0 by decide]
          · subst h10; simp [show Reg.x10 ≠ .x0 by decide, show Reg.x10 ≠ .x11 by decide]
          · simp [h11, h10]
      | SLLI rd rs sh =>
        cases rd <;> try exact False.elim hi
        cases rs <;> try exact False.elim hi
        refine ⟨rfl, fun r hr => by simp [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm], fun v => ?_⟩
        have hget : (st.setReg .x10 v).getReg .x11 = st.getReg .x11 :=
          MachineState.getReg_setReg_ne _ _ _ _ (by decide)
        cases st with
        | mk regs mem code pc committed publicValues privateInput inputBufBase =>
          simp only [execInstrBr]
          rw [hget]
          simp only [MachineState.setPC, MachineState.setReg, MachineState.mk.injEq, and_true, true_and]
          funext r
          by_cases h11 : r = .x11 <;> by_cases h10 : r = .x10
          · subst h11; exact absurd h10 (by decide)
          · subst h11; simp [show Reg.x11 ≠ .x0 by decide]
          · subst h10; simp [show Reg.x10 ≠ .x0 by decide, show Reg.x10 ≠ .x11 by decide]
          · simp [h11, h10]
      | _ => exact False.elim hi
    have ih := runBlock_only_x11_aux rest hrest (execInstrBr st i)
    refine ⟨ih.1.trans hstep.1, fun r hr => (ih.2.1 r hr).trans (hstep.2.1 r hr), fun v => ?_⟩
    simp only [runBlock, List.foldl_cons]
    rw [hstep.2.2 v]
    exact ih.2.2 v

private theorem randCps_bind_map {α β : Type} {img : Image} {regs : Option MemoryRegions}
    {s0 : State} {m1 : ProbComp α} {f1 : α → State} {c1 : Nat}
    (h1 : RandCps img regs s0 ((fun a => (f1 a, c1, c1)) <$> m1) c1 c1)
    {m2 : α → ProbComp β} {f2 : α → β → State} {c2 : Nat}
    (extract : State → α) (hex : ∀ a, extract (f1 a) = a)
    (h2 : ∀ a, RandCps img regs (f1 a) ((fun b => (f2 a b, c2, c2)) <$> m2 a) c2 c2) :
    RandCps img regs s0
      ((fun ab : α × β => (f2 ab.1 ab.2, c1 + c2, c1 + c2)) <$> (do let a ← m1; let b ← m2 a; pure (a, b)))
      (c1 + c2) (c1 + c2) := by
  have hb := h1.bind (comp2 := fun st => (fun b => (f2 (extract st) b, c2, c2)) <$> m2 (extract st))
    (fun res hres => by
      simp only [support_map, Set.mem_image] at hres
      rcases hres with ⟨a, _, rfl⟩
      rw [hex a]
      exact h2 a)
  have heq : (do
      let r1 ← (fun a => (f1 a, c1, c1)) <$> m1
      let r2 ← (fun b => (f2 (extract r1.1) b, c2, c2)) <$> m2 (extract r1.1)
      pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)) =
      ((fun ab : α × β => (f2 ab.1 ab.2, c1 + c2, c1 + c2)) <$> (do let a ← m1; let b ← m2 a; pure (a, b))) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, hex]
  rwa [heq] at hb

private theorem state_execAnd_eq (sb : State) (raw mask pc' : Word)
    (h11 : sb.getReg .x11 = mask) (hpc : sb.pc + 4 = pc') :
    execInstrBr (sb.setReg .x10 raw) (.AND .x10 .x10 .x11) =
    (sb.setReg .x10 (raw &&& mask)).setPC pc' := by
  have h10 : (sb.setReg .x10 raw).getReg .x10 = raw :=
    MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0)
  have h11' : (sb.setReg .x10 raw).getReg .x11 = mask :=
    (MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x11)).trans h11
  cases sb with
  | mk regs mem code pc committed publicValues privateInput inputBufBase =>
    simp only [execInstrBr]
    rw [h10, h11']
    simp only [MachineState.setReg, MachineState.setPC, MachineState.mk.injEq, and_true, true_and] at hpc ⊢
    refine ⟨?_, hpc⟩
    funext r
    by_cases hr10 : r = .x10
    · subst hr10; simp [show Reg.x10 ≠ .x0 by decide]
    · simp [hr10]

private theorem loadConst11_x11_only (v : Nat) :
    ∀ i ∈ loadConst11 .x11 v, match i with
      | .ADDI .x11 rs _ => rs = .x0 ∨ rs = .x11
      | .SLLI .x11 .x11 _ => True
      | _ => False := by
  intro i hi
  simp only [loadConst11, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Master randomized execution theorem for `DRAW_SEED_SUB` (`IDX_W4_DRAW_SEED_SUB`):
executes 6 masked `RAND64` draws matching `drawSeed6 w4.eBits` in exact `ProbEq` and `139` cycles,
storing `z 0 .. z 5` into `w4QueryBuf[5..10]` and returning to `pcAt retIdx`! -/
theorem sub_draw_seed_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions}
    {heap retIdx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hw3 : w4.bkzCfg.w3Mode = true) (hret : retIdx < 2 ^ 18)
    (hv_qb : W4Region.w4QueryBuf.base w4 + 80 < 2 ^ 44)
    (s : State) (hpc : s.pc = pcAt IDX_W4_DRAW_SEED_SUB)
    (hx1 : s.getReg .x1 = pcAt retIdx) (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 (w4Image w4 esc) regions heap) :
    ∃ (nextOf : (Fin 6 → BitVec 64) → State),
      RandCps (w4Image w4 esc) regions s
        ((fun z => (nextOf z, 139, 139)) <$> drawSeed6 w4.eBits) 139 139 ∧
      ∀ z : Fin 6 → BitVec 64,
        let t := nextOf z
        t.pc = pcAt retIdx ∧
        W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
          (fun x => match x with
            | ⟨.w4QueryBuf, 5⟩  => z ⟨0, by decide⟩
            | ⟨.w4QueryBuf, 6⟩  => z ⟨1, by decide⟩
            | ⟨.w4QueryBuf, 7⟩  => z ⟨2, by decide⟩
            | ⟨.w4QueryBuf, 8⟩  => z ⟨3, by decide⟩
            | ⟨.w4QueryBuf, 9⟩  => z ⟨4, by decide⟩
            | ⟨.w4QueryBuf, 10⟩ => z ⟨5, by decide⟩
            | _                 => w4Words x) ∧
        ControlFrame s t heap ∧
        (∀ r, r ∉ [.x5, .x10, .x11, .x31] → t.getReg r = s.getReg r) := by
  have sl := w4Segs_CELL_EQ_SUB w4 esc hw3
  have hseg := sl.seg_DRAW_SEED_SUB
  unfold segW4_DRAW_SEED_SUB at hseg
  -- Unpack the 6 × 5 = 30 items + final JALR!
  obtain ⟨a0, h1⟩ := codeSlice_w4Seq_cons hseg
  obtain ⟨a1, h2⟩ := codeSlice_w4Seq_cons h1
  obtain ⟨a2, h3⟩ := codeSlice_w4Seq_cons h2
  obtain ⟨a3, h4⟩ := codeSlice_w4Seq_cons h3
  obtain ⟨a4, h5⟩ := codeSlice_w4Seq_cons h4
  obtain ⟨b0, h6⟩ := codeSlice_w4Seq_cons h5
  obtain ⟨b1, h7⟩ := codeSlice_w4Seq_cons h6
  obtain ⟨b2, h8⟩ := codeSlice_w4Seq_cons h7
  obtain ⟨b3, h9⟩ := codeSlice_w4Seq_cons h8
  obtain ⟨b4, h10⟩ := codeSlice_w4Seq_cons h9
  obtain ⟨c0, h11⟩ := codeSlice_w4Seq_cons h10
  obtain ⟨c1, h12⟩ := codeSlice_w4Seq_cons h11
  obtain ⟨c2, h13⟩ := codeSlice_w4Seq_cons h12
  obtain ⟨c3, h14⟩ := codeSlice_w4Seq_cons h13
  obtain ⟨c4, h15⟩ := codeSlice_w4Seq_cons h14
  obtain ⟨d0, h16⟩ := codeSlice_w4Seq_cons h15
  obtain ⟨d1, h17⟩ := codeSlice_w4Seq_cons h16
  obtain ⟨d2, h18⟩ := codeSlice_w4Seq_cons h17
  obtain ⟨d3, h19⟩ := codeSlice_w4Seq_cons h18
  obtain ⟨d4, h20⟩ := codeSlice_w4Seq_cons h19
  obtain ⟨e0, h21⟩ := codeSlice_w4Seq_cons h20
  obtain ⟨e1, h22⟩ := codeSlice_w4Seq_cons h21
  obtain ⟨e2, h23⟩ := codeSlice_w4Seq_cons h22
  obtain ⟨e3, h24⟩ := codeSlice_w4Seq_cons h23
  obtain ⟨e4, h25⟩ := codeSlice_w4Seq_cons h24
  obtain ⟨f0, h26⟩ := codeSlice_w4Seq_cons h25
  obtain ⟨f1, h27⟩ := codeSlice_w4Seq_cons h26
  obtain ⟨f2, h28⟩ := codeSlice_w4Seq_cons h27
  obtain ⟨f3, h29'⟩ := codeSlice_w4Seq_cons h28
  obtain ⟨f4, h30⟩ := codeSlice_w4Seq_cons h29'
  obtain ⟨jret, _⟩ := codeSlice_w4Seq_cons h30
  simp only [List.length_cons, List.length_nil, len_loadConst11, len_w4SdConst, Nat.add_assoc] at a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 e0 e1 e2 e3 e4 f0 f1 f2 f3 f4 jret
  -- Chain the 6 masked word draws + JALR deterministically as a function of `(w0..w5)`!
  -- Notice `nextOf` actually only depends on the masked values `z : Fin 6 → BitVec 64`?
  -- Wait: `x10, x11, x31` hold masked `w5`, `mask5`, `addr5` — ALL depend ONLY on `z 5`!
  -- Actually even simpler: write `nextRaw : BitVec 64 → ... → State` first, OR note `s` at exit has
  -- `w4QueryBuf[5..10] = z 0..z 5`! Even cleaner: use `Classical.choose` on the deterministic
  -- post-state from `z` since each `w_i` ONLY affects `s` through `w_i &&& mask_i`!!
  -- Let's prove each word step's `nextOf` ONLY depends on `raw &&& mask`!
  -- Actually in `drawSeedWord_at`, `s2 = (s1.setReg .x10 raw).setPC ...`, `s3 = loadConst11 .x11 mask s2`,
  -- `s4 = execInstrBr s3 (.AND .x10 .x10 .x11)` — AFTER `AND`, `x10 = raw &&& mask`, so `s4` depends ONLY on `raw &&& mask`!
  -- Even simpler: prove `RandCps` directly by composing `drawSeedWord_at` 6 times, and package `nextOf`!
  -- WAIT: for `drawSeed6`, `z i = raw_i &&& mask_i`! Since `w_i &&& mask_i` is idempotent
  -- (`(z i) &&& mask_i = z i`!), if we evaluate `nextOf` at `raw_i := z i`, we get the EXACT SAME state
  -- for every `(raw0..raw5)` that maps to `z`? Wait: `s2` had `raw` in `x10`, `s4` overwrites `x10` with
  -- `raw &&& mask`, and `s4` ONLY reads `x10` via `raw &&& mask`!
  -- Let's verify: `nextOf` from `drawSeedWord_at` IS `runBlock` on `s4`, which depends ONLY on `raw &&& mask`!
  -- Even simpler: we don't even have to restrict `nextOf` to depend only on `z` if we just prove
  -- `RandCps` directly with `do let w0 ← $ᵗ ...; ...; pure (t w0..w5, 139, 139)` — wait: if we want
  -- `((fun z => (nextOf z, 139, 139)) <$> drawSeed6 w4.eBits)`, we just pass `z` via `raw &&& mask`!
  -- Let's check: does `s4` depend ONLY on `raw &&& mask`? YES! `s4 = execInstrBr s3 (.AND .x10 .x10 .x11)`
  -- overwrites `x10` with `raw &&& mask`, and NO earlier instruction read `x10`!
  have hword_dep : ∀ (st0 : State) (stIdx : Nat) (w : Nat) (hw : w < 6) (w4W : W4Word → Word)
      (hbb : stIdx + 23 < 2 ^ 18) (hvb : W4Region.w4QueryBuf.base w4 + 8 * (5 + w) < 2 ^ 44)
      (g0 : (w4Image w4 esc).code[stIdx]?.bind decodeInstruction = some (.base (.ADDI .x5 .x0 2)))
      (g1 : (w4Image w4 esc).code[stIdx + 1]?.bind decodeInstruction = some (.base .ECALL))
      (g2 : CodeSlice (w4Image w4 esc) (stIdx + 2) (loadConst11 .x11 (seedWordMask w4.eBits w)))
      (g13 : (w4Image w4 esc).code[stIdx + 13]?.bind decodeInstruction = some (.base (.AND .x10 .x10 .x11)))
      (g14 : CodeSlice (w4Image w4 esc) (stIdx + 14) (w4SdConst .x10 (W4Region.w4QueryBuf.base w4 + 8 * (5 + w))))
      (hp0 : st0.pc = pcAt stIdx) (h290 : st0.getReg .x29 = BitVec.ofNat 64 heap)
      (hr0 : W4Realizes w4 st0 heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4W),
      ∃ (f : BitVec 64 → State),
        RandCps (w4Image w4 esc) regions st0
          ((fun raw => (f (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits w)), 23, 23)) <$> ($ᵗ BitVec 64)) 23 23 ∧
        ∀ mval : BitVec 64,
          let t := f mval
          t.pc = pcAt (stIdx + 23) ∧
          W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
            (fun x => if x = ⟨.w4QueryBuf, 5 + w⟩ then mval else w4W x) ∧
          ControlFrame st0 t heap ∧
          (∀ r, r ∉ [.x5, .x10, .x11, .x31] → t.getReg r = st0.getReg r) := by
    intro st0 stIdx w hw w4W hbb hvb g0 g1 g2 g13 g14 hp0 h290 hr0
    obtain ⟨s1, c1, pc1, m1, r1_5, r1_oth⟩ := ex_addi (by omega) .x5 .x0 (by decide) 2 g0 st0 hp0
    have h1_5 : s1.getReg .x5 = 2#64 := by rw [r1_5, MachineState.getReg_x0]; decide
    have hmask_lt : seedWordMask w4.eBits w < 2 ^ 64 := by
      unfold seedWordMask; dsimp only; split_ifs with h0' h64'
      · decide
      · decide
      · have : w4.eBits - 64 * w < 64 := by omega
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show w4.eBits - 64 * w ≤ 64 by omega)
        have := Nat.one_le_pow (w4.eBits - 64 * w) 2 (by decide)
        omega
    -- Notice `runBlock (loadConst11 .x11 mask) ((s1.setReg .x10 raw).setPC ...)` ONLY changes `x11` and `pc`,
    -- and then `execInstrBr _ (.AND .x10 .x10 .x11)` sets `x10 := raw &&& mask`, so the state right after `AND`
    -- is literally `((runBlock (loadConst11 .x11 mask) (s1.setPC (pcAt (stIdx + 2)))).setReg .x10 (raw &&& mask)).setPC (pcAt (stIdx + 14))`!!
    let sBase := (runBlock (loadConst11 .x11 (seedWordMask w4.eBits w)) (s1.setPC (pcAt (stIdx + 2))))
    let s4Of : BitVec 64 → State := fun mval => (sBase.setReg .x10 mval).setPC (pcAt (stIdx + 14))
    have hlcProps := runBlock_only_x11_aux (loadConst11 .x11 (seedWordMask w4.eBits w))
      (loadConst11_x11_only (seedWordMask w4.eBits w)) (s1.setPC (pcAt (stIdx + 2)))
    have h11_val : sBase.getReg .x11 = BitVec.ofNat 64 (seedWordMask w4.eBits w) := by
      have hlc := loadConst11_value (seedWordMask w4.eBits w) hmask_lt
      have h5 := signExtend12_ofNat_lt2048 ((seedWordMask w4.eBits w) / 36028797018963968) (by omega)
      have h4 := signExtend12_ofNat_lt2048 (((seedWordMask w4.eBits w) / 17592186044416) % 2048) (Nat.mod_lt _ (by decide))
      have h3 := signExtend12_ofNat_lt2048 (((seedWordMask w4.eBits w) / 8589934592) % 2048) (Nat.mod_lt _ (by decide))
      have h2 := signExtend12_ofNat_lt2048 (((seedWordMask w4.eBits w) / 4194304) % 2048) (Nat.mod_lt _ (by decide))
      have h1' := signExtend12_ofNat_lt2048 (((seedWordMask w4.eBits w) / 2048) % 2048) (Nat.mod_lt _ (by decide))
      have h0' := signExtend12_ofNat_lt2048 ((seedWordMask w4.eBits w) % 2048) (Nat.mod_lt _ (by decide))
      have hx0 : (s1.setPC (pcAt (stIdx + 2))).getReg .x0 = 0#64 := rfl
      simp only [sBase, loadConst11, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0), hx0, BitVec.zero_add,
        h5, h4, h3, h2, h1', h0', BitVec.toNat_ofNat]
      exact hlc
    have hpcB : sBase.pc = pcAt (stIdx + 13) := by
      have hadv : ∀ i ∈ loadConst11 .x11 (seedWordMask w4.eBits w), StraightExecution.Advances i :=
        SignedControl.advances_of_all _ rfl
      rw [show sBase = runBlock (loadConst11 .x11 (seedWordMask w4.eBits w)) (s1.setPC (pcAt (stIdx + 2))) from rfl,
        block_pc _ hadv _, len_loadConst11]
      simpa [MachineState.setPC, Nat.add_assoc] using pc_add (stIdx + 2) 11
    have hpc14 : sBase.pc + 4 = pcAt (stIdx + 14) := by rw [hpcB]; exact pc_add (stIdx + 13) 1
    have hs4_eq : ∀ raw : BitVec 64,
        execInstrBr (runBlock (loadConst11 .x11 (seedWordMask w4.eBits w)) ((s1.setReg .x10 raw).setPC (pcAt (stIdx + 2))))
          (.AND .x10 .x10 .x11) = s4Of (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits w)) := by
      intro raw
      have hpc_comm : (s1.setReg .x10 raw).setPC (pcAt (stIdx + 2)) = (s1.setPC (pcAt (stIdx + 2))).setReg .x10 raw := by
        cases s1; rfl
      rw [hpc_comm, hlcProps.2.2 raw]
      exact state_execAnd_eq sBase raw _ _ h11_val hpc14
    -- Now run `w4SdConst` from `s4Of mval`!
    have hsd : ∀ mval : BitVec 64,
        ∃ t, Cps (w4Image w4 esc) regions (s4Of mval) t 9 9 ∧ t.pc = pcAt (stIdx + 23) ∧
          W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
            (fun x => if x = ⟨.w4QueryBuf, 5 + w⟩ then mval else w4W x) ∧
          ControlFrame st0 t heap ∧
          (∀ r, r ∉ [.x5, .x10, .x11, .x31] → t.getReg r = st0.getReg r) := by
      intro mval
      have hmB : sBase.mem = st0.mem := hlcProps.1.trans m1
      have hregB : ∀ r, r ≠ .x11 → sBase.getReg r = s1.getReg r := fun r hr =>
        (hlcProps.2.1 r hr).trans MachineState.getReg_setPC
      have h4_29 : (s4Of mval).getReg .x29 = BitVec.ofNat 64 heap := by
        simp only [s4Of, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x29)]
        rw [hregB .x29 (by decide)]; exact (r1_oth .x29 (by decide)).trans h290
      have h4_10 : (s4Of mval).getReg .x10 = mval := by
        simp only [s4Of, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0)]
      have hwp : (⟨.w4QueryBuf, 5 + w⟩ : W4Word).placed w4 := by
        unfold W4Word.placed W4WordKind.wordCount W4WordKind.toRegion W4Region.count W4_ENTRY_WORDS; dsimp only; omega
      obtain ⟨t, ct, pct, realt, cft, rt_oth⟩ := ex_w4_sd_const_slice (by omega) .x10 (by decide)
        .w4QueryBuf (5 + w) hwp hvb g14 (s4Of mval) rfl h4_29
        (hr0.of_mem_eq (by simp only [s4Of, setPC_mem, setReg_mem]; exact hmB)) acc
      rw [h4_10] at realt
      refine ⟨t, ct, (by simpa [Nat.add_assoc] using pct), realt,
        fun slot hs => (cft slot hs).trans (congrFun (by simp only [s4Of, setPC_mem, setReg_mem]; exact hmB) _), fun r hr => ?_⟩
      have h5' : r ≠ .x5 := fun h => hr (by simp [h])
      have h10' : r ≠ .x10 := fun h => hr (by simp [h])
      have h11' : r ≠ .x11 := fun h => hr (by simp [h])
      have h31' : r ≠ .x31 := fun h => hr (by simp [h])
      rw [rt_oth r h31']
      simp only [s4Of, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h10'.symm]
      rw [hregB r h11']; exact r1_oth r h5'
    choose f hf using hsd
    refine ⟨f, ?_, fun mval => (hf mval).2⟩
    -- Build `RandCps` cleanly from `c1`, `of_rand64`, `loadConst11_at`, `alu_step_at`, and `(hf _).1`!
    have hdet21 : ∀ raw : BitVec 64,
        Cps (w4Image w4 esc) regions ((s1.setReg .x10 raw).setPC (pcAt (stIdx + 2)))
          (f (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits w))) 21 21 := by
      intro raw
      let s2 := (s1.setReg .x10 raw).setPC (pcAt (stIdx + 2))
      have hsafe : Safe (w4Image w4 esc) regions (loadConst11 .x11 (seedWordMask w4.eBits w)) s2 :=
        FixedMemorySafety.pure_safe _ _ s2 _ rfl
      have hadv : ∀ i ∈ loadConst11 .x11 (seedWordMask w4.eBits w), StraightExecution.Advances i :=
        SignedControl.advances_of_all _ rfl
      have c3 : Cps (w4Image w4 esc) regions s2 (runBlock (loadConst11 .x11 (seedWordMask w4.eBits w)) s2) 11 11 := by
        intro fuel
        have h := block_at _ hadv (w4Image w4 esc) (stIdx + 2) (by rw [len_loadConst11]; omega) g2 s2 rfl fuel regions hsafe
        have hcyc : ((loadConst11 .x11 (seedWordMask w4.eBits w)).map fun i => instructionCycles (.base i)).sum = 11 := rfl
        rw [len_loadConst11, hcyc] at h; exact h
      have pc3 : (runBlock (loadConst11 .x11 (seedWordMask w4.eBits w)) s2).pc = pcAt (stIdx + 13) := by
        rw [block_pc _ hadv s2, len_loadConst11]; simpa [s2, MachineState.setPC, Nat.add_assoc] using pc_add (stIdx + 2) 11
      have c4 := (alu_step_at (regions := regions) (by omega) (.AND .x10 .x10 .x11) rfl g13 _ pc3).1
      rw [hs4_eq raw] at c4
      exact (c3.trans c4).trans (hf (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits w))).1
    have hr1 : RandCps (w4Image w4 esc) regions st0 (pure (s1, 1, 1)) 1 1 := RandCps.of_cps c1
    have hr2 : RandCps (w4Image w4 esc) regions s1
        ((fun raw => ((s1.setReg .x10 raw).setPC (pcAt (stIdx + 2)), 1, 1)) <$> ($ᵗ BitVec 64)) 1 1 := by
      have h := RandCps.of_rand64 (image := w4Image w4 esc) (regions := regions) (idx := stIdx + 1) (by omega) pc1 g1 h1_5
      simpa only [CellClear64.pcAt, pcAt, Nat.add_assoc] using h
    have hr12 := hr1.bind (comp2 := fun _ => (fun raw => ((s1.setReg .x10 raw).setPC (pcAt (stIdx + 2)), 1, 1)) <$> ($ᵗ BitVec 64))
      (fun res hres => by simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; exact hr2)
    have hr123 := hr12.bind (comp2 := fun s2 => pure (f (s2.getReg .x10 &&& BitVec.ofNat 64 (seedWordMask w4.eBits w)), 21, 21))
      (fun res hres => by
        simp only [support_bind, support_pure, support_map, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_image] at hres
        rcases hres with ⟨_, rfl, _, ⟨raw, _, rfl⟩, rfl⟩
        have hx10 : ((s1.setReg .x10 raw).setPC (pcAt (stIdx + 2))).getReg .x10 = raw := by
          simp [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0)]
        rw [hx10]; exact RandCps.of_cps (hdet21 raw))
    have hcomp_eq : (do
        let r1 ← (do
          let r1 ← (pure (s1, 1, 1) : ProbComp _)
          let r2 ← (fun raw => ((s1.setReg .x10 raw).setPC (pcAt (stIdx + 2)), 1, 1)) <$> ($ᵗ BitVec 64)
          pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2))
        let r2 ← pure (f (r1.1.getReg .x10 &&& BitVec.ofNat 64 (seedWordMask w4.eBits w)), 21, 21)
        pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)) =
        ((fun raw => (f (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits w)), 23, 23)) <$> ($ᵗ BitVec 64)) := by
      simp only [pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_apply,
        MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x10 ≠ .x0)]
      rfl
    rwa [hcomp_eq] at hr123
  -- Now chain `hword_dep` 6 times (`w = 0..5`) + final `JALR x0 x1 0`!
  obtain ⟨f0', hr0, hsp0⟩ := hword_dep s IDX_W4_DRAW_SEED_SUB 0 (by decide) w4Words
    (by unfold IDX_W4_DRAW_SEED_SUB; omega) (by omega)
    (codeSlice_head a0) (codeSlice_head a1) a2 (codeSlice_head a3) a4 hpc h29 realizes
  -- Build recursive 1..5 via `Classical.choose` on each masked value `m0..m5`:
  have h1_all : ∀ m0, ∃ (f1' : BitVec 64 → State), RandCps (w4Image w4 esc) regions (f0' m0)
      ((fun raw => (f1' (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits 1)), 23, 23)) <$> ($ᵗ BitVec 64)) 23 23 ∧
      ∀ m1, let t := f1' m1; t.pc = pcAt (IDX_W4_DRAW_SEED_SUB + 46) ∧
        W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
          (fun x => if x = ⟨.w4QueryBuf, 6⟩ then m1 else if x = ⟨.w4QueryBuf, 5⟩ then m0 else w4Words x) ∧
        ControlFrame s t heap ∧ (∀ r, r ∉ [.x5, .x10, .x11, .x31] → t.getReg r = s.getReg r) := by
    intro m0
    obtain ⟨f1', hr1', hsp1'⟩ := hword_dep (f0' m0) (IDX_W4_DRAW_SEED_SUB + 23) 1 (by decide) _
      (by unfold IDX_W4_DRAW_SEED_SUB; omega) (by omega)
      (codeSlice_head b0) (codeSlice_head b1) b2 (codeSlice_head b3) b4
      (hsp0 m0).1 (((hsp0 m0).2.2.2 .x29 (by decide)).trans h29) (hsp0 m0).2.1
    exact ⟨f1', hr1', fun m1 => ⟨by simpa [Nat.add_assoc] using (hsp1' m1).1, (hsp1' m1).2.1,
      fun slot hs => ((hsp1' m1).2.2.1 slot hs).trans ((hsp0 m0).2.2.1 slot hs),
      fun r hr => ((hsp1' m1).2.2.2 r hr).trans ((hsp0 m0).2.2.2 r hr)⟩⟩
  choose f1' hr1 hsp1 using h1_all
  have h2_all : ∀ m0 m1, ∃ (f2' : BitVec 64 → State), RandCps (w4Image w4 esc) regions (f1' m0 m1)
      ((fun raw => (f2' (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits 2)), 23, 23)) <$> ($ᵗ BitVec 64)) 23 23 ∧
      ∀ m2, let t := f2' m2; t.pc = pcAt (IDX_W4_DRAW_SEED_SUB + 69) ∧
        W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
          (fun x => if x = ⟨.w4QueryBuf, 7⟩ then m2 else if x = ⟨.w4QueryBuf, 6⟩ then m1 else if x = ⟨.w4QueryBuf, 5⟩ then m0 else w4Words x) ∧
        ControlFrame s t heap ∧ (∀ r, r ∉ [.x5, .x10, .x11, .x31] → t.getReg r = s.getReg r) := by
    intro m0 m1
    obtain ⟨f2', hr2', hsp2'⟩ := hword_dep (f1' m0 m1) (IDX_W4_DRAW_SEED_SUB + 46) 2 (by decide) _
      (by unfold IDX_W4_DRAW_SEED_SUB; omega) (by omega)
      (codeSlice_head c0) (codeSlice_head c1) c2 (codeSlice_head c3) c4
      (hsp1 m0 m1).1 (((hsp1 m0 m1).2.2.2 .x29 (by decide)).trans h29) (hsp1 m0 m1).2.1
    exact ⟨f2', hr2', fun m2 => ⟨by simpa [Nat.add_assoc] using (hsp2' m2).1, (hsp2' m2).2.1,
      fun slot hs => ((hsp2' m2).2.2.1 slot hs).trans ((hsp1 m0 m1).2.2.1 slot hs),
      fun r hr => ((hsp2' m2).2.2.2 r hr).trans ((hsp1 m0 m1).2.2.2 r hr)⟩⟩
  choose f2' hr2 hsp2 using h2_all
  have h3_all : ∀ m0 m1 m2, ∃ (f3' : BitVec 64 → State), RandCps (w4Image w4 esc) regions (f2' m0 m1 m2)
      ((fun raw => (f3' (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits 3)), 23, 23)) <$> ($ᵗ BitVec 64)) 23 23 ∧
      ∀ m3, let t := f3' m3; t.pc = pcAt (IDX_W4_DRAW_SEED_SUB + 92) ∧
        W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
          (fun x => if x = ⟨.w4QueryBuf, 8⟩ then m3 else if x = ⟨.w4QueryBuf, 7⟩ then m2 else if x = ⟨.w4QueryBuf, 6⟩ then m1 else if x = ⟨.w4QueryBuf, 5⟩ then m0 else w4Words x) ∧
        ControlFrame s t heap ∧ (∀ r, r ∉ [.x5, .x10, .x11, .x31] → t.getReg r = s.getReg r) := by
    intro m0 m1 m2
    obtain ⟨f3', hr3', hsp3'⟩ := hword_dep (f2' m0 m1 m2) (IDX_W4_DRAW_SEED_SUB + 69) 3 (by decide) _
      (by unfold IDX_W4_DRAW_SEED_SUB; omega) (by omega)
      (codeSlice_head d0) (codeSlice_head d1) d2 (codeSlice_head d3) d4
      (hsp2 m0 m1 m2).1 (((hsp2 m0 m1 m2).2.2.2 .x29 (by decide)).trans h29) (hsp2 m0 m1 m2).2.1
    exact ⟨f3', hr3', fun m3 => ⟨by simpa [Nat.add_assoc] using (hsp3' m3).1, (hsp3' m3).2.1,
      fun slot hs => ((hsp3' m3).2.2.1 slot hs).trans ((hsp2 m0 m1 m2).2.2.1 slot hs),
      fun r hr => ((hsp3' m3).2.2.2 r hr).trans ((hsp2 m0 m1 m2).2.2.2 r hr)⟩⟩
  choose f3' hr3 hsp3 using h3_all
  have h4_all : ∀ m0 m1 m2 m3, ∃ (f4' : BitVec 64 → State), RandCps (w4Image w4 esc) regions (f3' m0 m1 m2 m3)
      ((fun raw => (f4' (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits 4)), 23, 23)) <$> ($ᵗ BitVec 64)) 23 23 ∧
      ∀ m4, let t := f4' m4; t.pc = pcAt (IDX_W4_DRAW_SEED_SUB + 115) ∧
        W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
          (fun x => if x = ⟨.w4QueryBuf, 9⟩ then m4 else if x = ⟨.w4QueryBuf, 8⟩ then m3 else if x = ⟨.w4QueryBuf, 7⟩ then m2 else if x = ⟨.w4QueryBuf, 6⟩ then m1 else if x = ⟨.w4QueryBuf, 5⟩ then m0 else w4Words x) ∧
        ControlFrame s t heap ∧ (∀ r, r ∉ [.x5, .x10, .x11, .x31] → t.getReg r = s.getReg r) := by
    intro m0 m1 m2 m3
    obtain ⟨f4', hr4', hsp4'⟩ := hword_dep (f3' m0 m1 m2 m3) (IDX_W4_DRAW_SEED_SUB + 92) 4 (by decide) _
      (by unfold IDX_W4_DRAW_SEED_SUB; omega) (by omega)
      (codeSlice_head e0) (codeSlice_head e1) e2 (codeSlice_head e3) e4
      (hsp3 m0 m1 m2 m3).1 (((hsp3 m0 m1 m2 m3).2.2.2 .x29 (by decide)).trans h29) (hsp3 m0 m1 m2 m3).2.1
    exact ⟨f4', hr4', fun m4 => ⟨by simpa [Nat.add_assoc] using (hsp4' m4).1, (hsp4' m4).2.1,
      fun slot hs => ((hsp4' m4).2.2.1 slot hs).trans ((hsp3 m0 m1 m2 m3).2.2.1 slot hs),
      fun r hr => ((hsp4' m4).2.2.2 r hr).trans ((hsp3 m0 m1 m2 m3).2.2.2 r hr)⟩⟩
  choose f4' hr4 hsp4 using h4_all
  have h5_all : ∀ m0 m1 m2 m3 m4, ∃ (f5' : BitVec 64 → State), RandCps (w4Image w4 esc) regions (f4' m0 m1 m2 m3 m4)
      ((fun raw => (f5' (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits 5)), 23, 23)) <$> ($ᵗ BitVec 64)) 23 23 ∧
      ∀ m5, let t := f5' m5; t.pc = pcAt (IDX_W4_DRAW_SEED_SUB + 138) ∧
        W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
          (fun x => if x = ⟨.w4QueryBuf, 10⟩ then m5 else if x = ⟨.w4QueryBuf, 9⟩ then m4 else if x = ⟨.w4QueryBuf, 8⟩ then m3 else if x = ⟨.w4QueryBuf, 7⟩ then m2 else if x = ⟨.w4QueryBuf, 6⟩ then m1 else if x = ⟨.w4QueryBuf, 5⟩ then m0 else w4Words x) ∧
        ControlFrame s t heap ∧ (∀ r, r ∉ [.x5, .x10, .x11, .x31] → t.getReg r = s.getReg r) := by
    intro m0 m1 m2 m3 m4
    obtain ⟨f5', hr5', hsp5'⟩ := hword_dep (f4' m0 m1 m2 m3 m4) (IDX_W4_DRAW_SEED_SUB + 115) 5 (by decide) _
      (by unfold IDX_W4_DRAW_SEED_SUB; omega) (by omega)
      (codeSlice_head f0) (codeSlice_head f1) f2 (codeSlice_head f3) f4
      (hsp4 m0 m1 m2 m3 m4).1 (((hsp4 m0 m1 m2 m3 m4).2.2.2 .x29 (by decide)).trans h29) (hsp4 m0 m1 m2 m3 m4).2.1
    exact ⟨f5', hr5', fun m5 => ⟨by simpa [Nat.add_assoc] using (hsp5' m5).1, (hsp5' m5).2.1,
      fun slot hs => ((hsp5' m5).2.2.1 slot hs).trans ((hsp4 m0 m1 m2 m3 m4).2.2.1 slot hs),
      fun r hr => ((hsp5' m5).2.2.2 r hr).trans ((hsp4 m0 m1 m2 m3 m4).2.2.2 r hr)⟩⟩
  choose f5' hr5 hsp5 using h5_all
  -- Final `JALR x0 x1 0` from `f5' m0..m5`:
  have hret_all : ∀ (z : Fin 6 → BitVec 64),
      let s5 := f5' (z ⟨0, by decide⟩) (z ⟨1, by decide⟩) (z ⟨2, by decide⟩) (z ⟨3, by decide⟩) (z ⟨4, by decide⟩) (z ⟨5, by decide⟩)
      ∃ t, Cps (w4Image w4 esc) regions s5 t 1 1 ∧ t.pc = pcAt retIdx ∧ t.mem = s5.mem ∧
        (∀ r, t.getReg r = s5.getReg r) := fun z =>
    ex_jalr_x1 (by unfold IDX_W4_DRAW_SEED_SUB; omega) (by omega) (codeSlice_head jret) _
      (hsp5 _ _ _ _ _ _).1 (((hsp5 _ _ _ _ _ _).2.2.2 .x1 (by decide)).trans hx1)
  choose nextOf hnext using hret_all
  -- Prove `RandCps` for `nextOf <$> drawSeed6 w4.eBits` cleanly via `randCps_bind_map` (zero 6-deep nesting!):
  have hget_qb : ∀ (st : State) (w4W : W4Word → Word) (i : Nat) (hi : i < 6),
      W4Realizes w4 st heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4W →
      st.getMem ((⟨.w4QueryBuf, 5 + i⟩ : W4Word).address w4 heap) = w4W ⟨.w4QueryBuf, 5 + i⟩ := fun st w4W i hi hr =>
    hr.w4WordVal ⟨.w4QueryBuf, 5 + i⟩ (by unfold W4Word.placed W4WordKind.wordCount W4WordKind.toRegion W4Region.count W4_ENTRY_WORDS; dsimp only; omega)
  let qAt (st : State) (i : Nat) : BitVec 64 := st.getMem ((⟨.w4QueryBuf, 5 + i⟩ : W4Word).address w4 heap)
  let mW (w : Nat) : ProbComp Word := (fun raw => raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits w)) <$> ($ᵗ BitVec 64)
  have hm_map : ∀ {α : Type} (g : Word → α) (w : Nat),
      ((fun raw => g (raw &&& BitVec.ofNat 64 (seedWordMask w4.eBits w))) <$> ($ᵗ BitVec 64)) = (g <$> mW w) := fun _ _ => by
    simp [mW, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  have hrc0 : RandCps (w4Image w4 esc) regions s ((fun m0 => (f0' m0, 23, 23)) <$> mW 0) 23 23 := by
    rw [← hm_map]; exact hr0
  have hrc1 := randCps_bind_map hrc0 (m2 := fun _ => mW 1) (f2 := fun m0 m1 => f1' m0 m1)
    (fun st => qAt st 0)
    (fun m0 => by simpa [qAt] using hget_qb _ _ 0 (by decide) (hsp0 m0).2.1)
    (fun m0 => by rw [← hm_map]; exact hr1 m0)
  have hrc2 := randCps_bind_map hrc1 (m2 := fun _ => mW 2) (f2 := fun p m2 => f2' p.1 p.2 m2)
    (fun st => (qAt st 0, qAt st 1))
    (fun p => by
      have h0 : qAt (f1' p.1 p.2) 0 = p.1 := by simpa [qAt] using hget_qb _ _ 0 (by decide) (hsp1 p.1 p.2).2.1
      have h1 : qAt (f1' p.1 p.2) 1 = p.2 := by simpa [qAt] using hget_qb _ _ 1 (by decide) (hsp1 p.1 p.2).2.1
      exact Prod.ext h0 h1)
    (fun p => by rw [← hm_map]; exact hr2 p.1 p.2)
  have hrc3 := randCps_bind_map hrc2 (m2 := fun _ => mW 3) (f2 := fun p m3 => f3' p.1.1 p.1.2 p.2 m3)
    (fun st => ((qAt st 0, qAt st 1), qAt st 2))
    (fun p => by
      have h0 : qAt (f2' p.1.1 p.1.2 p.2) 0 = p.1.1 := by simpa [qAt] using hget_qb _ _ 0 (by decide) (hsp2 p.1.1 p.1.2 p.2).2.1
      have h1 : qAt (f2' p.1.1 p.1.2 p.2) 1 = p.1.2 := by simpa [qAt] using hget_qb _ _ 1 (by decide) (hsp2 p.1.1 p.1.2 p.2).2.1
      have h2 : qAt (f2' p.1.1 p.1.2 p.2) 2 = p.2 := by simpa [qAt] using hget_qb _ _ 2 (by decide) (hsp2 p.1.1 p.1.2 p.2).2.1
      exact Prod.ext (Prod.ext h0 h1) h2)
    (fun p => by rw [← hm_map]; exact hr3 p.1.1 p.1.2 p.2)
  have hrc4 := randCps_bind_map hrc3 (m2 := fun _ => mW 4) (f2 := fun p m4 => f4' p.1.1.1 p.1.1.2 p.1.2 p.2 m4)
    (fun st => (((qAt st 0, qAt st 1), qAt st 2), qAt st 3))
    (fun p => by
      have h0 : qAt (f3' p.1.1.1 p.1.1.2 p.1.2 p.2) 0 = p.1.1.1 := by simpa [qAt] using hget_qb _ _ 0 (by decide) (hsp3 p.1.1.1 p.1.1.2 p.1.2 p.2).2.1
      have h1 : qAt (f3' p.1.1.1 p.1.1.2 p.1.2 p.2) 1 = p.1.1.2 := by simpa [qAt] using hget_qb _ _ 1 (by decide) (hsp3 p.1.1.1 p.1.1.2 p.1.2 p.2).2.1
      have h2 : qAt (f3' p.1.1.1 p.1.1.2 p.1.2 p.2) 2 = p.1.2 := by simpa [qAt] using hget_qb _ _ 2 (by decide) (hsp3 p.1.1.1 p.1.1.2 p.1.2 p.2).2.1
      have h3 : qAt (f3' p.1.1.1 p.1.1.2 p.1.2 p.2) 3 = p.2 := by simpa [qAt] using hget_qb _ _ 3 (by decide) (hsp3 p.1.1.1 p.1.1.2 p.1.2 p.2).2.1
      exact Prod.ext (Prod.ext (Prod.ext h0 h1) h2) h3)
    (fun p => by rw [← hm_map]; exact hr4 p.1.1.1 p.1.1.2 p.1.2 p.2)
  have hrc5 := randCps_bind_map hrc4 (m2 := fun _ => mW 5) (f2 := fun p m5 => f5' p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 m5)
    (fun st => ((((qAt st 0, qAt st 1), qAt st 2), qAt st 3), qAt st 4))
    (fun p => by
      have h0 : qAt (f4' p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 0 = p.1.1.1.1 := by simpa [qAt] using hget_qb _ _ 0 (by decide) (hsp4 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h1 : qAt (f4' p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 1 = p.1.1.1.2 := by simpa [qAt] using hget_qb _ _ 1 (by decide) (hsp4 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h2 : qAt (f4' p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 2 = p.1.1.2 := by simpa [qAt] using hget_qb _ _ 2 (by decide) (hsp4 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h3 : qAt (f4' p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 3 = p.1.2 := by simpa [qAt] using hget_qb _ _ 3 (by decide) (hsp4 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h4 : qAt (f4' p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 4 = p.2 := by simpa [qAt] using hget_qb _ _ 4 (by decide) (hsp4 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      exact Prod.ext (Prod.ext (Prod.ext (Prod.ext h0 h1) h2) h3) h4)
    (fun p => by rw [← hm_map]; exact hr5 p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
  let pack6 : (((((Word × Word) × Word) × Word) × Word) × Word) → (Fin 6 → Word) := fun p i =>
    match i with
    | ⟨0, _⟩ => p.1.1.1.1.1 | ⟨1, _⟩ => p.1.1.1.1.2 | ⟨2, _⟩ => p.1.1.1.2
    | ⟨3, _⟩ => p.1.1.2     | ⟨4, _⟩ => p.1.2       | ⟨5, _⟩ => p.2
  have hrcAll := randCps_bind_map hrc5 (m2 := fun _ => pure ()) (f2 := fun p _ => nextOf (pack6 p))
    (fun st => (((((qAt st 0, qAt st 1), qAt st 2), qAt st 3), qAt st 4), qAt st 5))
    (fun p => by
      have h0 : qAt (f5' p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 0 = p.1.1.1.1.1 := by simpa [qAt] using hget_qb _ _ 0 (by decide) (hsp5 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h1 : qAt (f5' p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 1 = p.1.1.1.1.2 := by simpa [qAt] using hget_qb _ _ 1 (by decide) (hsp5 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h2 : qAt (f5' p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 2 = p.1.1.1.2 := by simpa [qAt] using hget_qb _ _ 2 (by decide) (hsp5 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h3 : qAt (f5' p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 3 = p.1.1.2 := by simpa [qAt] using hget_qb _ _ 3 (by decide) (hsp5 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h4 : qAt (f5' p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 4 = p.1.2 := by simpa [qAt] using hget_qb _ _ 4 (by decide) (hsp5 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      have h5 : qAt (f5' p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) 5 = p.2 := by simpa [qAt] using hget_qb _ _ 5 (by decide) (hsp5 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2).2.1
      exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext h0 h1) h2) h3) h4) h5)
    (fun p => by
      have hc := (hnext (pack6 p)).1
      simpa [pack6] using RandCps.of_cps hc)
  let p1 : ProbComp (Word × Word) := mW 0 >>= fun a => mW 1 >>= fun b => pure (a, b)
  let p2 := p1 >>= fun a => mW 2 >>= fun b => pure (a, b)
  let p3 := p2 >>= fun a => mW 3 >>= fun b => pure (a, b)
  let p4 := p3 >>= fun a => mW 4 >>= fun b => pure (a, b)
  let p5 := p4 >>= fun a => mW 5 >>= fun b => pure (a, b)
  let p6 := p5 >>= fun a => (pure () : ProbComp Unit) >>= fun b => pure (a, b)
  have hrcAll' : RandCps (w4Image w4 esc) regions s
      ((fun ab => (nextOf (pack6 ab.1), 139, 139)) <$> p6) 139 139 := hrcAll
  have hmonad_eq :
      ((fun ab => (nextOf (pack6 ab.1), 139, 139)) <$> p6) =
      ((fun z => (nextOf z, 139, 139)) <$> drawSeed6 w4.eBits) := by
    unfold drawSeed6
    simp only [p6, p5, p4, p3, p2, p1, mW, pack6, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  refine ⟨nextOf, ?_, fun z => ?_⟩
  · rw [← hmonad_eq]; exact hrcAll'
  · have hr := (hsp5 (z ⟨0, by decide⟩) (z ⟨1, by decide⟩) (z ⟨2, by decide⟩) (z ⟨3, by decide⟩) (z ⟨4, by decide⟩) (z ⟨5, by decide⟩))
    have hnf := hnext z
    refine ⟨hnf.2.1, ?_, fun slot hs => (congrFun hnf.2.2.1 _).trans (hr.2.2.1 slot hs),
      fun r hrr => (hnf.2.2.2 r).trans (hr.2.2.2 r hrr)⟩
    have hreal := hr.2.1.of_mem_eq hnf.2.2.1
    have hfun : (fun x : W4Word => if x = ⟨.w4QueryBuf, 10⟩ then z ⟨5, by decide⟩
        else if x = ⟨.w4QueryBuf, 9⟩ then z ⟨4, by decide⟩
        else if x = ⟨.w4QueryBuf, 8⟩ then z ⟨3, by decide⟩
        else if x = ⟨.w4QueryBuf, 7⟩ then z ⟨2, by decide⟩
        else if x = ⟨.w4QueryBuf, 6⟩ then z ⟨1, by decide⟩
        else if x = ⟨.w4QueryBuf, 5⟩ then z ⟨0, by decide⟩ else w4Words x) =
        (fun x => match x with
          | ⟨.w4QueryBuf, 5⟩  => z ⟨0, by decide⟩
          | ⟨.w4QueryBuf, 6⟩  => z ⟨1, by decide⟩
          | ⟨.w4QueryBuf, 7⟩  => z ⟨2, by decide⟩
          | ⟨.w4QueryBuf, 8⟩  => z ⟨3, by decide⟩
          | ⟨.w4QueryBuf, 9⟩  => z ⟨4, by decide⟩
          | ⟨.w4QueryBuf, 10⟩ => z ⟨5, by decide⟩
          | _                 => w4Words x) := by
      funext ⟨wk, idx⟩
      cases wk <;> try rfl
      rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl
    rwa [hfun] at hreal

end HermiteSVP.W4.Leaves

#print axioms HermiteSVP.W4.Leaves.sub_cell_eq_at
#print axioms HermiteSVP.W4.Leaves.sub_log2_16_at
#print axioms HermiteSVP.W4.Leaves.sub_draw_seed_at
