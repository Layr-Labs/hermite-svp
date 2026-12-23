import Submission.W4.W4ExecutionPrepPart1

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


private theorem prep_mu_zero_loop_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (pp : W4PrepParams w4 esc)
    (acc : W4Access w4 (w4Image w4 esc) regions heap) :
    let dstC : W4AnyCell := W4AnyCell.ofBase ⟨.wide, 0⟩
    ∀ (rem idx : Nat) (s : State),
      idx + rem = w4.wMuDigits →
      s.pc = pcAt IDX_W4_PREP_MU_ZERO →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x11 = BitVec.ofNat 64 idx →
      s.getReg .x9 = BitVec.ofNat 64 w4.wMuDigits →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 7 + 2 ∧
        t.pc = pcAt IDX_W4_PREP_MU_CPY_INIT ∧
        (∀ j, idx ≤ j → j < w4.wMuDigits → t.getMem (atOffset (dstC.pointer w4 heap) j) = 0#64) ∧
        (∀ addr, (∀ j, idx ≤ j → j < w4.wMuDigits → addr ≠ atOffset (dstC.pointer w4 heap) j) →
          t.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x11, .x12] → t.getReg r = s.getReg r) := by
  intro dstC rem
  have hseg := (w4Segs_PREP w4 esc hw3).seg_PREP_MU_ZERO; unfold segW4_PREP_MU_ZERO at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5
  have hmu64 := pp.hwMu_le
  have hdp : dstC.placed w4 := by change 0 < Kind.wide.count; decide
  have hcap : dstC.capacity w4 = 18022400 := rfl
  induction rem with
  | zero =>
    intro idx s hsum hpc h20 h11 h9
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_PREP_MU_ZERO; omega) (by unfold IDX_W4_PREP_MU_CPY_INIT; omega)
      .x11 .x9 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnotlt : ¬ (s.getReg .x11).toNat < (s.getReg .x9).toNat := by
      rw [h11, h9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    exact ⟨s1, bs1, k1, by omega, pc1, fun _ h1 h2 => by omega, fun addr _ => congrFun m1 addr, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro idx s hsum hpc h20 h11 h9
    have hilt : idx < w4.wMuDigits := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_PREP_MU_ZERO; omega) (by unfold IDX_W4_PREP_MU_CPY_INIT; omega)
      .x11 .x9 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x11).toNat < (s.getReg .x9).toNat := by
      rw [h11, h9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hilt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_12, r2⟩ := ex_slli (regions := regions) (by unfold IDX_W4_PREP_MU_ZERO; omega) .x12 .x11 (by decide) 3#6 (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_12, r3⟩ := ex_add (regions := regions) (by unfold IDX_W4_PREP_MU_ZERO; omega) .x12 .x20 .x12 (by decide) (codeSlice_head c2) s2 pc2
    have h3_12 : s3.getReg .x12 = atOffset (dstC.pointer w4 heap) idx := by
      rw [r3_12, r2 .x20 (by decide), r1 .x20, h20, r2_12, r1 .x11, h11]
      change dstC.pointer w4 heap + (BitVec.ofNat 64 idx <<< (3 : BitVec 6).toNat) = dstC.pointer w4 heap + BitVec.ofNat 64 (8 * idx)
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show (3 : BitVec 6).toNat = 3 by decide, show 2 ^ 3 = 8 by decide]; omega
    have hval3 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s3.getReg .x12 + signExtend12 0) := by
      rw [h3_12, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
      exact acc.w4AnyCell_digit dstC hdp idx (by omega)
    obtain ⟨s4, k4, pc4, m4_eq, m4_oth, r4⟩ := ex_store_mem (regions := regions) (by unfold IDX_W4_PREP_MU_ZERO; omega) .x12 .x0 0 (codeSlice_head c3) s3 pc3 hval3
    obtain ⟨s5, k5, pc5, m5, r5_11, r5⟩ := ex_addi (regions := regions) (by unfold IDX_W4_PREP_MU_ZERO; omega) .x11 .x11 (by decide) 1 (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_PREP_MU_ZERO; omega) (by unfold IDX_W4_PREP_MU_ZERO; omega) (codeSlice_head c5) s5 pc5
    have hpres6 : ∀ r, r ∉ [.x11, .x12] → s6.getReg r = s.getReg r := fun r hr =>
      (r6 r).trans ((r5 r (fun h => hr (by simp [h]))).trans ((r4 r).trans ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r)))))
    obtain ⟨t, stR, cR, hstR, pcR, hZ, hOth, rR⟩ :=
      ih (idx + 1) s6 (by omega) pc6 ((hpres6 .x20 (by decide)).trans h20)
        (by rw [r6 .x11, r5_11, r4 .x11, r3 .x11 (by decide), r2 .x11 (by decide), r1 .x11, h11, bv_add_one])
        ((hpres6 .x9 (by decide)).trans h9)
    have hm64 : s6.mem = s4.mem := m6.trans m5
    have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
    have haddr4 : s3.getReg .x12 + signExtend12 0 = atOffset (dstC.pointer w4 heap) idx := by
      rw [h3_12, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    refine ⟨t, _, (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans cR, by omega, pcR, ?_, ?_, fun r hr => (rR r hr).trans (hpres6 r hr)⟩
    · intro j hj1 hj2
      by_cases hji : j = idx
      · subst hji
        have hne : ∀ u, j + 1 ≤ u → u < w4.wMuDigits → atOffset (dstC.pointer w4 heap) j ≠ atOffset (dstC.pointer w4 heap) u := by
          intro u hu1 hu2
          rw [dstC.word_digit, dstC.word_digit]
          have h1 := dstC.word_nat w4 heap hdp acc.space (j + 2) (by omega)
          have h2 := dstC.word_nat w4 heap hdp acc.space (u + 2) (by omega)
          intro heq; have := congrArg BitVec.toNat heq; omega
        rw [hOth _ hne, show s6.getMem _ = s4.getMem _ from congrFun hm64 _, ← haddr4, m4_eq, MachineState.getReg_x0]
      · exact hZ j (by omega) hj2
    · intro addr had
      rw [hOth addr (fun j hj1 hj2 => had j (by omega) hj2), show s6.getMem addr = s4.getMem addr from congrFun hm64 _,
        m4_oth addr (by rw [haddr4]; exact had idx le_rfl hilt), show s3.getMem addr = s.getMem addr from congrFun hm30 _]

private theorem prep_mu_cpy_loop_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (pp : W4PrepParams w4 esc)
    (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (srcC : W4AnyCell) (hsp : srcC.placed w4) (hne : srcC ≠ W4AnyCell.ofBase ⟨.wide, 0⟩)
    (len : Nat) (hlen : len ≤ srcC.capacity w4) (hlen35 : len ≤ 35137) :
    let dstC : W4AnyCell := W4AnyCell.ofBase ⟨.wide, 0⟩
    ∀ (rem idx : Nat) (s : State),
      idx + rem = len →
      s.pc = pcAt IDX_W4_PREP_MU_CPY →
      s.getReg .x18 = srcC.pointer w4 heap →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x8 = BitVec.ofNat 64 len →
      s.getReg .x9 = BitVec.ofNat 64 w4.wMuDigits →
      s.getReg .x11 = BitVec.ofNat 64 idx →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 11 + 2 ∧
        t.pc = pcAt IDX_W4_PREP_MU_DIV ∧
        (∀ j, idx ≤ j → j < len → t.getMem (atOffset (dstC.pointer w4 heap) (j + w4.wMuDigits)) =
          s.getMem (atOffset (srcC.pointer w4 heap) j)) ∧
        (∀ addr, (∀ j, idx ≤ j → j < len → addr ≠ atOffset (dstC.pointer w4 heap) (j + w4.wMuDigits)) →
          t.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x11, .x12, .x13, .x14] → t.getReg r = s.getReg r) := by
  intro dstC rem
  have hseg := (w4Segs_PREP w4 esc hw3).seg_PREP_MU_CPY; unfold segW4_PREP_MU_CPY at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have hmu64 := pp.hwMu_le
  have hdp : dstC.placed w4 := by change 0 < Kind.wide.count; decide
  have hcap : dstC.capacity w4 = 18022400 := rfl
  induction rem with
  | zero =>
    intro idx s hsum hpc h18 h20 h8 h9 h11
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_PREP_MU_CPY; omega) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x11 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnotlt : ¬ (s.getReg .x11).toNat < (s.getReg .x8).toNat := by
      rw [h11, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    exact ⟨s1, bs1, k1, by omega, pc1, fun _ h1 h2 => by omega, fun addr _ => congrFun m1 addr, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro idx s hsum hpc h18 h20 h8 h9 h11
    have hilt : idx < len := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_PREP_MU_CPY; omega) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x11 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x11).toNat < (s.getReg .x8).toNat := by
      rw [h11, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hilt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_12, r2⟩ := ex_slli (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) .x12 .x11 (by decide) 3#6 (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_13, r3⟩ := ex_add (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) .x13 .x18 .x12 (by decide) (codeSlice_head c2) s2 pc2
    have h3_13 : s3.getReg .x13 = atOffset (srcC.pointer w4 heap) idx := by
      rw [r3_13, r2 .x18 (by decide), r1 .x18, h18, r2_12, r1 .x11, h11]
      change srcC.pointer w4 heap + (BitVec.ofNat 64 idx <<< (3 : BitVec 6).toNat) = srcC.pointer w4 heap + BitVec.ofNat 64 (8 * idx)
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show (3 : BitVec 6).toNat = 3 by decide, show 2 ^ 3 = 8 by decide]; omega
    have hval3 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s3.getReg .x13 + signExtend12 0) := by
      rw [h3_13, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
      exact acc.w4AnyCell_digit srcC hsp idx (by omega)
    obtain ⟨s4, k4, pc4, m4, r4_14, r4⟩ := ex_load_mem (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) .x14 .x13 (by decide) 0 (codeSlice_head c3) s3 pc3 hval3
    have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
    have h4_14 : s4.getReg .x14 = s.getMem (atOffset (srcC.pointer w4 heap) idx) := by
      rw [r4_14, h3_13, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; exact congrFun hm30 _
    obtain ⟨s5, k5, pc5, m5, r5_13, r5⟩ := ex_add (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) .x13 .x11 .x9 (by decide) (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_13, r6⟩ := ex_slli (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) .x13 .x13 (by decide) 3#6 (codeSlice_head c5) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7_13, r7⟩ := ex_add (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) .x13 .x20 .x13 (by decide) (codeSlice_head c6) s6 pc6
    have hpres4 : ∀ r, r ∉ [.x11, .x12, .x13, .x14] → s4.getReg r = s.getReg r := fun r hr =>
      (r4 r (fun h => hr (by simp [h]))).trans ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r)))
    have h7_13 : s7.getReg .x13 = atOffset (dstC.pointer w4 heap) (idx + w4.wMuDigits) := by
      rw [r7_13, r6 .x20 (by decide), r5 .x20 (by decide), hpres4 .x20 (by decide), h20,
        r6_13, r5_13, r4 .x11 (by decide), r3 .x11 (by decide), r2 .x11 (by decide), r1 .x11, h11,
        hpres4 .x9 (by decide), h9, ← BitVec.ofNat_add]
      change dstC.pointer w4 heap + (BitVec.ofNat 64 (idx + w4.wMuDigits) <<< (3 : BitVec 6).toNat) =
        dstC.pointer w4 heap + BitVec.ofNat 64 (8 * (idx + w4.wMuDigits))
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show (3 : BitVec 6).toNat = 3 by decide, show 2 ^ 3 = 8 by decide]; omega
    have hval7 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s7.getReg .x13 + signExtend12 0) := by
      rw [h7_13, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
      exact acc.w4AnyCell_digit dstC hdp (idx + w4.wMuDigits) (by omega)
    obtain ⟨s8, k8, pc8, m8_eq, m8_oth, r8⟩ := ex_store_mem (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) .x13 .x14 0 (codeSlice_head c7) s7 pc7 hval7
    obtain ⟨s9, k9, pc9, m9, r9_11, r9⟩ := ex_addi (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) .x11 .x11 (by decide) 1 (codeSlice_head c8) s8 pc8
    obtain ⟨s10, k10, pc10, m10, r10⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_PREP_MU_CPY; omega) (by unfold IDX_W4_PREP_MU_CPY; omega) (codeSlice_head c9) s9 pc9
    have hpres10 : ∀ r, r ∉ [.x11, .x12, .x13, .x14] → s10.getReg r = s.getReg r := fun r hr =>
      (r10 r).trans ((r9 r (fun h => hr (by simp [h]))).trans ((r8 r).trans ((r7 r (fun h => hr (by simp [h]))).trans
        ((r6 r (fun h => hr (by simp [h]))).trans ((r5 r (fun h => hr (by simp [h]))).trans (hpres4 r hr))))))
    have hm108 : s10.mem = s8.mem := m10.trans m9
    have hm70 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans hm30)))
    have haddr8 : s7.getReg .x13 + signExtend12 0 = atOffset (dstC.pointer w4 heap) (idx + w4.wMuDigits) := by
      rw [h7_13, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    have h7_14 : s7.getReg .x14 = s.getMem (atOffset (srcC.pointer w4 heap) idx) :=
      (r7 .x14 (by decide)).trans ((r6 .x14 (by decide)).trans ((r5 .x14 (by decide)).trans h4_14))
    obtain ⟨t, stR, cR, hstR, pcR, hCpy, hOth, rR⟩ :=
      ih (idx + 1) s10 (by omega) pc10 ((hpres10 .x18 (by decide)).trans h18) ((hpres10 .x20 (by decide)).trans h20)
        ((hpres10 .x8 (by decide)).trans h8) ((hpres10 .x9 (by decide)).trans h9)
        (by rw [r10 .x11, r9_11, r8 .x11, r7 .x11 (by decide), r6 .x11 (by decide), r5 .x11 (by decide),
          r4 .x11 (by decide), r3 .x11 (by decide), r2 .x11 (by decide), r1 .x11, h11, bv_add_one])
    refine ⟨t, _, (((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans cR,
      by omega, pcR, ?_, ?_, fun r hr => (rR r hr).trans (hpres10 r hr)⟩
    · intro j hj1 hj2
      by_cases hji : j = idx
      · subst hji
        have hne : ∀ u, j + 1 ≤ u → u < len → atOffset (dstC.pointer w4 heap) (j + w4.wMuDigits) ≠ atOffset (dstC.pointer w4 heap) (u + w4.wMuDigits) := by
          intro u hu1 hu2
          rw [dstC.word_digit, dstC.word_digit]
          have h1 := dstC.word_nat w4 heap hdp acc.space (j + w4.wMuDigits + 2) (by omega)
          have h2 := dstC.word_nat w4 heap hdp acc.space (u + w4.wMuDigits + 2) (by omega)
          intro heq; have := congrArg BitVec.toNat heq; omega
        rw [hOth _ hne, show s10.getMem _ = s8.getMem _ from congrFun hm108 _, ← haddr8, m8_eq, h7_14]
      · rw [hCpy j (by omega) hj2, show s10.getMem _ = s8.getMem _ from congrFun hm108 _, m8_oth _ ?_, show s7.getMem _ = s.getMem _ from congrFun hm70 _]
        rw [haddr8, srcC.word_digit, dstC.word_digit]
        exact srcC.words_apart w4 heap dstC hsp hdp hne acc.space (j + 2) (idx + w4.wMuDigits + 2) (by omega) (by omega)
    · intro addr had
      rw [hOth addr (fun j hj1 hj2 => had j (by omega) hj2), show s10.getMem addr = s8.getMem addr from congrFun hm108 _,
        m8_oth addr (by rw [haddr8]; exact had idx le_rfl hilt), show s7.getMem addr = s.getMem addr from congrFun hm70 _]

def w4FloorUpper (w : Nat) : Nat :=
  19 * (35137 + w) + 16 * 35137 + (35137 + w + 1) * (30 * 35137 + 87) + 225

def w4PrepCapFull (w4 : W4Config) (maxDim : Nat) : Nat :=
  maxDim * 700 + (w4.bBits + w4.eBits) * (maxDim * 38 + 70) +
    maxDim * maxDim * (w4FloorUpper w4.wMuDigits + 12 * 35137 + 16 * w4.wMuDigits + 300) + 2000

private theorem prep_mu_i_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (pp : W4PrepParams w4 esc)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bMat : Hex.Matrix Int k k}
    (mStar j : Nat) (hjm : j < mStar) (hmk : mStar ≤ k) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let rowCap := w4FloorUpper w4.wMuDigits + 12 * 35137 + 16 * w4.wMuDigits + 260
    ∀ (rem i : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : i + rem = j) →
      s.pc = pcAt IDX_W4_PREP_MU_I_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 i →
      w4Words ⟨.w4ZRaw, 1⟩ = BitVec.ofNat 64 j →
      (∀ (u : Nat) (hu : u < i), w4Live ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + u⟩ ∧
        w4Cells ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + u⟩ =
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨j, by omega⟩ ⟨u, by omega⟩ *
            (2 : Int) ^ (32 * w4.wMuDigits)).fdiv (Hex.GramSchmidt.Int.gramDet bMat (u + 1) (by omega) : Int)) →
      ∃ t st cy cells' w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * rowCap + 22 ∧ cy ≤ rem * rowCap + 22 ∧
        t.pc = pcAt IDX_W4_PREP_MU_J_NEXT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live' cells' w3Cells w4Cells' words w3Words w4Words' ∧
        (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 0⟩ → w4Words' w = w4Words w) ∧
        (∀ c : W4Cell, (∀ u < j, c ≠ ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + u⟩) →
          (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
        (∀ (u : Nat) (hu : u < j), w4Live' ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + u⟩ ∧
          w4Cells' ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + u⟩ =
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨j, by omega⟩ ⟨u, by omega⟩ *
              (2 : Int) ^ (32 * w4.wMuDigits)).fdiv (Hex.GramSchmidt.Int.gramDet bMat (u + 1) (by omega) : Int)) := by
  intro regs4 rowCap rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hmu1 := pp.hwMu1; have hmu64 := pp.hwMu_le
  have hMtb := w4MuTilde_base16_lt_44 hs pp
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ1 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have sl := w4Segs_PREP w4 esc hw3
  have hi_s := sl.seg_PREP_MU_I_LOOP; unfold segW4_PREP_MU_I_LOOP at hi_s
  obtain ⟨a0, h⟩ := codeSlice_w4Seq_cons hi_s; obtain ⟨a1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a15, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_loadCellPtrReg, len_loadCellPtrConst, Nat.add_assoc] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  have hnz := sl.seg_PREP_MU_NZ; unfold segW4_PREP_MU_NZ at hnz
  obtain ⟨z0, h⟩ := codeSlice_w4Seq_cons hnz; obtain ⟨z1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨z2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨z3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨z4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨z5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadConst5, Nat.add_assoc] at z1 z2 z3 z4 z5
  have hci := sl.seg_PREP_MU_CPY_INIT; unfold segW4_PREP_MU_CPY_INIT at hci
  obtain ⟨ci0, _⟩ := codeSlice_w4Seq_cons hci
  have hdv := sl.seg_PREP_MU_DIV; unfold segW4_PREP_MU_DIV at hdv
  obtain ⟨v0, h⟩ := codeSlice_w4Seq_cons hdv; obtain ⟨v1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨v3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨v5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨v7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨v9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨v11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨v13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨v15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨v17, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨v18, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst5, len_loadCellPtrReg, len_loadCellPtrConst, Nat.add_assoc] at v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
  have ha0' : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_I_LOOP (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using a0
  have ha1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_I_LOOP + 9) (w4LdConst .x6 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1)) := a1
  have hv1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_DIV + 1) (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using v1
  have hv8' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_DIV + (0 + (1 + (9 + (0 + (1 + (15 + (8 + (0 + (1 + (0 + (1 + 8)))))))))))) (w4LdConst .x6 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1)) := v8
  have hv9' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_DIV + (0 + (1 + (9 + (0 + (1 + (15 + (8 + (0 + (1 + (0 + (1 + (8 + 9))))))))))))) (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using v9
  have hv15' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_DIV + (0 + (1 + (9 + (0 + (1 + (15 + (8 + (0 + (1 + (0 + (1 + (8 + (9 + (9 + (5 + (0 + (1 + (0 + (1 + (15 + 1))))))))))))))))))))) (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using v15
  have hv17' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_DIV + (0 + (1 + (9 + (0 + (1 + (15 + (8 + (0 + (1 + (0 + (1 + (8 + (9 + (9 + (5 + (0 + (1 + (0 + (1 + (15 + (0 + (1 + (9 + 1)))))))))))))))))))))))) (w4SdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using v17
  induction rem with
  | zero =>
    intro i s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ0 hZ1 hDone
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 ha0' s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      .x6 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 ha1' s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      (by unfold IDX_W4_PREP_MU_J_NEXT; omega) .x5 .x6 (codeSlice_head a2) (codeSlice_head (codeSlice_tail a2)) s2 pc2
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ0, r2_6, hZ1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    exact ⟨s3, _, _, cells, w4Live, w4Cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3),
      fun _ _ => rfl, fun _ _ => ⟨id, rfl⟩, fun u hu => hDone u (by omega)⟩
  | succ rem' ih =>
    intro i s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hZ0 hZ1 hDone
    have hij : i < j := by omega
    obtain ⟨sState, hbMat, hbd, hlll, hnv⟩ := core.w3.nativeState
    have hind : bMat.independent := hbMat ▸ hbd.independent
    have hnuVal : cells (.base ⟨.nu, 1024 * j + i⟩) = Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨j, by omega⟩ ⟨i, by omega⟩ := by
      have h1 := hnv.coefficient ⟨j, by omega⟩ ⟨i, by omega⟩ hij
      have h2 := hbd.valid.ν_eq j i (by omega) (by omega) hij
      rw [hbMat] at h2
      exact h1.trans h2
    have hdetVal : cells (.base ⟨.determinant, i + 1⟩) = (Hex.GramSchmidt.Int.gramDet bMat (i + 1) (by omega) : Int) := by
      have h1 := hnv.determinant ⟨i + 1, by omega⟩
      have h2 := hbd.valid.d_eq (i + 1) (by omega)
      rw [hbMat] at h2
      exact h1.trans (congrArg Int.ofNat h2)
    have hdetPos : 0 < cells (.base ⟨.determinant, i + 1⟩) := by
      rw [hdetVal]; exact_mod_cast gramDet_pos_all bMat hind (i + 1) (by omega)
    set nuVal := cells (.base ⟨.nu, 1024 * j + i⟩)
    -- Step A: enter loop, load `nu` ptr into `x18` and `wide[0]` ptr into `x20`, write `nuVal * 2^{32*wMuDigits}` into `wide[0]`
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 ha0' s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      .x6 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 ha1' s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      (by unfold IDX_W4_PREP_MU_J_NEXT; omega) .x5 .x6 (codeSlice_head a2) (codeSlice_head (codeSlice_tail a2)) s2 pc2
    have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ0, r2_6, hZ1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hij
    rw [ite_eq_left hlt] at pc3
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 i := (r3 .x5).trans ((r2 .x5 (by decide) (by decide)).trans (r1_5.trans hZ0))
    have h3_6 : s3.getReg .x6 = BitVec.ofNat 64 j := (r3 .x6).trans (r2_6.trans hZ1)
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega) .x7 .x6 (by decide) 10#6 (codeSlice_head a3) s3 pc3
    obtain ⟨s5, k5, pc5, m5, r5_7, r5⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega) .x7 .x7 .x5 (by decide) (codeSlice_head a4) s4 pc4
    have h5_7 : s5.getReg .x7 = BitVec.ofNat 64 (1024 * j + i) := by
      rw [r5_7, r4_7, h3_6, r4 .x5 (by decide), h3_5]
      have hsh : BitVec.ofNat 64 j <<< (10#6).toNat = BitVec.ofNat 64 (1024 * j) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [show 2 ^ (10 % 2 ^ 6) = 1024 by decide]; omega
      rw [hsh, ← BitVec.ofNat_add]
    obtain ⟨s6, k6, pc6, m6, r6_18, r6⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      .x18 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.nu.base Kind.nu.stride (by decide) (by decide) a5 s5 pc5
      ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29)) h5_7
    obtain ⟨s7, k7, pc7, m7, r7_20, r7⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) a6 s6 pc6
      ((r6 .x29 (by decide) (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29)))
    let nuC : W4AnyCell := W4AnyCell.ofBase ⟨.nu, 1024 * j + i⟩
    let w0C : W4AnyCell := W4AnyCell.ofBase ⟨.wide, 0⟩
    have hnuP : nuC.placed w4 := by unfold nuC W4AnyCell.ofBase W4AnyCell.placed W3AnyCell.placed AnyCell.placed Cell.placed Kind.count; dsimp only; omega
    have hw0P : w0C.placed w4 := by change 0 < Kind.wide.count; decide
    have h7_18 : s7.getReg .x18 = nuC.pointer w4 (bkzHeap p k a b) := (r7 .x18 (by decide)).trans (r6_18.trans (nu_ptr_eq w4 _ _))
    have h7_20 : s7.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := r7_20.trans (wide_ptr_eq w4 _ 0)
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r7 .x29 (by decide)).trans ((r6 .x29 (by decide) (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h3_29)))
    have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
      (r7 .x30 (by decide)).trans ((r6 .x30 (by decide) (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h3_30)))
    have hm70 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))
    have hreal7 := core.realizes.of_mem_eq hm70
    obtain ⟨vNu, veqNu⟩ := hreal7.cellValid_any nuC hnuP trivial
    have hnuCap : nuC.capacity w4 = 35137 := rfl
    have hw0Cap : w0C.capacity w4 = 18022400 := rfl
    set nuLen := Digit32Cell.usedLength s7 (nuC.pointer w4 (bkzHeap p k a b))
    have hnuLen_pos : 1 ≤ nuLen := vNu.positive
    have hnuLen_le : nuLen ≤ 35137 := vNu.fits
    have hm16_nu : nuC.pointer w4 (bkzHeap p k a b) + signExtend12 (-16) = nuC.pointer w4 (bkzHeap p k a b) - 16 := by
      rw [show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ _).symm
    have hm8_nu : nuC.pointer w4 (bkzHeap p k a b) + signExtend12 (-8) = nuC.pointer w4 (bkzHeap p k a b) - 8 := by
      rw [show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ _).symm
    have hm16_w0 : w0C.pointer w4 (bkzHeap p k a b) + signExtend12 (-16) = w0C.pointer w4 (bkzHeap p k a b) - 16 := by
      rw [show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ _).symm
    have hm8_w0 : w0C.pointer w4 (bkzHeap p k a b) + signExtend12 (-8) = w0C.pointer w4 (bkzHeap p k a b) - 8 := by
      rw [show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ _).symm
    obtain ⟨s8, k8, pc8, m8, r8_8, r8⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      .x8 .x18 (by decide) (-16) (codeSlice_head a7) s7 pc7 (by rw [h7_18, hm16_nu]; exact hacc.w4AnyCell_length nuC hnuP)
    obtain ⟨s9, k9, pc9, m9, r9_9, r9⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega) .x9 .x0 (by decide) 1 (codeSlice_head a8) s8 pc8
    obtain ⟨s10, bs10, k10, hbs10, pc10, m10, r10⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
      (by unfold IDX_W4_PREP_MU_NZ; omega) .x8 .x9 (codeSlice_head a9) (codeSlice_head (codeSlice_tail a9)) s9 pc9
    have h8_8 : s8.getReg .x8 = BitVec.ofNat 64 nuLen := by
      rw [r8_8, h7_18, hm16_nu]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    have h9_9 : s9.getReg .x9 = 1#64 := by rw [r9_9, MachineState.getReg_x0]; decide
    have h10_18 : s10.getReg .x18 = nuC.pointer w4 (bkzHeap p k a b) := (r10 .x18).trans ((r9 .x18 (by decide)).trans ((r8 .x18 (by decide)).trans h7_18))
    have h10_20 : s10.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := (r10 .x20).trans ((r9 .x20 (by decide)).trans ((r8 .x20 (by decide)).trans h7_20))
    have h10_8 : s10.getReg .x8 = BitVec.ofNat 64 nuLen := (r10 .x8).trans ((r9 .x8 (by decide)).trans h8_8)
    have h10_9 : s10.getReg .x9 = 1#64 := (r10 .x9).trans h9_9
    have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r10 .x29).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans h7_29))
    have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k := (r10 .x30).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans h7_30))
    have hm107 : s10.mem = s7.mem := m10.trans (m9.trans m8)
    -- Helper: prove BOTH branches (`nuVal = 0` or `nuVal ≠ 0`) reach `IDX_W4_PREP_MU_DIV` with `wide[0] := nuVal * 2^{32*wMuDigits}`!
    have hShl : ∃ sD stD, Cps (w4Image w4 esc) regs4 s10 sD stD stD ∧ stD ≤ 12 * nuLen + 8 * w4.wMuDigits + 30 ∧
        sD.pc = pcAt IDX_W4_PREP_MU_DIV ∧
        sD.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) ∧
        sD.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
        sD.getReg .x30 = BitVec.ofNat 64 k ∧
        Digit32Cell.usedLength sD (w0C.pointer w4 (bkzHeap p k a b)) ≤ 35137 + w4.wMuDigits ∧
        W4Realizes w4 sD (bkzHeap p k a b) live w3Live w4Live
          (updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits))) w3Cells w4Cells
          words w3Words w4Words ∧
        ControlFrame s10 sD (bkzHeap p k a b) := by
      -- Reusable proof for `IDX_W4_PREP_MU_NZ → IDX_W4_PREP_MU_DIV` when `nu` is canonical non-zero!
      have hNzPath : ∀ (sNZ : State),
          sNZ.pc = pcAt IDX_W4_PREP_MU_NZ → sNZ.mem = s7.mem →
          sNZ.getReg .x18 = nuC.pointer w4 (bkzHeap p k a b) → sNZ.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) →
          sNZ.getReg .x8 = BitVec.ofNat 64 nuLen →
          sNZ.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) → sNZ.getReg .x30 = BitVec.ofNat 64 k →
          (Digit32Cell.words s7 (nuC.pointer w4 (bkzHeap p k a b)) ≠ [0#64]) →
          ∃ sD stD, Cps (w4Image w4 esc) regs4 sNZ sD stD stD ∧ stD ≤ 12 * nuLen + 8 * w4.wMuDigits + 20 ∧
            sD.pc = pcAt IDX_W4_PREP_MU_DIV ∧
            sD.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) ∧
            sD.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
            sD.getReg .x30 = BitVec.ofNat 64 k ∧
            Digit32Cell.usedLength sD (w0C.pointer w4 (bkzHeap p k a b)) ≤ 35137 + w4.wMuDigits ∧
            W4Realizes w4 sD (bkzHeap p k a b) live w3Live w4Live
              (updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits))) w3Cells w4Cells
              words w3Words w4Words ∧
            ControlFrame sNZ sD (bkzHeap p k a b) := by
        intro sNZ hpcNZ hmNZ h18NZ h20NZ h8NZ h29NZ h30NZ hwordsNe0
        obtain ⟨n1, kn1, pcn1, mn1, rn1_9, rn1⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_PREP_MU_NZ; omega) .x9 (by decide) w4.wMuDigits (by omega) z0 sNZ hpcNZ
        obtain ⟨n2, kn2, pcn2, mn2, rn2_10, rn2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_MU_NZ; omega) .x10 .x8 .x9 (by decide) (codeSlice_head z1) n1 pcn1
        have hn2_10 : n2.getReg .x10 = BitVec.ofNat 64 (nuLen + w4.wMuDigits) := by
          rw [rn2_10, rn1 .x8 (by decide), h8NZ, rn1_9, ← BitVec.ofNat_add]
        have hn2_20 : n2.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := (rn2 .x20 (by decide)).trans ((rn1 .x20 (by decide)).trans h20NZ)
        obtain ⟨n3, kn3, pcn3, mn3_eq, mn3_oth, rn3⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_PREP_MU_NZ; omega)
          .x20 .x10 (-16) (codeSlice_head z2) n2 pcn2 (by rw [hn2_20, hm16_w0]; exact hacc.w4AnyCell_length w0C hw0P)
        have hn3_18 : n3.getReg .x18 = nuC.pointer w4 (bkzHeap p k a b) := (rn3 .x18).trans ((rn2 .x18 (by decide)).trans ((rn1 .x18 (by decide)).trans h18NZ))
        obtain ⟨n4, kn4, pcn4, mn4, rn4_10, rn4⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_PREP_MU_NZ; omega)
          .x10 .x18 (by decide) (-8) (codeSlice_head z3) n3 pcn3 (by rw [hn3_18, hm8_nu]; exact hacc.w4AnyCell_sign nuC hnuP)
        have hne_nu_w0 : nuC ≠ w0C := by intro h; dsimp only [nuC, w0C, W4AnyCell.ofBase] at h; cases h
        have h4_10 : n4.getReg .x10 = s7.getMem (nuC.pointer w4 (bkzHeap p k a b) - 8) := by
          rw [rn4_10, hn3_18, hm8_nu, mn3_oth _ (by
            rw [hn2_20, hm16_w0, ← nuC.sign_address, ← w0C.length_address]
            exact nuC.words_apart w4 (bkzHeap p k a b) w0C hnuP hw0P hne_nu_w0 hacc.space 1 0 (by omega) (by omega))]
          exact congrFun (mn2.trans (mn1.trans hmNZ)) _
        obtain ⟨n5, kn5, pcn5, mn5_eq, mn5_oth, rn5⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_PREP_MU_NZ; omega)
          .x20 .x10 (-8) (codeSlice_head z4) n4 pcn4 (by rw [rn4 .x20 (by decide), rn3 .x20, hn2_20, hm8_w0]; exact hacc.w4AnyCell_sign w0C hw0P)
        obtain ⟨n6, kn6, pcn6, mn6, rn6_11, rn6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_MU_NZ; omega) .x11 .x0 (by decide) 0 (codeSlice_head z5) n5 pcn5
        have hpres6 : ∀ r, r ∉ [.x9, .x10, .x11] → n6.getReg r = sNZ.getReg r := fun r hr =>
          (rn6 r (fun h => hr (by simp [h]))).trans ((rn5 r).trans ((rn4 r (fun h => hr (by simp [h]))).trans ((rn3 r).trans
            ((rn2 r (fun h => hr (by simp [h]))).trans (rn1 r (fun h => hr (by simp [h])))))))
        have hn6_9 : n6.getReg .x9 = BitVec.ofNat 64 w4.wMuDigits :=
          (rn6 .x9 (by decide)).trans ((rn5 .x9).trans ((rn4 .x9 (by decide)).trans ((rn3 .x9).trans ((rn2 .x9 (by decide)).trans rn1_9))))
        obtain ⟨n7, st7, kn7, hst7, pcn7, h7_Z, h7_Oth, rn7⟩ :=
          prep_mu_zero_loop_at hw3 pp hacc w4.wMuDigits 0 n6 (Nat.zero_add _)
            (by simpa only [IDX_W4_PREP_MU_NZ, IDX_W4_PREP_MU_ZERO] using pcn6)
            ((hpres6 .x20 (by decide)).trans h20NZ) (by rw [rn6_11, MachineState.getReg_x0]; decide) hn6_9
        obtain ⟨n8, kn8, pcn8, mn8, rn8_11, rn8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_MU_CPY_INIT; omega) .x11 .x0 (by decide) 0 (codeSlice_head ci0) n7 pcn7
        obtain ⟨n9, st9, kn9, hst9, pcn9, h9_Cpy, h9_Oth, rn9⟩ :=
          prep_mu_cpy_loop_at hw3 pp hacc nuC hnuP hne_nu_w0 nuLen vNu.fits hnuLen_le nuLen 0 n8 (Nat.zero_add _)
            (by simpa only [IDX_W4_PREP_MU_CPY_INIT, IDX_W4_PREP_MU_CPY] using pcn8)
            ((rn8 .x18 (by decide)).trans ((rn7 .x18 (by decide)).trans ((hpres6 .x18 (by decide)).trans h18NZ)))
            ((rn8 .x20 (by decide)).trans ((rn7 .x20 (by decide)).trans ((hpres6 .x20 (by decide)).trans h20NZ)))
            ((rn8 .x8 (by decide)).trans ((rn7 .x8 (by decide)).trans ((hpres6 .x8 (by decide)).trans h8NZ)))
            ((rn8 .x9 (by decide)).trans ((rn7 .x9 (by decide)).trans hn6_9))
            (by rw [rn8_11, MachineState.getReg_x0]; decide)
        -- Frame & exact cell validity / value for `n9` on `w0C`
        have gm : ∀ {s1 s2 : State}, s1.mem = s2.mem → ∀ a, s1.getMem a = s2.getMem a := fun h a => congrFun h a
        have h9_frame : ∀ addr, (∀ d < w0C.capacity w4, addr ≠ atOffset (w0C.pointer w4 (bkzHeap p k a b)) d) →
            addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 8 →
            n9.getMem addr = sNZ.getMem addr := by
          intro addr hd hl hsgn
          rw [h9_Oth addr (fun d _ hd' => hd (d + w4.wMuDigits) (by omega)), gm mn8 addr,
            h7_Oth addr (fun d _ hd' => hd d (by omega)), gm mn6 addr,
            mn5_oth addr (by rw [rn4 .x20 (by decide), rn3 .x20, hn2_20, hm8_w0]; exact hsgn),
            gm mn4 addr, mn3_oth addr (by rw [hn2_20, hm16_w0]; exact hl), gm (mn2.trans mn1) addr]
        have hne_w0_addr : ∀ u v, u < w0C.capacity w4 + 2 → v < w0C.capacity w4 + 2 → u ≠ v →
            w0C.wordAddress w4 (bkzHeap p k a b) u ≠ w0C.wordAddress w4 (bkzHeap p k a b) v := fun u v hu hv huv heq => by
          have h1 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space u hu
          have h2 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space v hv
          have := congrArg BitVec.toNat heq; omega
        have h9_len : n9.getMem (w0C.pointer w4 (bkzHeap p k a b) - 16) = BitVec.ofNat 64 (nuLen + w4.wMuDigits) := by
          rw [h9_Oth _ (fun d _ hd' => by rw [← w0C.length_address, w0C.word_digit]; exact hne_w0_addr 0 _ (by omega) (by omega) (by omega)),
            gm mn8 _, h7_Oth _ (fun d _ hd' => by rw [← w0C.length_address, w0C.word_digit]; exact hne_w0_addr 0 _ (by omega) (by omega) (by omega)),
            gm mn6 _, mn5_oth _ (by rw [rn4 .x20 (by decide), rn3 .x20, hn2_20, hm8_w0, ← w0C.length_address, ← w0C.sign_address]; exact hne_w0_addr 0 1 (by omega) (by omega) (by decide)),
            gm mn4 _, ← hm16_w0, ← hn2_20, mn3_eq, hn2_10]
        have h9_sgn : n9.getMem (w0C.pointer w4 (bkzHeap p k a b) - 8) = s7.getMem (nuC.pointer w4 (bkzHeap p k a b) - 8) := by
          rw [h9_Oth _ (fun d _ hd' => by rw [← w0C.sign_address, w0C.word_digit]; exact hne_w0_addr 1 _ (by omega) (by omega) (by omega)),
            gm mn8 _, h7_Oth _ (fun d _ hd' => by rw [← w0C.sign_address, w0C.word_digit]; exact hne_w0_addr 1 _ (by omega) (by omega) (by omega)),
            gm mn6 _, ← hm8_w0, ← hn2_20, ← rn3 .x20, ← rn4 .x20 (by decide), mn5_eq, h4_10]
        have h9_words : Digit32Cell.words n9 (w0C.pointer w4 (bkzHeap p k a b)) =
            List.replicate w4.wMuDigits (0#64) ++ Digit32Cell.words s7 (nuC.pointer w4 (bkzHeap p k a b)) := by
          unfold Digit32Cell.words Digit32Cell.usedLength
          rw [h9_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [readWords_eq_ofFn n9 _ (nuLen + w4.wMuDigits)
            (fun d => if d < w4.wMuDigits then 0#64 else s7.getMem (atOffset (nuC.pointer w4 (bkzHeap p k a b)) (d - w4.wMuDigits)))]
          · apply List.ext_getElem
            · rw [List.length_map, List.length_range, List.length_append, List.length_replicate, LimbMemory.readWords_length]
              change nuLen + w4.wMuDigits = w4.wMuDigits + nuLen; omega
            · intro d hd1 hd2
              simp only [List.length_map, List.length_range] at hd1
              rw [List.getElem_map, List.getElem_range]
              by_cases hdw : d < w4.wMuDigits
              · rw [ite_eq_left hdw, List.getElem_append_left (by simp [hdw]), List.getElem_replicate]
              · rw [ite_eq_right hdw, List.getElem_append_right (by rw [List.length_replicate]; omega)]
                have hidx : d - (List.replicate w4.wMuDigits 0#64).length = d - w4.wMuDigits := by rw [List.length_replicate]
                have hcongr : ∀ {l : List Word} {i j : Nat} (hi : i < l.length) (hj : j < l.length), i = j → l[i]'hi = l[j]'hj := fun _ _ h => by subst h; rfl
                exact (readWords_getElem_eq s7 (nuC.pointer w4 (bkzHeap p k a b)) nuLen (d - w4.wMuDigits) (by omega)).symm.trans (hcongr _ _ hidx.symm)
          · intro d hd
            by_cases hdw : d < w4.wMuDigits
            · rw [ite_eq_left hdw, h9_Oth _ (fun u _ hu => by rw [w0C.word_digit, w0C.word_digit]; exact hne_w0_addr _ _ (by omega) (by omega) (by omega)),
                gm mn8 _, h7_Z d (Nat.zero_le _) hdw]
            · rw [ite_eq_right hdw]
              have h1 := h9_Cpy (d - w4.wMuDigits) (Nat.zero_le _) (by omega)
              rw [Nat.sub_add_cancel (by omega)] at h1
              rw [h1, gm mn8 _, h7_Oth _ (fun u _ hu => by rw [nuC.word_digit, w0C.word_digit]; exact nuC.words_apart w4 (bkzHeap p k a b) w0C hnuP hw0P hne_nu_w0 hacc.space _ _ (by omega) (by omega)),
                gm mn6 _, mn5_oth _ (by rw [rn4 .x20 (by decide), rn3 .x20, hn2_20, hm8_w0, nuC.word_digit, ← w0C.sign_address]; exact nuC.words_apart w4 _ w0C hnuP hw0P hne_nu_w0 hacc.space _ 1 (by omega) (by omega)),
                gm mn4 _, mn3_oth _ (by rw [hn2_20, hm16_w0, nuC.word_digit, ← w0C.length_address]; exact nuC.words_apart w4 _ w0C hnuP hw0P hne_nu_w0 hacc.space _ 0 (by omega) (by omega)),
                gm (mn2.trans (mn1.trans hmNZ)) _]
        have h9_used : Digit32Cell.usedLength n9 (w0C.pointer w4 (bkzHeap p k a b)) = nuLen + w4.wMuDigits := by
          unfold Digit32Cell.usedLength; rw [h9_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hnuCan : Digit32Cell.words s7 (nuC.pointer w4 (bkzHeap p k a b)) ≠ [] ∧
            (Digit32Cell.words s7 (nuC.pointer w4 (bkzHeap p k a b))).getLast? ≠ some 0 := by
          rcases vNu.canonical with h0 | h1
          · exact absurd h0 hwordsNe0
          · exact h1
        have h9_valid : Digit32Cell.Valid n9 (w0C.pointer w4 (bkzHeap p k a b)) (w0C.capacity w4) := by
          refine ⟨by omega, by omega, ?_, ?_, h9_sgn ▸ vNu.signBit⟩
          · rw [h9_words]; intro w hw
            simp only [List.mem_append, List.mem_replicate] at hw
            rcases hw with ⟨_, rfl⟩ | hw
            · unfold Digit32.Digit; decide
            · exact vNu.digits w hw
          · rw [h9_words]; right
            exact ⟨by simp [hnuCan.1], by rw [List.getLast?_append_of_ne_nil _ hnuCan.1]; exact hnuCan.2⟩
        have h9_val : Digit32Cell.value n9 (w0C.pointer w4 (bkzHeap p k a b)) = nuVal * (2 : Int) ^ (32 * w4.wMuDigits) := by
          have hvNu : Digit32Cell.value s7 (nuC.pointer w4 (bkzHeap p k a b)) = nuVal := by
            simpa only [nuC, W4AnyCell.ofBase, w4CellVal, w3CellVal, nuVal] using veqNu
          rw [← hvNu]; unfold Digit32Cell.value Digit32Cell.signedValue
          simp only [Digit32Cell.sign, h9_sgn]
          rw [h9_words, digit32_value_replicate_zero_append]
          by_cases hs : (s7.getMem (nuC.pointer w4 (bkzHeap p k a b) - 8) != 0) = true <;>
            simp only [hs, ↓reduceIte, Bool.false_eq_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> ring
        have hreal9 := (hreal7.of_mem_eq hmNZ).of_outside_w4AnyCell hacc.space w0C hw0P
          (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)) h9_valid h9_val h9_frame
        have hreal9' : W4Realizes w4 n9 (bkzHeap p k a b) live w3Live w4Live
            (updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits))) w3Cells w4Cells words w3Words w4Words := by
          simpa only [w0C, W4AnyCell.ofBase, addLiveW4Bkz, addLiveW4W3, addLiveW4, addLiveBkz, addLiveW3, addLive,
            updateW4BkzCells, updateW4W3Cells, updateW4Cells, updateBkzCells, updateW3Cells] using hreal9
        exact ⟨n9, _, (((((((kn1.trans kn2).trans kn3).trans kn4).trans kn5).trans kn6).trans kn7).trans kn8).trans kn9,
          by omega, pcn9,
          (rn9 .x20 (by decide)).trans ((rn8 .x20 (by decide)).trans ((rn7 .x20 (by decide)).trans ((hpres6 .x20 (by decide)).trans h20NZ))),
          (rn9 .x29 (by decide)).trans ((rn8 .x29 (by decide)).trans ((rn7 .x29 (by decide)).trans ((hpres6 .x29 (by decide)).trans h29NZ))),
          (rn9 .x30 (by decide)).trans ((rn8 .x30 (by decide)).trans ((rn7 .x30 (by decide)).trans ((hpres6 .x30 (by decide)).trans h30NZ))),
          by omega, hreal9', controlFrame_of_outside_w4AnyCell hacc.space w0C hw0P h9_frame⟩
      by_cases hlen1 : nuLen = 1
      · have heq : s9.getReg .x8 = s9.getReg .x9 := by rw [r9 .x8 (by decide), h8_8, hlen1, h9_9]
        rw [ite_eq_left heq] at pc10
        have hval10 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regs4 (s10.getReg .x18 + signExtend12 0) := by
          rw [h10_18, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
          simpa [atOffset] using hacc.w4AnyCell_digit nuC hnuP 0 (by omega)
        obtain ⟨s11, k11, pc11, m11, r11_10, r11⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
          .x10 .x18 (by decide) 0 (codeSlice_head a10) s10 pc10 hval10
        obtain ⟨s12, bs12, k12, hbs12, pc12, m12, r12⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
          (by unfold IDX_W4_PREP_MU_NZ; omega) .x10 .x0 (codeSlice_head a11) (codeSlice_head (codeSlice_tail a11)) s11 pc11
        have h11_10 : s11.getReg .x10 = s7.getMem (atOffset (nuC.pointer w4 (bkzHeap p k a b)) 0) := by
          have gm : ∀ {s1 s2 : State}, s1.mem = s2.mem → ∀ a, s1.getMem a = s2.getMem a := fun h a => congrFun h a
          rw [r11_10, h10_18, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero, gm hm107 _]; simp [atOffset]
        have hm127 : s12.mem = s7.mem := m12.trans (m11.trans hm107)
        by_cases hd0 : s7.getMem (atOffset (nuC.pointer w4 (bkzHeap p k a b)) 0) = 0#64
        · -- `nuVal = 0`: write canonical 0 into `wide[0]`!
          have heq0 : s11.getReg .x10 = s11.getReg .x0 := by rw [h11_10, hd0, MachineState.getReg_x0]
          rw [ite_eq_left heq0] at pc12
          have h12_20 : s12.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := (r12 .x20).trans ((r11 .x20 (by decide)).trans h10_20)
          have h12_9 : s12.getReg .x9 = 1#64 := (r12 .x9).trans ((r11 .x9 (by decide)).trans h10_9)
          obtain ⟨s13, k13, pc13, m13_eq, m13_oth, r13⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
            .x20 .x9 (-16) (codeSlice_head a12) s12 pc12 (by rw [h12_20, hm16_w0]; exact hacc.w4AnyCell_length w0C hw0P)
          obtain ⟨s14, k14, pc14, m14_eq, m14_oth, r14⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
            .x20 .x0 (-8) (codeSlice_head a13) s13 pc13 (by rw [r13 .x20, h12_20, hm8_w0]; exact hacc.w4AnyCell_sign w0C hw0P)
          obtain ⟨s15, k15, pc15, m15_eq, m15_oth, r15⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega)
            .x20 .x0 0 (codeSlice_head a14) s14 pc14 (by rw [r14 .x20, r13 .x20, h12_20, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; simpa [atOffset] using hacc.w4AnyCell_digit w0C hw0P 0 (by omega))
          obtain ⟨s16, k16, pc16, m16, r16⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_MU_I_LOOP; omega) (by unfold IDX_W4_PREP_MU_DIV; omega) (codeSlice_head a15) s15 pc15
          have hnu0 : nuVal = 0 := by
            have hvNu : Digit32Cell.value s7 (nuC.pointer w4 (bkzHeap p k a b)) = nuVal := by
              simpa only [nuC, W4AnyCell.ofBase, w4CellVal, w3CellVal, nuVal] using veqNu
            rw [← hvNu]; unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.words
            rw [show Digit32Cell.usedLength s7 (nuC.pointer w4 (bkzHeap p k a b)) = 1 from hlen1]
            have hrw : s7.readWords (nuC.pointer w4 (bkzHeap p k a b)) 1 = [0#64] := by
              rw [readWords_eq_ofFn s7 _ 1 (fun _ => 0#64) (fun u hu => by
                have hu0 : u = 0 := by omega
                subst hu0; exact hd0)]; rfl
            rw [hrw]; simp [Digit32.value]
          have gm : ∀ {s1 s2 : State}, s1.mem = s2.mem → ∀ a, s1.getMem a = s2.getMem a := fun h a => congrFun h a
          have h16_frame : ∀ addr, (∀ d < w0C.capacity w4, addr ≠ atOffset (w0C.pointer w4 (bkzHeap p k a b)) d) →
              addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 8 →
              s16.getMem addr = s10.getMem addr := fun addr hd hl hsgn => by
            rw [gm m16 addr,
              m15_oth addr (by rw [r14 .x20, r13 .x20, h12_20, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; simpa [atOffset] using hd 0 (by omega)),
              m14_oth addr (by rw [r13 .x20, h12_20, hm8_w0]; exact hsgn),
              m13_oth addr (by rw [h12_20, hm16_w0]; exact hl), gm (m12.trans m11) addr]
          have hne_w0_addr : ∀ u v, u < 3 → v < 3 → u ≠ v →
              w0C.wordAddress w4 (bkzHeap p k a b) u ≠ w0C.wordAddress w4 (bkzHeap p k a b) v := fun u v hu hv huv heq => by
            have h1 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space u (by omega)
            have h2 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space v (by omega)
            have := congrArg BitVec.toNat heq; omega
          have h16_len : s16.getMem (w0C.pointer w4 (bkzHeap p k a b) - 16) = 1#64 := by
            rw [gm m16 _, m15_oth _ (by rw [r14 .x20, r13 .x20, h12_20, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero, ← w0C.length_address, show w0C.pointer w4 (bkzHeap p k a b) = atOffset (w0C.pointer w4 (bkzHeap p k a b)) 0 by simp [atOffset], w0C.word_digit]; exact hne_w0_addr 0 2 (by decide) (by decide) (by decide)),
              m14_oth _ (by rw [r13 .x20, h12_20, hm8_w0, ← w0C.length_address, ← w0C.sign_address]; exact hne_w0_addr 0 1 (by decide) (by decide) (by decide)),
              ← hm16_w0, ← h12_20, m13_eq, h12_9]
          have h16_sgn : s16.getMem (w0C.pointer w4 (bkzHeap p k a b) - 8) = 0#64 := by
            rw [gm m16 _, m15_oth _ (by rw [r14 .x20, r13 .x20, h12_20, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero, ← w0C.sign_address, show w0C.pointer w4 (bkzHeap p k a b) = atOffset (w0C.pointer w4 (bkzHeap p k a b)) 0 by simp [atOffset], w0C.word_digit]; exact hne_w0_addr 1 2 (by decide) (by decide) (by decide)),
              ← hm8_w0, ← h12_20, ← r13 .x20, m14_eq, MachineState.getReg_x0]
          have h16_d0 : s16.getMem (atOffset (w0C.pointer w4 (bkzHeap p k a b)) 0) = 0#64 := by
            rw [gm m16 _]
            have : atOffset (w0C.pointer w4 (bkzHeap p k a b)) 0 = s14.getReg .x20 + signExtend12 0 := by
              rw [r14 .x20, r13 .x20, h12_20]; simp [atOffset, signExtend12]
            rw [this, m15_eq, MachineState.getReg_x0]
          have h16_words : Digit32Cell.words s16 (w0C.pointer w4 (bkzHeap p k a b)) = [0#64] := by
            unfold Digit32Cell.words Digit32Cell.usedLength; rw [h16_len]
            rw [show (1#64 : Word).toNat = 1 by decide]
            rw [readWords_eq_ofFn s16 _ 1 (fun _ => 0#64) (fun u hu => by
              have hu0 : u = 0 := by omega
              subst hu0; exact h16_d0)]; rfl
          have h16_valid : Digit32Cell.Valid s16 (w0C.pointer w4 (bkzHeap p k a b)) (w0C.capacity w4) := by
            have hu1 : Digit32Cell.usedLength s16 (w0C.pointer w4 (bkzHeap p k a b)) = 1 := by
              unfold Digit32Cell.usedLength; rw [h16_len]; decide
            refine ⟨by omega, by omega, ?_, Or.inl h16_words, Or.inl h16_sgn⟩
            rw [h16_words]; intro w hw; simp at hw; subst hw; unfold Digit32.Digit; decide
          have h16_val : Digit32Cell.value s16 (w0C.pointer w4 (bkzHeap p k a b)) = nuVal * (2 : Int) ^ (32 * w4.wMuDigits) := by
            rw [hnu0]; unfold Digit32Cell.value Digit32Cell.signedValue
            simp [Digit32Cell.sign, h16_sgn, h16_words, Digit32.value]
          have hreal16 := (hreal7.of_mem_eq hm107).of_outside_w4AnyCell hacc.space w0C hw0P
            (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)) h16_valid h16_val h16_frame
          have hreal16' : W4Realizes w4 s16 (bkzHeap p k a b) live w3Live w4Live
              (updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits))) w3Cells w4Cells words w3Words w4Words := by
            simpa only [w0C, W4AnyCell.ofBase, addLiveW4Bkz, addLiveW4W3, addLiveW4, addLiveBkz, addLiveW3, addLive,
              updateW4BkzCells, updateW4W3Cells, updateW4Cells, updateBkzCells, updateW3Cells] using hreal16
          exact ⟨s16, _, (((((k11.trans k12).trans k13).trans k14).trans k15).trans k16), by omega, pc16,
            (r16 .x20).trans ((r15 .x20).trans ((r14 .x20).trans ((r13 .x20).trans h12_20))),
            (r16 .x29).trans ((r15 .x29).trans ((r14 .x29).trans ((r13 .x29).trans ((r12 .x29).trans ((r11 .x29 (by decide)).trans h10_29))))),
            (r16 .x30).trans ((r15 .x30).trans ((r14 .x30).trans ((r13 .x30).trans ((r12 .x30).trans ((r11 .x30 (by decide)).trans h10_30))))),
            by unfold Digit32Cell.usedLength; rw [h16_len]; simp; omega, hreal16',
            controlFrame_of_outside_w4AnyCell hacc.space w0C hw0P h16_frame⟩
        · have hne0 : s11.getReg .x10 ≠ s11.getReg .x0 := by rw [h11_10, MachineState.getReg_x0]; exact hd0
          rw [ite_eq_right hne0] at pc12
          have hwn0 : Digit32Cell.words s7 (nuC.pointer w4 (bkzHeap p k a b)) ≠ [0#64] := by
            intro h; have h0 := readWords_getElem_eq s7 (nuC.pointer w4 (bkzHeap p k a b)) nuLen 0 (by omega)
            have h0' : (Digit32Cell.words s7 (nuC.pointer w4 (bkzHeap p k a b)))[0]'(by unfold Digit32Cell.words; rw [LimbMemory.readWords_length]; omega) =
                s7.getMem (atOffset (nuC.pointer w4 (bkzHeap p k a b)) 0) := h0
            simp only [h, List.getElem_cons_zero] at h0'; exact hd0 h0'.symm
          obtain ⟨sD, stD, kD, hstD, pcD, hD20, hD29, hD30, hDlen, hDreal, hDcf⟩ :=
            hNzPath s12 pc12 hm127 ((r12 .x18).trans ((r11 .x18 (by decide)).trans h10_18))
              ((r12 .x20).trans ((r11 .x20 (by decide)).trans h10_20))
              ((r12 .x8).trans ((r11 .x8 (by decide)).trans h10_8))
              ((r12 .x29).trans ((r11 .x29 (by decide)).trans h10_29))
              ((r12 .x30).trans ((r11 .x30 (by decide)).trans h10_30)) hwn0
          exact ⟨sD, _, (k11.trans k12).trans kD, by omega, pcD, hD20, hD29, hD30, hDlen, hDreal,
            fun slot hsl => (hDcf slot hsl).trans (congrFun (m12.trans m11) _)⟩
      · have hne1 : s9.getReg .x8 ≠ s9.getReg .x9 := by
          rw [r9 .x8 (by decide), h8_8, h9_9]; intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; omega
        rw [ite_eq_right hne1] at pc10
        have hwn0 : Digit32Cell.words s7 (nuC.pointer w4 (bkzHeap p k a b)) ≠ [0#64] := by
          intro h; have := congrArg List.length h
          rw [Digit32Cell.words, LimbMemory.readWords_length, List.length_singleton] at this; exact hlen1 this
        obtain ⟨sD, stD, kD, hstD, pcD, hD20, hD29, hD30, hDlen, hDreal, hDcf⟩ :=
          hNzPath s10 pc10 hm107 h10_18 h10_20 h10_8 h10_29 h10_30 hwn0
        exact ⟨sD, stD, kD, by omega, pcD, hD20, hD29, hD30, hDlen, hDreal, hDcf⟩
    obtain ⟨sD, stD, kD, hstD, pcD, hD20, hD29, hD30, hDlen, hDreal, hDcf⟩ := hShl
    -- Step B: `PREP_MU_DIV`: `wide[2] := wide[0].fdiv det[i+1]`, copy to `w4MuTilde[j*maxDim + i]`, `i++`
    obtain ⟨d1, kd1, pcd1, md1, rd1_18, rd1⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega) .x18 .x20 .x0 (by decide) (codeSlice_head v0) sD pcD
    obtain ⟨d2, kd2, pcd2, md2, rd2_5, rd2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hv1'
      d1 pcd1 ((rd1 .x29 (by decide)).trans hD29) (hDreal.of_mem_eq md1) hacc
    obtain ⟨d3, kd3, pcd3, md3, rd3_5, rd3⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega) .x5 .x5 (by decide) 1 (codeSlice_head v2) d2 pcd2
    have hd3_5 : d3.getReg .x5 = BitVec.ofNat 64 (i + 1) := by rw [rd3_5, rd2_5, hZ0, bv_add_one]
    have hd3_29 : d3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (rd3 .x29 (by decide)).trans ((rd2 .x29 (by decide) (by decide)).trans ((rd1 .x29 (by decide)).trans hD29))
    obtain ⟨d4, kd4, pcd4, md4, rd4_19, rd4⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x19 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) Kind.determinant.base Kind.determinant.stride (by decide) (by decide) v3 d3 pcd3 hd3_29 hd3_5
    obtain ⟨d5, kd5, pcd5, md5, rd5_20, rd5⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (by decide) v4 d4 pcd4 ((rd4 .x29 (by decide) (by decide)).trans hd3_29)
    obtain ⟨d6, kd6, pcd6, md6, rd6_17, rd6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega) .x17 .x29 (by decide) 512 (codeSlice_head v5) d5 pcd5
    have hmd6D : d6.mem = sD.mem := md6.trans (md5.trans (md4.trans (md3.trans (md2.trans md1))))
    have hd6_29 : d6.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (rd6 .x29 (by decide)).trans ((rd5 .x29 (by decide)).trans ((rd4 .x29 (by decide) (by decide)).trans hd3_29))
    have hd6_30 : d6.getReg .x30 = BitVec.ofNat 64 k :=
      (rd6 .x30 (by decide)).trans ((rd5 .x30 (by decide)).trans ((rd4 .x30 (by decide) (by decide)).trans
        ((rd3 .x30 (by decide)).trans ((rd2 .x30 (by decide) (by decide)).trans ((rd1 .x30 (by decide)).trans hD30)))))
    have hd6_18 : d6.getReg .x18 = (⟨.wide, 0⟩ : Cell).pointer (bkzHeap p k a b) := by
      rw [rd6 .x18 (by decide), rd5 .x18 (by decide), rd4 .x18 (by decide) (by decide), rd3 .x18 (by decide),
        rd2 .x18 (by decide) (by decide), rd1_18, hD20, MachineState.getReg_x0, BitVec.add_zero]; rfl
    have hd6_19 : d6.getReg .x19 = (⟨.determinant, i + 1⟩ : Cell).pointer (bkzHeap p k a b) := by
      rw [rd6 .x19 (by decide), rd5 .x19 (by decide), rd4_19]
      simpa only [W4AnyCell.ofBase, W4AnyCell.pointer, W3AnyCell.pointer, AnyCell.pointer] using det_ptr_eq w4 (bkzHeap p k a b) (i + 1)
    have hd6_20 : d6.getReg .x20 = (⟨.wide, 2⟩ : Cell).pointer (bkzHeap p k a b) := by
      rw [rd6 .x20 (by decide), rd5_20]
      simpa only [W4AnyCell.ofBase, W4AnyCell.pointer, W3AnyCell.pointer, AnyCell.pointer] using wide_ptr_eq w4 (bkzHeap p k a b) 2
    have hd6_17 : d6.getReg .x17 = BitVec.ofNat 64 (bkzHeap p k a b + 512) := by
      rw [rd6_17, rd5 .x29 (by decide), rd4 .x29 (by decide) (by decide), hd3_29,
        show signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 512 by decide, ← BitVec.ofNat_add]
    set nLen := Digit32Cell.usedLength d6 ((⟨.wide, 0⟩ : Cell).pointer (bkzHeap p k a b))
    set mLen := Digit32Cell.usedLength d6 ((⟨.determinant, i + 1⟩ : Cell).pointer (bkzHeap p k a b))
    have hnLen_le : nLen ≤ 35137 + w4.wMuDigits := by
      simpa only [nLen, Digit32Cell.usedLength, MachineState.getMem, hmd6D, w0C, W4AnyCell.ofBase, W4AnyCell.pointer, W3AnyCell.pointer, AnyCell.pointer] using hDlen
    have hmLen_le : mLen ≤ 35137 := by
      have hv := ((hDreal.of_mem_eq hmd6D).cellValid_any (W4AnyCell.ofBase ⟨.determinant, i + 1⟩) (detCell_placed (i + 1) (by omega)) trivial).1
      exact hv.fits
    have hdetPosU : 0 < updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)) (.base ⟨.determinant, i + 1⟩) := by
      simp [updateMap, hdetPos]
    obtain ⟨d7, stF, cyF, cr7, hstF, hcyF⟩ := w4_call_floor_base (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
      (by unfold IDX_W4_PREP_MU_DIV; omega) (codeSlice_head v6) d6 pcd6 (hDreal.of_mem_eq hmd6D) hacc
      ⟨.wide, 0⟩ ⟨.determinant, i + 1⟩ ⟨.wide, 2⟩ (by change 0 < Kind.wide.count; decide) (by change i + 1 < 1025; omega) (by change 2 < Kind.wide.count; decide)
      (by intro h; cases h) (by intro h; cases h) hd6_18 hd6_19 hd6_20 hd6_17 nLen mLen rfl rfl (by change nLen ≤ 18022400; omega) hdetPosU
    have hd7_29 := (cr7.registers .x29 (by decide)).trans hd6_29
    have hd7_30 := (cr7.registers .x30 (by decide)).trans hd6_30
    -- Compute `w4MuTilde[j * maxDim + i]` pointer and copy from `wide[2]`
    obtain ⟨d8, kd8, pcd8, md8, rd8_18, rd8⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (by decide) v7
      d7 (by rw [cr7.pc]; exact congrArg pcAt (by omega)) hd7_29
    obtain ⟨d9, kd9, pcd9, md9, rd9_6, rd9⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x6 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 hv8'
      d8 pcd8 ((rd8 .x29 (by decide)).trans hd7_29) (cr7.realizes.of_mem_eq md8) hacc
    obtain ⟨d10, kd10, pcd10, md10, rd10_5, rd10⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hv9'
      d9 pcd9 ((rd9 .x29 (by decide) (by decide)).trans ((rd8 .x29 (by decide)).trans hd7_29)) (cr7.realizes.of_mem_eq (md9.trans md8)) hacc
    obtain ⟨d11, kd11, pcd11, md11, rd11_7, rd11⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x7 (by decide) w4.bkzCfg.maxDim (by have := hs.cfg_valid.2.1; omega) v10 d10 pcd10
    obtain ⟨d12, kd12, pcd12, md12, rd12_7, rd12⟩ := ex_mul (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega) .x7 .x6 .x7 (by decide) (codeSlice_head v11) d11 pcd11
    obtain ⟨d13, kd13, pcd13, md13, rd13_7, rd13⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega) .x7 .x7 .x5 (by decide) (codeSlice_head v12) d12 pcd12
    have hd13_7 : d13.getReg .x7 = BitVec.ofNat 64 (j * w4.bkzCfg.maxDim + i) := by
      rw [rd13_7, rd12_7, rd11 .x6 (by decide), rd10 .x6 (by decide) (by decide), rd9_6, hZ1, rd11_7,
        rd12 .x5 (by decide), rd11 .x5 (by decide), rd10_5, hZ0, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    have hd13_29 : d13.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (rd13 .x29 (by decide)).trans ((rd12 .x29 (by decide)).trans ((rd11 .x29 (by decide)).trans
        ((rd10 .x29 (by decide) (by decide)).trans ((rd9 .x29 (by decide) (by decide)).trans ((rd8 .x29 (by decide)).trans hd7_29)))))
    have hd13_30 : d13.getReg .x30 = BitVec.ofNat 64 k :=
      (rd13 .x30 (by decide)).trans ((rd12 .x30 (by decide)).trans ((rd11 .x30 (by decide)).trans
        ((rd10 .x30 (by decide) (by decide)).trans ((rd9 .x30 (by decide) (by decide)).trans ((rd8 .x30 (by decide)).trans hd7_30)))))
    obtain ⟨d14, kd14, pcd14, md14, rd14_20, rd14⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x20 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (W4Region.w4MuTilde.base w4) (W4Region.w4MuTilde.stride w4) hMtb.1 hMtb.2 v13 d13 pcd13 hd13_29 hd13_7
    let w2C : W4AnyCell := W4AnyCell.ofBase ⟨.wide, 2⟩
    let mtC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + i⟩
    have hw2P : w2C.placed w4 := by change 2 < Kind.wide.count; decide
    have hmtP : mtC.placed w4 := by
      change j * w4.bkzCfg.maxDim + i < w4.bkzCfg.maxDim * w4.bkzCfg.maxDim
      have h1 : (j + 1) * w4.bkzCfg.maxDim ≤ w4.bkzCfg.maxDim * w4.bkzCfg.maxDim := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hmd147 : d14.mem = d7.mem := md14.trans (md13.trans (md12.trans (md11.trans (md10.trans (md9.trans md8)))))
    have hd14_18 : d14.getReg .x18 = w2C.pointer w4 (bkzHeap p k a b) :=
      (rd14 .x18 (by decide) (by decide)).trans ((rd13 .x18 (by decide)).trans ((rd12 .x18 (by decide)).trans
        ((rd11 .x18 (by decide)).trans ((rd10 .x18 (by decide) (by decide)).trans ((rd9 .x18 (by decide) (by decide)).trans (rd8_18.trans (wide_ptr_eq w4 _ 2)))))))
    have hd14_20 : d14.getReg .x20 = mtC.pointer w4 (bkzHeap p k a b) := rd14_20.trans (w4MuTilde_ptr_eq w4 _ _)
    -- Prove `usedLength d14 w2C ≤ w4.wMuDigits + 2 = mtC.capacity` from `w4_muTilde_bounds`!
    set muQ := (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨j, by omega⟩ ⟨i, by omega⟩ *
      (2 : Int) ^ (32 * w4.wMuDigits)).fdiv (Hex.GramSchmidt.Int.gramDet bMat (i + 1) (by omega) : Int)
    have hmuAbs : |muQ| ≤ (2 : Int) ^ (32 * w4.wMuDigits - 1) := (w4_muTilde_bounds hind hlll w4.wMuDigits hmu1 i j hij (by omega)).1
    have hmuValEq : updateMap (updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)))
        (.base ⟨.wide, 2⟩) ((updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)) (.base ⟨.wide, 0⟩)).fdiv
          (updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)) (.base ⟨.determinant, i + 1⟩)))
        (.base ⟨.wide, 2⟩) = muQ := by
      simp [updateMap, nuVal, hnuVal, hdetVal, muQ]
    set qLen := Digit32Cell.usedLength d14 (w2C.pointer w4 (bkzHeap p k a b))
    have hqLen_le : qLen ≤ w4.wMuDigits + 2 := by
      have ⟨vW2, veqW2⟩ := (cr7.realizes.of_mem_eq hmd147).cellValid_any w2C hw2P trivial
      have hvalW2 : Digit32Cell.value d14 (w2C.pointer w4 (bkzHeap p k a b)) = muQ := by
        simpa only [w2C, W4AnyCell.ofBase, w4CellVal, w3CellVal] using veqW2.trans hmuValEq
      by_contra hgt; push Not at hgt
      -- Since `qLen > w4.wMuDigits + 2 ≥ 2` and canonical, `|Digit32Cell.value| ≥ 2^{32*(qLen - 1)} ≥ 2^{32*(wMuDigits + 2)} > 2^{32*wMuDigits - 1}`!
      have hws_len : (Digit32Cell.words d14 (w2C.pointer w4 (bkzHeap p k a b))).length = qLen := LimbMemory.readWords_length _ _ _
      have hne1 : Digit32Cell.words d14 (w2C.pointer w4 (bkzHeap p k a b)) ≠ [0#64] := fun h => by
        have := congrArg List.length h; rw [hws_len, List.length_singleton] at this; omega
      have hcan : (Digit32Cell.words d14 (w2C.pointer w4 (bkzHeap p k a b))) ≠ [] ∧
          (Digit32Cell.words d14 (w2C.pointer w4 (bkzHeap p k a b))).getLast? ≠ some 0 := by
        rcases vW2.canonical with h0 | h1
        · exact absurd h0 hne1
        · exact h1
      have hge_of_can : ∀ (xs : List Word), xs ≠ [] → xs.getLast? ≠ some 0 → 2 ^ (32 * (xs.length - 1)) ≤ Digit32.value xs := by
        intro xs; induction xs with
        | nil => intro h; exact absurd rfl h
        | cons x tl ih =>
          intro _ hlast
          cases tl with
          | nil =>
            simp only [List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Digit32.value, Nat.add_zero]
            have hx0 : x ≠ 0#64 := fun h => hlast (by simp [h])
            have : x.toNat ≠ 0 := fun h => hx0 (BitVec.eq_of_toNat_eq h)
            omega
          | cons y tl' =>
            have htl_ne : y :: tl' ≠ [] := List.cons_ne_nil _ _
            have htl_last : (y :: tl').getLast? ≠ some 0 := by simpa [List.getLast?_cons_cons] using hlast
            have hih := ih htl_ne htl_last
            rw [Digit32.value, Digit32.base]
            have hpow : 2 ^ (32 * ((x :: y :: tl').length - 1)) = 2 ^ 32 * 2 ^ (32 * ((y :: tl').length - 1)) := by
              rw [← Nat.pow_add]; congr 1; simp only [List.length_cons]; omega
            have hmul := Nat.mul_le_mul_left (2 ^ 32) hih
            omega
      have hge_nat : 2 ^ (32 * (qLen - 1)) ≤ Digit32.value (Digit32Cell.words d14 (w2C.pointer w4 (bkzHeap p k a b))) := by
        have := hge_of_can _ hcan.1 hcan.2; rwa [hws_len] at this
      have habs_val : (Digit32.value (Digit32Cell.words d14 (w2C.pointer w4 (bkzHeap p k a b))) : Int) = |muQ| := by
        rw [← hvalW2]; unfold Digit32Cell.value Digit32Cell.signedValue; split_ifs <;> simp
      have hpow_lt : (2 : Int) ^ (32 * w4.wMuDigits - 1) < (2 : Int) ^ (32 * (qLen - 1)) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hge_int : (2 : Int) ^ (32 * (qLen - 1)) ≤ |muQ| := by rw [← habs_val]; exact_mod_cast hge_nat
      linarith
    obtain ⟨d15, cr15, _⟩ := w4_call_copy (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
      (by unfold IDX_W4_PREP_MU_DIV; omega) (codeSlice_head v14) d14 pcd14 (cr7.realizes.of_mem_eq hmd147) hacc
      w2C mtC hw2P trivial hmtP (by intro h; dsimp only [mtC, w2C, W4AnyCell.ofW4, W4AnyCell.ofBase] at h; cases h)
      hd14_18 hd14_20 qLen rfl (by change qLen ≤ w4.wMuDigits + 2; exact hqLen_le)
    have hd15_29 := (cr15.registers .x29 (by decide)).trans ((rd14 .x29 (by decide) (by decide)).trans hd13_29)
    have hd15_30 := (cr15.registers .x30 (by decide)).trans ((rd14 .x30 (by decide) (by decide)).trans hd13_30)
    obtain ⟨d16, kd16, pcd16, md16, rd16_5, rd16⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hv15'
      d15 (by rw [cr15.pc]; exact congrArg pcAt (by omega)) hd15_29 cr15.realizes hacc
    obtain ⟨d17, kd17, pcd17, md17, rd17_5, rd17⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega) .x5 .x5 (by decide) 1 (codeSlice_head v16) d16 pcd16
    have hd17_5 : d17.getReg .x5 = BitVec.ofNat 64 (i + 1) := by rw [rd17_5, rd16_5, hZ0, bv_add_one]
    obtain ⟨d18, kd18, pcd18, hrd18, cfd18, rd18⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega)
      .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hv17'
      d17 pcd17 ((rd17 .x29 (by decide)).trans ((rd16 .x29 (by decide) (by decide)).trans hd15_29)) (cr15.realizes.of_mem_eq (md17.trans md16)) hacc
    obtain ⟨d19, kd19, pcd19, md19, rd19⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_MU_DIV; omega) (by unfold IDX_W4_PREP_MU_I_LOOP; omega) (codeSlice_head v18) d18 pcd18
    have hcf19 : ControlFrame s d19 (bkzHeap p k a b) := fun slot hsl =>
      (congrFun md19 _).trans ((cfd18 slot hsl).trans ((congrFun (md17.trans md16) _).trans ((cr15.controls slot hsl).trans
        ((congrFun hmd147 _).trans ((cr7.controls slot hsl).trans ((congrFun hmd6D _).trans ((hDcf slot hsl).trans (congrFun (hm107.trans hm70) _))))))))
    let cells19 : AnyCell → Int :=
      updateMap (updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)))
        (.base ⟨.wide, 2⟩) ((updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)) (.base ⟨.wide, 0⟩)).fdiv
          (updateMap cells (.base ⟨.wide, 0⟩) (nuVal * (2 : Int) ^ (32 * w4.wMuDigits)) (.base ⟨.determinant, i + 1⟩)))
    have hkeep_base : ∀ c : Cell, c.kind ≠ .wide → cells19 (.base c) = cells (.base c) := fun c hnw => by
      have hne0 : (AnyCell.base c) ≠ AnyCell.base ⟨.wide, 0⟩ := fun h => hnw (by cases h; rfl)
      have hne2 : (AnyCell.base c) ≠ AnyCell.base ⟨.wide, 2⟩ := fun h => hnw (by cases h; rfl)
      simp [cells19, updateMap, hne0, hne2]
    have hreal19 : W4Realizes w4 d19 (bkzHeap p k a b) live w3Live (addLiveW4 w4Live mtC) cells19 w3Cells
        (updateW4Cells w4Cells mtC (w4CellVal cells19 w3Cells w4Cells w2C)) words w3Words
        (fun w => if w = ⟨.w4ZRaw, 0⟩ then d17.getReg .x5 else w4Words w) := by
      simpa only [cells19, mtC, W4AnyCell.ofW4, addLiveW4Bkz, addLiveW4W3, updateW4BkzCells, updateW4W3Cells] using hrd18.of_mem_eq md19
    have core19 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat d19
        live w3Live (addLiveW4 w4Live mtC) cells19 w3Cells
        (updateW4Cells w4Cells mtC (w4CellVal cells19 w3Cells w4Cells w2C)) words w3Words
        (fun w => if w = ⟨.w4ZRaw, 0⟩ then d17.getReg .x5 else w4Words w) :=
      { w3 := ⟨
          (rd19 .x29).trans ((rd18 .x29 (by decide)).trans ((rd17 .x29 (by decide)).trans ((rd16 .x29 (by decide) (by decide)).trans hd15_29))),
          (rd19 .x30).trans ((rd18 .x30 (by decide)).trans ((rd17 .x30 (by decide)).trans ((rd16 .x30 (by decide) (by decide)).trans hd15_30))),
          (hcf19 1 (by decide)).trans core.w3.slotDest,
          (hcf19 2 (by decide)).trans core.w3.slotDim,
          hreal19.w3,
          ⟨(hkeep_base CellLovasz64.constantThree (by decide)).trans core.w3.consts.1,
           (hkeep_base CellLovasz64.constantFifty (by decide)).trans core.w3.consts.2⟩,
          (hkeep_base constantOne (by decide)).trans core.w3.constOne,
          ⟨sState, hbMat, hbd, hlll,
            ⟨fun r c => (hkeep_base _ (by intro h; cases h)).trans (hnv.basis r c),
             fun r c h => (hkeep_base _ (by intro h; cases h)).trans (hnv.coefficient r c h),
             fun r => (hkeep_base _ (by intro h; cases h)).trans (hnv.determinant r)⟩⟩,
          core.w3.memLattice, core.w3.fullDet⟩
        realizes := hreal19 }
    obtain ⟨t, stR, cyR, cR_cells, w4L', w4C', w4W', cR, hstR, hcyR, pcR, coreR, hWothR, hCothR, hDoneR⟩ :=
      ih (i + 1) d19 live w3Live _ _ w3Cells _ words w3Words _ (by omega) pcd19 core19
        (by simp [hd17_5]) (by simp [hZ1])
        (fun u hu => by
          by_cases hui : u = i
          · subst hui
            exact ⟨Or.inl rfl, by simp [cells19, updateW4Cells, mtC, w2C, W4AnyCell.ofW4, W4AnyCell.ofBase, w4CellVal, w3CellVal, hmuValEq, muQ]⟩
          · have hne : (⟨.w4MuTilde, j * w4.bkzCfg.maxDim + u⟩ : W4Cell) ≠ ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + i⟩ := by
              intro h; have := congrArg W4Cell.index h; dsimp at this; omega
            have hp := hDone u (by omega)
            exact ⟨Or.inr hp.1, by simp [updateW4Cells, mtC, W4AnyCell.ofW4, hne, hp.2]⟩)
    have hcS1 := (((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans kD
    have hcS2 := (((((((kd1.trans kd2).trans kd3).trans kd4).trans kd5).trans kd6).trans cr7.execution).trans kd8).trans kd9
    have hcS3 := (((((((kd10.trans kd11).trans kd12).trans kd13).trans kd14).trans cr15.execution).trans kd16).trans kd17).trans (kd18.trans kd19)
    have hcStep := (hcS1.trans hcS2).trans hcS3
    have hFB_le : Digit32Floor.budget nLen mLen ≤ w4FloorUpper w4.wMuDigits := by
      unfold Digit32Floor.budget w4FloorUpper
      have h1 : (nLen - mLen + 1) * (30 * mLen + 87) ≤ (35137 + w4.wMuDigits + 1) * (30 * 35137 + 87) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    refine ⟨t, _, _, cR_cells, w4L', w4C', w4W', hcStep.trans cR, ?_, ?_, pcR, coreR,
      fun w hw => (hWothR w hw).trans (by simp [hw]),
      fun c hc => ⟨fun hl => (hCothR c hc).1 (Or.inr hl), (hCothR c hc).2.trans (by simp [updateW4Cells, mtC, W4AnyCell.ofW4, hc i hij])⟩,
      hDoneR⟩
    · have hmul : (rem' + 1) * rowCap = rem' * rowCap + rowCap := by ring
      dsimp only [rowCap] at hmul hstR hcyR ⊢; omega
    · have hmul : (rem' + 1) * rowCap = rem' * rowCap + rowCap := by ring
      dsimp only [rowCap] at hmul hstR hcyR ⊢; omega

private theorem prep_mu_j_loop_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (pp : W4PrepParams w4 esc)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bMat : Hex.Matrix Int k k}
    (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let rowCap := w4FloorUpper w4.wMuDigits + 12 * 35137 + 16 * w4.wMuDigits + 260
    ∀ (rem j : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : j + rem = mStar) → 1 ≤ j →
      s.pc = pcAt IDX_W4_PREP_MU_J_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Words ⟨.w4ZRaw, 1⟩ = BitVec.ofNat 64 j →
      w4Words ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar →
      (∀ (u v : Nat) (huv : u < v) (hvj : v < j), w4Live ⟨.w4MuTilde, v * w4.bkzCfg.maxDim + u⟩ ∧
        w4Cells ⟨.w4MuTilde, v * w4.bkzCfg.maxDim + u⟩ =
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨v, by omega⟩ ⟨u, by omega⟩ *
            (2 : Int) ^ (32 * w4.wMuDigits)).fdiv (Hex.GramSchmidt.Int.gramDet bMat (u + 1) (by omega) : Int)) →
      ∃ t st cy cells' w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * (mStar * rowCap + 80) + 22 ∧ cy ≤ rem * (mStar * rowCap + 80) + 22 ∧
        t.pc = pcAt IDX_W4_TABLE_FILL ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live' cells' w3Cells w4Cells' words w3Words w4Words' ∧
        (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 0⟩ → w ≠ ⟨.w4ZRaw, 1⟩ → w4Words' w = w4Words w) ∧
        (∀ c : W4Cell, c.kind ≠ .w4MuTilde → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
        (∀ (u v : Nat) (huv : u < v) (hvm : v < mStar), w4Live' ⟨.w4MuTilde, v * w4.bkzCfg.maxDim + u⟩ ∧
          w4Cells' ⟨.w4MuTilde, v * w4.bkzCfg.maxDim + u⟩ =
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨v, by omega⟩ ⟨u, by omega⟩ *
              (2 : Int) ^ (32 * w4.wMuDigits)).fdiv (Hex.GramSchmidt.Int.gramDet bMat (u + 1) (by omega) : Int)) := by
  intro regs4 rowCap rem
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ1 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ7 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have sl := w4Segs_PREP w4 esc hw3
  have hj_s := sl.seg_PREP_MU_J_LOOP; unfold segW4_PREP_MU_J_LOOP at hj_s
  obtain ⟨j0, h⟩ := codeSlice_w4Seq_cons hj_s; obtain ⟨j1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨j2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨j3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at j1 j2 j3
  have hn_s := sl.seg_PREP_MU_J_NEXT; unfold segW4_PREP_MU_J_NEXT at hn_s
  obtain ⟨n0, h⟩ := codeSlice_w4Seq_cons hn_s; obtain ⟨n1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨n2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨n3, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at n1 n2 n3
  have hj0' : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_J_LOOP (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1)) := j0
  have hj1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_J_LOOP + 9) (w4LdConst .x6 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7)) := j1
  have hj3' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_J_LOOP + (9 + (9 + (0 + (1 + 1))))) (w4SdConst .x0 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using j3
  have hn0' : CodeSlice (w4Image w4 esc) IDX_W4_PREP_MU_J_NEXT (w4LdConst .x6 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1)) := n0
  have hn2' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_MU_J_NEXT + (9 + 1)) (w4SdConst .x6 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1)) := n2
  induction rem with
  | zero =>
    intro j s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum _ hpc core hZ1 hZ7 hDone
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_J_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 hj0' s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_J_LOOP; omega)
      .x6 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 hj1' s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_PREP_MU_J_LOOP; omega)
      (by unfold IDX_W4_TABLE_FILL; omega) .x5 .x6 (codeSlice_head j2) (codeSlice_head (codeSlice_tail j2)) s2 pc2
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ1, r2_6, hZ7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    exact ⟨s3, _, _, cells, w4Live, w4Cells, w4Words, (k1.trans k2).trans k3, by omega, by omega, pc3,
      core.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30)))
        (CellControl64.of_memory hm3) (core.realizes.of_mem_eq hm3),
      fun _ _ _ => rfl, fun _ _ => ⟨id, rfl⟩, fun u v huv hvm => hDone u v huv (by omega)⟩
  | succ rem' ih =>
    intro j s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hj1 hpc core hZ1 hZ7 hDone
    have hjm : j < mStar := by omega
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_J_LOOP; omega)
      .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 hj0' s hpc core.w3.reg29 core.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_J_LOOP; omega)
      .x6 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 hj1' s1 pc1
      ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29) (core.realizes.of_mem_eq m1) hacc
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_PREP_MU_J_LOOP; omega)
      (by unfold IDX_W4_TABLE_FILL; omega) .x5 .x6 (codeSlice_head j2) (codeSlice_head (codeSlice_tail j2)) s2 pc2
    have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide) (by decide), r1_5, hZ1, r2_6, hZ7, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjm
    rw [ite_eq_left hlt] at pc3
    have hm3 : s3.mem = s.mem := m3.trans (m2.trans m1)
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core.w3.reg29))
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k :=
      (r3 .x30).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core.w3.reg30))
    obtain ⟨s4, k4, pc4, hr4, cf4, r4⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_J_LOOP; omega)
      .x0 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hj3' s3 pc3 h3_29 (core.realizes.of_mem_eq hm3) hacc
    have core4 := core.of_w4_step ((r4 .x29 (by decide)).trans h3_29) ((r4 .x30 (by decide)).trans h3_30)
      (fun slot hsl => (cf4 slot hsl).trans (congrFun hm3 _)) hr4
    obtain ⟨s5, st5, cy5, cells5, w4L5, w4C5, w4W5, k5, hst5, hcy5, pc5, core5, hWoth5, hCoth5, hRow5⟩ :=
      prep_mu_i_loop_at hs pp hk1 hkp hp hinput mStar j hjm hmk j 0 s4
        live w3Live w4Live cells w3Cells w4Cells words w3Words _ (Nat.zero_add _)
        (by simpa only [IDX_W4_PREP_MU_J_LOOP, IDX_W4_PREP_MU_I_LOOP] using pc4) core4
        (by simp [MachineState.getReg_x0]) (by simp [hZ1]) (fun _ h => by omega)
    obtain ⟨s6, k6, pc6, m6, r6_6, r6⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_J_NEXT; omega)
      .x6 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 hn0' s5 pc5 core5.w3.reg29 core5.realizes hacc
    obtain ⟨s7, k7, pc7, m7, r7_6, r7⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_MU_J_NEXT; omega) .x6 .x6 (by decide) 1 (codeSlice_head n1) s6 pc6
    have h7_6 : s7.getReg .x6 = BitVec.ofNat 64 (j + 1) := by
      rw [r7_6, r6_6, hWoth5 ⟨.w4ZRaw, 1⟩ (by decide), ite_eq_right (by decide), hZ1, bv_add_one]
    obtain ⟨s8, k8, pc8, hr8, cf8, r8⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_PREP_MU_J_NEXT; omega)
      .x6 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 hn2' s7 pc7
      ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide) (by decide)).trans core5.w3.reg29)) (core5.realizes.of_mem_eq (m7.trans m6)) hacc
    obtain ⟨s9, k9, pc9, m9, r9⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_PREP_MU_J_NEXT; omega) (by unfold IDX_W4_PREP_MU_J_LOOP; omega) (codeSlice_head n3) s8 pc8
    have core9 := core5.of_w4_step
      ((r9 .x29).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide) (by decide)).trans core5.w3.reg29))))
      ((r9 .x30).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide) (by decide)).trans core5.w3.reg30))))
      (fun slot hsl => (congrFun m9 _).trans ((cf8 slot hsl).trans (congrFun (m7.trans m6) _))) (hr8.of_mem_eq m9)
    have hZ7_9 : (fun x : W4Word => if x = ⟨.w4ZRaw, 1⟩ then s7.getReg .x6 else w4W5 x) ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar := by
      simp [hWoth5 ⟨.w4ZRaw, 7⟩ (by decide), hZ7]
    obtain ⟨t, stR, cyR, cellsR, w4LR, w4CR, w4WR, cR, hstR, hcyR, pcR, coreR, hWothR, hCothR, hDoneR⟩ :=
      ih (j + 1) s9 live w3Live w4L5 cells5 w3Cells w4C5 words w3Words _ (by omega) (by omega) pc9 core9
        (by simp [h7_6]) hZ7_9
        (fun u v huv hvj => by
          by_cases hveq : v = j
          · subst hveq; exact hRow5 u huv
          · have hne : ∀ u' < j, (⟨.w4MuTilde, v * w4.bkzCfg.maxDim + u⟩ : W4Cell) ≠ ⟨.w4MuTilde, j * w4.bkzCfg.maxDim + u'⟩ := by
              intro u' hu' h; have hi := congrArg W4Cell.index h; dsimp at hi
              have h1 : (v + 1) * w4.bkzCfg.maxDim ≤ j * w4.bkzCfg.maxDim := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h1; omega
            have hp := hDone u v huv (by omega)
            exact ⟨(hCoth5 _ hne).1 hp.1, (hCoth5 _ hne).2.trans hp.2⟩)
    refine ⟨t, _, _, cellsR, w4LR, w4CR, w4WR, (((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans cR),
      ?_, ?_, pcR, coreR,
      fun w h0 h1 => (hWothR w h0 h1).trans (by simp [h1, hWoth5 w h0, h0]),
      fun c hc => ⟨fun hl => (hCothR c hc).1 ((hCoth5 c (fun _ _ h => hc (by rw [h]))).1 hl),
        (hCothR c hc).2.trans ((hCoth5 c (fun _ _ h => hc (by rw [h]))).2)⟩, hDoneR⟩
    · have hjle : j * rowCap ≤ mStar * rowCap := Nat.mul_le_mul_right rowCap (by omega)
      have hmul : (rem' + 1) * (mStar * rowCap + 80) = rem' * (mStar * rowCap + 80) + (mStar * rowCap + 80) := by ring
      dsimp only [rowCap] at hjle hmul hst5 hstR ⊢; omega
    · have hjle : j * rowCap ≤ mStar * rowCap := Nat.mul_le_mul_right rowCap (by omega)
      have hmul : (rem' + 1) * (mStar * rowCap + 80) = rem' * (mStar * rowCap + 80) + (mStar * rowCap + 80) := by ring
      dsimp only [rowCap] at hjle hmul hcy5 hcyR ⊢; omega

/-! ## Section 6: Master `blkW4_prep_at` Theorem -/

/-- Master execution theorem for `blkW4_PREP` (`IDX_W4_PREP`):
either `m* < esc.mDetMin` and execution lands at `IDX_W4_DONE_EXIT` with the argmin prefix inequality
`D[m*]^{1/m*} ≤ 2^{2/(65536*m*)} * D[k]^{1/k}`, OR `esc.mDetMin ≤ m*` and execution lands at
`IDX_W4_TABLE_FILL` with a complete verified `W4PrepState`! -/
theorem blkW4_prep_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (pp : W4PrepParams w4 esc)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {bMat : Hex.Matrix Int k k} {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_PREP) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    (∃ (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k) (t : State) (st cy : Nat) (w4Words' : W4Word → Word),
      mStar < esc.mDetMin ∧
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ w4PrepCapFull w4 maxDim ∧ cy ≤ w4PrepCapFull w4 maxDim ∧
      t.pc = pcAt IDX_W4_DONE_EXIT ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
      (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) ≤
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) *
          (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ∨
    (∃ (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k) (t : State) (st cy : Nat)
        (cells' : AnyCell → Int) (w4Live' : W4Cell → Prop) (w4Cells' : W4Cell → Int) (w4Words' : W4Word → Word)
        (pAlloc eAlloc : Fin mStar → Nat) (muInt : Fin mStar → Fin mStar → Int),
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ w4PrepCapFull w4 maxDim ∧ cy ≤ w4PrepCapFull w4 maxDim ∧
      t.pc = pcAt IDX_W4_TABLE_FILL ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live' cells' w3Cells w4Cells' words w3Words w4Words' ∧
      W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt) := by
  intro regs4
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkMax : k ≤ maxDim := hkp.trans hp
  have hkCfg : k ≤ w4.bkzCfg.maxDim := hkMax.trans hs.dim_le_cfg
  have hvLog := hs.w4Region_base_lt_44 .w4LogW
  have hvP5 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 5 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 5 (by change 5 < 32; decide)
  have hvZ7 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  obtain ⟨hind, hlll, _⟩ := core0.det_info hs hk1 hkp hp hinput
  have sl := w4Segs_PREP w4 esc hw3
  -- 1. `PREP` (`x5 := 0`) + `PREP_LOG_LOOP`
  have hp0 := sl.seg_PREP; unfold segW4_PREP at hp0
  obtain ⟨p0, _⟩ := codeSlice_w4Seq_cons hp0
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP; omega) .x5 .x0 (by decide) 0 (codeSlice_head p0) s0 hpc0
  have core1 := core0.of_w4_step ((r1 .x29 (by decide)).trans core0.w3.reg29) ((r1 .x30 (by decide)).trans core0.w3.reg30)
    (CellControl64.of_memory m1) (core0.realizes.of_mem_eq m1)
  obtain ⟨s2, st2, cy2, L, w4W2, k2, hst2, hcy2, pc2, core2, _, hL2⟩ :=
    prep_log_loop_at hs hk1 hkp hp hinput (k + 1) 0 (fun _ => 0) s1 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      (Nat.zero_add _) (by simpa only [IDX_W4_PREP, IDX_W4_PREP_LOG_LOOP] using pc1)
      (by rw [r1_5, MachineState.getReg_x0]; decide) core1 (fun _ h => by omega)
  -- 2. `PREP_LOG_DONE` + `PREP_ARGMIN_LOOP`
  have hld := sl.seg_PREP_LOG_DONE; unfold segW4_PREP_LOG_DONE at hld
  obtain ⟨ld0, h⟩ := codeSlice_w4Seq_cons hld; obtain ⟨ld1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨ld2, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, Nat.add_assoc] at ld1 ld2
  obtain ⟨s3, k3, pc3, m3, r3_7, r3⟩ := ex_add (regions := regs4) (by unfold IDX_W4_PREP_LOG_DONE; omega) .x7 .x30 .x0 (by decide) (codeSlice_head ld0) s2 pc2
  have hld1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_LOG_DONE + 1) (w4LdArr .x8 .x30 (W4WordKind.w4LogW.toRegion.base w4)) := ld1
  obtain ⟨s4, k4, pc4, m4, r4_8, r4⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_PREP_LOG_DONE; omega)
    .x8 .x30 (by decide) (by decide) .w4LogW (by change k < w4.bkzCfg.maxDim + 1; omega) hvLog (by omega) hld1'
    s3 pc3 ((r3 .x29 (by decide)).trans core2.w3.reg29) ((r3 .x30 (by decide)).trans core2.w3.reg30) (core2.realizes.of_mem_eq m3) hacc
  obtain ⟨s5, k5, pc5, m5, r5_5, r5⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_LOG_DONE; omega) .x5 .x0 (by decide) 1 (codeSlice_head ld2) s4 pc4
  have hm52 : s5.mem = s2.mem := m5.trans (m4.trans m3)
  have core5 := core2.of_w4_step
    ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide) (by decide) (by decide)).trans ((r3 .x29 (by decide)).trans core2.w3.reg29)))
    ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide) (by decide) (by decide)).trans ((r3 .x30 (by decide)).trans core2.w3.reg30)))
    (CellControl64.of_memory hm52) (core2.realizes.of_mem_eq hm52)
  obtain ⟨mStar, s6, st6, cy6, hm1, hmk, hmin, k6, hst6, hcy6, pc6, m6, h6_7, core6⟩ :=
    prep_argmin_loop_at hs hk1 hkp hp L (fun r hr => (hL2 r hr).2.1) (k - 1) 1 k s5
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4W2 (by omega) le_rfl hk1 le_rfl
      (fun j hj => by
        rcases hj with ⟨h1, hlt⟩ | rfl
        · omega
        · exact le_rfl)
      (by simpa only [IDX_W4_PREP_LOG_DONE, IDX_W4_PREP_ARGMIN_LOOP] using pc5)
      (by rw [r5_5, MachineState.getReg_x0]; decide)
      (by rw [r5 .x7 (by decide), r4 .x7 (by decide) (by decide) (by decide), r3_7, core2.w3.reg30, MachineState.getReg_x0, BitVec.add_zero])
      ((r5 .x8 (by decide)).trans (r4_8.trans (hL2 k le_rfl).1)) core5 (fun i hi => (hL2 i hi).1)
  -- Analytic prefix slack & det ratio from `hmin`
  have ⟨hpref, hdetRatio⟩ := w4_argmin_analytic hind hm1 hmk L (fun r hr => ⟨(hL2 r hr).2.2.1, (hL2 r hr).2.2.2⟩) hmin
  -- 3. `PREP_ARGMIN_DONE`: store `mStar` into `w4Persist[5]` & `w4ZRaw[7]`, branch on `mStar < esc.mDetMin`
  have had := sl.seg_PREP_ARGMIN_DONE; unfold segW4_PREP_ARGMIN_DONE at had
  obtain ⟨ad0, h⟩ := codeSlice_w4Seq_cons had; obtain ⟨ad1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨ad2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨ad3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨ad4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨ad5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨ad6, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4SdConst, len_loadConst5, Nat.add_assoc] at ad1 ad2 ad3 ad4 ad5 ad6
  have had0' : CodeSlice (w4Image w4 esc) IDX_W4_PREP_ARGMIN_DONE (w4SdConst .x7 (W4WordKind.w4Persist.toRegion.base w4 + 8 * 5)) := ad0
  have had1' : CodeSlice (w4Image w4 esc) (IDX_W4_PREP_ARGMIN_DONE + 9) (w4SdConst .x7 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7)) := ad1
  obtain ⟨s7, k7, pc7, hr7, cf7, r7⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_DONE; omega)
    .x7 (by decide) .w4Persist 5 (by change 5 < 32; decide) hvP5 had0' s6 pc6 core6.w3.reg29 core6.realizes hacc
  obtain ⟨s8, k8, pc8, hr8, cf8, r8⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_DONE; omega)
    .x7 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ7 had1' s7 pc7
    ((r7 .x29 (by decide)).trans core6.w3.reg29) hr7 hacc
  obtain ⟨s9, k9, pc9, m9, r9_8, r9⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_DONE; omega)
    .x8 (by decide) esc.mDetMin (by have := pp.hmDetMin_le; omega) ad2 s8 pc8
  obtain ⟨s10, bs10, k10, hbs10, pc10, m10, r10⟩ := ex_sltu_beq_jal (regions := regs4)
    (by unfold IDX_W4_PREP_ARGMIN_DONE; omega) (by unfold IDX_W4_DONE_EXIT; omega)
    .x7 .x8 (codeSlice_head ad3) (codeSlice_head (codeSlice_tail ad3))
    (codeSlice_head (codeSlice_tail (codeSlice_tail ad3))) s9 pc9
  have h9_7 : s9.getReg .x7 = BitVec.ofNat 64 mStar := (r9 .x7 (by decide)).trans ((r8 .x7 (by decide)).trans ((r7 .x7 (by decide)).trans h6_7))
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans core6.w3.reg29)))
  have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k :=
    (r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans core6.w3.reg30)))
  have hcf10_6 : ControlFrame s6 s10 (bkzHeap p k a b) := fun slot hsl =>
    (congrFun (m10.trans m9) _).trans ((cf8 slot hsl).trans (cf7 slot hsl))
  have core10 := core6.of_w4_step h10_29 h10_30 hcf10_6 (hr8.of_mem_eq (m10.trans m9))
  have hcTo10 := ((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10
  have hcap_base : (k + 1) * 500 + (k - 1) * 28 + 100 ≤ w4PrepCapFull w4 maxDim := by
    unfold w4PrepCapFull; omega
  by_cases hshort : mStar < esc.mDetMin
  · left
    have hlt_s : (s9.getReg .x7).toNat < (s9.getReg .x8).toNat := by
      have := pp.hmDetMin_le
      rw [h9_7, r9_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hshort
    rw [ite_eq_left hlt_s] at pc10
    exact ⟨mStar, hm1, hmk, s10, _, _, _, hshort, hcTo10, by omega, by omega, pc10, core10, hdetRatio⟩
  · right
    have hnot_s : ¬ (s9.getReg .x7).toNat < (s9.getReg .x8).toNat := by
      have := pp.hmDetMin_le
      rw [h9_7, r9_8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hshort
    rw [ite_eq_right hnot_s] at pc10
    -- 4. Finish `PREP_ARGMIN_DONE` (`x8 := 2^40`, `x5 := 0`) + `PREP_DIFF_LOOP`
    obtain ⟨s11, k11, pc11, m11, r11_8, r11⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_DONE; omega) .x8 .x0 (by decide) 1 (codeSlice_head ad4) s10 pc10
    obtain ⟨s12, k12, pc12, m12, r12_8, r12⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_DONE; omega) .x8 .x8 (by decide) 40#6 (codeSlice_head ad5) s11 pc11
    obtain ⟨s13, k13, pc13, m13, r13_5, r13⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_PREP_ARGMIN_DONE; omega) .x5 .x0 (by decide) 0 (codeSlice_head ad6) s12 pc12
    have hm1310 : s13.mem = s10.mem := m13.trans (m12.trans m11)
    have core13 := core10.of_w4_step
      ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans h10_29)))
      ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans h10_30)))
      (CellControl64.of_memory hm1310) (core10.realizes.of_mem_eq hm1310)
    have hL_diff : ∀ i < k, L i < L (i + 1) + 2 ^ 39 := fun i hi =>
      lll_diff_no_underflow hind hlll hk1024 L (fun r hr => ⟨(hL2 r hr).2.2.1, (hL2 r hr).2.2.2⟩) i hi
    set W : Nat → Nat := fun i => 2 ^ 40 + L (i + 1) - L i
    have hW_lo : ∀ u < mStar, 2 ^ 38 ≤ W u := fun u hu => by have := hL_diff u (by omega); dsimp [W]; omega
    have hW_hi : ∀ u < mStar, W u < 2 ^ 47 := fun u hu => by have := (hL2 (u + 1) (by omega)).2.1; dsimp [W]; omega
    obtain ⟨s14, st14, cy14, w4W14, k14, hst14, hcy14, pc14, h14_7, core14, hWoth14, hDiff14⟩ :=
      prep_diff_loop_at hs hk1 hkp hp mStar hm1 hmk L (fun r hr => (hL2 r hr).2.1) hL_diff mStar 0 s13
        live w3Live w4Live cells w3Cells w4Cells words w3Words _ (Nat.zero_add _)
        (by simpa only [IDX_W4_PREP_ARGMIN_DONE, IDX_W4_PREP_DIFF_LOOP] using pc13)
        (by rw [r13_5, MachineState.getReg_x0]; decide)
        ((r13 .x7 (by decide)).trans ((r12 .x7 (by decide)).trans ((r11 .x7 (by decide)).trans ((r10 .x7 (by decide)).trans h9_7))))
        (by rw [r13 .x8 (by decide), r12_8, r11_8, MachineState.getReg_x0]; decide)
        core13 (fun _ h => by omega)
        (fun u _ hu2 => by simp [(hL2 u (by omega)).1])
    -- 5. `PREP_DIFF_DONE` (`x6 := bBits`) + `PREP_GP_OUTER`
    have hdd := sl.seg_PREP_DIFF_DONE; unfold segW4_PREP_DIFF_DONE at hdd
    obtain ⟨dd0, _⟩ := codeSlice_w4Seq_cons hdd
    obtain ⟨s15, k15, pc15, m15, r15_6, r15⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_PREP_DIFF_DONE; omega)
      .x6 (by decide) w4.bBits (by have := pp.hbBits_le; omega) dd0 s14 pc14
    have core15 := core14.of_w4_step ((r15 .x29 (by decide)).trans core14.w3.reg29) ((r15 .x30 (by decide)).trans core14.w3.reg30)
      (CellControl64.of_memory m15) (core14.realizes.of_mem_eq m15)
    obtain ⟨pOut, s16, st16, w4W16, hsumP, hinvP, k16, hst16, pc16, h16_7, core16, hWoth16, hPOut⟩ :=
      prep_gp_outer_at hs pp hkp hp mStar hm1 hmk W hW_lo hW_hi w4.bBits (fun _ => 0) s15
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4W14
        (by simp) (fun _ _ h => by omega) (by simpa only [IDX_W4_PREP_DIFF_DONE, IDX_W4_PREP_GP_OUTER] using pc15)
        r15_6 ((r15 .x7 (by decide)).trans h14_7) core15
        (fun u => ⟨(hDiff14 u.val u.isLt).1, (hDiff14 u.val u.isLt).2.1⟩)
    -- 6. `PREP_GP_DONE` (`x6 := eBits`) + `PREP_GE_OUTER`
    have hpd := sl.seg_PREP_GP_DONE; unfold segW4_PREP_GP_DONE at hpd
    obtain ⟨pd0, _⟩ := codeSlice_w4Seq_cons hpd
    obtain ⟨s17, k17, pc17, m17, r17_6, r17⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_PREP_GP_DONE; omega)
      .x6 (by decide) w4.eBits (by have := pp.heBits_le; omega) pd0 s16 pc16
    have core17 := core16.of_w4_step ((r17 .x29 (by decide)).trans core16.w3.reg29) ((r17 .x30 (by decide)).trans core16.w3.reg30)
      (CellControl64.of_memory m17) (core16.realizes.of_mem_eq m17)
    obtain ⟨eOut, s18, st18, w4W18, hsumE, hinvE, k18, hst18, pc18, core18, hWoth18, hEOut⟩ :=
      prep_ge_outer_at hs pp hkp hp mStar hm1 hmk W hW_hi w4.eBits (fun _ => 0) s17
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4W16
        (by simp) (fun _ _ h => by omega) (by simpa only [IDX_W4_PREP_GP_DONE, IDX_W4_PREP_GE_OUTER] using pc17)
        r17_6 ((r17 .x7 (by decide)).trans h16_7) core17
        (fun u => ⟨(hWoth16 ⟨.w4LogW, u.val⟩ (fun h => by cases h)).trans (hDiff14 u.val u.isLt).1,
          (hWoth16 ⟨.w4E, u.val⟩ (fun h => by cases h)).trans (hDiff14 u.val u.isLt).2.2⟩)
    -- 7. `PREP_GE_DONE / HALF_*` + `PREP_MU_J_LOOP`
    obtain ⟨s19, st19, w4L19, w4C19, w4W19, k19, hst19, pc19, core19, h14L, h14V, h15L, h15V, hWoth19, hZ1_19⟩ :=
      prep_half_at hs pp hkp hp core18 pc18
    have hZ7_19 : w4W19 ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar := by
      rw [hWoth19 ⟨.w4ZRaw, 7⟩ (by decide), hWoth18 ⟨.w4ZRaw, 7⟩ (by decide),
        hWoth16 ⟨.w4ZRaw, 7⟩ (by decide), hWoth14 ⟨.w4ZRaw, 7⟩ (by decide) (by decide) (by decide)]
      simp [r7 .x7 (by decide), h6_7]
    obtain ⟨s20, st20, cy20, cells20, w4L20, w4C20, w4W20, k20, hst20, hcy20, pc20, core20, hWoth20, hCoth20, hMu20⟩ :=
      prep_mu_j_loop_at hs pp hk1 hkp hp hinput mStar hm1 hmk (mStar - 1) 1 s19
        live w3Live w4L19 cells w3Cells w4C19 words w3Words w4W19 (by omega) le_rfl pc19 core19
        hZ1_19 hZ7_19 (fun _ _ h1 h2 => by omega)
    -- Assemble analytic `W4PrepState`
    have hWerr : ∀ i : Fin mStar,
        |(((W i.val : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536)) - Real.log (gsoNormR bMat i.val)| ≤
          2 * Real.log 2 / 65536 :=
      w4_diff_log_bounds hind hmk L W (fun r hr => ⟨(hL2 r hr).2.2.1, (hL2 r hr).2.2.2⟩) (fun u hu => by
        have hdl := hL_diff u (by omega); dsimp only [W]
        rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring)
    have hWge : ∀ i : Fin mStar, 131072 * pOut i ≤ W i.val := fun i => by
      have h1 : pOut i ≤ ∑ u : Fin mStar, pOut u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := pp.hbBits_le; have := hW_lo i.val i.isLt; omega
    have hGP := w4_greedyP_water_level hm1 hmk W pOut hWerr hWge hinvP
    have hGE := w4_greedyE_water_level hm1 hmk W eOut hWerr hinvE
    have hKeepP : ∀ w : W4Word, w.kind = .w4Persist ∨ w.kind = .w4P ∨ w.kind = .w4E ∨ w = ⟨.w4ZRaw, 7⟩ →
        w4W20 w = w4W18 w := fun w hw => by
      have hne0 : w ≠ ⟨.w4ZRaw, 0⟩ := by rcases hw with h | h | h | rfl <;> intro heq <;> cases heq <;> cases h
      have hne1 : w ≠ ⟨.w4ZRaw, 1⟩ := by rcases hw with h | h | h | rfl <;> intro heq <;> cases heq <;> cases h
      exact (hWoth20 w hne0 hne1).trans (hWoth19 w hne1)
    have hP5_eq : w4W20 ⟨.w4Persist, 5⟩ = BitVec.ofNat 64 mStar := by
      rw [hKeepP _ (Or.inl rfl), hWoth18 _ (by decide), hWoth16 _ (by decide), hWoth14 _ (by decide) (by decide) (by decide)]
      simp [h6_7]
    have hZ7_eq : w4W20 ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar :=
      (hWoth20 _ (by decide) (by decide)).trans hZ7_19
    let muInt : Fin mStar → Fin mStar → Int := fun j i =>
      (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ *
        (2 : Int) ^ (32 * w4.wMuDigits)).fdiv (Hex.GramSchmidt.Int.gramDet bMat (i.val + 1) (by omega) : Int)
    have hPrepSt : W4PrepState w4 esc bMat mStar hm1 hmk w4L20 w4C20 w4W20 pOut eOut muInt :=
      { hmDet := by omega
        mPersist := hP5_eq
        mZRaw := hZ7_eq
        hsumP := hsumP
        hsumE := hsumE
        w4P_eq := fun i => (hKeepP _ (Or.inr (Or.inl rfl))).trans ((hWoth18 _ (fun h => by cases h)).trans (hPOut i))
        w4E_eq := fun i => (hKeepP _ (Or.inr (Or.inr (Or.inl rfl)))).trans (hEOut i)
        work14_l := (hCoth20 ⟨.w4Work, 14⟩ (by decide)).1 h14L
        work14_v := (hCoth20 ⟨.w4Work, 14⟩ (by decide)).2.trans h14V
        work15_l := (hCoth20 ⟨.w4Work, 15⟩ (by decide)).1 h15L
        work15_v := (hCoth20 ⟨.w4Work, 15⟩ (by decide)).2.trans h15V
        muLive := fun i j hij => (hMu20 i.val j.val hij j.isLt).1
        muVal := fun i j hij => (hMu20 i.val j.val hij j.isLt).2
        muAbsLe := fun i j hij => (w4_muTilde_bounds hind hlll w4.wMuDigits pp.hwMu1 i.val j.val hij (by omega)).1
        muErr := fun i j hij => (w4_muTilde_bounds hind hlll w4.wMuDigits pp.hwMu1 i.val j.val hij (by omega)).2
        prefSlack := hpref
        detRatio := hdetRatio
        greedyP := hGP
        greedyE := hGE }
    have hcAll := (((((((((hcTo10.trans k11).trans k12).trans k13).trans k14).trans k15).trans k16).trans k17).trans k18).trans k19).trans k20
    have hcap_all : ∀ sA, sA ≤ (k + 1) * 500 + (k - 1) * 28 + mStar * 65 + w4.bBits * (mStar * 34 + 62) +
        w4.eBits * (mStar * 35 + 64) + 7 * w4.wMuDigits +
        (mStar - 1) * (mStar * (w4FloorUpper w4.wMuDigits + 12 * 35137 + 16 * w4.wMuDigits + 260) + 80) + 300 →
        sA ≤ w4PrepCapFull w4 maxDim := fun sA hsA => by
      unfold w4PrepCapFull
      set rc := w4FloorUpper w4.wMuDigits + 12 * 35137 + 16 * w4.wMuDigits + 260
      have h1 : mStar * rc ≤ maxDim * rc := Nat.mul_le_mul_right rc (by omega)
      have h2 : (mStar - 1) * (mStar * rc + 80) ≤ maxDim * (maxDim * rc + 80) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : maxDim * (maxDim * rc + 80) ≤
          maxDim * maxDim * (w4FloorUpper w4.wMuDigits + 12 * 35137 + 16 * w4.wMuDigits + 300) + maxDim * 80 := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by dsimp only [rc]; omega)) _
      have h4 : w4.bBits * (mStar * 34 + 62) + w4.eBits * (mStar * 35 + 64) ≤ (w4.bBits + w4.eBits) * (maxDim * 38 + 70) := by
        have hb1 : mStar * 34 + 62 ≤ maxDim * 38 + 70 := by omega
        have he1 : mStar * 35 + 64 ≤ maxDim * 38 + 70 := by omega
        have hba := Nat.mul_le_mul_left w4.bBits hb1
        have hea := Nat.mul_le_mul_left w4.eBits he1
        rw [Nat.add_mul]; omega
      have h5 : 7 * w4.wMuDigits ≤ 500 := by have := pp.hwMu_le; omega
      have h6 : (k + 1) * 500 + (k - 1) * 28 + mStar * 65 + maxDim * 80 + 500 + 300 ≤ maxDim * 700 + 2000 := by omega
      omega
    exact ⟨mStar, hm1, hmk, s20, _, _, cells20, w4L20, w4C20, w4W20, pOut, eOut, muInt, hcAll, hcap_all _ (by omega), hcap_all _ (by omega), pc20, core20, hPrepSt⟩

end HermiteSVP.W4.ExecutionPrep

#print axioms HermiteSVP.W4.ExecutionPrep.w4_argmin_analytic
#print axioms HermiteSVP.W4.ExecutionPrep.w4_greedyP_water_level
#print axioms HermiteSVP.W4.ExecutionPrep.w4_greedyE_water_level
#print axioms HermiteSVP.W4.ExecutionPrep.w4_muTilde_bounds
#print axioms HermiteSVP.W4.ExecutionPrep.blkW4_prep_at
