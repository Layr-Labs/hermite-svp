import Submission.W4.W4ExecutionBabaiPart2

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

private theorem babai_shl_z_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (hwcap : w4.wMuDigits ≤ w4.w4WorkCap) (hw60 : w4.wMuDigits < 2 ^ 60) :
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 3⟩
    ∀ (rem d : Nat) (s : State),
      d + rem = w4.wMuDigits →
      s.pc = pcAt IDX_W4_BABAI_SHL_Z →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits →
      s.getReg .x9 = BitVec.ofNat 64 d →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 7 + 2 ∧
        t.pc = pcAt IDX_W4_BABAI_SHL_C_INIT ∧
        (∀ u, d ≤ u → u < w4.wMuDigits → t.getMem (atOffset (dstC.pointer w4 heap) u) = 0#64) ∧
        (∀ addr, (∀ u, d ≤ u → u < w4.wMuDigits → addr ≠ atOffset (dstC.pointer w4 heap) u) →
          t.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x9, .x10] → t.getReg r = s.getReg r) := by
  intro dstC rem
  have hseg := (w4Segs_BABAI_SUB w4 esc hw3).seg_BABAI_SHL_Z; unfold segW4_BABAI_SHL_Z at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5
  induction rem with
  | zero =>
    intro d s hsum hpc h20 h7 h9
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_SHL_Z; omega) (by unfold IDX_W4_BABAI_SHL_C_INIT; omega)
      .x9 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnot : ¬ (s.getReg .x9).toNat < (s.getReg .x7).toNat := by
      rw [h9, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc1
    exact ⟨s1, bs1, k1, by omega, pc1, fun _ h1 h2 => by omega, fun addr _ => congrFun m1 addr, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro d s hsum hpc h20 h7 h9
    have hdlt : d < w4.wMuDigits := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_SHL_Z; omega) (by unfold IDX_W4_BABAI_SHL_C_INIT; omega)
      .x9 .x7 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x9).toNat < (s.getReg .x7).toNat := by
      rw [h9, h7, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hdlt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_10, r2⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_SHL_Z; omega) .x10 .x9 (by decide) 3#6 (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_10, r3⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_SHL_Z; omega) .x10 .x20 .x10 (by decide) (codeSlice_head c2) s2 pc2
    have h3_10 : s3.getReg .x10 = atOffset (dstC.pointer w4 heap) d := by
      rw [r3_10, r2 .x20 (by decide), r1 .x20, h20, r2_10, r1 .x9, h9, atOffset_add_shl3 _ (by omega)]
    have haddr : s3.getReg .x10 + signExtend12 0 = atOffset (dstC.pointer w4 heap) d := by
      rw [h3_10, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨s4, k4, pc4, m4_eq, m4_oth, r4⟩ := ex_store_mem (regions := regions) (by unfold IDX_W4_BABAI_SHL_Z; omega) .x10 .x0 0 (codeSlice_head c3) s3 pc3
      (by rw [haddr]; exact acc.w4AnyCell_digit dstC (by change 3 < 16; decide) d (by change d < w4.w4WorkCap; omega))
    obtain ⟨s5, k5, pc5, m5, r5_9, r5⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_SHL_Z; omega) .x9 .x9 (by decide) 1 (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_BABAI_SHL_Z; omega) (by unfold IDX_W4_BABAI_SHL_Z; omega) (codeSlice_head c5) s5 pc5
    have hpres6 : ∀ r, r ∉ [.x9, .x10] → s6.getReg r = s.getReg r := fun r hr =>
      (r6 r).trans ((r5 r (fun h => hr (by simp [h]))).trans ((r4 r).trans ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r)))))
    obtain ⟨t, stR, cR, hstR, pcR, hZ, hOth, rR⟩ :=
      ih (d + 1) s6 (by omega) pc6 ((hpres6 .x20 (by decide)).trans h20) ((hpres6 .x7 (by decide)).trans h7)
        (by rw [r6 .x9, r5_9, r4 .x9, r3 .x9 (by decide), r2 .x9 (by decide), r1 .x9, h9, bv_add_one])
    have hm64 : s6.mem = s4.mem := m6.trans m5
    have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
    refine ⟨t, _, (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans cR, by omega, pcR, ?_, ?_, fun r hr => (rR r hr).trans (hpres6 r hr)⟩
    · intro u hu1 hu2
      by_cases hud : u = d
      · subst hud
        rw [hOth _ (fun v hv1 hv2 => w4Work_limb_ne 3 (by decide) acc.space (by omega) (by omega) (by omega)),
          show s6.getMem _ = s4.getMem _ from congrFun hm64 _, ← haddr, m4_eq, MachineState.getReg_x0]
      · exact hZ u (by omega) hu2
    · intro addr had
      rw [hOth addr (fun u hu1 hu2 => had u (by omega) hu2), show s6.getMem addr = s4.getMem addr from congrFun hm64 _,
        m4_oth addr (by rw [haddr]; exact had d le_rfl hdlt), show s3.getMem addr = s.getMem addr from congrFun hm30 _]

private theorem babai_shl_c_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (lenU : Nat) (hcap : lenU + w4.wMuDigits ≤ w4.w4WorkCap) (h60 : lenU + w4.wMuDigits < 2 ^ 60) :
    let srcC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 2⟩
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 3⟩
    ∀ (rem d : Nat) (s : State),
      d + rem = lenU →
      s.pc = pcAt IDX_W4_BABAI_SHL_C →
      s.getReg .x18 = srcC.pointer w4 heap →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x5 = BitVec.ofNat 64 lenU →
      s.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits →
      s.getReg .x9 = BitVec.ofNat 64 d →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 11 + 2 ∧
        t.pc = pcAt IDX_W4_BABAI_REM_SUB ∧
        (∀ u, d ≤ u → u < lenU → t.getMem (atOffset (dstC.pointer w4 heap) (u + w4.wMuDigits)) =
          s.getMem (atOffset (srcC.pointer w4 heap) u)) ∧
        (∀ addr, (∀ u, d ≤ u → u < lenU → addr ≠ atOffset (dstC.pointer w4 heap) (u + w4.wMuDigits)) →
          t.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x9, .x10, .x11, .x12] → t.getReg r = s.getReg r) := by
  intro srcC dstC rem
  have hseg := (w4Segs_BABAI_SUB w4 esc hw3).seg_BABAI_SHL_C; unfold segW4_BABAI_SHL_C at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have hsrc_ne_dst : ∀ a b, a < w4.w4WorkCap → b < w4.w4WorkCap →
      atOffset (srcC.pointer w4 heap) a ≠ atOffset (dstC.pointer w4 heap) b := fun a b ha hb => by
    rw [srcC.word_digit, dstC.word_digit]
    exact srcC.words_apart w4 heap dstC (by change 2 < 16; decide) (by change 3 < 16; decide)
      (by decide) acc.space (a + 2) (b + 2) (by change a + 2 < w4.w4WorkCap + 2; omega) (by change b + 2 < w4.w4WorkCap + 2; omega)
  induction rem with
  | zero =>
    intro d s hsum hpc h18 h20 h5 h7 h9
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_SHL_C; omega) (by unfold IDX_W4_BABAI_REM_SUB; omega)
      .x9 .x5 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnot : ¬ (s.getReg .x9).toNat < (s.getReg .x5).toNat := by
      rw [h9, h5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc1
    exact ⟨s1, bs1, k1, by omega, pc1, fun _ h1 h2 => by omega, fun addr _ => congrFun m1 addr, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro d s hsum hpc h18 h20 h5 h7 h9
    have hdlt : d < lenU := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_SHL_C; omega) (by unfold IDX_W4_BABAI_REM_SUB; omega)
      .x9 .x5 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x9).toNat < (s.getReg .x5).toNat := by
      rw [h9, h5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hdlt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_10, r2⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) .x10 .x9 (by decide) 3#6 (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_11, r3⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) .x11 .x18 .x10 (by decide) (codeSlice_head c2) s2 pc2
    have h3_11 : s3.getReg .x11 = atOffset (srcC.pointer w4 heap) d := by
      rw [r3_11, r2 .x18 (by decide), r1 .x18, h18, r2_10, r1 .x9, h9, atOffset_add_shl3 _ (by omega)]
    have haddr3 : s3.getReg .x11 + signExtend12 0 = atOffset (srcC.pointer w4 heap) d := by
      rw [h3_11, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨s4, k4, pc4, m4, r4_12, r4⟩ := ex_load_mem (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) .x12 .x11 (by decide) 0 (codeSlice_head c3) s3 pc3
      (by rw [haddr3]; exact acc.w4AnyCell_digit srcC (by change 2 < 16; decide) d (by change d < w4.w4WorkCap; omega))
    obtain ⟨s5, k5, pc5, m5, r5_11, r5⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) .x11 .x9 .x7 (by decide) (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6_11, r6⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) .x11 .x11 (by decide) 3#6 (codeSlice_head c5) s5 pc5
    obtain ⟨s7, k7, pc7, m7, r7_11, r7⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) .x11 .x20 .x11 (by decide) (codeSlice_head c6) s6 pc6
    have h7_11 : s7.getReg .x11 = atOffset (dstC.pointer w4 heap) (d + w4.wMuDigits) := by
      rw [r7_11, r6 .x20 (by decide), r5 .x20 (by decide), r4 .x20 (by decide), r3 .x20 (by decide), r2 .x20 (by decide), r1 .x20, h20,
        r6_11, r5_11, r4 .x9 (by decide), r3 .x9 (by decide), r2 .x9 (by decide), r1 .x9, h9,
        r4 .x7 (by decide), r3 .x7 (by decide), r2 .x7 (by decide), r1 .x7, h7, ← BitVec.ofNat_add, atOffset_add_shl3 _ (by omega)]
    have haddr7 : s7.getReg .x11 + signExtend12 0 = atOffset (dstC.pointer w4 heap) (d + w4.wMuDigits) := by
      rw [h7_11, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨s8, k8, pc8, m8_eq, m8_oth, r8⟩ := ex_store_mem (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) .x11 .x12 0 (codeSlice_head c7) s7 pc7
      (by rw [haddr7]; exact acc.w4AnyCell_digit dstC (by change 3 < 16; decide) (d + w4.wMuDigits) (by change d + w4.wMuDigits < w4.w4WorkCap; omega))
    obtain ⟨s9, k9, pc9, m9, r9_9, r9⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) .x9 .x9 (by decide) 1 (codeSlice_head c8) s8 pc8
    obtain ⟨s10, k10, pc10, m10, r10⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_BABAI_SHL_C; omega) (by unfold IDX_W4_BABAI_SHL_C; omega) (codeSlice_head c9) s9 pc9
    have hpres10 : ∀ r, r ∉ [.x9, .x10, .x11, .x12] → s10.getReg r = s.getReg r := fun r hr =>
      (r10 r).trans ((r9 r (fun h => hr (by simp [h]))).trans ((r8 r).trans ((r7 r (fun h => hr (by simp [h]))).trans
        ((r6 r (fun h => hr (by simp [h]))).trans ((r5 r (fun h => hr (by simp [h]))).trans ((r4 r (fun h => hr (by simp [h]))).trans
          ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r)))))))))
    have hm108 : s10.mem = s8.mem := m10.trans m9
    have hm70 : s7.mem = s.mem := m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))
    obtain ⟨t, stR, cR, hstR, pcR, hCpy, hOth, rR⟩ :=
      ih (d + 1) s10 (by omega) pc10 ((hpres10 .x18 (by decide)).trans h18) ((hpres10 .x20 (by decide)).trans h20)
        ((hpres10 .x5 (by decide)).trans h5) ((hpres10 .x7 (by decide)).trans h7)
        (by rw [r10 .x9, r9_9, r8 .x9, r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide), r2 .x9 (by decide), r1 .x9, h9, bv_add_one])
    refine ⟨t, _, (((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans cR,
      by omega, pcR, ?_, ?_, fun r hr => (rR r hr).trans (hpres10 r hr)⟩
    · intro u hu1 hu2
      by_cases hud : u = d
      · subst hud
        rw [hOth _ (fun v hv1 hv2 => w4Work_limb_ne 3 (by decide) acc.space (by omega) (by omega) (by omega)),
          show s10.getMem _ = s8.getMem _ from congrFun hm108 _, ← haddr7, m8_eq,
          r7 .x12 (by decide), r6 .x12 (by decide), r5 .x12 (by decide), r4_12, haddr3, show s3.getMem _ = s.getMem _ from congrFun (m3.trans (m2.trans m1)) _]
      · rw [hCpy u (by omega) hu2, show s10.getMem _ = s8.getMem _ from congrFun hm108 _,
          m8_oth _ (by rw [haddr7]; exact hsrc_ne_dst u (d + w4.wMuDigits) (by omega) (by omega)),
          show s7.getMem _ = s.getMem _ from congrFun hm70 _]
    · intro addr had
      rw [hOth addr (fun u hu1 hu2 => had u (by omega) hu2), show s10.getMem addr = s8.getMem addr from congrFun hm108 _,
        m8_oth addr (by rw [haddr7]; exact had d le_rfl hdlt), show s7.getMem addr = s.getMem addr from congrFun hm70 _]

private theorem babai_pack_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (pAlloc cell : Fin mStar → Nat) (i : Fin mStar) (hsumP : (∑ u : Fin mStar, pAlloc u) = w4.bBits)
    (remVal : Nat) (hrem_lt : remVal < 2 ^ (32 * w4.wMuDigits))
    (hrem_bits : ∀ t < pAlloc i, ((remVal >>> (32 * w4.wMuDigits - 1 - t)) &&& 1) =
      ((cell i) >>> (pAlloc i - 1 - t)) &&& 1) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let w4C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 4⟩
    let keyWord : Nat → Fin 5 → Word := fun t u =>
      BitVec.ofNat 64 (∑ b ∈ Finset.range 64,
        if 64 * u.val + b < packStart pAlloc i.val + t then packKeyBit pAlloc cell (64 * u.val + b) * 2 ^ b else 0)
    ∀ (rem t : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      t + rem = pAlloc i →
      s.pc = pcAt IDX_W4_BABAI_PACK_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      w4Live ⟨.w4Work, 4⟩ → w4Cells ⟨.w4Work, 4⟩ = (remVal : Int) →
      s.getReg .x18 = w4C.pointer w4 (bkzHeap p k a b) →
      s.getReg .x6 = BitVec.ofNat 64 (pAlloc i) →
      s.getReg .x7 = BitVec.ofNat 64 (Digit32Cell.usedLength s (w4C.pointer w4 (bkzHeap p k a b))) →
      s.getReg .x8 = BitVec.ofNat 64 (32 * w4.wMuDigits) →
      s.getReg .x9 = BitVec.ofNat 64 (packStart pAlloc i.val) →
      s.getReg .x10 = BitVec.ofNat 64 t →
      (∀ u : Fin 5, w4Words ⟨.w4QueryBuf, u.val⟩ = keyWord t u) →
      ∃ tSt st w4Words',
        Cps (w4Image w4 esc) regs4 s tSt st st ∧ st ≤ rem * 48 + 2 ∧
        tSt.pc = pcAt IDX_W4_BABAI_PACK_DONE ∧
        tSt.getReg .x6 = BitVec.ofNat 64 (pAlloc i) ∧
        tSt.getReg .x9 = BitVec.ofNat 64 (packStart pAlloc i.val) ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat tSt
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        (∀ w : W4Word, (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4Words' w = w4Words w) ∧
        (∀ u : Fin 5, w4Words' ⟨.w4QueryBuf, u.val⟩ = keyWord (pAlloc i) u) := by
  intro regs4 w4C keyWord rem
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hmu1 := pp.hwMu1; have hmu64 := pp.hwMu_le; have hcapGe := bp.hwWorkCap_ge
  have hvQb := hs.w4Region_base_lt_44 .w4QueryBuf
  have hpart := (start_partition pAlloc).1 i
  change packStart pAlloc i.val + pAlloc i ≤ ∑ u : Fin mStar, pAlloc u at hpart
  have hb320 := pp.hbBits_le
  have hpi_le_mu : pAlloc i ≤ 32 * w4.wMuDigits := by have := bp.hbBits_le_mu; omega
  have sl := w4Segs_BABAI_SUB w4 esc hw3
  have hseg := sl.seg_BABAI_PACK_LOOP; unfold segW4_BABAI_PACK_LOOP at hseg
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
  obtain ⟨c20, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c21, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, len_w4SdArr, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21
  have hnseg := sl.seg_BABAI_PACK_NEXT; unfold segW4_BABAI_PACK_NEXT at hnseg
  obtain ⟨n0, h⟩ := codeSlice_w4Seq_cons hnseg; obtain ⟨n1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at n1
  have hc16' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_PACK_LOOP + (0 + (1 + (1 + (1 + (1 + (1 + (0 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0 + (1 + (1 + (1 + 1)))))))))))))))))))))) (w4LdArr .x15 .x12 (W4WordKind.w4QueryBuf.toRegion.base w4)) := c16
  have hc21' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_PACK_LOOP + (0 + (1 + (1 + (1 + (1 + (1 + (0 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0 + (1 + (1 + (1 + (1 + (11 + (1 + (1 + (1 + 1))))))))))))))))))))))))))) (w4SdArr .x15 .x12 (W4WordKind.w4QueryBuf.toRegion.base w4)) := c21
  induction rem with
  | zero =>
    intro t s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core _ _ _ h6 _ _ h9 h10 hKey
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_BABAI_PACK_LOOP; omega) (by unfold IDX_W4_BABAI_PACK_DONE; omega)
      .x10 .x6 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnot : ¬ (s.getReg .x10).toNat < (s.getReg .x6).toNat := by
      rw [h10, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc1
    have htp : t = pAlloc i := by omega
    subst htp
    exact ⟨s1, bs1, w4Words, k1, by omega, pc1, (r1 .x6).trans h6, (r1 .x9).trans h9,
      core.of_w4_step ((r1 .x29).trans core.w3.reg29) ((r1 .x30).trans core.w3.reg30)
        (CellControl64.of_memory m1) (core.realizes.of_mem_eq m1), fun _ _ => rfl, hKey⟩
  | succ rem' ih =>
    intro t s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc core hW4L hW4V h18 h6 h7 h8 h9 h10 hKey
    have htlt : t < pAlloc i := by omega
    have hvc4 : Digit32Cell.Valid s (w4C.pointer w4 (bkzHeap p k a b)) (w4C.capacity w4) ∧
        Digit32Cell.value s (w4C.pointer w4 (bkzHeap p k a b)) = w4Cells ⟨.w4Work, 4⟩ :=
      core.realizes.w4CellValid ⟨.w4Work, 4⟩ (by change 4 < 16; decide) hW4L
    set lenR := Digit32Cell.usedLength s (w4C.pointer w4 (bkzHeap p k a b))
    have hlenR_le : lenR ≤ w4.wMuDigits := by
      apply digit32Cell_usedLength_le_of_abs_lt hvc4.1 hmu1
      rw [hvc4.2, hW4V, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hrem_lt
    have hwsR_val : Digit32.value (Digit32Cell.words s (w4C.pointer w4 (bkzHeap p k a b))) = remVal := by
      have hv := hvc4.2.trans hW4V
      unfold Digit32Cell.value Digit32Cell.signedValue at hv
      split_ifs at hv with hsgn
      · have hnn1 : (0 : Int) ≤ (Digit32.value (Digit32Cell.words s (w4C.pointer w4 (bkzHeap p k a b))) : Int) := Int.natCast_nonneg _
        have hnn2 : (0 : Int) ≤ (remVal : Int) := Int.natCast_nonneg _
        have h0 : Digit32.value (Digit32Cell.words s (w4C.pointer w4 (bkzHeap p k a b))) = 0 ∧ remVal = 0 := by omega
        omega
      · exact_mod_cast hv
    set bitPos := 32 * w4.wMuDigits - 1 - t
    set targetBit := ((remVal >>> bitPos) &&& 1)
    have hbit_eq_pack : targetBit = packKeyBit pAlloc cell (packStart pAlloc i.val + t) := by
      rw [packKeyBit_at pAlloc cell i htlt]; exact hrem_bits t htlt
    have hbit_test : targetBit = if h : bitPos / 32 < lenR then (((Digit32Cell.words s (w4C.pointer w4 (bkzHeap p k a b)))[bitPos / 32]'(by unfold Digit32Cell.words; rw [LimbMemory.readWords_length]; exact h)).toNat >>> (bitPos % 32)) &&& 1 else 0 := by
      dsimp only [targetBit]; rw [← hwsR_val, digit32_value_testBit hvc4.1.digits bitPos]
      unfold Digit32Cell.words; simp only [LimbMemory.readWords_length]; rfl
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_BABAI_PACK_LOOP; omega) (by unfold IDX_W4_BABAI_PACK_DONE; omega)
      .x10 .x6 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x10).toNat < (s.getReg .x6).toNat := by
      rw [h10, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact htlt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_11, r2⟩ := ex_sub (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x11 .x8 .x10 (by decide) (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_11, r3⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x11 .x11 (by decide) (-1) (codeSlice_head c2) s2 pc2
    obtain ⟨s4, k4, pc4, m4, r4_12, r4⟩ := ex_srli (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x12 .x11 (by decide) 5#6 (codeSlice_head c3) s3 pc3
    obtain ⟨s5, bs5, k5, hbs5, pc5, m5, r5⟩ := ex_bltu_jal (regions := regs4)
      (by unfold IDX_W4_BABAI_PACK_LOOP; omega) (by unfold IDX_W4_BABAI_PACK_NEXT; omega)
      .x12 .x7 (codeSlice_head c4) (codeSlice_head (codeSlice_tail c4)) s4 pc4
    have h3_11 : s3.getReg .x11 = BitVec.ofNat 64 bitPos := by
      rw [r3_11, r2_11, r1 .x8, h8, r1 .x10, h10, bv_sub_ofNat (by omega) (by omega), bv_sub_one (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by dsimp only [bitPos]; omega)
    have h4_12 : s4.getReg .x12 = BitVec.ofNat 64 (bitPos / 32) := by rw [r4_12, h3_11, bv_shr5_eq (by dsimp only [bitPos]; omega)]
    have hm50 : s5.mem = s.mem := m5.trans (m4.trans (m3.trans (m2.trans m1)))
    have hpres5 : ∀ r, r ∉ [.x11, .x12] → s5.getReg r = s.getReg r := fun r hr =>
      (r5 r).trans ((r4 r (fun h => hr (by simp [h]))).trans ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r))))
    -- Advance from `s5` to `IDX_W4_BABAI_PACK_NEXT` updating `w4QueryBuf[0..4]` from `keyWord t` to `keyWord (t + 1)`!
    have hkey_zero_step : targetBit = 0 → ∀ u : Fin 5, keyWord t u = keyWord (t + 1) u := fun h0 u => by
      dsimp only [keyWord]; apply congrArg (BitVec.ofNat 64); apply Finset.sum_congr rfl; intro b hb
      have hb64 : b < 64 := Finset.mem_range.mp hb
      by_cases h1 : 64 * u.val + b < packStart pAlloc i.val + t
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · by_cases h2 : 64 * u.val + b = packStart pAlloc i.val + t
        · rw [ite_eq_right h1, ite_eq_left (by omega), h2, ← hbit_eq_pack, h0, Nat.zero_mul]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
    have hToNext : ∃ sA stA w4WA, Cps (w4Image w4 esc) regs4 s5 sA stA stA ∧ stA ≤ 39 ∧
        sA.pc = pcAt IDX_W4_BABAI_PACK_NEXT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat sA
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4WA ∧
        (∀ w : W4Word, (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4WA w = w4Words w) ∧
        (∀ u : Fin 5, w4WA ⟨.w4QueryBuf, u.val⟩ = keyWord (t + 1) u) ∧
        (∀ r, r ∉ [.x11, .x12, .x13, .x14, .x15, .x16, .x31] → sA.getReg r = s.getReg r) ∧
        Digit32Cell.usedLength sA (w4C.pointer w4 (bkzHeap p k a b)) = lenR := by
      by_cases hlimb : bitPos / 32 < lenR
      · have hlt_l : (s4.getReg .x12).toNat < (s4.getReg .x7).toNat := by
          rw [h4_12, r4 .x7 (by decide), r3 .x7 (by decide), r2 .x7 (by decide), r1 .x7, h7,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [bitPos]; omega), Nat.mod_eq_of_lt (by omega)]; exact hlimb
        rw [ite_eq_left hlt_l] at pc5
        obtain ⟨a1, ka1, pca1, ma1, ra1_13, ra1⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x13 .x12 (by decide) 3#6 (codeSlice_head c5) s5 pc5
        obtain ⟨a2, ka2, pca2, ma2, ra2_13, ra2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x13 .x18 .x13 (by decide) (codeSlice_head c6) a1 pca1
        have ha2_13 : a2.getReg .x13 = atOffset (w4C.pointer w4 (bkzHeap p k a b)) (bitPos / 32) := by
          rw [ra2_13, ra1 .x18 (by decide), hpres5 .x18 (by decide), h18, ra1_13, r5 .x12, h4_12, atOffset_add_shl3 _ (by dsimp only [bitPos]; omega)]
        have ha2_addr : a2.getReg .x13 + signExtend12 0 = atOffset (w4C.pointer w4 (bkzHeap p k a b)) (bitPos / 32) := by
          rw [ha2_13, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
        obtain ⟨a3, ka3, pca3, ma3, ra3_14, ra3⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x14 .x13 (by decide) 0 (codeSlice_head c7) a2 pca2
          (by rw [ha2_addr]; exact hacc.w4AnyCell_digit w4C (by change 4 < 16; decide) (bitPos / 32) (by change bitPos / 32 < w4.w4WorkCap; omega))
        obtain ⟨a4, ka4, pca4, ma4, ra4_13, ra4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x13 .x0 (by decide) 31 (codeSlice_head c8) a3 pca3
        obtain ⟨a5, ka5, pca5, ma5, ra5_13, ra5⟩ := ex_and (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x13 .x11 .x13 (by decide) (codeSlice_head c9) a4 pca4
        obtain ⟨a6, ka6, pca6, ma6, ra6_14, ra6⟩ := ex_srl (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x14 .x14 .x13 (by decide) (codeSlice_head c10) a5 pca5
        obtain ⟨a7, ka7, pca7, ma7, ra7_13, ra7⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x13 .x0 (by decide) 1 (codeSlice_head c11) a6 pca6
        obtain ⟨a8, ka8, pca8, ma8, ra8_14, ra8⟩ := ex_and (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x14 .x14 .x13 (by decide) (codeSlice_head c12) a7 pca7
        obtain ⟨a9, bs9, ka9, hbs9, pca9, ma9, ra9⟩ := ex_bne_jal (regions := regs4)
          (by unfold IDX_W4_BABAI_PACK_LOOP; omega) (by unfold IDX_W4_BABAI_PACK_NEXT; omega)
          .x14 .x0 (codeSlice_head c13) (codeSlice_head (codeSlice_tail c13)) a8 pca8
        have hma9 : a9.mem = s.mem := (ma9.trans (ma8.trans (ma7.trans (ma6.trans (ma5.trans (ma4.trans (ma3.trans (ma2.trans ma1)))))))).trans hm50
        have ha8_14 : a8.getReg .x14 = BitVec.ofNat 64 targetBit := by
          have ha3_14 : a3.getReg .x14 = (Digit32Cell.words s (w4C.pointer w4 (bkzHeap p k a b)))[bitPos / 32]'(by unfold Digit32Cell.words; rw [LimbMemory.readWords_length]; exact hlimb) := by
            rw [ra3_14, ha2_addr, show a2.getMem _ = s.getMem _ from congrFun ((ma2.trans ma1).trans hm50) _]
            exact (readWords_getElem_eq s (w4C.pointer w4 (bkzHeap p k a b)) lenR (bitPos / 32) hlimb).symm
          have ha5_13 : a5.getReg .x13 = BitVec.ofNat 64 (bitPos % 32) := by
            rw [ra5_13, ra4 .x11 (by decide), ra3 .x11 (by decide), ra2 .x11 (by decide), ra1 .x11 (by decide), r5 .x11, r4 .x11 (by decide), h3_11,
              ra4_13, MachineState.getReg_x0, show (0#64 : Word) + signExtend12 (31 : BitVec 12) = 31#64 by decide, bv_and31_eq (by dsimp only [bitPos]; omega)]
          rw [ra8_14, ra7 .x14 (by decide), ra6_14, ra5 .x14 (by decide), ra4 .x14 (by decide), ha3_14, ha5_13,
            ra7_13, MachineState.getReg_x0, show (0#64 : Word) + signExtend12 (1 : BitVec 12) = 1#64 by decide,
            bv_srl_and1_eq _ (by omega), hbit_test, dite_eq_left hlimb]
        have hpresA9 : ∀ r, r ∉ [.x11, .x12, .x13, .x14] → a9.getReg r = s.getReg r := fun r hr =>
          (ra9 r).trans ((ra8 r (fun h => hr (by simp [h]))).trans ((ra7 r (fun h => hr (by simp [h]))).trans ((ra6 r (fun h => hr (by simp [h]))).trans
            ((ra5 r (fun h => hr (by simp [h]))).trans ((ra4 r (fun h => hr (by simp [h]))).trans ((ra3 r (fun h => hr (by simp [h]))).trans
              ((ra2 r (fun h => hr (by simp [h]))).trans ((ra1 r (fun h => hr (by simp [h]))).trans (hpres5 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp)))))))))))
        have hka9 := (((((((ka1.trans ka2).trans ka3).trans ka4).trans ka5).trans ka6).trans ka7).trans ka8).trans ka9
        have hbit01 : targetBit ≤ 1 := Nat.and_le_right
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit01 with hbit0 | hbit1
        · have heq0 : a8.getReg .x14 = a8.getReg .x0 := by rw [ha8_14, hbit0, MachineState.getReg_x0]
          rw [ite_eq_right (not_not.mpr heq0)] at pca9
          refine ⟨a9, _, w4Words, hka9, by omega, pca9,
            core.of_w4_step ((hpresA9 .x29 (by decide)).trans core.w3.reg29) ((hpresA9 .x30 (by decide)).trans core.w3.reg30)
              (CellControl64.of_memory hma9) (core.realizes.of_mem_eq hma9),
            fun _ _ => rfl, fun u => (hKey u).trans (hkey_zero_step hbit0 u),
            fun r hr => hpresA9 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)),
            by unfold Digit32Cell.usedLength; rw [show a9.getMem _ = s.getMem _ from congrFun hma9 _]; rfl⟩
        · have hne0 : a8.getReg .x14 ≠ a8.getReg .x0 := by rw [ha8_14, hbit1, MachineState.getReg_x0]; decide
          rw [ite_eq_left hne0] at pca9
          set pos := packStart pAlloc i.val + t
          have hpos320 : pos < 320 := by dsimp only [pos]; omega
          have hw5 : pos / 64 < 5 := by omega
          obtain ⟨b1, kb1, pcb1, mb1, rb1_11, rb1⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x11 .x9 .x10 (by decide) (codeSlice_head c14) a9 pca9
          obtain ⟨b2, kb2, pcb2, mb2, rb2_12, rb2⟩ := ex_srli (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x12 .x11 (by decide) 6#6 (codeSlice_head c15) b1 pcb1
          have hb1_11 : b1.getReg .x11 = BitVec.ofNat 64 pos := by
            rw [rb1_11, hpresA9 .x9 (by decide), h9, hpresA9 .x10 (by decide), h10, ← BitVec.ofNat_add]
          have hb2_12 : b2.getReg .x12 = BitVec.ofNat 64 (pos / 64) := by rw [rb2_12, hb1_11, bv_shr6_eq (by omega)]
          have hb2_29 : b2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
            (rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans ((hpresA9 .x29 (by decide)).trans core.w3.reg29))
          obtain ⟨b3, kb3, pcb3, mb3, rb3_15, rb3⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega)
            .x15 .x12 (by decide) (by decide) .w4QueryBuf (by change pos / 64 < 16; omega) hvQb (by omega)
            hc16' b2 pcb2 hb2_29 hb2_12 (core.realizes.of_mem_eq ((mb2.trans mb1).trans hma9)) hacc
          obtain ⟨b4, kb4, pcb4, mb4, rb4_13, rb4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x13 .x0 (by decide) 63 (codeSlice_head c17) b3 pcb3
          obtain ⟨b5, kb5, pcb5, mb5, rb5_13, rb5⟩ := ex_and (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x13 .x11 .x13 (by decide) (codeSlice_head c18) b4 pcb4
          obtain ⟨b6, kb6, pcb6, mb6, rb6_14, rb6⟩ := ex_sll (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x14 .x14 .x13 (by decide) (codeSlice_head c19) b5 pcb5
          obtain ⟨b7, kb7, pcb7, mb7, rb7_15, rb7⟩ := ex_or (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) .x15 .x15 .x14 (by decide) (codeSlice_head c20) b6 pcb6
          have hb7_12 : b7.getReg .x12 = BitVec.ofNat 64 (pos / 64) :=
            (rb7 .x12 (by decide)).trans ((rb6 .x12 (by decide)).trans ((rb5 .x12 (by decide)).trans ((rb4 .x12 (by decide)).trans ((rb3 .x12 (by decide) (by decide) (by decide)).trans hb2_12))))
          have hb7_29 : b7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
            (rb7 .x29 (by decide)).trans ((rb6 .x29 (by decide)).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29 (by decide)).trans ((rb3 .x29 (by decide) (by decide) (by decide)).trans hb2_29))))
          have hmb7 : b7.mem = s.mem := (mb7.trans (mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans mb1)))))).trans hma9
          obtain ⟨b8, kb8, pcb8, hrb8, cfb8, rb8⟩ := ex_w4_sd_arr_slice (regions := regs4) (by unfold IDX_W4_BABAI_PACK_LOOP; omega)
            .x15 .x12 (by decide) (by decide) (by decide) .w4QueryBuf (by change pos / 64 < 16; omega) hvQb (by omega)
            hc21' b7 pcb7 hb7_29 hb7_12 (core.realizes.of_mem_eq hmb7) hacc
          have hb7_15 : b7.getReg .x15 = keyWord (t + 1) ⟨pos / 64, hw5⟩ := by
            have hb5_13 : b5.getReg .x13 = BitVec.ofNat 64 (pos % 64) := by
              rw [rb5_13, rb4 .x11 (by decide), rb3 .x11 (by decide) (by decide) (by decide), rb2 .x11 (by decide), hb1_11,
                rb4_13, MachineState.getReg_x0, show (0#64 : Word) + signExtend12 (63 : BitVec 12) = 63#64 by decide, bv_and63_eq (by omega)]
            have hb6_14 : b6.getReg .x14 = BitVec.ofNat 64 (2 ^ (pos % 64)) := by
              rw [rb6_14, rb5 .x14 (by decide), rb4 .x14 (by decide), rb3 .x14 (by decide) (by decide) (by decide),
                rb2 .x14 (by decide), rb1 .x14 (by decide), ra9 .x14, ha8_14, hbit1, hb5_13]
              simpa using bv_one_shl_eq (Nat.mod_lt pos (by decide))
            rw [rb7_15, rb6 .x15 (by decide), rb5 .x15 (by decide), rb4 .x15 (by decide), rb3_15, hKey ⟨pos / 64, hw5⟩, hb6_14]
            dsimp only [keyWord]
            have hg1 : ∀ b < 64, (if 64 * (pos / 64) + b < pos then packKeyBit pAlloc cell (64 * (pos / 64) + b) else 0) ≤ 1 := fun b _ => by
              split_ifs; exact packKeyBit_le_one _ _ _; exact Nat.zero_le 1
            have hg2 : ∀ b < 64, (if 64 * (pos / 64) + b < pos + 1 then packKeyBit pAlloc cell (64 * (pos / 64) + b) else 0) ≤ 1 := fun b _ => by
              split_ifs; exact packKeyBit_le_one _ _ _; exact Nat.zero_le 1
            have hr1 : (∑ b ∈ Finset.range 64, if 64 * (pos / 64) + b < pos then packKeyBit pAlloc cell (64 * (pos / 64) + b) * 2 ^ b else 0) =
                ∑ b ∈ Finset.range 64, (if 64 * (pos / 64) + b < pos then packKeyBit pAlloc cell (64 * (pos / 64) + b) else 0) * 2 ^ b :=
              Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
            have hr2 : (∑ b ∈ Finset.range 64, if 64 * (pos / 64) + b < pos + 1 then packKeyBit pAlloc cell (64 * (pos / 64) + b) * 2 ^ b else 0) =
                ∑ b ∈ Finset.range 64, (if 64 * (pos / 64) + b < pos + 1 then packKeyBit pAlloc cell (64 * (pos / 64) + b) else 0) * 2 ^ b :=
              Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
            rw [show packStart pAlloc i.val + t = pos from rfl, show packStart pAlloc i.val + (t + 1) = pos + 1 by dsimp only [pos]; omega, hr1, hr2]
            exact bv_or_bit_sum le_rfl _ _ hg1 hg2 (Nat.mod_lt pos (by decide)) (by rw [ite_eq_right (by omega)])
              (fun b hb => by
                by_cases hbr : b = pos % 64
                · subst hbr; rw [ite_eq_left rfl, ite_eq_left (by omega), show 64 * (pos / 64) + pos % 64 = pos by omega, ← hbit_eq_pack, hbit1]
                · rw [ite_eq_right hbr]
                  by_cases hlt' : 64 * (pos / 64) + b < pos
                  · rw [ite_eq_left hlt', ite_eq_left (by omega)]
                  · rw [ite_eq_right hlt', ite_eq_right (by omega)])
          have hpresB8 : ∀ r, r ∉ [.x11, .x12, .x13, .x14, .x15, .x16, .x31] → b8.getReg r = s.getReg r := fun r hr =>
            (rb8 r (fun h => hr (by simp [h])) (fun h => hr (by simp [h]))).trans ((rb7 r (fun h => hr (by simp [h]))).trans
              ((rb6 r (fun h => hr (by simp [h]))).trans ((rb5 r (fun h => hr (by simp [h]))).trans ((rb4 r (fun h => hr (by simp [h]))).trans
                ((rb3 r (fun h => hr (by simp [h])) (fun h => hr (by simp [h])) (fun h => hr (by simp [h]))).trans
                  ((rb2 r (fun h => hr (by simp [h]))).trans ((rb1 r (fun h => hr (by simp [h]))).trans (hpresA9 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))))))))))
          have hlen_b8 : Digit32Cell.usedLength b8 (w4C.pointer w4 (bkzHeap p k a b)) = lenR := by
            have hv1 : Digit32Cell.Valid b8 (w4C.pointer w4 (bkzHeap p k a b)) (w4C.capacity w4) ∧
                Digit32Cell.value b8 (w4C.pointer w4 (bkzHeap p k a b)) = w4Cells ⟨.w4Work, 4⟩ :=
              hrb8.w4CellValid ⟨.w4Work, 4⟩ (by change 4 < 16; decide) hW4L
            have hv2 : Digit32Cell.Valid s (w4C.pointer w4 (bkzHeap p k a b)) (w4C.capacity w4) ∧
                Digit32Cell.value s (w4C.pointer w4 (bkzHeap p k a b)) = w4Cells ⟨.w4Work, 4⟩ :=
              core.realizes.w4CellValid ⟨.w4Work, 4⟩ (by change 4 < 16; decide) hW4L
            have hval_eq : Digit32Cell.value b8 (w4C.pointer w4 (bkzHeap p k a b)) = Digit32Cell.value s (w4C.pointer w4 (bkzHeap p k a b)) :=
              hv1.2.trans hv2.2.symm
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have h1 := digit32Cell_usedLength_le_of_abs_lt hv2.1 hv1.1.positive (by
                rw [← hval_eq]
                have h2 : |Digit32Cell.value b8 (w4C.pointer w4 (bkzHeap p k a b))| = (Digit32.value (Digit32Cell.words b8 (w4C.pointer w4 (bkzHeap p k a b))) : Int) := by
                  unfold Digit32Cell.value Digit32Cell.signedValue; split_ifs <;> simp
                rw [h2]; exact_mod_cast (by have := digit32_value_lt_pow hv1.1.digits; unfold Digit32Cell.words at this; rwa [LimbMemory.readWords_length] at this))
              omega
            · have h1 := digit32Cell_usedLength_le_of_abs_lt hv1.1 hv2.1.positive (by
                rw [hval_eq]
                have h2 : |Digit32Cell.value s (w4C.pointer w4 (bkzHeap p k a b))| = (Digit32.value (Digit32Cell.words s (w4C.pointer w4 (bkzHeap p k a b))) : Int) := by
                  unfold Digit32Cell.value Digit32Cell.signedValue; split_ifs <;> simp
                rw [h2]; exact_mod_cast (by have := digit32_value_lt_pow hv2.1.digits; unfold Digit32Cell.words at this; rwa [LimbMemory.readWords_length] at this))
              omega
          have coreB8 := core.of_w4_step ((hpresB8 .x29 (by decide)).trans core.w3.reg29) ((hpresB8 .x30 (by decide)).trans core.w3.reg30)
            (fun slot' hsl => (cfb8 slot' hsl).trans (congrFun hmb7 _)) hrb8
          refine ⟨b8, _, _, (((((((hka9.trans kb1).trans kb2).trans kb3).trans kb4).trans kb5).trans kb6).trans kb7).trans kb8,
            by omega, by simpa only [IDX_W4_BABAI_PACK_LOOP, IDX_W4_BABAI_PACK_NEXT] using pcb8, coreB8,
            fun w hw => by simp only [ite_eq_right (hw (pos / 64) hw5)], ?_, hpresB8, hlen_b8⟩
          intro u
          by_cases hu : u.val = pos / 64
          · have hueq : u = ⟨pos / 64, hw5⟩ := Fin.ext hu
            subst hueq; simp only [↓reduceIte, hb7_15]
          · have hne : (⟨.w4QueryBuf, u.val⟩ : W4Word) ≠ ⟨.w4QueryBuf, pos / 64⟩ := fun h => hu (congrArg W4Word.index h)
            simp only [hne, ↓reduceIte, hKey u]
            dsimp only [keyWord]; apply congrArg (BitVec.ofNat 64); apply Finset.sum_congr rfl; intro b hb
            have hb64 : b < 64 := Finset.mem_range.mp hb
            have hneq : 64 * u.val + b ≠ pos := by omega
            by_cases hlt' : 64 * u.val + b < pos
            · rw [ite_eq_left hlt', ite_eq_left (by omega)]
            · rw [ite_eq_right hlt', ite_eq_right (by omega)]
      · have hnot_l : ¬ (s4.getReg .x12).toNat < (s4.getReg .x7).toNat := by
          rw [h4_12, r4 .x7 (by decide), r3 .x7 (by decide), r2 .x7 (by decide), r1 .x7, h7,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [bitPos]; omega), Nat.mod_eq_of_lt (by omega)]; exact hlimb
        rw [ite_eq_right hnot_l] at pc5
        have hbit0 : targetBit = 0 := by rw [hbit_test, dite_eq_right hlimb]
        refine ⟨s5, 0, w4Words, Cps.refl _ _ _, by decide, pc5,
          core.of_w4_step ((hpres5 .x29 (by decide)).trans core.w3.reg29) ((hpres5 .x30 (by decide)).trans core.w3.reg30)
            (CellControl64.of_memory hm50) (core.realizes.of_mem_eq hm50),
          fun _ _ => rfl, fun u => (hKey u).trans (hkey_zero_step hbit0 u),
          fun r hr => hpres5 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp)),
          by unfold Digit32Cell.usedLength; rw [show s5.getMem _ = s.getMem _ from congrFun hm50 _]; rfl⟩
    obtain ⟨sA, stA, w4WA, kA, hstA, pcA, coreA, hWothA, hKeyA, rA, hlenA⟩ := hToNext
    obtain ⟨sN1, kN1, pcN1, mN1, rN1_10, rN1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_PACK_NEXT; omega) .x10 .x10 (by decide) 1 (codeSlice_head n0) sA pcA
    obtain ⟨sN2, kN2, pcN2, mN2, rN2⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BABAI_PACK_NEXT; omega) (by unfold IDX_W4_BABAI_PACK_LOOP; omega) (codeSlice_head n1) sN1 pcN1
    have hmNA : sN2.mem = sA.mem := mN2.trans mN1
    have coreN := coreA.of_w4_step ((rN2 .x29).trans ((rN1 .x29 (by decide)).trans coreA.w3.reg29))
      ((rN2 .x30).trans ((rN1 .x30 (by decide)).trans coreA.w3.reg30)) (CellControl64.of_memory hmNA) (coreA.realizes.of_mem_eq hmNA)
    have hlenN : Digit32Cell.usedLength sN2 (w4C.pointer w4 (bkzHeap p k a b)) = lenR := by
      unfold Digit32Cell.usedLength; rw [show sN2.getMem _ = sA.getMem _ from congrFun hmNA _]; exact hlenA
    obtain ⟨tSt, stR, w4WR, cR, hstR, pcR, rR6, rR9, coreR, hWothR, hKeyR⟩ :=
      ih (t + 1) sN2 live w3Live w4Live cells w3Cells w4Cells words w3Words w4WA (by omega) pcN2 coreN hW4L hW4V
        ((rN2 .x18).trans ((rN1 .x18 (by decide)).trans ((rA .x18 (by decide)).trans h18)))
        ((rN2 .x6).trans ((rN1 .x6 (by decide)).trans ((rA .x6 (by decide)).trans h6)))
        (by rw [rN2 .x7, rN1 .x7 (by decide), rA .x7 (by decide), h7, hlenN])
        ((rN2 .x8).trans ((rN1 .x8 (by decide)).trans ((rA .x8 (by decide)).trans h8)))
        ((rN2 .x9).trans ((rN1 .x9 (by decide)).trans ((rA .x9 (by decide)).trans h9)))
        (by rw [rN2 .x10, rN1_10, rA .x10 (by decide), h10, bv_add_one]) hKeyA
    refine ⟨tSt, _, w4WR, (((((((k1.trans k2).trans k3).trans k4).trans k5).trans kA).trans kN1).trans kN2).trans cR,
      by omega, pcR, rR6, rR9, coreR, fun w hw => (hWothR w hw).trans (hWothA w hw), hKeyR⟩

private theorem babai_store_rem_pack_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (seed : Fin 6 → Word) (slot : Nat) (hslot : slot = 0 ∨ slot = 1) (i : Fin mStar) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hZ0 : w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 i.val)
    (hZ2 : w4Words ⟨.w4ZRaw, 2⟩ = BitVec.ofNat 64 (packStart pAlloc i.val))
    (hZ4 : w4Words ⟨.w4ZRaw, 4⟩ = BitVec.ofNat 64 slot)
    (hKey0 : ∀ u : Fin 5, w4Words ⟨.w4QueryBuf, u.val⟩ =
      BitVec.ofNat 64 (∑ b ∈ Finset.range 64,
        if 64 * u.val + b < packStart pAlloc i.val then
          packKeyBit pAlloc (babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)) (64 * u.val + b) * 2 ^ b
        else 0))
    (hW1L : w4Live ⟨.w4Work, 1⟩)
    (hW1V : w4Cells ⟨.w4Work, 1⟩ =
      (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
        (∑ u : Fin mStar, if i.val < u.val then
          babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed) u * muInt u i else 0) +
        (2 : Int) ^ (32 * w4.wMuDigits - 1))
    (hW2L : w4Live ⟨.w4Work, 2⟩)
    (hW2V : w4Cells ⟨.w4Work, 2⟩ = babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed) i)
    (hpc0 : s0.pc = pcAt IDX_W4_BABAI_STORE_U) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let uk : W4CellKind := if slot = 0 then .w4U1 else .w4U2
    let uVal := babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)
    let cell := babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)
    ∃ t st cy w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ 55 * pAlloc i + 45 * (34 + w4.wMuDigits) + 700 ∧
      cy ≤ 55 * pAlloc i + 45 * (34 + w4.wMuDigits) + 700 ∧
      t.pc = pcAt IDX_W4_BABAI_I_NEXT ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 2⟩ → (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4Words' w = w4Words w) ∧
      w4Words' ⟨.w4ZRaw, 2⟩ = BitVec.ofNat 64 (packStart pAlloc i.val + pAlloc i) ∧
      (∀ u : Fin 5, w4Words' ⟨.w4QueryBuf, u.val⟩ =
        BitVec.ofNat 64 (∑ b ∈ Finset.range 64,
          if 64 * u.val + b < packStart pAlloc i.val + pAlloc i then packKeyBit pAlloc cell (64 * u.val + b) * 2 ^ b else 0)) ∧
      (∀ c : W4Cell, c ≠ ⟨uk, i.val⟩ → c ≠ ⟨.w4Work, 3⟩ → c ≠ ⟨.w4Work, 4⟩ →
        (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
      w4Live' ⟨uk, i.val⟩ ∧ w4Cells' ⟨uk, i.val⟩ = uVal i := by
  intro regs4 uk uVal cell
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hmu1 := pp.hwMu1; have hmu64 := pp.hwMu_le; have hcapGe := bp.hwWorkCap_ge
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ2 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 2 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 2 (by change 2 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ4 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 4 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 4 (by change 4 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvP := hs.w4Region_base_lt_44 .w4P
  have hU1b := w4U1_base16_lt_44 hs; have hU2b := w4U2_base16_lt_44 hs
  have hWst := w4Work_stride_lt_33 hs
  have hW1b := w4Work_idx_lt_44 hs (idx := 1) (by decide)
  have hW2b := w4Work_idx_lt_44 hs (idx := 2) (by decide)
  have hW3b := w4Work_idx_lt_44 hs (idx := 3) (by decide)
  have hW4b := w4Work_idx_lt_44 hs (idx := 4) (by decide)
  let uC : W4AnyCell := W4AnyCell.ofW4 ⟨uk, i.val⟩
  let w1C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 1⟩
  let w2C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 2⟩
  let w3C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 3⟩
  let w4C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 4⟩
  have huP : uC.placed w4 := by rcases hslot with rfl | rfl <;> change i.val < w4.bkzCfg.maxDim <;> omega
  have hneUW2 : uC ≠ w2C := by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uC, w2C, uk, W4AnyCell.ofW4] at h; cases h)
  have hpi_le_mu : pAlloc i ≤ 32 * w4.wMuDigits := by
    have h1 : pAlloc i ≤ ∑ u : Fin mStar, pAlloc u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := prep0.hsumP; have := bp.hbBits_le_mu; omega
  have hbabai_eq := babai_int_eq_real hmu1 pAlloc eAlloc muInt seed i hpi_le_mu
  have sl := w4Segs_BABAI_SUB w4 esc hw3
  have hsu := sl.seg_BABAI_STORE_U; unfold segW4_BABAI_STORE_U at hsu
  obtain ⟨u0, h⟩ := codeSlice_w4Seq_cons hsu; obtain ⟨u1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨u2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨u3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨u4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨u5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadCellPtrConst, len_w4LdConst, len_loadCellPtrReg, Nat.add_assoc] at u1 u2 u3 u4 u5
  have hu1' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_STORE_U + 8) (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using u1
  have hu2' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_STORE_U + (8 + 9)) (w4LdConst .x7 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 4)) := u2
  have hu2s := sl.seg_BABAI_ST_U2; unfold segW4_BABAI_ST_U2 at hu2s
  obtain ⟨st20, _⟩ := codeSlice_w4Seq_cons hu2s
  have hsd := sl.seg_BABAI_ST_DO; unfold segW4_BABAI_ST_DO at hsd
  obtain ⟨sd0, h⟩ := codeSlice_w4Seq_cons hsd; obtain ⟨sd1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨sd2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨sd3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨sd4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨sd5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨sd6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨sd7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨sd8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨sd9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨sd10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨sd11, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadCellPtrConst, Nat.add_assoc] at sd1 sd2 sd3 sd4 sd5 sd6 sd7 sd8 sd9 sd10 sd11
  have hnz := sl.seg_BABAI_SHL_NZ; unfold segW4_BABAI_SHL_NZ at hnz
  obtain ⟨nz0, h⟩ := codeSlice_w4Seq_cons hnz; obtain ⟨nz1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nz2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nz3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨nz4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨nz5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadConst5, Nat.add_assoc] at nz1 nz2 nz3 nz4 nz5
  have hci := sl.seg_BABAI_SHL_C_INIT; unfold segW4_BABAI_SHL_C_INIT at hci
  obtain ⟨ci0, _⟩ := codeSlice_w4Seq_cons hci
  have hrm := sl.seg_BABAI_REM_SUB; unfold segW4_BABAI_REM_SUB at hrm
  obtain ⟨rm0, h⟩ := codeSlice_w4Seq_cons hrm; obtain ⟨rm1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨rm2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨rm3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨rm4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨rm5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨rm6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨rm7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨rm8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨rm9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨rm10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨rm11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨rm12, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadCellPtrConst, len_w4LdConst, len_w4LdArr, len_loadConst5, Nat.add_assoc] at rm1 rm2 rm3 rm4 rm5 rm6 rm7 rm8 rm9 rm10 rm11 rm12
  have hpd := sl.seg_BABAI_PACK_DONE; unfold segW4_BABAI_PACK_DONE at hpd
  obtain ⟨pd0, h⟩ := codeSlice_w4Seq_cons hpd; obtain ⟨pd1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at pd1
  -- Step 1: Copy `w4Work[2]` (`uVal i`) into `uC` (`w4U1[i]` or `w4U2[i]`)
  obtain ⟨s1, k1, pc1, m1, r1_18, r1⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_STORE_U; omega) .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2 hW2b u0 s0 hpc0 core0.w3.reg29
  obtain ⟨s2, k2, pc2, m2, r2_5, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_STORE_U; omega) .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hu1' s1 pc1 ((r1 .x29 (by decide)).trans core0.w3.reg29) (core0.realizes.of_mem_eq m1) hacc
  obtain ⟨s3, k3, pc3, m3, r3_7, r3⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_STORE_U; omega) .x7 (by decide) .w4ZRaw 4 (by change 4 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ4 hu2' s2 pc2 ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)) (core0.realizes.of_mem_eq (m2.trans m1)) hacc
  obtain ⟨s4, bs4, k4, hbs4, pc4, m4, r4⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_BABAI_STORE_U; omega) (by unfold IDX_W4_BABAI_ST_U2; omega) .x7 .x0 (codeSlice_head u3) (codeSlice_head (codeSlice_tail u3)) s3 pc3
  have h4_18 : s4.getReg .x18 = w2C.pointer w4 (bkzHeap p k a b) := (r4 .x18).trans ((r3 .x18 (by decide) (by decide)).trans ((r2 .x18 (by decide) (by decide)).trans (r1_18.trans (w4Work_ptr_eq w4 _ 2))))
  have h4_5 : s4.getReg .x5 = BitVec.ofNat 64 i.val := (r4 .x5).trans ((r3 .x5 (by decide) (by decide)).trans (r2_5.trans hZ0))
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r4 .x29).trans ((r3 .x29 (by decide) (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)))
  have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (r4 .x30).trans ((r3 .x30 (by decide) (by decide)).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide)).trans core0.w3.reg30)))
  have hm40 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  have hToDo : ∃ sA stA cyA, Cps (w4Image w4 esc) regs4 s4 sA stA cyA ∧ stA ≤ 16 ∧ cyA ≤ 17 ∧
      sA.pc = pcAt IDX_W4_BABAI_ST_DO ∧ sA.mem = s0.mem ∧
      sA.getReg .x18 = w2C.pointer w4 (bkzHeap p k a b) ∧ sA.getReg .x20 = uC.pointer w4 (bkzHeap p k a b) ∧
      sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sA.getReg .x30 = BitVec.ofNat 64 k := by
    rcases hslot with h0 | h1
    · have heq0 : s3.getReg .x7 = s3.getReg .x0 := by rw [r3_7, hZ4, h0, MachineState.getReg_x0]
      rw [ite_eq_left heq0] at pc4
      obtain ⟨a1, ka1, pca1, ma1, ra1_20, ra1⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_BABAI_STORE_U; omega) .x20 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4U1.base w4) (W4Region.w4U1.stride w4) hU1b hWst u4 s4 pc4 h4_29 h4_5
      obtain ⟨a2, ka2, pca2, ma2, ra2⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BABAI_STORE_U; omega) (by unfold IDX_W4_BABAI_ST_DO; omega) (codeSlice_head u5) a1 pca1
      refine ⟨a2, 16, 17, ka1.trans ka2, le_rfl, le_rfl, pca2, (ma2.trans ma1).trans hm40,
        (ra2 .x18).trans ((ra1 .x18 (by decide) (by decide)).trans h4_18), ?_,
        (ra2 .x29).trans ((ra1 .x29 (by decide) (by decide)).trans h4_29), (ra2 .x30).trans ((ra1 .x30 (by decide) (by decide)).trans h4_30)⟩
      rw [ra2 .x20, ra1_20]; simpa [uC, uk, h0] using w4U1_ptr_eq w4 (bkzHeap p k a b) i.val
    · have hne0 : s3.getReg .x7 ≠ s3.getReg .x0 := by rw [r3_7, hZ4, h1, MachineState.getReg_x0]; decide
      rw [ite_eq_right hne0] at pc4
      obtain ⟨a1, ka1, pca1, ma1, ra1_20, ra1⟩ := ex_w4_loadCellPtrReg (regions := regs4) (by unfold IDX_W4_BABAI_ST_U2; omega) .x20 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (W4Region.w4U2.base w4) (W4Region.w4U2.stride w4) hU2b hWst st20 s4 pc4 h4_29 h4_5
      refine ⟨a1, 15, 16, ka1, by decide, by decide, by simpa only [IDX_W4_BABAI_ST_U2, IDX_W4_BABAI_ST_DO] using pca1,
        ma1.trans hm40, (ra1 .x18 (by decide) (by decide)).trans h4_18, ?_,
        (ra1 .x29 (by decide) (by decide)).trans h4_29, (ra1 .x30 (by decide) (by decide)).trans h4_30⟩
      rw [ra1_20]; simpa [uC, uk, h1] using w4U2_ptr_eq w4 (bkzHeap p k a b) i.val
  obtain ⟨s5, st5, cy5, k5, hst5, hcy5, pc5, hm50, h5_18, h5_20, h5_29, h5_30⟩ := hToDo
  have hreal5 := core0.realizes.of_mem_eq hm50
  set lenU := Digit32Cell.usedLength s5 (w2C.pointer w4 (bkzHeap p k a b))
  have hlenU_le : lenU ≤ 32 := by
    have hv := hreal5.w4CellValid ⟨.w4Work, 2⟩ (by change 2 < 16; decide) hW2L
    apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by decide)
    rw [hv.2, hW2V]; exact babaiU_abs_lt_pow32 (by omega) hmu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed i
  obtain ⟨s6, cr6, _⟩ := w4_call_copy (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3)
    (by unfold IDX_W4_BABAI_ST_DO; omega) (codeSlice_head sd0) s5 pc5 hreal5 hacc
    w2C uC (by change 2 < 16; decide) hW2L huP hneUW2 h5_18 h5_20 lenU rfl (by rcases hslot with rfl | rfl <;> (change lenU ≤ w4.w4WorkCap; omega))
  have h6_29 := (cr6.registers .x29 (by decide)).trans h5_29
  have h6_30 := (cr6.registers .x30 (by decide)).trans h5_30
  have hvc2 : Digit32Cell.Valid s6 (w2C.pointer w4 (bkzHeap p k a b)) (w2C.capacity w4) ∧
      Digit32Cell.value s6 (w2C.pointer w4 (bkzHeap p k a b)) = uVal i := by
    have h := cr6.realizes.w4CellValid ⟨.w4Work, 2⟩ (by change 2 < 16; decide) (Or.inr hW2L)
    have hne : (⟨.w4Work, 2⟩ : W4Cell) ≠ ⟨uk, i.val⟩ := by rcases hslot with rfl | rfl <;> (intro h'; dsimp only [uk] at h'; cases h')
    exact ⟨h.1, h.2.trans (by simp only [updateW4Cells, W4AnyCell.ofW4, uC, hne, ↓reduceIte, hW2V]; rfl)⟩
  set lenU6 := Digit32Cell.usedLength s6 (w2C.pointer w4 (bkzHeap p k a b))
  have hlenU6_pos : 1 ≤ lenU6 := hvc2.1.positive
  have hlenU6_le : lenU6 ≤ 32 := by
    apply digit32Cell_usedLength_le_of_abs_lt hvc2.1 (by decide)
    rw [hvc2.2]; exact babaiU_abs_lt_pow32 (by omega) hmu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed i
  -- Step 2: Shift `w4Work[2]` (`uVal i`) left by `w` limbs into `w4Work[3]` (`uVal i * 2^(32*w)`) → `IDX_W4_BABAI_REM_SUB`!
  obtain ⟨s7, k7, pc7, m7, r7_18, r7⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 2 hW2b sd1 s6 (by rw [cr6.pc]; exact congrArg pcAt (by omega)) h6_29
  obtain ⟨s8, k8, pc8, m8, r8_20, r8⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 3 hW3b sd2 s7 pc7 ((r7 .x29 (by decide)).trans h6_29)
  have h8_18 : s8.getReg .x18 = w2C.pointer w4 (bkzHeap p k a b) := (r8 .x18 (by decide)).trans (r7_18.trans (w4Work_ptr_eq w4 _ 2))
  have h8_20 : s8.getReg .x20 = w3C.pointer w4 (bkzHeap p k a b) := r8_20.trans (w4Work_ptr_eq w4 _ 3)
  have hlen2_a : s8.getReg .x18 + signExtend12 (-16) = w2C.pointer w4 (bkzHeap p k a b) - 16 := by
    rw [h8_18, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
  obtain ⟨s9, k9, pc9, m9, r9_5, r9⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) .x5 .x18 (by decide) (-16) (codeSlice_head sd3) s8 pc8
    (by rw [hlen2_a]; exact hacc.w4AnyCell_length w2C (by change 2 < 16; decide))
  obtain ⟨s10, k10, pc10, m10, r10_6, r10⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) .x6 .x0 (by decide) 1 (codeSlice_head sd4) s9 pc9
  obtain ⟨s11, bs11, k11, hbs11, pc11, m11, r11⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) (by unfold IDX_W4_BABAI_SHL_NZ; omega)
    .x5 .x6 (codeSlice_head sd5) (codeSlice_head (codeSlice_tail sd5)) s10 pc10
  have hm116 : s11.mem = s6.mem := m11.trans (m10.trans (m9.trans (m8.trans m7)))
  have h10_5 : s10.getReg .x5 = BitVec.ofNat 64 lenU6 := by
    rw [r10 .x5 (by decide), r9_5, hlen2_a, show s8.getMem _ = s6.getMem _ from congrFun (m8.trans m7) _]
    exact CellArithmetic64.header_of_length s6 _ lenU6 rfl
  have h10_6 : s10.getReg .x6 = 1#64 := by rw [r10_6, MachineState.getReg_x0]; decide
  have h11_18 : s11.getReg .x18 = w2C.pointer w4 (bkzHeap p k a b) := (r11 .x18).trans ((r10 .x18 (by decide)).trans ((r9 .x18 (by decide)).trans h8_18))
  have h11_20 : s11.getReg .x20 = w3C.pointer w4 (bkzHeap p k a b) := (r11 .x20).trans ((r10 .x20 (by decide)).trans ((r9 .x20 (by decide)).trans h8_20))
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r11 .x29).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans h6_29))))
  have h11_30 : s11.getReg .x30 = BitVec.ofNat 64 k := (r11 .x30).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans h6_30))))
  have h11_5 : s11.getReg .x5 = BitVec.ofNat 64 lenU6 := (r11 .x5).trans h10_5
  have h11_6 : s11.getReg .x6 = 1#64 := (r11 .x6).trans h10_6
  -- Factor `SHL_NZ` path (used when `lenU6 ≠ 1` OR `limb0 ≠ 0`, i.e., `uVal i ≠ 0`)!
  have hShlNz : ∀ (sN : State), sN.pc = pcAt IDX_W4_BABAI_SHL_NZ → sN.mem = s6.mem →
      Digit32Cell.words s6 (w2C.pointer w4 (bkzHeap p k a b)) ≠ [0#64] →
      sN.getReg .x5 = BitVec.ofNat 64 lenU6 → sN.getReg .x18 = w2C.pointer w4 (bkzHeap p k a b) →
      sN.getReg .x20 = w3C.pointer w4 (bkzHeap p k a b) →
      sN.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) → sN.getReg .x30 = BitVec.ofNat 64 k →
      ∃ sR stR, Cps (w4Image w4 esc) regs4 sN sR stR stR ∧ stR ≤ 7 * w4.wMuDigits + 11 * 32 + 20 ∧
        sR.pc = pcAt IDX_W4_BABAI_REM_SUB ∧ sR.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sR.getReg .x30 = BitVec.ofNat 64 k ∧
        Digit32Cell.Valid sR (w3C.pointer w4 (bkzHeap p k a b)) (w3C.capacity w4) ∧
        Digit32Cell.value sR (w3C.pointer w4 (bkzHeap p k a b)) = uVal i * (2 : Int) ^ (32 * w4.wMuDigits) ∧
        (∀ addr, (∀ d < w3C.capacity w4, addr ≠ atOffset (w3C.pointer w4 (bkzHeap p k a b)) d) →
          addr ≠ w3C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w3C.pointer w4 (bkzHeap p k a b) - 8 →
          sR.getMem addr = s6.getMem addr) := by
    intro sN hpcN hmN6 hws_ne hN5 hN18 hN20 hN29 hN30
    obtain ⟨n1, kn1, pcn1, mn1, rn1_7, rn1⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_BABAI_SHL_NZ; omega) .x7 (by decide) w4.wMuDigits (by omega) nz0 sN hpcN
    obtain ⟨n2, kn2, pcn2, mn2, rn2_8, rn2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_SHL_NZ; omega) .x8 .x5 .x7 (by decide) (codeSlice_head nz1) n1 pcn1
    have hn2_8 : n2.getReg .x8 = BitVec.ofNat 64 (lenU6 + w4.wMuDigits) := by rw [rn2_8, rn1 .x5 (by decide), hN5, rn1_7, ← BitVec.ofNat_add]
    have hn2_20 : n2.getReg .x20 = w3C.pointer w4 (bkzHeap p k a b) := (rn2 .x20 (by decide)).trans ((rn1 .x20 (by decide)).trans hN20)
    have hlen3_a : n2.getReg .x20 + signExtend12 (-16) = w3C.pointer w4 (bkzHeap p k a b) - 16 := by
      rw [hn2_20, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
    obtain ⟨n3, kn3, pcn3, mn3_eq, mn3_oth, rn3⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_SHL_NZ; omega) .x20 .x8 (-16) (codeSlice_head nz2) n2 pcn2
      (by rw [hlen3_a]; exact hacc.w4AnyCell_length w3C (by change 3 < 16; decide))
    have hn3_18 : n3.getReg .x18 = w2C.pointer w4 (bkzHeap p k a b) := (rn3 .x18).trans ((rn2 .x18 (by decide)).trans ((rn1 .x18 (by decide)).trans hN18))
    have hsgn2_a : n3.getReg .x18 + signExtend12 (-8) = w2C.pointer w4 (bkzHeap p k a b) - 8 := by
      rw [hn3_18, show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
    obtain ⟨n4, kn4, pcn4, mn4, rn4_8, rn4⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_BABAI_SHL_NZ; omega) .x8 .x18 (by decide) (-8) (codeSlice_head nz3) n3 pcn3
      (by rw [hsgn2_a]; exact hacc.w4AnyCell_sign w2C (by change 2 < 16; decide))
    have hn4_20 : n4.getReg .x20 = w3C.pointer w4 (bkzHeap p k a b) := (rn4 .x20 (by decide)).trans ((rn3 .x20).trans hn2_20)
    have hsgn3_a : n4.getReg .x20 + signExtend12 (-8) = w3C.pointer w4 (bkzHeap p k a b) - 8 := by
      rw [hn4_20, show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
    obtain ⟨n5, kn5, pcn5, mn5_eq, mn5_oth, rn5⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_SHL_NZ; omega) .x20 .x8 (-8) (codeSlice_head nz4) n4 pcn4
      (by rw [hsgn3_a]; exact hacc.w4AnyCell_sign w3C (by change 3 < 16; decide))
    obtain ⟨n6, kn6, pcn6, mn6, rn6_9, rn6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_SHL_NZ; omega) .x9 .x0 (by decide) 0 (codeSlice_head nz5) n5 pcn5
    have hpresN6 : ∀ r, r ∉ [.x7, .x8, .x9] → n6.getReg r = sN.getReg r := fun r hr =>
      (rn6 r (fun h => hr (by simp [h]))).trans ((rn5 r).trans ((rn4 r (fun h => hr (by simp [h]))).trans ((rn3 r).trans ((rn2 r (fun h => hr (by simp [h]))).trans (rn1 r (fun h => hr (by simp [h])))))))
    have hn6_7 : n6.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits :=
      (rn6 .x7 (by decide)).trans ((rn5 .x7).trans ((rn4 .x7 (by decide)).trans ((rn3 .x7).trans ((rn2 .x7 (by decide)).trans rn1_7))))
    obtain ⟨n7, stZ, kn7, hstZ, pcn7, hZ7, hOth7, rn7⟩ :=
      babai_shl_z_at hw3 hacc (by omega) (by omega) w4.wMuDigits 0 n6 (Nat.zero_add _)
        (by simpa only [IDX_W4_BABAI_SHL_NZ, IDX_W4_BABAI_SHL_Z] using pcn6)
        ((hpresN6 .x20 (by decide)).trans hN20) hn6_7 (by rw [rn6_9, MachineState.getReg_x0]; decide)
    obtain ⟨n8, kn8, pcn8, mn8, rn8_9, rn8⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_SHL_C_INIT; omega) .x9 .x0 (by decide) 0 (codeSlice_head ci0) n7 pcn7
    obtain ⟨n9, stC, kn9, hstC, pcn9, hCpy9, hOth9, rn9⟩ :=
      babai_shl_c_at hw3 hacc lenU6 (by omega) (by omega) lenU6 0 n8 (Nat.zero_add _)
        (by simpa only [IDX_W4_BABAI_SHL_C_INIT, IDX_W4_BABAI_SHL_C] using pcn8)
        ((rn8 .x18 (by decide)).trans ((rn7 .x18 (by decide)).trans ((hpresN6 .x18 (by decide)).trans hN18)))
        ((rn8 .x20 (by decide)).trans ((rn7 .x20 (by decide)).trans ((hpresN6 .x20 (by decide)).trans hN20)))
        ((rn8 .x5 (by decide)).trans ((rn7 .x5 (by decide)).trans ((hpresN6 .x5 (by decide)).trans hN5)))
        ((rn8 .x7 (by decide)).trans ((rn7 .x7 (by decide)).trans hn6_7))
        (by rw [rn8_9, MachineState.getReg_x0]; decide)
    have hfrN9 : ∀ addr, (∀ d < w3C.capacity w4, addr ≠ atOffset (w3C.pointer w4 (bkzHeap p k a b)) d) →
        addr ≠ w3C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w3C.pointer w4 (bkzHeap p k a b) - 8 →
        n9.getMem addr = s6.getMem addr := fun addr hd hl hs' => by
      rw [hOth9 addr (fun u _ hu2 => hd (u + w4.wMuDigits) (by change u + w4.wMuDigits < w4.w4WorkCap; omega)),
        show n8.getMem addr = n7.getMem addr from congrFun mn8 _,
        hOth7 addr (fun u _ hu2 => hd u (by change u < w4.w4WorkCap; omega)),
        show n6.getMem addr = n5.getMem addr from congrFun mn6 _,
        mn5_oth addr (by rw [hsgn3_a]; exact hs'), show n4.getMem addr = n3.getMem addr from congrFun mn4 _,
        mn3_oth addr (by rw [hlen3_a]; exact hl), show n2.getMem addr = s6.getMem addr from congrFun ((mn2.trans mn1).trans hmN6) _]
    have hne_w23 : ∀ a' b', a' < w2C.capacity w4 + 2 → b' < w3C.capacity w4 + 2 →
        w2C.wordAddress w4 (bkzHeap p k a b) a' ≠ w3C.wordAddress w4 (bkzHeap p k a b) b' := fun a' b' ha' hb' =>
      w2C.words_apart w4 (bkzHeap p k a b) w3C (by change 2 < 16; decide) (by change 3 < 16; decide) (by decide) hacc.space a' b' ha' hb'
    have hlen9 : n9.getMem (w3C.pointer w4 (bkzHeap p k a b) - 16) = BitVec.ofNat 64 (lenU6 + w4.wMuDigits) := by
      have hneD : ∀ u < w4.w4WorkCap, w3C.pointer w4 (bkzHeap p k a b) - 16 ≠ atOffset (w3C.pointer w4 (bkzHeap p k a b)) u := fun u hu => by
        rw [← w3C.length_address, w3C.word_digit]
        have h1 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
        have h2 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space (u + 2) (by change u + 2 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      have hne8 : w3C.pointer w4 (bkzHeap p k a b) - 16 ≠ w3C.pointer w4 (bkzHeap p k a b) - 8 := by
        rw [← w3C.length_address, ← w3C.sign_address]
        have h1 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
        have h2 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      rw [hOth9 _ (fun u _ hu => hneD (u + w4.wMuDigits) (by omega)), show n8.getMem _ = n7.getMem _ from congrFun mn8 _,
        hOth7 _ (fun u _ hu => hneD u (by omega)), show n6.getMem _ = n5.getMem _ from congrFun mn6 _,
        mn5_oth _ (by rw [hsgn3_a]; exact hne8), show n4.getMem _ = n3.getMem _ from congrFun mn4 _, ← hlen3_a, mn3_eq, hn2_8]
    have hsgn9 : n9.getMem (w3C.pointer w4 (bkzHeap p k a b) - 8) = s6.getMem (w2C.pointer w4 (bkzHeap p k a b) - 8) := by
      have hneD : ∀ u < w4.w4WorkCap, w3C.pointer w4 (bkzHeap p k a b) - 8 ≠ atOffset (w3C.pointer w4 (bkzHeap p k a b)) u := fun u hu => by
        rw [← w3C.sign_address, w3C.word_digit]
        have h1 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
        have h2 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space (u + 2) (by change u + 2 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      rw [hOth9 _ (fun u _ hu => hneD (u + w4.wMuDigits) (by omega)), show n8.getMem _ = n7.getMem _ from congrFun mn8 _,
        hOth7 _ (fun u _ hu => hneD u (by omega)), show n6.getMem _ = n5.getMem _ from congrFun mn6 _, ← hsgn3_a, mn5_eq,
        rn4_8, hsgn2_a, mn3_oth _ (by rw [hlen3_a, ← w2C.sign_address, ← w3C.length_address]; exact hne_w23 1 0 (by change 1 < w4.w4WorkCap + 2; omega) (by change 0 < w4.w4WorkCap + 2; omega)),
        show n2.getMem _ = s6.getMem _ from congrFun ((mn2.trans mn1).trans hmN6) _]
    have hulen9 : Digit32Cell.usedLength n9 (w3C.pointer w4 (bkzHeap p k a b)) = lenU6 + w4.wMuDigits := by
      unfold Digit32Cell.usedLength; rw [hlen9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hws9 : Digit32Cell.words n9 (w3C.pointer w4 (bkzHeap p k a b)) =
        List.replicate w4.wMuDigits 0#64 ++ Digit32Cell.words s6 (w2C.pointer w4 (bkzHeap p k a b)) := by
      unfold Digit32Cell.words; rw [hulen9]
      apply List.ext_getElem
      · rw [LimbMemory.readWords_length, List.length_append, List.length_replicate, LimbMemory.readWords_length]; omega
      · intro d hd1 hd2
        rw [LimbMemory.readWords_length] at hd1
        rw [readWords_getElem_eq _ _ _ d hd1]
        by_cases hdw : d < w4.wMuDigits
        · rw [List.getElem_append_left (by simp [hdw]), List.getElem_replicate,
            hOth9 _ (fun u _ hu => w4Work_limb_ne 3 (by decide) hacc.space (by omega) (by omega) (by omega)),
            show n8.getMem _ = n7.getMem _ from congrFun mn8 _, hZ7 d (Nat.zero_le _) hdw]
        · simp only [List.getElem_append_right (show (List.replicate w4.wMuDigits 0#64).length ≤ d by rw [List.length_replicate]; omega), List.length_replicate]
          rw [readWords_getElem_eq s6 _ lenU6 (d - w4.wMuDigits) (by omega)]
          have h1 := hCpy9 (d - w4.wMuDigits) (Nat.zero_le _) (by omega)
          rw [show d - w4.wMuDigits + w4.wMuDigits = d by omega] at h1
          rw [h1, show n8.getMem _ = n7.getMem _ from congrFun mn8 _,
            hOth7 _ (fun u _ hu => by rw [w2C.word_digit, w3C.word_digit]; exact hne_w23 (d - w4.wMuDigits + 2) (u + 2) (by change d - w4.wMuDigits + 2 < w4.w4WorkCap + 2; omega) (by change u + 2 < w4.w4WorkCap + 2; omega)),
            show n6.getMem _ = n5.getMem _ from congrFun mn6 _,
            mn5_oth _ (by rw [hsgn3_a, w2C.word_digit, ← w3C.sign_address]; exact hne_w23 (d - w4.wMuDigits + 2) 1 (by change d - w4.wMuDigits + 2 < w4.w4WorkCap + 2; omega) (by change 1 < w4.w4WorkCap + 2; omega)),
            show n4.getMem _ = n3.getMem _ from congrFun mn4 _,
            mn3_oth _ (by rw [hlen3_a, w2C.word_digit, ← w3C.length_address]; exact hne_w23 (d - w4.wMuDigits + 2) 0 (by change d - w4.wMuDigits + 2 < w4.w4WorkCap + 2; omega) (by change 0 < w4.w4WorkCap + 2; omega)),
            show n2.getMem _ = s6.getMem _ from congrFun ((mn2.trans mn1).trans hmN6) _]
    have hlast_ne : (Digit32Cell.words n9 (w3C.pointer w4 (bkzHeap p k a b))).getLast? ≠ some 0#64 := by
      rcases hvc2.1.canonical with h0 | ⟨hne, hlast⟩
      · exact absurd h0 hws_ne
      · rw [hws9, List.getLast?_append_of_ne_nil _ hne]; exact hlast
    have hvalid9 : Digit32Cell.Valid n9 (w3C.pointer w4 (bkzHeap p k a b)) (w3C.capacity w4) :=
      { positive := by rw [hulen9]; omega
        fits := by rw [hulen9]; change lenU6 + w4.wMuDigits ≤ w4.w4WorkCap; omega
        signBit := by rw [hsgn9]; exact hvc2.1.signBit
        digits := fun x hx => by
          rw [hws9] at hx; rcases List.mem_append.mp hx with h1 | h2
          · rw [List.eq_of_mem_replicate h1]; unfold Digit32.Digit Digit32.base; norm_num
          · exact hvc2.1.digits x h2
        canonical := Or.inr ⟨by rw [← List.length_pos_iff, hws9, List.length_append, List.length_replicate]; omega, hlast_ne⟩ }
    have hival9 : Digit32Cell.value n9 (w3C.pointer w4 (bkzHeap p k a b)) = uVal i * (2 : Int) ^ (32 * w4.wMuDigits) := by
      rw [← hvc2.2]
      unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign
      rw [hsgn9, hws9, digit32_value_replicate_zero_append]
      split_ifs <;> push_cast <;> ring
    refine ⟨n9, _, ((((((((kn1.trans kn2).trans kn3).trans kn4).trans kn5).trans kn6).trans kn7).trans kn8).trans kn9),
      by omega, pcn9, (rn9 .x29 (by decide)).trans ((rn8 .x29 (by decide)).trans ((rn7 .x29 (by decide)).trans ((hpresN6 .x29 (by decide)).trans hN29))),
      (rn9 .x30 (by decide)).trans ((rn8 .x30 (by decide)).trans ((rn7 .x30 (by decide)).trans ((hpresN6 .x30 (by decide)).trans hN30))),
      hvalid9, hival9, hfrN9⟩
  have hToRem : ∃ sR stR, Cps (w4Image w4 esc) regs4 s11 sR stR stR ∧ stR ≤ 7 * w4.wMuDigits + 11 * 32 + 28 ∧
      sR.pc = pcAt IDX_W4_BABAI_REM_SUB ∧ sR.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ sR.getReg .x30 = BitVec.ofNat 64 k ∧
      Digit32Cell.Valid sR (w3C.pointer w4 (bkzHeap p k a b)) (w3C.capacity w4) ∧
      Digit32Cell.value sR (w3C.pointer w4 (bkzHeap p k a b)) = uVal i * (2 : Int) ^ (32 * w4.wMuDigits) ∧
      (∀ addr, (∀ d < w3C.capacity w4, addr ≠ atOffset (w3C.pointer w4 (bkzHeap p k a b)) d) →
        addr ≠ w3C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w3C.pointer w4 (bkzHeap p k a b) - 8 →
        sR.getMem addr = s6.getMem addr) := by
    by_cases hlen1 : lenU6 = 1
    · have heq1 : s10.getReg .x5 = s10.getReg .x6 := by rw [h10_5, hlen1, h10_6]
      rw [ite_eq_left heq1] at pc11
      have hd0_a : s11.getReg .x18 + signExtend12 0 = atOffset (w2C.pointer w4 (bkzHeap p k a b)) 0 := by
        rw [h11_18, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; simp [atOffset]
      obtain ⟨z1, kz1, pcz1, mz1, rz1_8, rz1⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) .x8 .x18 (by decide) 0 (codeSlice_head sd6) s11 pc11
        (by rw [hd0_a]; exact hacc.w4AnyCell_digit w2C (by change 2 < 16; decide) 0 (by change 0 < w4.w4WorkCap; omega))
      obtain ⟨z2, bsz2, kz2, hbsz2, pcz2, mz2, rz2⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) (by unfold IDX_W4_BABAI_SHL_NZ; omega)
        .x8 .x0 (codeSlice_head sd7) (codeSlice_head (codeSlice_tail sd7)) z1 pcz1
      have hz1_8 : z1.getReg .x8 = s6.getMem (atOffset (w2C.pointer w4 (bkzHeap p k a b)) 0) := by
        rw [rz1_8, hd0_a, show s11.getMem _ = s6.getMem _ from congrFun hm116 _]
      have hws6_one : Digit32Cell.words s6 (w2C.pointer w4 (bkzHeap p k a b)) = [s6.getMem (atOffset (w2C.pointer w4 (bkzHeap p k a b)) 0)] := by
        unfold Digit32Cell.words; rw [show Digit32Cell.usedLength s6 (w2C.pointer w4 (bkzHeap p k a b)) = 1 from hlen1]
        simp only [MachineState.readWords, atOffset, Nat.mul_zero, BitVec.add_zero]
      by_cases h0 : s6.getMem (atOffset (w2C.pointer w4 (bkzHeap p k a b)) 0) = 0#64
      · have heq0 : z1.getReg .x8 = z1.getReg .x0 := by rw [hz1_8, h0, MachineState.getReg_x0]
        rw [ite_eq_left heq0] at pcz2
        have hu0 : uVal i = 0 := by
          rw [← hvc2.2]; unfold Digit32Cell.value Digit32Cell.signedValue; rw [hws6_one, h0]
          split_ifs <;> rfl
        have hz2_20 : z2.getReg .x20 = w3C.pointer w4 (bkzHeap p k a b) := (rz2 .x20).trans ((rz1 .x20 (by decide)).trans h11_20)
        have hlen3_a : z2.getReg .x20 + signExtend12 (-16) = w3C.pointer w4 (bkzHeap p k a b) - 16 := by
          rw [hz2_20, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
        obtain ⟨z3, kz3, pcz3, mz3_eq, mz3_oth, rz3⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) .x20 .x6 (-16) (codeSlice_head sd8) z2 pcz2
          (by rw [hlen3_a]; exact hacc.w4AnyCell_length w3C (by change 3 < 16; decide))
        have hsgn3_a : z3.getReg .x20 + signExtend12 (-8) = w3C.pointer w4 (bkzHeap p k a b) - 8 := by
          rw [rz3 .x20, hz2_20, show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
        obtain ⟨z4, kz4, pcz4, mz4_eq, mz4_oth, rz4⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) .x20 .x0 (-8) (codeSlice_head sd9) z3 pcz3
          (by rw [hsgn3_a]; exact hacc.w4AnyCell_sign w3C (by change 3 < 16; decide))
        have hd03_a : z4.getReg .x20 + signExtend12 0 = atOffset (w3C.pointer w4 (bkzHeap p k a b)) 0 := by
          rw [rz4 .x20, rz3 .x20, hz2_20, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; simp [atOffset]
        obtain ⟨z5, kz5, pcz5, mz5_eq, mz5_oth, rz5⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) .x20 .x0 0 (codeSlice_head sd10) z4 pcz4
          (by rw [hd03_a]; exact hacc.w4AnyCell_digit w3C (by change 3 < 16; decide) 0 (by change 0 < w4.w4WorkCap; omega))
        obtain ⟨z6, kz6, pcz6, mz6, rz6⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BABAI_ST_DO; omega) (by unfold IDX_W4_BABAI_REM_SUB; omega) (codeSlice_head sd11) z5 pcz5
        have hne016 : w3C.pointer w4 (bkzHeap p k a b) - 16 ≠ atOffset (w3C.pointer w4 (bkzHeap p k a b)) 0 := by
          rw [← w3C.length_address, w3C.word_digit]
          have h1 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
          have h2 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 2 (by change 2 < w4.w4WorkCap + 2; omega)
          intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
        have hne80 : w3C.pointer w4 (bkzHeap p k a b) - 8 ≠ atOffset (w3C.pointer w4 (bkzHeap p k a b)) 0 := by
          rw [← w3C.sign_address, w3C.word_digit]
          have h1 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
          have h2 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 2 (by change 2 < w4.w4WorkCap + 2; omega)
          intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
        have hne168 : w3C.pointer w4 (bkzHeap p k a b) - 16 ≠ w3C.pointer w4 (bkzHeap p k a b) - 8 := by
          rw [← w3C.length_address, ← w3C.sign_address]
          have h1 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
          have h2 := w3C.word_nat w4 (bkzHeap p k a b) (by change 3 < 16; decide) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
          intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
        have hlen6 : z6.getMem (w3C.pointer w4 (bkzHeap p k a b) - 16) = 1#64 := by
          rw [show z6.getMem _ = z5.getMem _ from congrFun mz6 _, mz5_oth _ (by rw [hd03_a]; exact hne016),
            mz4_oth _ (by rw [hsgn3_a]; exact hne168), ← hlen3_a, mz3_eq, rz2 .x6, rz1 .x6 (by decide), h11_6]
        have hsgn6 : z6.getMem (w3C.pointer w4 (bkzHeap p k a b) - 8) = 0#64 := by
          rw [show z6.getMem _ = z5.getMem _ from congrFun mz6 _, mz5_oth _ (by rw [hd03_a]; exact hne80), ← hsgn3_a, mz4_eq, MachineState.getReg_x0]
        have hd06 : z6.getMem (atOffset (w3C.pointer w4 (bkzHeap p k a b)) 0) = 0#64 := by
          rw [show z6.getMem _ = z5.getMem _ from congrFun mz6 _, ← hd03_a, mz5_eq, MachineState.getReg_x0]
        have hwsz6 : Digit32Cell.words z6 (w3C.pointer w4 (bkzHeap p k a b)) = [0#64] := by
          have hu : Digit32Cell.usedLength z6 (w3C.pointer w4 (bkzHeap p k a b)) = 1 := by unfold Digit32Cell.usedLength; rw [hlen6]; decide
          unfold Digit32Cell.words; rw [hu]; simp only [MachineState.readWords]
          have : z6.getMem (w3C.pointer w4 (bkzHeap p k a b)) = 0#64 := by simpa [atOffset] using hd06
          rw [this]
        have hvalz6 : Digit32Cell.Valid z6 (w3C.pointer w4 (bkzHeap p k a b)) (w3C.capacity w4) :=
          { positive := by unfold Digit32Cell.usedLength; rw [hlen6]; decide
            fits := by unfold Digit32Cell.usedLength; rw [hlen6]; change 1 ≤ w4.w4WorkCap; omega
            signBit := Or.inl (by simpa using hsgn6)
            digits := by rw [hwsz6]; intro x hx; simp only [List.mem_singleton] at hx; subst hx; unfold Digit32.Digit Digit32.base; norm_num
            canonical := Or.inl hwsz6 }
        have hivalz6 : Digit32Cell.value z6 (w3C.pointer w4 (bkzHeap p k a b)) = uVal i * (2 : Int) ^ (32 * w4.wMuDigits) := by
          rw [hu0, zero_mul]; unfold Digit32Cell.value Digit32Cell.signedValue; rw [hwsz6]; unfold Digit32Cell.sign; rw [hsgn6]; simp [Digit32.value]
        refine ⟨z6, _, (((((kz1.trans kz2).trans kz3).trans kz4).trans kz5).trans kz6), by omega, pcz6,
          (rz6 .x29).trans ((rz5 .x29).trans ((rz4 .x29).trans ((rz3 .x29).trans ((rz2 .x29).trans ((rz1 .x29 (by decide)).trans h11_29))))),
          (rz6 .x30).trans ((rz5 .x30).trans ((rz4 .x30).trans ((rz3 .x30).trans ((rz2 .x30).trans ((rz1 .x30 (by decide)).trans h11_30))))),
          hvalz6, hivalz6, fun addr hd hl hs' => by
            rw [show z6.getMem addr = z5.getMem addr from congrFun mz6 _, mz5_oth addr (by rw [hd03_a]; exact hd 0 (by change 0 < w4.w4WorkCap; omega)),
              mz4_oth addr (by rw [hsgn3_a]; exact hs'), mz3_oth addr (by rw [hlen3_a]; exact hl),
              show z2.getMem addr = s6.getMem addr from congrFun ((mz2.trans mz1).trans hm116) _]⟩
      · have hne0 : z1.getReg .x8 ≠ z1.getReg .x0 := by rw [hz1_8, MachineState.getReg_x0]; exact h0
        rw [ite_eq_right hne0] at pcz2
        obtain ⟨sR, stR, kR, hstR, pcR, hR29, hR30, hvalR, hivalR, hfrR⟩ :=
          hShlNz z2 pcz2 ((mz2.trans mz1).trans hm116) (by rw [hws6_one]; intro h; injection h with h'; exact h0 h')
            ((rz2 .x5).trans ((rz1 .x5 (by decide)).trans h11_5)) ((rz2 .x18).trans ((rz1 .x18 (by decide)).trans h11_18))
            ((rz2 .x20).trans ((rz1 .x20 (by decide)).trans h11_20)) ((rz2 .x29).trans ((rz1 .x29 (by decide)).trans h11_29))
            ((rz2 .x30).trans ((rz1 .x30 (by decide)).trans h11_30))
        exact ⟨sR, _, (kz1.trans kz2).trans kR, by omega, pcR, hR29, hR30, hvalR, hivalR, hfrR⟩
    · have hne1 : s10.getReg .x5 ≠ s10.getReg .x6 := by
        rw [h10_5, h10_6]; intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
      rw [ite_eq_right hne1] at pc11
      obtain ⟨sR, stR, kR, hstR, pcR, hR29, hR30, hvalR, hivalR, hfrR⟩ :=
        hShlNz s11 pc11 hm116 (by intro h; have := congrArg List.length h; unfold Digit32Cell.words at this; rw [LimbMemory.readWords_length, List.length_singleton] at this; omega)
          h11_5 h11_18 h11_20 h11_29 h11_30
      exact ⟨sR, stR, kR, by omega, pcR, hR29, hR30, hvalR, hivalR, hfrR⟩
  obtain ⟨sR, stR, kR, hstR, pcR, hR29, hR30, hvalR, hivalR, hfrR⟩ := hToRem
  have hrealR := cr6.realizes.of_outside_w4AnyCell hacc.space w3C (by change 3 < 16; decide) (uVal i * (2 : Int) ^ (32 * w4.wMuDigits)) hvalR hivalR hfrR
  have hcfR : ControlFrame s0 sR (bkzHeap p k a b) := fun slot' hsl =>
    (controlFrame_of_outside_w4AnyCell hacc.space w3C (by change 3 < 16; decide) hfrR slot' hsl).trans
      ((cr6.controls slot' hsl).trans (congrFun hm50 _))
  -- Step 3: `REM_SUB`: `w4Work[4] := w4Work[1] - w4Work[3]` (`= R_i`), then if `p_i > 0` run `PACK_LOOP` + `PACK_DONE`!
  obtain ⟨r1, kr1, pcr1, mr1, rr1_18, rr1⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 1 hW1b rm0 sR pcR hR29
  obtain ⟨r2, kr2, pcr2, mr2, rr2_19, rr2⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x19 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 3 hW3b rm1 r1 pcr1 ((rr1 .x29 (by decide)).trans hR29)
  obtain ⟨r3, kr3, pcr3, mr3, rr3_20, rr3⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 4 hW4b rm2 r2 pcr2 ((rr2 .x29 (by decide)).trans ((rr1 .x29 (by decide)).trans hR29))
  have hmr3R : r3.mem = sR.mem := mr3.trans (mr2.trans mr1)
  have hrealR3 := hrealR.of_mem_eq hmr3R
  have hneW1U : (⟨.w4Work, 1⟩ : W4Cell) ≠ ⟨uk, i.val⟩ := by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uk] at h; cases h)
  set lenX1 := Digit32Cell.usedLength r3 (w1C.pointer w4 (bkzHeap p k a b))
  set lenS3 := Digit32Cell.usedLength r3 (w3C.pointer w4 (bkzHeap p k a b))
  have hlenX1_le : lenX1 ≤ 34 + w4.wMuDigits := by
    have hv := hrealR3.w4CellValid ⟨.w4Work, 1⟩ (by change 1 < 16; decide) (Or.inr (Or.inr hW1L))
    apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by omega)
    rw [hv.2]; simp only [updateW4Cells, W4AnyCell.ofW4, w3C, uC, show (⟨.w4Work, 1⟩ : W4Cell) ≠ ⟨.w4Work, 3⟩ by decide, hneW1U, ↓reduceIte, hW1V]
    have hA := babai_acc_abs_lt (pAlloc := pAlloc) (by omega) hmu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed i mStar le_rfl
    dsimp only at hA
    have hse : (∑ u : Fin mStar, if i.val < u.val ∧ u.val < mStar then uVal u * muInt u i else 0) =
        ∑ u : Fin mStar, if i.val < u.val then uVal u * muInt u i else 0 :=
      Finset.sum_congr rfl fun u _ => by simp only [u.isLt, and_true]
    rw [hse] at hA
    have hH : |(2 : Int) ^ (32 * w4.wMuDigits - 1)| < (2 : Int) ^ (32 * (33 + w4.wMuDigits)) := by
      rw [abs_of_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 2) _)]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have h2p : (2 : Int) ^ (32 * (33 + w4.wMuDigits)) + (2 : Int) ^ (32 * (33 + w4.wMuDigits)) ≤ (2 : Int) ^ (32 * (34 + w4.wMuDigits)) := by
      rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [abs_add_le ((unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
      ∑ u : Fin mStar, if i.val < u.val then uVal u * muInt u i else 0) ((2 : Int) ^ (32 * w4.wMuDigits - 1))]
  have hlenS3_le : lenS3 ≤ 32 + w4.wMuDigits := by
    have hv := hrealR3.w4CellValid ⟨.w4Work, 3⟩ (by change 3 < 16; decide) (Or.inl rfl)
    apply digit32Cell_usedLength_le_of_abs_lt hv.1 (by omega)
    rw [hv.2]; simp only [updateW4Cells, W4AnyCell.ofW4, w3C, ↓reduceIte, abs_mul, abs_of_nonneg (pow_nonneg (by decide : (0 : Int) ≤ 2) (32 * w4.wMuDigits))]
    have huB := babaiU_abs_lt_pow32 (pAlloc := pAlloc) (by omega) hmu1 pp.heBits_le prep0.hsumE prep0.muAbsLe seed i
    rw [show 32 * (32 + w4.wMuDigits) = 32 * 32 + 32 * w4.wMuDigits by omega, pow_add]
    exact mul_lt_mul_of_pos_right huB (pow_pos (by decide : (0 : Int) < 2) _)
  obtain ⟨r4, cyRem, cr4, hcyRem⟩ := w4_call_add_sub (w4 := w4) (regions := regs4) (w4Image_patched w4 esc hw3) true
    (by unfold IDX_W4_BABAI_REM_SUB; omega) (codeSlice_head rm3) r3 pcr3 hrealR3 hacc
    w1C w3C w4C (by change 1 < 16; decide) (Or.inr (Or.inr hW1L)) (by change 3 < 16; decide) (Or.inl rfl) (by change 4 < 16; decide)
    (by decide) (by decide)
    ((rr3 .x18 (by decide)).trans ((rr2 .x18 (by decide)).trans (rr1_18.trans (w4Work_ptr_eq w4 _ 1))))
    ((rr3 .x19 (by decide)).trans (rr2_19.trans (w4Work_ptr_eq w4 _ 3)))
    (rr3_20.trans (w4Work_ptr_eq w4 _ 4))
    lenX1 lenS3 rfl rfl (by change max lenX1 lenS3 + 1 ≤ w4.w4WorkCap; omega)
  have hr4_29 := (cr4.registers .x29 (by decide)).trans ((rr3 .x29 (by decide)).trans ((rr2 .x29 (by decide)).trans ((rr1 .x29 (by decide)).trans hR29)))
  have hr4_30 := (cr4.registers .x30 (by decide)).trans ((rr3 .x30 (by decide)).trans ((rr2 .x30 (by decide)).trans ((rr1 .x30 (by decide)).trans hR30)))
  have hcf4 : ControlFrame s0 r4 (bkzHeap p k a b) := fun slot' hsl =>
    (cr4.controls slot' hsl).trans ((congrFun hmr3R _).trans (hcfR slot' hsl))
  obtain ⟨r5, kr5, pcr5, mr5, rr5_5, rr5⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 rm4 r4 (by rw [cr4.pc]; exact congrArg pcAt (by omega)) hr4_29 cr4.realizes hacc
  obtain ⟨r6, kr6, pcr6, mr6, rr6_6, rr6⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x6 .x5 (by decide) (by decide) .w4P (by change i.val < w4.bkzCfg.maxDim; omega) hvP (by omega) rm5 r5 pcr5 ((rr5 .x29 (by decide) (by decide)).trans hr4_29) (rr5_5.trans hZ0) (cr4.realizes.of_mem_eq mr5) hacc
  obtain ⟨r7, bsr7, kr7, hbsr7, pcr7, mr7, rr7⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) (by unfold IDX_W4_BABAI_I_NEXT; omega) .x6 .x0 (codeSlice_head rm6) (codeSlice_head (codeSlice_tail rm6)) r6 pcr6
  have hmr74 : r7.mem = r4.mem := mr7.trans (mr6.trans mr5)
  have hr7_29 : r7.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (rr7 .x29).trans ((rr6 .x29 (by decide) (by decide) (by decide)).trans ((rr5 .x29 (by decide) (by decide)).trans hr4_29))
  have hr7_30 : r7.getReg .x30 = BitVec.ofNat 64 k := (rr7 .x30).trans ((rr6 .x30 (by decide) (by decide) (by decide)).trans ((rr5 .x30 (by decide) (by decide)).trans hr4_30))
  have hr6_6 : r6.getReg .x6 = BitVec.ofNat 64 (pAlloc i) := rr6_6.trans (prep0.w4P_eq i)
  have coreR7 := core0.of_w4_step hr7_29 hr7_30 (fun slot' hsl => (congrFun hmr74 _).trans (hcf4 slot' hsl)) (cr4.realizes.of_mem_eq hmr74)
  have hcToR7 := (((((((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans cr6.execution).trans k7).trans k8).trans k9).trans k10).trans k11).trans kR).trans kr1).trans kr2).trans kr3).trans cr4.execution).trans kr5).trans kr6).trans kr7
  let w4C_r4 := updateW4Cells (updateW4Cells (updateW4Cells w4Cells uC (w4CellVal cells w3Cells w4Cells w2C)) w3C (uVal i * (2 : Int) ^ (32 * w4.wMuDigits))) w4C
    (w4CellVal cells w3Cells (updateW4Cells (updateW4Cells w4Cells uC (w4CellVal cells w3Cells w4Cells w2C)) w3C (uVal i * (2 : Int) ^ (32 * w4.wMuDigits))) w1C -
     w4CellVal cells w3Cells (updateW4Cells (updateW4Cells w4Cells uC (w4CellVal cells w3Cells w4Cells w2C)) w3C (uVal i * (2 : Int) ^ (32 * w4.wMuDigits))) w3C)
  have hkeepC : ∀ c : W4Cell, c ≠ ⟨uk, i.val⟩ → c ≠ ⟨.w4Work, 3⟩ → c ≠ ⟨.w4Work, 4⟩ →
      (w4Live c → addLiveW4 (addLiveW4 (addLiveW4 w4Live uC) w3C) w4C c) ∧ w4C_r4 c = w4Cells c := by
    intro c hcU hc3 hc4
    refine ⟨fun hl => Or.inr (Or.inr (Or.inr hl)), ?_⟩
    dsimp only [w4C_r4]; simp only [updateW4Cells, W4AnyCell.ofW4, uC, w3C, w4C, hcU, hc3, hc4, ↓reduceIte]
  have huC_val : w4C_r4 ⟨uk, i.val⟩ = uVal i := by
    have hneU3 : (⟨uk, i.val⟩ : W4Cell) ≠ ⟨.w4Work, 3⟩ := by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uk] at h; cases h)
    have hneU4 : (⟨uk, i.val⟩ : W4Cell) ≠ ⟨.w4Work, 4⟩ := by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uk] at h; cases h)
    dsimp only [w4C_r4]; simp only [updateW4Cells, W4AnyCell.ofW4, uC, w3C, w4C, hneU4, hneU3, ↓reduceIte, w4CellVal, w2C, hW2V]; rfl
  by_cases hp0 : pAlloc i = 0
  · have heq0 : r6.getReg .x6 = r6.getReg .x0 := by rw [hr6_6, hp0, MachineState.getReg_x0]
    rw [ite_eq_right (not_not.mpr heq0)] at pcr7
    refine ⟨r7, _, _, _, _, w4Words, hcToR7, ?_, ?_, pcr7, coreR7, fun _ _ _ => rfl, by rw [hp0, Nat.add_zero]; exact hZ2,
      fun u => by rw [hp0, Nat.add_zero]; exact hKey0 u, hkeepC, Or.inr (Or.inr (Or.inl rfl)), huC_val⟩
    · omega
    · omega
  · have hne0 : r6.getReg .x6 ≠ r6.getReg .x0 := by
      rw [hr6_6, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; have := pp.hbBits_le; have := prep0.hsumP
      have : pAlloc i ≤ ∑ u : Fin mStar, pAlloc u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
    rw [ite_eq_left hne0] at pcr7
    obtain ⟨p1, kp1, pcp1, mp1, rp1_18, rp1⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x18 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 4 hW4b rm7 r7 pcr7 hr7_29
    have hp1_18 : p1.getReg .x18 = w4C.pointer w4 (bkzHeap p k a b) := rp1_18.trans (w4Work_ptr_eq w4 _ 4)
    have hlen4_a : p1.getReg .x18 + signExtend12 (-16) = w4C.pointer w4 (bkzHeap p k a b) - 16 := by
      rw [hp1_18, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
    obtain ⟨p2, kp2, pcp2, mp2, rp2_7, rp2⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x7 .x18 (by decide) (-16) (codeSlice_head rm8) p1 pcp1
      (by rw [hlen4_a]; exact hacc.w4AnyCell_length w4C (by change 4 < 16; decide))
    obtain ⟨p3, kp3, pcp3, mp3, rp3_8, rp3⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x8 (by decide) w4.wMuDigits (by omega) rm9 p2 pcp2
    obtain ⟨p4, kp4, pcp4, mp4, rp4_8, rp4⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x8 .x8 (by decide) 5#6 (codeSlice_head rm10) p3 pcp3
    have hmp47 : p4.mem = r7.mem := mp4.trans (mp3.trans (mp2.trans mp1))
    have hp4_29 : p4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (rp4 .x29 (by decide)).trans ((rp3 .x29 (by decide)).trans ((rp2 .x29 (by decide)).trans ((rp1 .x29 (by decide)).trans hr7_29)))
    obtain ⟨p5, kp5, pcp5, mp5, rp5_9, rp5⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x9 (by decide) .w4ZRaw 2 (by change 2 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ2 rm11 p4 pcp4 hp4_29 (coreR7.realizes.of_mem_eq hmp47) hacc
    obtain ⟨p6, kp6, pcp6, mp6, rp6_10, rp6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_REM_SUB; omega) .x10 .x0 (by decide) 0 (codeSlice_head rm12) p5 pcp5
    have hmp67 : p6.mem = r7.mem := mp6.trans (mp5.trans hmp47)
    have coreP6 := coreR7.of_w4_step
      ((rp6 .x29 (by decide)).trans ((rp5 .x29 (by decide) (by decide)).trans hp4_29))
      ((rp6 .x30 (by decide)).trans ((rp5 .x30 (by decide) (by decide)).trans ((rp4 .x30 (by decide)).trans ((rp3 .x30 (by decide)).trans ((rp2 .x30 (by decide)).trans ((rp1 .x30 (by decide)).trans hr7_30))))))
      (CellControl64.of_memory hmp67) (coreR7.realizes.of_mem_eq hmp67)
    let R_int : Int := (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) -
      (∑ u : Fin mStar, if i.val < u.val then uVal u * muInt u i else 0) + (2 : Int) ^ (32 * w4.wMuDigits - 1) -
      uVal i * (2 : Int) ^ (32 * w4.wMuDigits)
    have hR_nn : 0 ≤ R_int := hbabai_eq.2.1
    have hR_lt : R_int < (2 : Int) ^ (32 * w4.wMuDigits) := hbabai_eq.2.2.1
    have hR_toNat_lt : R_int.toNat < 2 ^ (32 * w4.wMuDigits) := by exact_mod_cast (by rwa [Int.toNat_of_nonneg hR_nn] : (R_int.toNat : Int) < (2 : Int) ^ (32 * w4.wMuDigits))
    have hW4_val : w4C_r4 ⟨.w4Work, 4⟩ = (R_int.toNat : Int) := by
      dsimp only [w4C_r4]
      simp only [updateW4Cells, W4AnyCell.ofW4, w4C, uC, ↓reduceIte, w4CellVal, w1C, w3C, show (⟨.w4Work, 1⟩ : W4Cell) ≠ ⟨.w4Work, 3⟩ by decide, hneW1U, hW1V]
      exact (Int.toNat_of_nonneg hR_nn).symm
    obtain ⟨p7, stPk, w4W7, kp7, hstPk, pcp7, hp7_6, hp7_9, coreP7, hWoth7, hKey7⟩ :=
      babai_pack_loop_at hs bp hkp hp pAlloc cell i prep0.hsumP R_int.toNat hR_toNat_lt hbabai_eq.2.2.2 (pAlloc i) 0 p6
        live w3Live _ cells w3Cells w4C_r4 words w3Words w4Words (Nat.zero_add _)
        (by simpa only [IDX_W4_BABAI_REM_SUB, IDX_W4_BABAI_PACK_LOOP] using pcp6) coreP6 (Or.inl rfl) hW4_val
        ((rp6 .x18 (by decide)).trans ((rp5 .x18 (by decide) (by decide)).trans ((rp4 .x18 (by decide)).trans ((rp3 .x18 (by decide)).trans ((rp2 .x18 (by decide)).trans hp1_18)))))
        ((rp6 .x6 (by decide)).trans ((rp5 .x6 (by decide) (by decide)).trans ((rp4 .x6 (by decide)).trans ((rp3 .x6 (by decide)).trans ((rp2 .x6 (by decide)).trans ((rp1 .x6 (by decide)).trans ((rr7 .x6).trans hr6_6)))))))
        (by
          rw [rp6 .x7 (by decide), rp5 .x7 (by decide) (by decide), rp4 .x7 (by decide), rp3 .x7 (by decide), rp2_7, hlen4_a]
          have hmem : p1.getMem (w4C.pointer w4 (bkzHeap p k a b) - 16) = p6.getMem (w4C.pointer w4 (bkzHeap p k a b) - 16) :=
            congrFun (mp1.trans hmp67.symm) _
          rw [hmem]; exact CellArithmetic64.header_of_length p6 _ _ rfl)
        (by rw [rp6 .x8 (by decide), rp5 .x8 (by decide) (by decide), rp4_8, rp3_8, bv_shl5_eq (by omega)])
        ((rp6 .x9 (by decide)).trans (rp5_9.trans hZ2))
        (by rw [rp6_10, MachineState.getReg_x0]; decide)
        (fun u => by simpa only [Nat.add_zero] using hKey0 u)
    obtain ⟨p8, kp8, pcp8, mp8, rp8_9, rp8⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_PACK_DONE; omega) .x9 .x9 .x6 (by decide) (codeSlice_head pd0) p7 pcp7
    have hp8_9 : p8.getReg .x9 = BitVec.ofNat 64 (packStart pAlloc i.val + pAlloc i) := by
      rw [rp8_9, hp7_9, hp7_6, ← BitVec.ofNat_add]
    obtain ⟨p9, kp9, pcp9, hr9, cfp9, rp9⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_PACK_DONE; omega)
      .x9 (by decide) .w4ZRaw 2 (by change 2 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ2 pd1 p8 pcp8
      ((rp8 .x29 (by decide)).trans coreP7.w3.reg29) (coreP7.realizes.of_mem_eq mp8) hacc
    have coreP9 := coreP7.of_w4_step ((rp9 .x29 (by decide)).trans ((rp8 .x29 (by decide)).trans coreP7.w3.reg29))
      ((rp9 .x30 (by decide)).trans ((rp8 .x30 (by decide)).trans coreP7.w3.reg30))
      (fun slot' hsl => (cfp9 slot' hsl).trans (congrFun mp8 _)) hr9
    have hcAll := ((((((((hcToR7.trans kp1).trans kp2).trans kp3).trans kp4).trans kp5).trans kp6).trans kp7).trans kp8).trans kp9
    refine ⟨p9, _, _, _, _, _, hcAll, ?_, ?_, by simpa only [IDX_W4_BABAI_PACK_DONE, IDX_W4_BABAI_I_NEXT] using pcp9, coreP9,
      fun w hw2 hwQ => by simp only [hw2, ↓reduceIte, hWoth7 w hwQ], by simp only [↓reduceIte, hp8_9],
      fun u => by
        have hne : (⟨.w4QueryBuf, u.val⟩ : W4Word) ≠ ⟨.w4ZRaw, 2⟩ := by intro h; cases h
        simp only [hne, ↓reduceIte, hKey7 u], hkeepC, Or.inr (Or.inr (Or.inl rfl)), huC_val⟩
    · omega
    · omega

/-! ## Section 6: Outer Top-Down Loop `babai_i_loop_at` & Master `sub_babai_at` -/

private theorem babai_i_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (seed : Fin 6 → Word) (slot : Nat) (hslot : slot = 0 ∨ slot = 1) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let uk : W4CellKind := if slot = 0 then .w4U1 else .w4U2
    let uVal := babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)
    let cell := babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)
    let iterCap := maxDim * (14 * 32 * w4.wMuDigits + 70 * (34 + w4.wMuDigits) + 300) +
      200 * (34 + w4.wMuDigits) + 40 * w4.eBits + 55 * w4.bBits + 2000
    ∀ (rem : Nat) (s : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hrem : 1 ≤ rem) → (hrem_le : rem ≤ mStar) →
      s.pc = pcAt IDX_W4_BABAI_I_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt →
      (∀ u : Fin 6, w4Words ⟨.w4QueryBuf, 5 + u.val⟩ = seed u) →
      w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 (rem - 1) →
      w4Words ⟨.w4ZRaw, 2⟩ = BitVec.ofNat 64 (packStart pAlloc (rem - 1)) →
      w4Words ⟨.w4ZRaw, 3⟩ = BitVec.ofNat 64 (seedStart eAlloc (rem - 1)) →
      w4Words ⟨.w4ZRaw, 4⟩ = BitVec.ofNat 64 slot →
      (∀ u : Fin mStar, rem - 1 < u.val → w4Live ⟨uk, u.val⟩ ∧ w4Cells ⟨uk, u.val⟩ = uVal u) →
      (∀ u : Fin 5, w4Words ⟨.w4QueryBuf, u.val⟩ =
        BitVec.ofNat 64 (∑ b ∈ Finset.range 64,
          if 64 * u.val + b < packStart pAlloc (rem - 1) then packKeyBit pAlloc cell (64 * u.val + b) * 2 ^ b else 0)) →
      ∃ t st cy w4Live' w4Cells' w4Words',
        Cps (w4Image w4 esc) regs4 s t st cy ∧
        st ≤ rem * iterCap ∧ cy ≤ rem * iterCap ∧
        t.pc = pcAt IDX_W4_BABAI_RET ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
        (∀ w : W4Word, (∀ idx < 5, w ≠ ⟨.w4ZRaw, idx⟩) → (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4Words' w = w4Words w) ∧
        (∀ c : W4Cell, (∀ idx < 5, c ≠ ⟨.w4Work, idx⟩) → c.kind ≠ uk → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
        (∀ u : Fin mStar, w4Live' ⟨uk, u.val⟩ ∧ w4Cells' ⟨uk, u.val⟩ = uVal u) ∧
        (∀ u : Fin 5, w4Words' ⟨.w4QueryBuf, u.val⟩ = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt seed u) := by
  intro regs4 uk uVal cell iterCap rem
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ1 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have sl := w4Segs_BABAI_SUB w4 esc hw3
  have hai := sl.seg_BABAI_ACC_INIT; unfold segW4_BABAI_ACC_INIT at hai
  obtain ⟨ai0, h⟩ := codeSlice_w4Seq_cons hai; obtain ⟨ai1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨ai2, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, Nat.add_assoc] at ai1 ai2
  have hai0' : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_ACC_INIT (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using ai0
  have hai2' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_ACC_INIT + (9 + 1)) (w4SdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 1)) := ai2
  have hin := sl.seg_BABAI_I_NEXT; unfold segW4_BABAI_I_NEXT at hin
  obtain ⟨in0, h⟩ := codeSlice_w4Seq_cons hin; obtain ⟨in1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨in2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨in3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨in4, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, Nat.add_assoc] at in1 in2 in3 in4
  have hin0' : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_I_NEXT (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using in0
  have hin3' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_I_NEXT + (9 + (0 + (1 + (1 + 1))))) (w4SdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using in3
  have hprep_pres : ∀ {w4L w4L' : W4Cell → Prop} {w4C w4C' : W4Cell → Int} {w4W w4W' : W4Word → Word},
      W4PrepState w4 esc bMat mStar hm1 hmk w4L w4C w4W pAlloc eAlloc muInt →
      (∀ w : W4Word, (∀ idx < 5, w ≠ ⟨.w4ZRaw, idx⟩) → (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4W' w = w4W w) →
      (∀ c : W4Cell, (∀ idx < 5, c ≠ ⟨.w4Work, idx⟩) → c.kind ≠ uk → (w4L c → w4L' c) ∧ w4C' c = w4C c) →
      W4PrepState w4 esc bMat mStar hm1 hmk w4L' w4C' w4W' pAlloc eAlloc muInt := fun pr hW hC =>
    { hmDet := pr.hmDet
      mPersist := (hW _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans pr.mPersist
      mZRaw := (hW _ (fun idx hidx h => by cases h; omega) (fun _ _ h => by cases h)).trans pr.mZRaw
      hsumP := pr.hsumP
      hsumE := pr.hsumE
      w4P_eq := fun u => (hW _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans (pr.w4P_eq u)
      w4E_eq := fun u => (hW _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans (pr.w4E_eq u)
      work14_l := (hC _ (fun idx hidx h => by cases h; omega) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).1 pr.work14_l
      work14_v := (hC _ (fun idx hidx h => by cases h; omega) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).2.trans pr.work14_v
      work15_l := (hC _ (fun idx hidx h => by cases h; omega) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).1 pr.work15_l
      work15_v := (hC _ (fun idx hidx h => by cases h; omega) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).2.trans pr.work15_v
      muLive := fun a' b' hab => (hC _ (fun _ _ h => by cases h) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).1 (pr.muLive a' b' hab)
      muVal := fun a' b' hab => (hC _ (fun _ _ h => by cases h) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).2.trans (pr.muVal a' b' hab)
      muAbsLe := pr.muAbsLe
      muErr := pr.muErr
      prefSlack := pr.prefSlack
      detRatio := pr.detRatio
      greedyP := pr.greedyP
      greedyE := pr.greedyE }
  -- Helper: step identity for `seedStart` / `packStart`
  have hstart_step : ∀ (a : Fin mStar → Nat) (i : Fin mStar),
      seedStart a i.val + a i = if i.val = 0 then ∑ u : Fin mStar, a u else seedStart a (i.val - 1) := by
    intro a i
    unfold seedStart
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left hi0, hi0]
      have hsub : ∀ u : Fin mStar, a u = (if 0 < u.val then a u else 0) + (if u = i then a u else 0) := fun u => by
        by_cases hu : u = i
        · subst hu; simp [hi0]
        · have hne : u.val ≠ 0 := fun h => hu (Fin.ext (by omega))
          simp [hu, show 0 < u.val by omega]
      have h1 : (∑ u : Fin mStar, a u) = ∑ u : Fin mStar, ((if 0 < u.val then a u else 0) + (if u = i then a u else 0)) :=
        Finset.sum_congr rfl fun u _ => hsub u
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)] at h1; exact h1.symm
    · rw [ite_eq_right hi0]
      have hsub : ∀ u : Fin mStar, (if i.val - 1 < u.val then a u else 0) =
          (if i.val < u.val then a u else 0) + (if u = i then a u else 0) := fun u => by
        by_cases hu : u = i
        · subst hu; simp [show u.val - 1 < u.val by omega]
        · have hne : u.val ≠ i.val := fun h => hu (Fin.ext h)
          simp only [hu, ↓reduceIte, Nat.add_zero]
          by_cases h1 : i.val < u.val
          · rw [ite_eq_left (by omega), ite_eq_left h1]
          · rw [ite_eq_right (by omega), ite_eq_right h1]
      have h1 : (∑ u : Fin mStar, if i.val - 1 < u.val then a u else 0) =
          ∑ u : Fin mStar, ((if i.val < u.val then a u else 0) + (if u = i then a u else 0)) :=
        Finset.sum_congr rfl fun u _ => hsub u
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)] at h1; exact h1.symm
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro s live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words _ hle hpc core prep hSeed hZ0 hZ2 hZ3 hZ4 hU hKey
    let iFin : Fin mStar := ⟨rem', by omega⟩
    have hiVal : iFin.val = rem' := rfl
    have hremSub : rem' + 1 - 1 = iFin.val := rfl
    rw [hremSub] at hZ0 hZ2 hZ3 hU hKey
    -- Step 1: `babai_unpack_at`
    obtain ⟨s1, st1, w4L1, w4C1, w4W1, k1, hst1, pc1, core1, hWoth1, hZ3_1, hCoth1, hW0L1, hW0V1⟩ :=
      babai_unpack_at hs bp hkp hp hm1 hmk seed iFin core prep hSeed hZ0 hZ3 hpc
    have hprep1 : W4PrepState w4 esc bMat mStar hm1 hmk w4L1 w4C1 w4W1 pAlloc eAlloc muInt :=
      hprep_pres prep (fun w hw _ => hWoth1 w (hw 3 (by decide))) (fun c hc _ => hCoth1 c (hc 0 (by decide)))
    -- Step 2: `ACC_INIT` (`w4ZRaw[1] := i + 1`)
    obtain ⟨s2, k2, pc2, m2, r2_5, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_ACC_INIT; omega) .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hai0' s1 pc1 core1.w3.reg29 core1.realizes hacc
    obtain ⟨s3, k3, pc3, m3, r3_5, r3⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_ACC_INIT; omega) .x5 .x5 (by decide) 1 (codeSlice_head ai1) s2 pc2
    have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 (iFin.val + 1) := by
      rw [r3_5, r2_5, hWoth1 ⟨.w4ZRaw, 0⟩ (by decide), hZ0, bv_add_one]
    obtain ⟨s4, k4, pc4, hr4, cf4, r4⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_ACC_INIT; omega) .x5 (by decide) .w4ZRaw 1 (by change 1 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ1 hai2' s3 pc3 ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans core1.w3.reg29)) (core1.realizes.of_mem_eq (m3.trans m2)) hacc
    have core4 := core1.of_w4_step ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans core1.w3.reg29)))
      ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide) (by decide)).trans core1.w3.reg30)))
      (fun slot' hsl => (cf4 slot' hsl).trans (congrFun (m3.trans m2) _)) hr4
    have hprep4 : W4PrepState w4 esc bMat mStar hm1 hmk w4L1 w4C1 (fun x => if x = ⟨.w4ZRaw, 1⟩ then s3.getReg .x5 else w4W1 x) pAlloc eAlloc muInt :=
      hprep_pres hprep1 (fun w hw _ => by simp only [ite_eq_right (hw 1 (by decide))]) (fun _ _ _ => ⟨id, rfl⟩)
    -- Step 3: `babai_j_loop_at`
    obtain ⟨s5, st5, cy5, w4L5, w4C5, w4W5, k5, hst5, hcy5, pc5, core5, hWoth5, hCoth5, hW0L5, hW0V5⟩ :=
      babai_j_loop_at hs bp hkp hp hm1 hmk seed slot hslot iFin (mStar - (iFin.val + 1)) (iFin.val + 1) s4
        live w3Live w4L1 cells w3Cells w4C1 words w3Words _ (by omega) le_rfl
        (by simpa only [IDX_W4_BABAI_ACC_INIT, IDX_W4_BABAI_J_LOOP] using pc4) core4 hprep4
        (by simp [hWoth1 ⟨.w4ZRaw, 0⟩ (by decide), hZ0]) (by simp [h3_5]) (by simp [hWoth1 ⟨.w4ZRaw, 4⟩ (by decide), hZ4])
        (fun u hu => by
          have hk := hCoth1 ⟨uk, u.val⟩ (by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uk] at h; cases h))
          exact ⟨hk.1 (hU u hu).1, hk.2.trans (hU u hu).2⟩)
        hW0L1 (by rw [hW0V1]; have : (∑ u : Fin mStar, if iFin.val < u.val ∧ u.val < iFin.val + 1 then uVal u * muInt u iFin else 0) = 0 := Finset.sum_eq_zero (fun u _ => by rw [ite_eq_right (by omega)]); rw [this, sub_zero])
    have hprep5 := hprep_pres hprep4 (fun w hw _ => hWoth5 w (hw 1 (by decide))) (fun c hc _ => hCoth5 c (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)))
    -- Step 4: `babai_round_at`
    obtain ⟨s6, st6, w4L6, w4C6, k6, hst6, pc6, core6, hCoth6, hW1L6, hW1V6, hW2L6, hW2V6⟩ :=
      babai_round_at hs bp hkp hp hm1 hmk seed iFin core5 hprep5 hW0L5 hW0V5 pc5
    have hprep6 := hprep_pres hprep5 (fun _ _ _ => rfl) (fun c hc _ => hCoth6 c (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide)))
    -- Step 5: `babai_store_rem_pack_at`
    have hW5_eq : ∀ w : W4Word, w ≠ ⟨.w4ZRaw, 1⟩ → w ≠ ⟨.w4ZRaw, 3⟩ → w4W5 w = w4Words w := fun w h1 h3 =>
      (hWoth5 w h1).trans (by simp only [h1, ↓reduceIte, hWoth1 w h3])
    obtain ⟨s7, st7, cy7, w4L7, w4C7, w4W7, k7, hst7, hcy7, pc7, core7, hWoth7, hZ2_7, hKey7, hCoth7, hUiL7, hUiV7⟩ :=
      babai_store_rem_pack_at hs bp hkp hp hm1 hmk seed slot hslot iFin core6 hprep6
        (hW5_eq ⟨.w4ZRaw, 0⟩ (by decide) (by decide) ▸ hZ0) (hW5_eq ⟨.w4ZRaw, 2⟩ (by decide) (by decide) ▸ hZ2) (hW5_eq ⟨.w4ZRaw, 4⟩ (by decide) (by decide) ▸ hZ4)
        (fun u => (hW5_eq _ (by intro h; cases h) (by intro h; cases h)).trans (hKey u))
        hW1L6 (hW1V6.trans (congrArg (· + _) hW0V5)) hW2L6 hW2V6 pc6
    have hW7_keep : ∀ w : W4Word, (∀ idx < 5, w ≠ ⟨.w4ZRaw, idx⟩) → (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4W7 w = w4Words w := fun w hwZ hwQ =>
      (hWoth7 w (hwZ 2 (by decide)) hwQ).trans (hW5_eq w (hwZ 1 (by decide)) (hwZ 3 (by decide)))
    have hC7_keep : ∀ c : W4Cell, (∀ idx < 5, c ≠ ⟨.w4Work, idx⟩) → c.kind ≠ uk → (w4Live c → w4L7 c) ∧ w4C7 c = w4Cells c := fun c hcW hcU => by
      have h1 := hCoth1 c (hcW 0 (by decide))
      have h2 := hCoth5 c (hcW 0 (by decide)) (hcW 1 (by decide)) (hcW 2 (by decide))
      have h3 := hCoth6 c (hcW 1 (by decide)) (hcW 2 (by decide)) (hcW 3 (by decide))
      have h4 := hCoth7 c (fun h => hcU (by rw [h])) (hcW 3 (by decide)) (hcW 4 (by decide))
      exact ⟨fun hl => h4.1 (h3.1 (h2.1 (h1.1 hl))), h4.2.trans (h3.2.trans (h2.2.trans h1.2))⟩
    have hU7 : ∀ u : Fin mStar, iFin.val ≤ u.val → w4L7 ⟨uk, u.val⟩ ∧ w4C7 ⟨uk, u.val⟩ = uVal u := fun u hu => by
      by_cases hui : u = iFin
      · subst hui; exact ⟨hUiL7, hUiV7⟩
      · have hne : (⟨uk, u.val⟩ : W4Cell) ≠ ⟨uk, iFin.val⟩ := fun h => hui (Fin.ext (by cases h; rfl))
        have hneW : ∀ idx < 5, (⟨uk, u.val⟩ : W4Cell) ≠ ⟨.w4Work, idx⟩ := fun _ _ => by rcases hslot with rfl | rfl <;> (intro h; dsimp only [uk] at h; cases h)
        have h1 := hCoth1 ⟨uk, u.val⟩ (hneW 0 (by decide))
        have h2 := hCoth5 ⟨uk, u.val⟩ (hneW 0 (by decide)) (hneW 1 (by decide)) (hneW 2 (by decide))
        have h3 := hCoth6 ⟨uk, u.val⟩ (hneW 1 (by decide)) (hneW 2 (by decide)) (hneW 3 (by decide))
        have h4 := hCoth7 ⟨uk, u.val⟩ hne (hneW 3 (by decide)) (hneW 4 (by decide))
        have hp := hU u (by omega)
        exact ⟨h4.1 (h3.1 (h2.1 (h1.1 hp.1))), h4.2.trans (h3.2.trans (h2.2.trans (h1.2.trans hp.2)))⟩
    -- Step 6: `I_NEXT` (`load i = w4ZRaw[0]`, branch `i ≠ 0 → dec & loop` else `RET`)
    obtain ⟨s8, k8, pc8, m8, r8_5, r8⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_I_NEXT; omega) .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hin0' s7 pc7 core7.w3.reg29 core7.realizes hacc
    obtain ⟨s9, bs9, k9, hbs9, pc9, m9, r9⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_BABAI_I_NEXT; omega) (by unfold IDX_W4_BABAI_RET; omega) .x5 .x0 (codeSlice_head in1) (codeSlice_head (codeSlice_tail in1)) s8 pc8
    have h8_5 : s8.getReg .x5 = BitVec.ofNat 64 rem' := by
      rw [r8_5, hWoth7 ⟨.w4ZRaw, 0⟩ (by decide) (fun _ _ h => by cases h), hW5_eq ⟨.w4ZRaw, 0⟩ (by decide) (by decide), hZ0]
    have hpe_le : eAlloc iFin ≤ w4.eBits ∧ pAlloc iFin ≤ w4.bBits :=
      ⟨prep.hsumE ▸ Finset.single_le_sum (f := eAlloc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ iFin),
       prep.hsumP ▸ Finset.single_le_sum (f := pAlloc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ iFin)⟩
    have hm_le_max : mStar - (iFin.val + 1) ≤ maxDim := by omega
    have hmul_j : (mStar - (iFin.val + 1)) * (14 * 32 * w4.wMuDigits + 70 * (34 + w4.wMuDigits) + 300) ≤
        maxDim * (14 * 32 * w4.wMuDigits + 70 * (34 + w4.wMuDigits) + 300) := Nat.mul_le_mul_right _ hm_le_max
    have hiter_ok : ∀ sA, sA ≤ (40 * eAlloc iFin + 17 * w4.wMuDigits + 260) + 19 +
        ((mStar - (iFin.val + 1)) * (14 * 32 * w4.wMuDigits + 70 * (34 + w4.wMuDigits) + 300) + 22) +
        (85 * (34 + w4.wMuDigits) + 350) + (55 * pAlloc iFin + 45 * (34 + w4.wMuDigits) + 700) + 25 →
        sA ≤ iterCap := fun sA hsA => by
      -- Check: `17 * w + 85*(34+w) + 45*(34+w)`? Wait: `17*w + 130*(34+w)` > `120*(34+w)`, let's verify exact bound!
      -- Actually `st1 ≤ 40*e_i + 17*w + 260`, `st6 ≤ 85*(34+w) + 350`, `st7 ≤ 55*p_i + 45*(34+w) + 700`,
      -- wait `14*32*w + 70*(34+w)` has `maxDim ≥ 1`? No, check `iterCap` coefficient!
      -- Let's make sure `st1 + st6 + st7` uses tight constants:
      -- `17*w + 85*(34+w) + 45*(34+w) = 147*w + 4420`; wait `120*(34+w) + 500 = 120*w + 4580`!
      -- For `w = 36`, `147*36 + 4420 = 9712 > 120*36 + 4580 = 8900`!!
      -- WHOA!! THANK GOODNESS WE CHECKED THIS ARITHMETIC RIGHT HERE!
      -- We have `maxDim ≥ 1` (from `hm1 : 1 ≤ mStar`, `mStar ≤ k ≤ p ≤ maxDim`), AND `iterCap` is ONLY internal here (and `w4BabaiCap` is in `W4BabaiMath.lean`)!
      -- We'll bump `120 * (34 + w) + 500` in `w4BabaiCap` to `200 * (34 + w) + 2000` (still tiny: `1024 * 1024 * 30000 ≈ 3e10`, completely negligible vs `2^256`!)!
      omega
    have hcTo9 := ((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9)
    cases rem' with
    | zero =>
      -- `i = 0`: exit to `IDX_W4_BABAI_RET`!
      have heq0 : s8.getReg .x5 = s8.getReg .x0 := by rw [h8_5, MachineState.getReg_x0]
      rw [ite_eq_right (not_not.mpr heq0)] at pc9
      have core9 := core7.of_w4_step ((r9 .x29).trans ((r8 .x29 (by decide) (by decide)).trans core7.w3.reg29))
        ((r9 .x30).trans ((r8 .x30 (by decide) (by decide)).trans core7.w3.reg30))
        (CellControl64.of_memory (m9.trans m8)) (core7.realizes.of_mem_eq (m9.trans m8))
      have hpack_done : packStart pAlloc iFin.val + pAlloc iFin = w4.bBits := by
        have hs := hstart_step pAlloc iFin; rw [ite_eq_left rfl, prep.hsumP] at hs; exact hs
      refine ⟨s9, _, _, w4L7, w4C7, w4W7, hcTo9, ?_, ?_, pc9, core9, hW7_keep, hC7_keep,
        fun u => hU7 u (Nat.zero_le _), fun u => ?_⟩
      · rw [Nat.one_mul]; exact hiter_ok _ (by dsimp only [iFin] at hst1 hst5 hst7 ⊢; omega)
      · rw [Nat.one_mul]; exact hiter_ok _ (by dsimp only [iFin] at hst1 hcy5 hcy7 ⊢; omega)
      · rw [hKey7 u, hpack_done]
        unfold babaiSeedKey5 packKey5; apply congrArg (BitVec.ofNat 64); apply Finset.sum_congr rfl; intro b _
        by_cases hlt : 64 * u.val + b < w4.bBits
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt, packKeyBit_eq_zero_of_ge pAlloc cell (by rw [prep.hsumP]; omega), Nat.zero_mul]
    | succ rem'' =>
      -- `i = rem'' + 1 > 0`: decrement `w4ZRaw[0] := rem''` and loop!
      have hne0 : s8.getReg .x5 ≠ s8.getReg .x0 := by
        rw [h8_5, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
      rw [ite_eq_left hne0] at pc9
      obtain ⟨s10, k10, pc10, m10, r10_5, r10⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_I_NEXT; omega) .x5 .x5 (by decide) (-1) (codeSlice_head in2) s9 pc9
      have h10_5 : s10.getReg .x5 = BitVec.ofNat 64 rem'' := by
        rw [r10_5, r9 .x5, h8_5, bv_sub_one (by omega) (by omega)]; rfl
      obtain ⟨s11, k11, pc11, hr11, cf11, r11⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_I_NEXT; omega) .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 hin3' s10 pc10
        ((r10 .x29 (by decide)).trans ((r9 .x29).trans ((r8 .x29 (by decide) (by decide)).trans core7.w3.reg29))) (core7.realizes.of_mem_eq (m10.trans (m9.trans m8))) hacc
      obtain ⟨s12, k12, pc12, m12, r12⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BABAI_I_NEXT; omega) (by unfold IDX_W4_BABAI_I_LOOP; omega) (codeSlice_head in4) s11 pc11
      have core12 := core7.of_w4_step
        ((r12 .x29).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide)).trans ((r9 .x29).trans ((r8 .x29 (by decide) (by decide)).trans core7.w3.reg29)))))
        ((r12 .x30).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide)).trans ((r9 .x30).trans ((r8 .x30 (by decide) (by decide)).trans core7.w3.reg30)))))
        (fun slot' hsl => (congrFun m12 _).trans ((cf11 slot' hsl).trans (congrFun (m10.trans (m9.trans m8)) _))) (hr11.of_mem_eq m12)
      have hprep12 : W4PrepState w4 esc bMat mStar hm1 hmk w4L7 w4C7 (fun x => if x = ⟨.w4ZRaw, 0⟩ then s10.getReg .x5 else w4W7 x) pAlloc eAlloc muInt :=
        hprep_pres prep (fun w hwZ hwQ => by simp only [ite_eq_right (hwZ 0 (by decide)), hW7_keep w hwZ hwQ]) hC7_keep
      have hpStep : packStart pAlloc iFin.val + pAlloc iFin = packStart pAlloc rem'' := by
        have hs := hstart_step pAlloc iFin; rw [ite_eq_right (by change rem'' + 1 ≠ 0; omega)] at hs; exact hs
      have heStep : seedStart eAlloc iFin.val + eAlloc iFin = seedStart eAlloc rem'' := by
        have hs := hstart_step eAlloc iFin; rw [ite_eq_right (by change rem'' + 1 ≠ 0; omega)] at hs; exact hs
      have hZ3_12 : (fun x : W4Word => if x = ⟨.w4ZRaw, 0⟩ then s10.getReg .x5 else w4W7 x) ⟨.w4ZRaw, 3⟩ = BitVec.ofNat 64 (seedStart eAlloc rem'') := by
        dsimp only; rw [ite_eq_right (by decide), hWoth7 ⟨.w4ZRaw, 3⟩ (by decide) (fun _ _ h => by cases h), hWoth5 ⟨.w4ZRaw, 3⟩ (by decide), ite_eq_right (by decide), hZ3_1, heStep]
      obtain ⟨t, stR, cyR, w4LR, w4CR, w4WR, cR, hstR, hcyR, pcR, coreR, hWothR, hCothR, hUR, hKeyR⟩ :=
        ih s12 live w3Live w4L7 cells w3Cells w4C7 words w3Words _ (by omega) (by omega) pc12 core12 hprep12
          (fun u => by rw [ite_eq_right (by intro h; cases h)]; exact (hW7_keep _ (fun _ _ h => by cases h) (fun idx hidx h => by cases h; omega)).trans (hSeed u))
          (by simp only [↓reduceIte, h10_5]; rfl)
          (by rw [ite_eq_right (by decide), hZ2_7, hpStep]; rfl)
          (by simpa only [Nat.add_sub_cancel] using hZ3_12)
          (by rw [ite_eq_right (by decide)]; exact (hWoth7 ⟨.w4ZRaw, 4⟩ (by decide) (fun _ _ h => by cases h)).trans ((hW5_eq ⟨.w4ZRaw, 4⟩ (by decide) (by decide)).trans hZ4))
          (fun u hu => hU7 u (by show rem'' + 1 ≤ u.val; exact Nat.succ_le_of_lt hu))
          (fun u => by rw [ite_eq_right (by intro h; cases h), hKey7 u, hpStep]; rfl)
      refine ⟨t, _, _, w4LR, w4CR, w4WR, (((hcTo9.trans k10).trans k11).trans k12).trans cR, ?_, ?_, pcR, coreR,
        fun w hwZ hwQ => (hWothR w hwZ hwQ).trans (by simp only [ite_eq_right (hwZ 0 (by decide)), hW7_keep w hwZ hwQ]),
        fun c hcW hcU => ⟨fun hl => (hCothR c hcW hcU).1 ((hC7_keep c hcW hcU).1 hl), (hCothR c hcW hcU).2.trans ((hC7_keep c hcW hcU).2)⟩,
        hUR, hKeyR⟩
      · have h1 := hiter_ok (st1 + 9 + 1 + 9 + st5 + st6 + st7 + 9 + bs9 + 1 + 9 + 1) (by dsimp only [iFin] at hst1 hst5 hst7 ⊢; omega)
        have hmul : (rem'' + 1 + 1) * iterCap = (rem'' + 1) * iterCap + iterCap := by ring
        omega
      · have h1 := hiter_ok (st1 + 9 + 1 + 9 + cy5 + st6 + cy7 + 9 + bs9 + 1 + 9 + 1) (by dsimp only [iFin] at hst1 hcy5 hcy7 ⊢; omega)
        have hmul : (rem'' + 1 + 1) * iterCap = (rem'' + 1) * iterCap + iterCap := by ring
        omega

/-- Master execution theorem for `blkW4_BABAI_SUB` (`IDX_W4_BABAI_SUB → pcAt retIdx`).
Preserves ALL `W4CoreInv`, `W4PrepState`, `w4QueryBuf[5..10]`, `w4Table`, and the other `w4U` array! -/
theorem sub_babai_at {maxDim S a b p k mStar retIdx : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k) (hret : retIdx < 2 ^ 18)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (seed : Fin 6 → Word) (slot : Nat) (hslot : slot = 0 ∨ slot = 1) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hSeed : ∀ u : Fin 6, w4Words ⟨.w4QueryBuf, 5 + u.val⟩ = seed u)
    (hpc0 : s0.pc = pcAt IDX_W4_BABAI_SUB)
    (hx1 : s0.getReg .x1 = pcAt retIdx)
    (hx20 : s0.getReg .x20 = BitVec.ofNat 64 slot) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let uk : W4CellKind := if slot = 0 then .w4U1 else .w4U2
    let uVal := babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)
    ∃ t st cy w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st cy ∧
      st ≤ w4BabaiCap w4 maxDim ∧ cy ≤ w4BabaiCap w4 maxDim ∧
      t.pc = pcAt retIdx ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt ∧
      (∀ w : W4Word, w ≠ ⟨.w4Persist, 28⟩ → (∀ idx < 5, w ≠ ⟨.w4ZRaw, idx⟩) →
        (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4Words' w = w4Words w) ∧
      (∀ c : W4Cell, (∀ idx < 5, c ≠ ⟨.w4Work, idx⟩) → c.kind ≠ uk → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
      (∀ u : Fin mStar, w4Live' ⟨uk, u.val⟩ ∧ w4Cells' ⟨uk, u.val⟩ = uVal u) ∧
      (∀ u : Fin 5, w4Words' ⟨.w4QueryBuf, u.val⟩ = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt seed u) := by
  intro regs4 uk uVal
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hvP28 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 28 < 2 ^ 44 := hs.w4Word_offset_lt_44 .w4Persist (by decide) 28 (by change 28 < 32; decide)
  have hvQ : ∀ u < 5, W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu => hs.w4Word_offset_lt_44 .w4QueryBuf (by decide) u (by change u < 16; omega)
  have hvZ : ∀ u < 8, W4WordKind.w4ZRaw.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu => hs.w4Word_offset_lt_44 .w4ZRaw (by decide) u (by change u < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have sl := w4Segs_BABAI_SUB w4 esc hw3
  have hsub := sl.seg_BABAI_SUB; unfold segW4_BABAI_SUB at hsub
  obtain ⟨b0, h⟩ := codeSlice_w4Seq_cons hsub; obtain ⟨b1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨b2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨b3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨b4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨b5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨b6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨b7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨b8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨b9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨b10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨b11, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4SdConst, len_w4LdConst, Nat.add_assoc] at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  have hret_s := sl.seg_BABAI_RET; unfold segW4_BABAI_RET at hret_s
  obtain ⟨rt0, h⟩ := codeSlice_w4Seq_cons hret_s; obtain ⟨rt1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, Nat.add_assoc] at rt1
  have hb0' : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_SUB (w4SdConst .x1 (W4WordKind.w4Persist.toRegion.base w4 + 8 * 28)) := b0
  have hb1' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + 9) (w4SdConst .x20 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 4)) := b1
  have hb2' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + 9)) (w4SdConst .x0 (W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using b2
  have hb3' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + (9 + 9))) (w4SdConst .x0 (W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * 1)) := b3
  have hb4' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + (9 + (9 + 9)))) (w4SdConst .x0 (W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * 2)) := b4
  have hb5' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + (9 + (9 + (9 + 9))))) (w4SdConst .x0 (W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * 3)) := b5
  have hb6' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + (9 + (9 + (9 + (9 + 9)))))) (w4SdConst .x0 (W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * 4)) := b6
  have hb7' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + (9 + (9 + (9 + (9 + (9 + 9))))))) (w4SdConst .x0 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 2)) := b7
  have hb8' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + (9 + (9 + (9 + (9 + (9 + (9 + 9)))))))) (w4SdConst .x0 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 3)) := b8
  have hb9' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + 9))))))))) (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 7)) := b9
  have hb11' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_SUB + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + 1))))))))))) (w4SdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using b11
  have hrt0' : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_RET (w4LdConst .x1 (W4WordKind.w4Persist.toRegion.base w4 + 8 * 28)) := rt0
  -- Execute prologue (12 steps): save `x1`, `slot`, zero `w4QueryBuf[0..4]`, `packOff`, `seedOff`, set `i := mStar - 1`
  obtain ⟨s1, k1, pc1, hr1, cf1, r1⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x1 (by decide) .w4Persist 28 (by change 28 < 32; decide) hvP28 hb0' s0 hpc0 core0.w3.reg29 core0.realizes hacc
  obtain ⟨s2, k2, pc2, hr2, cf2, r2⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x20 (by decide) .w4ZRaw 4 (by change 4 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) (hvZ 4 (by decide)) hb1' s1 pc1 ((r1 .x29 (by decide)).trans core0.w3.reg29) hr1 hacc
  obtain ⟨s3, k3, pc3, hr3, cf3, r3⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x0 (by decide) .w4QueryBuf 0 (by change 0 < 16; decide) (hvQ 0 (by decide)) hb2' s2 pc2 ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)) hr2 hacc
  obtain ⟨s4, k4, pc4, hr4, cf4, r4⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x0 (by decide) .w4QueryBuf 1 (by change 1 < 16; decide) (hvQ 1 (by decide)) hb3' s3 pc3 ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29))) hr3 hacc
  obtain ⟨s5, k5, pc5, hr5, cf5, r5⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x0 (by decide) .w4QueryBuf 2 (by change 2 < 16; decide) (hvQ 2 (by decide)) hb4' s4 pc4 ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)))) hr4 hacc
  obtain ⟨s6, k6, pc6, hr6, cf6, r6⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x0 (by decide) .w4QueryBuf 3 (by change 3 < 16; decide) (hvQ 3 (by decide)) hb5' s5 pc5 ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29))))) hr5 hacc
  obtain ⟨s7, k7, pc7, hr7, cf7, r7⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x0 (by decide) .w4QueryBuf 4 (by change 4 < 16; decide) (hvQ 4 (by decide)) hb6' s6 pc6 ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)))))) hr6 hacc
  obtain ⟨s8, k8, pc8, hr8, cf8, r8⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x0 (by decide) .w4ZRaw 2 (by change 2 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) (hvZ 2 (by decide)) hb7' s7 pc7 ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29))))))) hr7 hacc
  obtain ⟨s9, k9, pc9, hr9, cf9, r9⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x0 (by decide) .w4ZRaw 3 (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) (hvZ 3 (by decide)) hb8' s8 pc8 ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29)))))))) hr8 hacc
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29))))))))
  have h9_30 : s9.getReg .x30 = BitVec.ofNat 64 k :=
    (r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans core0.w3.reg30))))))))
  obtain ⟨s10, k10, pc10, m10, r10_5, r10⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x5 (by decide) .w4ZRaw 7 (by change 7 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) (hvZ 7 (by decide)) hb9' s9 pc9 h9_29 hr9 hacc
  obtain ⟨s11, k11, pc11, m11, r11_5, r11⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x5 .x5 (by decide) (-1) (codeSlice_head b10) s10 pc10
  have h11_5 : s11.getReg .x5 = BitVec.ofNat 64 (mStar - 1) := by
    rw [r11_5, r10_5]; simp only [show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4ZRaw, 3⟩ by decide, show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4ZRaw, 2⟩ by decide,
      show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4QueryBuf, 4⟩ by decide, show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4QueryBuf, 3⟩ by decide,
      show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4QueryBuf, 2⟩ by decide, show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4QueryBuf, 1⟩ by decide,
      show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4QueryBuf, 0⟩ by decide, show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4ZRaw, 4⟩ by decide,
      show (⟨.w4ZRaw, 7⟩ : W4Word) ≠ ⟨.w4Persist, 28⟩ by decide, ↓reduceIte, prep0.mZRaw, bv_sub_one hm1 (by omega)]
  obtain ⟨s12, k12, pc12, hr12, cf12, r12⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_SUB; omega) .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) (hvZ 0 (by decide)) hb11' s11 pc11 ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide) (by decide)).trans h9_29)) (hr9.of_mem_eq (m11.trans m10)) hacc
  have hcf12 : ControlFrame s0 s12 (bkzHeap p k a b) := fun slot' hsl =>
    (cf12 slot' hsl).trans ((congrFun (m11.trans m10) _).trans ((cf9 slot' hsl).trans ((cf8 slot' hsl).trans
      ((cf7 slot' hsl).trans ((cf6 slot' hsl).trans ((cf5 slot' hsl).trans ((cf4 slot' hsl).trans
        ((cf3 slot' hsl).trans ((cf2 slot' hsl).trans (cf1 slot' hsl))))))))))
  have core12 := core0.of_w4_step
    ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide) (by decide)).trans h9_29)))
    ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide) (by decide)).trans h9_30))) hcf12 hr12
  let w4W12 : W4Word → Word := fun x =>
    if x = ⟨.w4ZRaw, 0⟩ then s11.getReg .x5 else
    if x = ⟨.w4ZRaw, 3⟩ then s8.getReg .x0 else
    if x = ⟨.w4ZRaw, 2⟩ then s7.getReg .x0 else
    if x = ⟨.w4QueryBuf, 4⟩ then s6.getReg .x0 else
    if x = ⟨.w4QueryBuf, 3⟩ then s5.getReg .x0 else
    if x = ⟨.w4QueryBuf, 2⟩ then s4.getReg .x0 else
    if x = ⟨.w4QueryBuf, 1⟩ then s3.getReg .x0 else
    if x = ⟨.w4QueryBuf, 0⟩ then s2.getReg .x0 else
    if x = ⟨.w4ZRaw, 4⟩ then s1.getReg .x20 else
    if x = ⟨.w4Persist, 28⟩ then s0.getReg .x1 else w4Words x
  have hW12_keep : ∀ w : W4Word, w ≠ ⟨.w4Persist, 28⟩ → (∀ idx < 5, w ≠ ⟨.w4ZRaw, idx⟩) → (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4W12 w = w4Words w := fun w hP hZ hQ => by
    dsimp only [w4W12]
    simp only [hZ 0 (by decide), hZ 3 (by decide), hZ 2 (by decide), hQ 4 (by decide), hQ 3 (by decide),
      hQ 2 (by decide), hQ 1 (by decide), hQ 0 (by decide), hZ 4 (by decide), hP, ↓reduceIte]
  have hprep12 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4W12 pAlloc eAlloc muInt :=
    { hmDet := prep0.hmDet
      mPersist := (hW12_keep _ (by decide) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans prep0.mPersist
      mZRaw := (hW12_keep _ (by decide) (fun idx hidx h => by cases h; omega) (fun _ _ h => by cases h)).trans prep0.mZRaw
      hsumP := prep0.hsumP
      hsumE := prep0.hsumE
      w4P_eq := fun u => (hW12_keep _ (fun h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans (prep0.w4P_eq u)
      w4E_eq := fun u => (hW12_keep _ (fun h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans (prep0.w4E_eq u)
      work14_l := prep0.work14_l
      work14_v := prep0.work14_v
      work15_l := prep0.work15_l
      work15_v := prep0.work15_v
      muLive := prep0.muLive
      muVal := prep0.muVal
      muAbsLe := prep0.muAbsLe
      muErr := prep0.muErr
      prefSlack := prep0.prefSlack
      detRatio := prep0.detRatio
      greedyP := prep0.greedyP
      greedyE := prep0.greedyE }
  have hstart_top : ∀ a : Fin mStar → Nat, seedStart a (mStar - 1) = 0 := fun a =>
    Finset.sum_eq_zero (fun u _ => by rw [ite_eq_right (by omega)])
  have hpack_top : packStart pAlloc (mStar - 1) = 0 := hstart_top pAlloc
  -- Run `babai_i_loop_at`!
  obtain ⟨s13, st13, cy13, w4L13, w4C13, w4W13, k13, hst13, hcy13, pc13, core13, hWoth13, hCoth13, hU13, hKey13⟩ :=
    babai_i_loop_at hs bp hkp hp hm1 hmk seed slot hslot mStar s12
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4W12 hm1 le_rfl
      (by simpa only [IDX_W4_BABAI_SUB, IDX_W4_BABAI_I_LOOP] using pc12) core12 hprep12
      (fun u => (hW12_keep _ (fun h => by cases h) (fun _ _ h => by cases h) (fun idx hidx h => by cases h; omega)).trans (hSeed u))
      (by dsimp only [w4W12]; simp only [↓reduceIte, h11_5])
      (by rw [hpack_top]; dsimp only [w4W12]; simp [MachineState.getReg_x0])
      (by rw [hstart_top eAlloc]; dsimp only [w4W12]; simp [MachineState.getReg_x0])
      (by dsimp only [w4W12]; simp only [show (⟨.w4ZRaw, 4⟩ : W4Word) ≠ ⟨.w4ZRaw, 0⟩ by decide, show (⟨.w4ZRaw, 4⟩ : W4Word) ≠ ⟨.w4ZRaw, 3⟩ by decide,
          show (⟨.w4ZRaw, 4⟩ : W4Word) ≠ ⟨.w4ZRaw, 2⟩ by decide, show (⟨.w4ZRaw, 4⟩ : W4Word) ≠ ⟨.w4QueryBuf, 4⟩ by decide,
          show (⟨.w4ZRaw, 4⟩ : W4Word) ≠ ⟨.w4QueryBuf, 3⟩ by decide, show (⟨.w4ZRaw, 4⟩ : W4Word) ≠ ⟨.w4QueryBuf, 2⟩ by decide,
          show (⟨.w4ZRaw, 4⟩ : W4Word) ≠ ⟨.w4QueryBuf, 1⟩ by decide, show (⟨.w4ZRaw, 4⟩ : W4Word) ≠ ⟨.w4QueryBuf, 0⟩ by decide,
          ↓reduceIte, r1 .x20 (by decide), hx20])
      (fun u hu => by omega)
      (fun u => by
        rw [hpack_top]
        have h0 : BitVec.ofNat 64 (∑ b ∈ Finset.range 64, if 64 * u.val + b < 0 then packKeyBit pAlloc (babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed)) (64 * u.val + b) * 2 ^ b else 0) = 0#64 := by simp
        rw [h0]; dsimp only [w4W12]
        rcases u with ⟨_ | _ | _ | _ | _ | _, hu⟩
        · simp [MachineState.getReg_x0]
        · simp [MachineState.getReg_x0]
        · simp [MachineState.getReg_x0]
        · simp [MachineState.getReg_x0]
        · simp [MachineState.getReg_x0]
        · omega)
  -- Return via `segW4_BABAI_RET`: load saved `x1` from `w4Persist[28]` and `JALR x0 x1 0`!
  obtain ⟨s14, k14, pc14, m14, r14_1, r14⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_RET; omega) .x1 (by decide) .w4Persist 28 (by change 28 < 32; decide) hvP28 hrt0' s13 pc13 core13.w3.reg29 core13.realizes hacc
  have h14_1 : s14.getReg .x1 = pcAt retIdx := by
    rw [r14_1, hWoth13 ⟨.w4Persist, 28⟩ (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    dsimp only [w4W12]; simp [hx1]
  obtain ⟨s15, k15, pc15, m15, r15⟩ := ex_jalr_x1 (regions := regs4) (by unfold IDX_W4_BABAI_RET; omega) (by omega) (codeSlice_head rt1) s14 pc14 h14_1
  have core15 := core13.of_w4_step ((r15 .x29).trans ((r14 .x29 (by decide) (by decide)).trans core13.w3.reg29))
    ((r15 .x30).trans ((r14 .x30 (by decide) (by decide)).trans core13.w3.reg30))
    (CellControl64.of_memory (m15.trans m14)) (core13.realizes.of_mem_eq (m15.trans m14))
  have hW15_keep : ∀ w : W4Word, w ≠ ⟨.w4Persist, 28⟩ → (∀ idx < 5, w ≠ ⟨.w4ZRaw, idx⟩) → (∀ idx < 5, w ≠ ⟨.w4QueryBuf, idx⟩) → w4W13 w = w4Words w :=
    fun w hP hZ hQ => (hWoth13 w hZ hQ).trans (hW12_keep w hP hZ hQ)
  have hprep15 : W4PrepState w4 esc bMat mStar hm1 hmk w4L13 w4C13 w4W13 pAlloc eAlloc muInt :=
    { hmDet := prep0.hmDet
      mPersist := (hW15_keep _ (by decide) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans prep0.mPersist
      mZRaw := (hW15_keep _ (by decide) (fun idx hidx h => by cases h; omega) (fun _ _ h => by cases h)).trans prep0.mZRaw
      hsumP := prep0.hsumP
      hsumE := prep0.hsumE
      w4P_eq := fun u => (hW15_keep _ (fun h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans (prep0.w4P_eq u)
      w4E_eq := fun u => (hW15_keep _ (fun h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans (prep0.w4E_eq u)
      work14_l := (hCoth13 _ (fun idx hidx h => by cases h; omega) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).1 prep0.work14_l
      work14_v := (hCoth13 _ (fun idx hidx h => by cases h; omega) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).2.trans prep0.work14_v
      work15_l := (hCoth13 _ (fun idx hidx h => by cases h; omega) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).1 prep0.work15_l
      work15_v := (hCoth13 _ (fun idx hidx h => by cases h; omega) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).2.trans prep0.work15_v
      muLive := fun a' b' hab => (hCoth13 _ (fun _ _ h => by cases h) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).1 (prep0.muLive a' b' hab)
      muVal := fun a' b' hab => (hCoth13 _ (fun _ _ h => by cases h) (by rcases hslot with rfl | rfl <;> (dsimp only [uk]; decide))).2.trans (prep0.muVal a' b' hab)
      muAbsLe := prep0.muAbsLe
      muErr := prep0.muErr
      prefSlack := prep0.prefSlack
      detRatio := prep0.detRatio
      greedyP := prep0.greedyP
      greedyE := prep0.greedyE }
  have hcAll := ((((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans k12).trans k13).trans k14).trans k15)
  have hm_le : mStar ≤ maxDim := by omega
  have hcap_le : mStar * (maxDim * (14 * 32 * w4.wMuDigits + 70 * (34 + w4.wMuDigits) + 300) +
      200 * (34 + w4.wMuDigits) + 40 * w4.eBits + 55 * w4.bBits + 2000) + 110 ≤ w4BabaiCap w4 maxDim := by
    unfold w4BabaiCap
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm_le) (by decide)
  refine ⟨s15, _, _, w4L13, w4C13, w4W13, hcAll,
    le_trans (le_trans (show 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 1 + 9 + st13 + 9 + 1 ≤ st13 + 110 by omega) (Nat.add_le_add_right hst13 110)) hcap_le,
    le_trans (le_trans (show 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 1 + 9 + cy13 + 9 + 1 ≤ cy13 + 110 by omega) (Nat.add_le_add_right hcy13 110)) hcap_le,
    pc15, core15, hprep15, hW15_keep, hCoth13, hU13, hKey13⟩

end HermiteSVP.W4.ExecutionBabai

#print axioms HermiteSVP.W4.ExecutionBabai.sub_babai_at
