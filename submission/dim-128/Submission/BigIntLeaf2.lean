import Submission.BigIntLeaf

/-!
# Verified Leaf Multi-Limb BigInt Subroutines, Part 2 (Universal in `L`)

Covers:
- `bi_add` (133..150)
- `bi_sub` (151..168)
- `bi_is_zero` (169..180)
- `bi_cmp_s` (181..206)
- `bi_cmp_u` (207..223)
- `bi_mul_small` (757..772)
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- =====================================================================
-- 5. bi_add (133..150): dst := pa + pb (mod 2^(64*L), safe for aliasing)
-- =====================================================================
private theorem bia_loop {regions : MemoryRegions} {dst pa pb L ret : Nat}
    (hdst : BufOk regions dst L true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hal_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hal_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i c : Nat) (s0 s : State),
      i + rem = L → c ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 35) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 pa →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x13 = BitVec.ofNat 64 L →
      (∀ j, i ≤ j → j < L → rdW s (pa + 8 * j) = rdW s0 (pa + 8 * j)) →
      (∀ j, i ≤ j → j < L → rdW s (pb + 8 * j) = rdW s0 (pb + 8 * j)) →
      getU s dst i + c * 2 ^ (64 * i) = getU s0 pa i + getU s0 pb i →
      ∃ s' : State, GuardedRunsLe regions s s' (2 + 15 * rem) (2 + 15 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (dst + 8 * i) (dst + 8 * L) ∧
        (∃ cf : Nat, cf ≤ 1 ∧ getU s' dst L + cf * 2 ^ (64 * L) = getU s0 pa L + getU s0 pb L) := by
  intro rem
  induction rem with
  | zero =>
    intro i c s0 s hsum hc hpc hra hx5 _ _ _ _ hx13 _ _ hinv
    have hi : i = L := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 35) (target := 50)
      (by omega) hpc dec_35 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 35) (target := 50) (off := 60) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 50) (target := ret)
      (by omega) hpc1 dec_50 ((hr1 .x1).trans hra) hret
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r _ => (hr2 r).trans (hr1 r), MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _, c, hc, ?_⟩
    have hUeq : getU s2 dst i = getU s dst i :=
      getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm2, hm1]
    rw [hUeq]; exact hinv
  | succ rem ih =>
    intro i c s0 s hsum hc hpc hra hx5 hx7 hx10 hx11 hx12 hx13 ha_eq hb_eq hinv
    have hi : i < L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    let wa : BitVec 64 := rdW s0 (pa + 8 * i)
    let wb : BitVec 64 := rdW s0 (pb + 8 * i)
    let w1 : BitVec 64 := wa + wb
    let c1 : Nat := if w1.toNat < wa.toNat then 1 else 0
    let w2 : BitVec 64 := w1 + BitVec.ofNat 64 c
    let c2 : Nat := if w2.toNat < w1.toNat then 1 else 0
    let c' : Nat := (BitVec.ofNat 64 c1 ||| BitVec.ofNat 64 c2).toNat
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 35) (target := 36)
      (by omega) hpc dec_35 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hlt]; simp [hpc, pc_add4])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 36)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_36 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 37)
      (rd := .x28) (val := BitVec.ofNat 64 (pa + 8 * i)) (by omega) hpc2 dec_37 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx6_2, bv64_add]) (by decide)
    have hwa := hpa.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 38)
      (addr := pa + 8 * i) (by omega) hpc3 dec_38
      (by rw [hx28_3, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
    have hx28_wa : s4.getReg .x28 = wa := by
      rw [hx28_4, show rdW s3 (pa + 8 * i) = rdW s (pa + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact ha_eq i le_rfl hi
    obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 39)
      (rd := .x29) (val := BitVec.ofNat 64 (pb + 8 * i)) (by omega) hpc4 dec_39 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx12_4 : s4.getReg .x12 = BitVec.ofNat 64 pb :=
          (hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)))
        have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 (8 * i) :=
          (hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2)
        rw [hx12_4, hx6_4, bv64_add]) (by decide)
    have hwb := hpb.word hi
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 40)
      (addr := pb + 8 * i) (by omega) hpc5 dec_40
      (by rw [hx29_5, sext12_zero, BitVec.add_zero]) hwb.1 hwb.2.1 hwb.2.2 (by decide)
    have hx29_wb : s6.getReg .x29 = wb := by
      rw [hx29_6, show rdW s5 (pb + 8 * i) = rdW s (pb + 8 * i) by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]]
      exact hb_eq i le_rfl hi
    have hx28_6 : s6.getReg .x28 = wa := (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_wa)
    obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 41)
      (rd := .x30) (val := w1) (by omega) hpc6 dec_41 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_6, hx29_wb]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx31_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 42)
      (rd := .x31) (val := BitVec.ofNat 64 c1) (by omega) hpc7 dec_42 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]; rw [hx30_7, (hr7 .x28 (by decide)).trans hx28_6]
        rw [BitVec.ult]; by_cases h : w1.toNat < wa.toNat <;> simp [c1, h]) (by decide)
    have hx7_8 : s8.getReg .x7 = BitVec.ofNat 64 c :=
      (hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans
        ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans
          ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 43)
      (rd := .x28) (val := w2) (by omega) hpc8 dec_43 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr8 .x30 (by decide)).trans hx30_7, hx7_8]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 44)
      (rd := .x7) (val := BitVec.ofNat 64 c2) (by omega) hpc9 dec_44 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]; rw [hx28_9, (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans hx30_7)]
        rw [BitVec.ult]; by_cases h : w2.toNat < w1.toNat <;> simp [c2, h]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 45)
      (rd := .x7) (val := BitVec.ofNat 64 c') (by omega) hpc10 dec_45 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx31_10 : s10.getReg .x31 = BitVec.ofNat 64 c1 :=
          (hr10 .x31 (by decide)).trans ((hr9 .x31 (by decide)).trans hx31_8)
        rw [hx31_10, hx7_10]
        dsimp [c']; rw [← BitVec.toNat_or, BitVec.ofNat_toNat]; rfl) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 46)
      (rd := .x29) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc11 dec_46 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx10_11 : s11.getReg .x10 = BitVec.ofNat 64 dst :=
          (hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans
            ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans
              ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
                ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10))))))))))
        have hx6_11 : s11.getReg .x6 = BitVec.ofNat 64 (8 * i) :=
          (hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans
            ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans
              ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2))))))))
        rw [hx10_11, hx6_11, bv64_add]) (by decide)
    have hwd := hdst.word hi
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12) (idx := 47)
      (addr := dst + 8 * i) (by omega) hpc12 dec_47
      (by rw [hx29_12, sext12_zero, BitVec.add_zero]) hwd.1 hwd.2.1 hwd.2.2
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 48)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc13 dec_48 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 i :=
          (hr13 .x5).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans
            ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
              ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
                ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))))))
        rw [hx5_13, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_j_ex (regions := regions) (s := s14) (idx := 49) (target := 35)
      (by omega) hpc14 dec_49 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s15 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s15 a = rdW s13 a by simp [rdW, MachineState.getMem, hm15, hm14]]
      rw [hfr13 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_w2 : rdW s15 (dst + 8 * i) = w2 := by
      rw [show rdW s15 (dst + 8 * i) = rdW s13 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm15, hm14], hwr13]
      exact (hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans hx28_9))
    have hc'_eq : c' = c1 + c2 ∧ c' ≤ 1 := by
      have ha_lt := wa.isLt; have hb_lt := wb.isLt
      have hw1_t : w1.toNat = (wa.toNat + wb.toNat) % 2 ^ 64 := BitVec.toNat_add wa wb
      have hw2_t : w2.toNat = (w1.toNat + c) % 2 ^ 64 := by
        simp [w2, BitVec.toNat_add, bv64_toNat_eq (by omega)]
      have hc1_le : c1 ≤ 1 := by dsimp [c1]; split_ifs <;> omega
      have hc2_le : c2 ≤ 1 := by dsimp [c2]; split_ifs <;> omega
      have hnot_both : ¬(c1 = 1 ∧ c2 = 1) := by
        rintro ⟨h1, h2⟩
        have hl1 : w1.toNat < wa.toNat := by dsimp [c1] at h1; split_ifs at h1 <;> omega
        have hl2 : w2.toNat < w1.toNat := by dsimp [c2] at h2; split_ifs at h2 <;> omega
        omega
      dsimp [c']
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
      rcases (by omega : (c1 = 0 ∧ c2 = 0) ∨ (c1 = 1 ∧ c2 = 0) ∨ (c1 = 0 ∧ c2 = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2]
    have hdst_lt := hdst.lt_pow64
    have hpa_lt := hpa.lt_pow64
    have hpb_lt := hpb.lt_pow64
    have hinv' : getU s15 dst (i + 1) + c' * 2 ^ (64 * (i + 1)) = getU s0 pa (i + 1) + getU s0 pb (i + 1) := by
      rw [getU_succ, getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_w2]
      have ha_lt := wa.isLt; have hb_lt := wb.isLt
      have h1 : w1.toNat + c1 * 2 ^ 64 = wa.toNat + wb.toNat := by
        have := BitVec.toNat_add wa wb; dsimp [w1, c1] at *; split_ifs <;> omega
      have h2 : w2.toNat + c2 * 2 ^ 64 = w1.toNat + c := by
        have : w2.toNat = (w1.toNat + c) % 2 ^ 64 := by simp [w2, BitVec.toNat_add, bv64_toNat_eq (by omega)]
        dsimp [c2]; split_ifs <;> omega
      have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
        rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
      rw [hpow, hc'_eq.1]
      have hl1 : w1.toNat * 2 ^ (64 * i) + c1 * (2 ^ 64 * 2 ^ (64 * i)) = (wa.toNat + wb.toNat) * 2 ^ (64 * i) := by
        rw [← h1]; ring
      have hl2 : w2.toNat * 2 ^ (64 * i) + c2 * (2 ^ 64 * 2 ^ (64 * i)) = (w1.toNat + c) * 2 ^ (64 * i) := by
        rw [← h2]; ring
      have : getU s dst i + w2.toNat * 2 ^ (64 * i) + (c1 + c2) * (2 ^ 64 * 2 ^ (64 * i)) =
          getU s0 pa i + wa.toNat * 2 ^ (64 * i) + (getU s0 pb i + wb.toNat * 2 ^ (64 * i)) := by
        have := hinv; linarith
      exact this
    have hkeep : ∀ r, IsNotLeafTemp r → s15.getReg r = s.getReg r := fun r hr => by
      obtain ⟨h5, h6, h7, h28, h29, h30, h31⟩ := hr
      exact (hr15 r).trans ((hr14 r h5).trans ((hr13 r).trans ((hr12 r h29).trans ((hr11 r h7).trans
        ((hr10 r h7).trans ((hr9 r h28).trans ((hr8 r h31).trans ((hr7 r h30).trans ((hr6 r h29).trans
          ((hr5 r h29).trans ((hr4 r h28).trans ((hr3 r h28).trans ((hr2 r h6).trans (hr1 r))))))))))))))
    have r_body := ((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) c' s0 s15 (by omega) hc'_eq.2 hpc15
      ((hkeep .x1 (by decide)).trans hra) ((hr15 .x5).trans hx5_14)
      ((hr15 .x7).trans ((hr14 .x7 (by decide)).trans ((hr13 .x7).trans ((hr12 .x7 (by decide)).trans hx7_11))))
      ((hkeep .x10 (by decide)).trans hx10) ((hkeep .x11 (by decide)).trans hx11)
      ((hkeep .x12 (by decide)).trans hx12) ((hkeep .x13 (by decide)).trans hx13)
      (fun j hj1 hj2 => by rw [hmem_step.rdW_eq (by omega) (by rcases hal_a with h | h | h <;> omega)]; exact ha_eq j (by omega) hj2)
      (fun j hj1 hj2 => by rw [hmem_step.rdW_eq (by omega) (by rcases hal_b with h | h | h <;> omega)]; exact hb_eq j (by omega) hj2)
      hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hregf r hr).trans (hkeep r hr),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hex⟩

theorem run_bi_add {regions : MemoryRegions} {s : State} {dst pa pb L ret : Nat}
    (hdst : BufOk regions dst L true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hal_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hal_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_add))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (4 + 15 * L) (4 + 15 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      getU s' dst L = (getU s pa L + getU s pb L) % 2 ^ (64 * L) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 33)
    (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc dec_33 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 34)
    (rd := .x7) (val := BitVec.ofNat 64 0) (by omega) hpc1 dec_34 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨sf, rf, hpcf, hregf, hmemf, cf, _, hsum⟩ := bia_loop hdst hpa hpb hal_a hal_b hL hret L 0 0 s s2
    (by omega) (by omega) hpc2
    ((hr2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra))
    ((hr2 .x5 (by decide)).trans hx5_1) hx7_2
    ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))
    ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))
    ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))
    ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))
    (fun _ _ _ => by simp [rdW, MachineState.getMem, hm2, hm1])
    (fun _ _ _ => by simp [rdW, MachineState.getMem, hm2, hm1])
    (by simp [getU])
  have hlt := getU_lt sf dst L
  have hU : getU sf dst L = (getU s pa L + getU s pb L) % 2 ^ (64 * L) := by
    rw [← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r hr).trans ((hr2 r hr.2.2.1).trans (hr1 r hr.1)),
    (MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _).trans (by simpa using hmemf), hU⟩

-- =====================================================================
-- 6. bi_sub (151..168): dst := pa - pb (mod 2^(64*L), safe for aliasing)
-- =====================================================================
/-- Cycle bound for the specialized in-place 8-limb `bi_sub` (`dst = pa`) fast loop. -/
def cyBiSub8 : Nat := 67

private theorem bv64_sub64_eq {pa : Nat} (hle : pa + 64 ≤ 2 ^ 64) :
    BitVec.ofNat 64 (pa + 64) - BitVec.ofNat 64 64 = BitVec.ofNat 64 pa := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show 64 % 2 ^ 64 = 64 by decide]
  by_cases h : pa + 64 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]
    have hpa : pa < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hpa]
    have heq : 2 ^ 64 - 64 + (pa + 64) = pa + 2 ^ 64 := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hpa]
  · have heq : pa + 64 = 2 ^ 64 := by omega
    have hpa : pa = 2 ^ 64 - 64 := by omega
    rw [heq, Nat.mod_self, add_zero, hpa]

private theorem pc_branch_bwd8 {idx off target : Nat} (hidx : idx < 2 ^ 40) (hlo : 4096 ≤ off) (hhi : off < 8192)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hse, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hidx64 : 4096 + 4 * idx < 2 ^ 64 := by omega
  have ht64 : 4096 + 4 * target < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hidx64, Nat.mod_eq_of_lt ht64]
  have hsum : 4096 + 4 * idx + (2 ^ 64 - (8192 - off)) = 4096 + 4 * target + 2 ^ 64 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht64]

private theorem step_bne_ex8 {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 off)))
    (hcond : (s.getReg rs1 ≠ s.getReg rs2 ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (s.getReg rs1 = s.getReg rs2 ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨hne, hpc'⟩ | ⟨heq, rfl⟩
  · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ite_true, hpc, hpc']
  · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false, hpc, pc_add4]

private theorem MemOnlyIn.union_le {s0 s1 s2 : State} {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : MemOnlyIn s0 s1 a b) (h2 : MemOnlyIn s1 s2 b c) :
    MemOnlyIn s0 s2 a c := by
  intro x hx hd
  by_cases hxb : x < b
  · have hxa : x < a := by
      rcases hd with h | h
      · exact h
      · omega
    exact (h2 x hx (Or.inl hxb)).trans (h1 x hx (Or.inl hxa))
  · exact (h2 x hx (Or.inr (by omega))).trans (h1 x hx (Or.inr (by omega)))

/-- Unrolled 8-limb in-place subtract: one limb block at `543 + 8 * i`. -/
private theorem sub8_limb {regions : MemoryRegions} {s s0 : State} {pa pb : Nat} {i : Nat} {b : Nat}
    (hdst : BufOk regions pa 8 true) (hpa : BufOk regions pa 8 false) (hpb : BufOk regions pb 8 false)
    (hal_b : pa = pb ∨ pa + 64 ≤ pb ∨ pb + 64 ≤ pa)
    (hi : i < 8) (hb : b ≤ 1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (198 + 8 * i)))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 b)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (ha_eq : ∀ j, i ≤ j → j < 8 → rdW s (pa + 8 * j) = rdW s0 (pa + 8 * j))
    (hb_eq : ∀ j, i ≤ j → j < 8 → rdW s (pb + 8 * j) = rdW s0 (pb + 8 * j))
    (hinv : getU s pa i + getU s0 pb i = getU s0 pa i + b * 2 ^ (64 * i))
    (hd1 : (image.code[198 + 8 * i]?).bind decodeInstruction =
      some (.base (.LD .x28 .x11 (BitVec.ofNat 12 (8 * i)))))
    (hd2 : (image.code[199 + 8 * i]?).bind decodeInstruction =
      some (.base (.LD .x29 .x12 (BitVec.ofNat 12 (8 * i)))))
    (hd3 : (image.code[200 + 8 * i]?).bind decodeInstruction = some (.base (.SLTU .x31 .x28 .x29)))
    (hd4 : (image.code[201 + 8 * i]?).bind decodeInstruction = some (.base (.SUB .x30 .x28 .x29)))
    (hd5 : (image.code[202 + 8 * i]?).bind decodeInstruction = some (.base (.SLTU .x28 .x30 .x7)))
    (hd6 : (image.code[203 + 8 * i]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)))
    (hd7 : (image.code[204 + 8 * i]?).bind decodeInstruction = some (.base (.OR .x7 .x31 .x28)))
    (hd8 : (image.code[205 + 8 * i]?).bind decodeInstruction =
      some (.base (.SD .x11 .x30 (BitVec.ofNat 12 (8 * i))))) :
    ∃ (sf : State) (bf : Nat), GuardedRunsLe regions s sf 8 8 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (206 + 8 * i)) ∧
      sf.getReg .x7 = BitVec.ofNat 64 bf ∧ bf ≤ 1 ∧
      sf.getReg .x11 = BitVec.ofNat 64 pa ∧
      sf.getReg .x12 = BitVec.ofNat 64 pb ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (pa + 8 * i) (pa + 8 * i + 8) ∧
      (∀ j, i + 1 ≤ j → j < 8 → rdW sf (pa + 8 * j) = rdW s0 (pa + 8 * j)) ∧
      (∀ j, i + 1 ≤ j → j < 8 → rdW sf (pb + 8 * j) = rdW s0 (pb + 8 * j)) ∧
      getU sf pa (i + 1) + getU s0 pb (i + 1) = getU s0 pa (i + 1) + bf * 2 ^ (64 * (i + 1)) := by
  have hwa := hpa.word hi
  have hwb := hpb.word hi
  have hpa_le : pa + 64 ≤ 2 ^ 64 := by have := hpa.lt_pow64; simpa using this
  have hpb_le : pb + 64 ≤ 2 ^ 64 := by have := hpb.lt_pow64; simpa using this
  let wa : BitVec 64 := rdW s0 (pa + 8 * i)
  let wb : BitVec 64 := rdW s0 (pb + 8 * i)
  let b1 : Nat := if wa.toNat < wb.toNat then 1 else 0
  let w1 : BitVec 64 := wa - wb
  let b2 : Nat := if w1.toNat < b then 1 else 0
  let w2 : BitVec 64 := w1 - BitVec.ofNat 64 b
  let b' : Nat := (BitVec.ofNat 64 b1 ||| BitVec.ofNat 64 b2).toNat
  -- LD x28, (8i)(x11)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 198 + 8 * i) (addr := pa + 8 * i) (by omega) hpc hd1
    (by rw [hx11]; exact bv64_add_sext12_nat (a := pa) (off := 8 * i) (by omega))
    hwa.1 hwa.2.1 hwa.2.2 (by decide)
  have hx28_1v : s1.getReg .x28 = wa := by
    rw [hx28_1]; exact ha_eq i le_rfl hi
  have hpc1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * (199 + 8 * i)) := by
    rw [hpc1]; congr 1; omega
  -- LD x29, (8i)(x12)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 199 + 8 * i) (addr := pb + 8 * i) (by omega) hpc1' hd2
    (by rw [(hr1 .x12 (by decide)).trans hx12]; exact bv64_add_sext12_nat (a := pb) (off := 8 * i) (by omega))
    hwb.1 hwb.2.1 hwb.2.2 (by decide)
  have hx29_2v : s2.getReg .x29 = wb := by
    rw [hx29_2, show rdW s1 (pb + 8 * i) = rdW s (pb + 8 * i) by
      simp [rdW, MachineState.getMem, hm1]]
    exact hb_eq i le_rfl hi
  have hx28_2v : s2.getReg .x28 = wa := (hr2 .x28 (by decide)).trans hx28_1v
  have hpc2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * (200 + 8 * i)) := by
    rw [hpc2]; congr 1; omega
  -- SLTU x31, x28, x29
  obtain ⟨s3, r3, hpc3, hm3, hx31_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2)
    (idx := 200 + 8 * i) (rd := .x31) (val := BitVec.ofNat 64 b1) (by omega) hpc2' hd3 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by
      dsimp only [execInstrBr]; rw [hx28_2v, hx29_2v]
      rw [BitVec.ult]; by_cases h : wa.toNat < wb.toNat <;> simp [b1, h]) (by decide)
  have hx28_3v : s3.getReg .x28 = wa := (hr3 .x28 (by decide)).trans hx28_2v
  have hx29_3v : s3.getReg .x29 = wb := (hr3 .x29 (by decide)).trans hx29_2v
  have hpc3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * (201 + 8 * i)) := by
    rw [hpc3]; congr 1; omega
  -- SUB x30, x28, x29
  obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3)
    (idx := 201 + 8 * i) (rd := .x30) (val := w1) (by omega) hpc3' hd4 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx28_3v, hx29_3v]) (by decide)
  have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 b :=
    (hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans
      ((hr1 .x7 (by decide)).trans hx7)))
  have hx30_4v : s4.getReg .x30 = w1 := hx30_4
  have hpc4' : s4.pc = BitVec.ofNat 64 (4096 + 4 * (202 + 8 * i)) := by
    rw [hpc4]; congr 1; omega
  -- SLTU x28, x30, x7
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4)
    (idx := 202 + 8 * i) (rd := .x28) (val := BitVec.ofNat 64 b2) (by omega) hpc4' hd5 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by
      dsimp only [execInstrBr]; rw [hx30_4v, hx7_4]
      rw [BitVec.ult, bv64_toNat_eq (by omega)]
      by_cases h : w1.toNat < b <;> simp [b2, h]) (by decide)
  have hx30_5v : s5.getReg .x30 = w1 := (hr5 .x30 (by decide)).trans hx30_4v
  have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 b := (hr5 .x7 (by decide)).trans hx7_4
  have hpc5' : s5.pc = BitVec.ofNat 64 (4096 + 4 * (203 + 8 * i)) := by
    rw [hpc5]; congr 1; omega
  -- SUB x30, x30, x7
  obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5)
    (idx := 203 + 8 * i) (rd := .x30) (val := w2) (by omega) hpc5' hd6 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx30_5v, hx7_5]) (by decide)
  have hx31_6 : s6.getReg .x31 = BitVec.ofNat 64 b1 :=
    (hr6 .x31 (by decide)).trans ((hr5 .x31 (by decide)).trans ((hr4 .x31 (by decide)).trans hx31_3))
  have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 b2 := (hr6 .x28 (by decide)).trans hx28_5
  have hpc6' : s6.pc = BitVec.ofNat 64 (4096 + 4 * (204 + 8 * i)) := by
    rw [hpc6]; congr 1; omega
  -- OR x7, x31, x28
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6)
    (idx := 204 + 8 * i) (rd := .x7) (val := BitVec.ofNat 64 b') (by omega) hpc6' hd7 rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩
    (by
      dsimp only [execInstrBr]; rw [hx31_6, hx28_6]
      dsimp [b']; rw [← BitVec.toNat_or, BitVec.ofNat_toNat]; rfl) (by decide)
  have hx30_7 : s7.getReg .x30 = w2 := (hr7 .x30 (by decide)).trans hx30_6
  have hx11_7 : s7.getReg .x11 = BitVec.ofNat 64 pa := by
    have h : s7.getReg .x11 = s.getReg .x11 :=
      (hr7 .x11 (by decide)).trans <|
      (hr6 .x11 (by decide)).trans <|
      (hr5 .x11 (by decide)).trans <|
      (hr4 .x11 (by decide)).trans <|
      (hr3 .x11 (by decide)).trans <|
      (hr2 .x11 (by decide)).trans <|
      (hr1 .x11 (by decide))
    exact h.trans hx11
  have hpc7' : s7.pc = BitVec.ofNat 64 (4096 + 4 * (205 + 8 * i)) := by
    rw [hpc7]; congr 1; omega
  -- SD x30, (8i)(x11)
  have hwd := hdst.word hi
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
    (idx := 205 + 8 * i) (addr := pa + 8 * i) (by omega) hpc7' hd8
    (by rw [hx11_7]; exact bv64_add_sext12_nat (a := pa) (off := 8 * i) (by omega))
    hwd.1 hwd.2.1 hwd.2.2
  have hpres8 : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      s8.getReg r = s.getReg r :=
    fun r h7 h28 h29 h30 h31 =>
      (hr8 r).trans ((hr7 r h7).trans ((hr6 r h30).trans ((hr5 r h28).trans
        ((hr4 r h30).trans ((hr3 r h31).trans ((hr2 r h29).trans ((hr1 r h28).trans rfl)))))))
  have hmem_step : MemOnlyIn s s8 (pa + 8 * i) (pa + 8 * i + 8) := fun a ha hd => by
    rw [hfr8 a ha (by omega)]
    simp [rdW, MachineState.getMem, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hwr_w2 : rdW s8 (pa + 8 * i) = w2 := by rw [hwr8, hx30_7]
  have hb'_eq : b' = b1 + b2 ∧ b' ≤ 1 := by
    have ha_lt := wa.isLt; have hb_lt := wb.isLt
    have hw1_t : w1.toNat = (2 ^ 64 - wb.toNat + wa.toNat) % 2 ^ 64 := BitVec.toNat_sub wa wb
    have hb1_le : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
    have hb2_le : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
    have hnot_both : ¬(b1 = 1 ∧ b2 = 1) := by
      rintro ⟨h1, h2⟩
      have hl1 : wa.toNat < wb.toNat := by dsimp [b1] at h1; split_ifs at h1 <;> omega
      have hl2 : w1.toNat < b := by dsimp [b2] at h2; split_ifs at h2 <;> omega
      omega
    dsimp [b']
    rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    rcases (by omega : (b1 = 0 ∧ b2 = 0) ∨ (b1 = 1 ∧ b2 = 0) ∨ (b1 = 0 ∧ b2 = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]
  have hinv'_s8 : getU s8 pa (i + 1) + getU s0 pb (i + 1) =
      getU s0 pa (i + 1) + b' * 2 ^ (64 * (i + 1)) := by
    rw [getU_succ, getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_w2]
    have ha_lt := wa.isLt; have hb_lt := wb.isLt
    have h1 : w1.toNat + wb.toNat = wa.toNat + b1 * 2 ^ 64 := by
      have : w1.toNat = (2 ^ 64 - wb.toNat + wa.toNat) % 2 ^ 64 := BitVec.toNat_sub wa wb
      dsimp [b1]; split_ifs <;> omega
    have h2 : w2.toNat + b = w1.toNat + b2 * 2 ^ 64 := by
      have hw1_lt := w1.isLt
      have : w2.toNat = (2 ^ 64 - b + w1.toNat) % 2 ^ 64 := by
        dsimp [w2]; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega)]
      dsimp [b2]; split_ifs <;> omega
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    rw [hpow, hb'_eq.1]
    have hl1 : w1.toNat * 2 ^ (64 * i) + wb.toNat * 2 ^ (64 * i) = wa.toNat * 2 ^ (64 * i) + b1 * (2 ^ 64 * 2 ^ (64 * i)) := by
      rw [← Nat.add_mul, h1]; ring
    have hl2 : w2.toNat * 2 ^ (64 * i) + b * 2 ^ (64 * i) = w1.toNat * 2 ^ (64 * i) + b2 * (2 ^ 64 * 2 ^ (64 * i)) := by
      rw [← Nat.add_mul, h2]; ring
    have : getU s pa i + w2.toNat * 2 ^ (64 * i) + (getU s0 pb i + wb.toNat * 2 ^ (64 * i)) =
        getU s0 pa i + wa.toNat * 2 ^ (64 * i) + (b1 + b2) * (2 ^ 64 * 2 ^ (64 * i)) := by
      have := hinv; linarith
    exact this
  have ha_eq' : ∀ j, i + 1 ≤ j → j < 8 → rdW s8 (pa + 8 * j) = rdW s0 (pa + 8 * j) := by
    intro j hj1 hj2
    rw [hmem_step.rdW_eq (by omega) (by omega)]
    exact ha_eq j (by omega) hj2
  have hb_eq' : ∀ j, i + 1 ≤ j → j < 8 → rdW s8 (pb + 8 * j) = rdW s0 (pb + 8 * j) := by
    intro j hj1 hj2
    rw [hmem_step.rdW_eq (by omega) (by rcases hal_b with h | h | h <;> omega)]
    exact hb_eq j (by omega) hj2
  have hrun_limb : GuardedRunsLe regions s s8 8 8 :=
    (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
  have hpc8' : s8.pc = BitVec.ofNat 64 (4096 + 4 * (206 + 8 * i)) := by
    rw [hpc8]; congr 1; omega
  refine ⟨s8, b', hrun_limb.mono (by decide) (by decide),
    hpc8', (hr8 .x7).trans hx7_7, hb'_eq.2,
    (hpres8 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11,
    (hpres8 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12,
    hpres8, hmem_step, ha_eq', hb_eq', hinv'_s8⟩

theorem run_bi_sub {regions : MemoryRegions} {s : State} {dst pa pb L ret : Nat}
    (hdst : BufOk regions dst L true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hal_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hal_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hL8 : L = 8) (hdst_pa : dst = pa)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_sub))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' cyBiSub8 cyBiSub8 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      ((getU s' dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 ^ (64 * L) : Int) = 0 := by
  subst L
  subst dst
  have hpa_le : pa + 64 ≤ 2 ^ 64 := by
    have h := hpa.lt_pow64; simpa using h
  have hpb_le : pb + 64 ≤ 2 ^ 64 := by
    have h := hpb.lt_pow64; simpa using h
  have hal_b8 : pa = pb ∨ pa + 64 ≤ pb ∨ pb + 64 ≤ pa := by
    rcases hal_b with h | h | h
    · left; exact h
    · right; left; omega
    · right; right; omega
  -- 151: J 542
  obtain ⟨u1, r1, hpc1, hm1, hr1⟩ := step_j_ex (regions := regions) (s := s)
    (idx := 51) (target := 197) (by omega) hpc dec_51
    (pc_jal_fwd (idx := 51) (off := 584) (target := 197) (by decide) (by decide))
  -- 542: ADDI x7, x0, 0
  obtain ⟨q0, r2, hpc2, hm2, hx7_2, hr2⟩ := step_alu_ex (regions := regions) (s := u1)
    (idx := 197) (rd := .x7) (val := BitVec.ofNat 64 0) (by omega) hpc1 dec_197 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hx7_0 : q0.getReg .x7 = BitVec.ofNat 64 0 := hx7_2
  have hx11_0 : q0.getReg .x11 = BitVec.ofNat 64 pa :=
    (hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11)
  have hx12_0 : q0.getReg .x12 = BitVec.ofNat 64 pb :=
    (hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)
  have ha0 : ∀ j, 0 ≤ j → j < 8 → rdW q0 (pa + 8 * j) = rdW s (pa + 8 * j) :=
    fun j _ _ => by simp [rdW, MachineState.getMem, hm2, hm1]
  have hb0 : ∀ j, 0 ≤ j → j < 8 → rdW q0 (pb + 8 * j) = rdW s (pb + 8 * j) :=
    fun j _ _ => by simp [rdW, MachineState.getMem, hm2, hm1]
  have hinv0 : getU q0 pa 0 + getU s pb 0 = getU s pa 0 + 0 * 2 ^ (64 * 0) := by simp [getU]
  have hmem0 : MemOnlyIn s q0 pa pa := MemOnlyIn.of_mem_eq (hm2.trans hm1) pa pa
  have hpres0 : ∀ r, r ≠ .x7 → q0.getReg r = s.getReg r :=
    fun r h7 => (hr2 r h7).trans (hr1 r)
  -- limb 0 (543..550)
  obtain ⟨q1, bb1, hr_l0, hpc_l0, hx7_l0, hbb1_le, hx11_l0, hx12_l0, hpres1, hmem_l1, ha1, hb1', hinv1⟩ :=
    sub8_limb (s := q0) (s0 := s) (pa := pa) (pb := pb) (i := 0) (b := 0)
      hdst hpa hpb hal_b8 (by omega) (by omega) hpc2 hx7_0 hx11_0 hx12_0 ha0 hb0 hinv0
      dec_198 dec_199 dec_200 dec_201 dec_202 dec_203 dec_204 dec_205
  have hmem1 : MemOnlyIn s q1 pa (pa + 8) :=
    MemOnlyIn.union_le (by omega) (by omega) hmem0 hmem_l1
  -- limb 1 (551..558)
  obtain ⟨q2, bb2, hr_l1, hpc_l1, hx7_l1, hbb2_le, hx11_l1, hx12_l1, hpres2, hmem_l2, ha2, hb2', hinv2⟩ :=
    sub8_limb (s := q1) (s0 := s) (pa := pa) (pb := pb) (i := 1) (b := bb1)
      hdst hpa hpb hal_b8 (by omega) hbb1_le hpc_l0 hx7_l0 hx11_l0 hx12_l0 ha1 hb1' hinv1
      dec_206 dec_207 dec_208 dec_209 dec_210 dec_211 dec_212 dec_213
  have hmem2 : MemOnlyIn s q2 pa (pa + 16) :=
    MemOnlyIn.union_le (by omega) (by omega) hmem1 hmem_l2
  -- limb 2 (559..566)
  obtain ⟨q3, bb3, hr_l2, hpc_l2, hx7_l2, hbb3_le, hx11_l2, hx12_l2, hpres3, hmem_l3, ha3, hb3', hinv3⟩ :=
    sub8_limb (s := q2) (s0 := s) (pa := pa) (pb := pb) (i := 2) (b := bb2)
      hdst hpa hpb hal_b8 (by omega) hbb2_le hpc_l1 hx7_l1 hx11_l1 hx12_l1 ha2 hb2' hinv2
      dec_214 dec_215 dec_216 dec_217 dec_218 dec_219 dec_220 dec_221
  have hmem3 : MemOnlyIn s q3 pa (pa + 24) :=
    MemOnlyIn.union_le (by omega) (by omega) hmem2 hmem_l3
  -- limb 3 (567..574)
  obtain ⟨q4, bb4, hr_l3, hpc_l3, hx7_l3, hbb4_le, hx11_l3, hx12_l3, hpres4, hmem_l4, ha4, hb4', hinv4⟩ :=
    sub8_limb (s := q3) (s0 := s) (pa := pa) (pb := pb) (i := 3) (b := bb3)
      hdst hpa hpb hal_b8 (by omega) hbb3_le hpc_l2 hx7_l2 hx11_l2 hx12_l2 ha3 hb3' hinv3
      dec_222 dec_223 dec_224 dec_225 dec_226 dec_227 dec_228 dec_229
  have hmem4 : MemOnlyIn s q4 pa (pa + 32) :=
    MemOnlyIn.union_le (by omega) (by omega) hmem3 hmem_l4
  -- limb 4 (575..582)
  obtain ⟨q5, bb5, hr_l4, hpc_l4, hx7_l4, hbb5_le, hx11_l4, hx12_l4, hpres5, hmem_l5, ha5, hb5', hinv5⟩ :=
    sub8_limb (s := q4) (s0 := s) (pa := pa) (pb := pb) (i := 4) (b := bb4)
      hdst hpa hpb hal_b8 (by omega) hbb4_le hpc_l3 hx7_l3 hx11_l3 hx12_l3 ha4 hb4' hinv4
      dec_230 dec_231 dec_232 dec_233 dec_234 dec_235 dec_236 dec_237
  have hmem5 : MemOnlyIn s q5 pa (pa + 40) :=
    MemOnlyIn.union_le (by omega) (by omega) hmem4 hmem_l5
  -- limb 5 (583..590)
  obtain ⟨q6, bb6, hr_l5, hpc_l5, hx7_l5, hbb6_le, hx11_l5, hx12_l5, hpres6, hmem_l6, ha6, hb6', hinv6⟩ :=
    sub8_limb (s := q5) (s0 := s) (pa := pa) (pb := pb) (i := 5) (b := bb5)
      hdst hpa hpb hal_b8 (by omega) hbb5_le hpc_l4 hx7_l4 hx11_l4 hx12_l4 ha5 hb5' hinv5
      dec_238 dec_239 dec_240 dec_241 dec_242 dec_243 dec_244 dec_245
  have hmem6 : MemOnlyIn s q6 pa (pa + 48) :=
    MemOnlyIn.union_le (by omega) (by omega) hmem5 hmem_l6
  -- limb 6 (591..598)
  obtain ⟨q7, bb7, hr_l6, hpc_l6, hx7_l6, hbb7_le, hx11_l6, hx12_l6, hpres7, hmem_l7, ha7, hb7', hinv7⟩ :=
    sub8_limb (s := q6) (s0 := s) (pa := pa) (pb := pb) (i := 6) (b := bb6)
      hdst hpa hpb hal_b8 (by omega) hbb6_le hpc_l5 hx7_l5 hx11_l5 hx12_l5 ha6 hb6' hinv6
      dec_246 dec_247 dec_248 dec_249 dec_250 dec_251 dec_252 dec_253
  have hmem7 : MemOnlyIn s q7 pa (pa + 56) :=
    MemOnlyIn.union_le (by omega) (by omega) hmem6 hmem_l7
  -- limb 7 (599..606)
  obtain ⟨q8, bb8, hr_l7, hpc_l7, hx7_l7, hbb8_le, hx11_l7, hx12_l7, hpres8, hmem_l8, ha8, hb8', hinv8⟩ :=
    sub8_limb (s := q7) (s0 := s) (pa := pa) (pb := pb) (i := 7) (b := bb7)
      hdst hpa hpb hal_b8 (by omega) hbb7_le hpc_l6 hx7_l6 hx11_l6 hx12_l6 ha7 hb7' hinv7
      dec_254 dec_255 dec_256 dec_257 dec_258 dec_259 dec_260 dec_261
  have hmem8 : MemOnlyIn s q8 pa (pa + 64) :=
    MemOnlyIn.union_le (by omega) (by omega) hmem7 hmem_l8
  have hinv_final : getU q8 pa 8 + getU s pb 8 = getU s pa 8 + bb8 * 2 ^ (64 * 8) := by
    have := hinv8
    norm_num at this ⊢
    exact this
  have hfin_regs : ∀ r, IsNotLeafTemp r → q8.getReg r = s.getReg r := by
    intro r hr
    have h7 : r ≠ .x7 := hr.2.2.1
    have h28 : r ≠ .x28 := hr.2.2.2.1
    have h29 : r ≠ .x29 := hr.2.2.2.2.1
    have h30 : r ≠ .x30 := hr.2.2.2.2.2.1
    have h31 : r ≠ .x31 := hr.2.2.2.2.2.2
    exact (hpres8 r h7 h28 h29 h30 h31).trans
      ((hpres7 r h7 h28 h29 h30 h31).trans
      ((hpres6 r h7 h28 h29 h30 h31).trans
      ((hpres5 r h7 h28 h29 h30 h31).trans
      ((hpres4 r h7 h28 h29 h30 h31).trans
      ((hpres3 r h7 h28 h29 h30 h31).trans
      ((hpres2 r h7 h28 h29 h30 h31).trans
      ((hpres1 r h7 h28 h29 h30 h31).trans (hpres0 r h7))))))))
  have hx1_q8 : q8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hfin_regs .x1 (by simp [IsNotLeafTemp])).trans hra
  -- 607: RET
  obtain ⟨sr, rret, hpc_final, hretmem, hrret⟩ := step_ret_ex (regions := regions) (s := q8)
    (idx := 262) (target := ret) (by omega) hpc_l7 dec_262 hx1_q8 hret
  have hmem_ret : MemOnlyIn q8 sr pa (pa + 64) := MemOnlyIn.of_mem_eq hretmem pa (pa + 64)
  have hmem_all : MemOnlyIn s sr pa (pa + 64) := hmem8.trans hmem_ret
  have hgetU_sr : getU sr pa 8 = getU q8 pa 8 :=
    getU_congr fun j _ => by simp [rdW, MachineState.getMem, hretmem]
  have hmod : ((getU sr pa 8 : Int) - ((getU s pa 8 : Int) - (getU s pb 8 : Int))) % (2 ^ (64 * 8) : Int) = 0 := by
    rw [hgetU_sr]
    have hZ : (getU q8 pa 8 : Int) - ((getU s pa 8 : Int) - (getU s pb 8 : Int)) =
        (bb8 : Int) * (2 ^ (64 * 8) : Int) := by
      have hcast : (getU q8 pa 8 : Int) + (getU s pb 8 : Int) =
          (getU s pa 8 : Int) + (bb8 : Int) * (2 ^ (64 * 8) : Int) := by
        exact_mod_cast hinv_final
      omega
    rw [hZ]
    simp
  have hrun_q : GuardedRunsLe regions q0 q8 64 64 :=
    (((((((hr_l0.thenDo hr_l1).thenDo hr_l2).thenDo hr_l3).thenDo hr_l4).thenDo hr_l5).thenDo hr_l6).thenDo hr_l7)
  have hrun_all : GuardedRunsLe regions s sr cyBiSub8 cyBiSub8 :=
    ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo hrun_q).thenDo
      (GuardedRunsLe.of_exact rret)).mono (by unfold cyBiSub8; decide)
      (by unfold cyBiSub8; decide)
  refine ⟨sr, hrun_all, hpc_final, ?_, hmem_all, hmod⟩
  intro r hr
  exact (hrret r).trans (hfin_regs r hr)

-- =====================================================================
-- 7. bi_is_zero (169..180): returns a0 = 1 if getU = 0 else 0
-- =====================================================================
private theorem biiz_loop {regions : MemoryRegions} {pa L ret : Nat}
    (hpa : BufOk regions pa L false) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s : State),
      i + rem = L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 53) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x10 = BitVec.ofNat 64 pa →
      s.getReg .x11 = BitVec.ofNat 64 L →
      ∃ s' : State, GuardedRunsLe regions s s' (3 + 8 * rem) (3 + 8 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        s'.mem = s.mem ∧
        (∀ r, IsNotLeafTemp r → r ≠ .x10 → s'.getReg r = s.getReg r) ∧
        s'.getReg .x10 = (if ∀ j, i ≤ j → j < L → rdW s (pa + 8 * j) = 0#64 then 1#64 else 0#64) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hsum hpc hra hx5 _ hx11
    have hge := bv64_bge_true_of_ge (i := i) (L := L) (by omega) (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 53) (target := 60)
      (by omega) hpc dec_53 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx11, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (28 : BitVec 13) = BitVec.ofNat 13 28 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 53) (target := 60) (off := 28) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 60)
      (rd := .x10) (val := 1#64) (by omega) hpc1 dec_60 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one]; rfl) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_ret_ex (regions := regions) (s := s2) (idx := 61) (target := ret)
      (by omega) hpc2 dec_61 ((hr2 .x1 (by decide)).trans ((hr1 .x1).trans hra)) hret
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by simp only [instructionCycles]; omega), hpc3,
      hm3.trans (hm2.trans hm1),
      fun r _ h10 => (hr3 r).trans ((hr2 r h10).trans (hr1 r)),
      by rw [(hr3 .x10).trans hx10_2, if_pos fun j h1 h2 => by omega]⟩
  | succ rem ih =>
    intro i s hsum hpc hra hx5 hx10 hx11
    have hi : i < L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 53) (target := 54)
      (by omega) hpc dec_53 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx11, hlt]; simp [hpc, pc_add4])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 54)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_54 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 55)
      (rd := .x6) (val := BitVec.ofNat 64 (pa + 8 * i)) (by omega) hpc2 dec_55 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10), hx6_2, bv64_add]) (by decide)
    have hw := hpa.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 56)
      (addr := pa + 8 * i) (by omega) hpc3 dec_56
      (by rw [hx6_3, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2 (by decide)
    have hx7_val : s4.getReg .x7 = rdW s (pa + 8 * i) := by
      rw [hx7_4]; simp [rdW, MachineState.getMem, hm3, hm2, hm1]
    by_cases hz : rdW s (pa + 8 * i) = 0#64
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4) (idx := 57) (target := 58)
        (by omega) hpc4 dec_57 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx7_val, hz, getReg_x0]; simp [hpc4, pc_add4])
      obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 58)
        (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc5 dec_58 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by
          dsimp only [execInstrBr]
          have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 i :=
            (hr5 .x5).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))
          rw [hx5_5, bv64_add_one (by omega)]) (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_j_ex (regions := regions) (s := s6) (idx := 59) (target := 53)
        (by omega) hpc6 dec_59 (pc_jal_bwd (off := 2097128) (by decide) (by decide) (by omega) (by omega))
      have hkeep : ∀ r, IsNotLeafTemp r → s7.getReg r = s.getReg r := fun r hr =>
        (hr7 r).trans ((hr6 r hr.1).trans ((hr5 r).trans ((hr4 r hr.2.2.1).trans ((hr3 r hr.2.1).trans ((hr2 r hr.2.1).trans (hr1 r))))))
      have hm7_eq : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
      obtain ⟨sf, rf, hpcf, hmf, hregf, hx10f⟩ := ih (i + 1) s7 (by omega) hpc7
        ((hkeep .x1 (by decide)).trans hra) ((hr7 .x5).trans hx5_6)
        ((hkeep .x10 (by decide)).trans hx10) ((hkeep .x11 (by decide)).trans hx11)
      have hiff : (∀ j, i + 1 ≤ j → j < L → rdW s7 (pa + 8 * j) = 0#64) ↔
          (∀ j, i ≤ j → j < L → rdW s (pa + 8 * j) = 0#64) := by
        simp_rw [show ∀ a, rdW s7 a = rdW s a from fun a => by simp [rdW, MachineState.getMem, hm7_eq]]
        exact ⟨fun h j h1 h2 => if he : j = i then he ▸ hz else h j (by omega) h2,
               fun h j h1 h2 => h j (by omega) h2⟩
      refine ⟨sf, ((GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).thenDo rf).mono
        (by omega) (by simp only [instructionCycles]; omega), hpcf, hmf.trans hm7_eq,
        fun r hr h10 => (hregf r hr h10).trans (hkeep r hr),
        by rw [hx10f]; exact if_congr hiff rfl rfl⟩
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4) (idx := 57) (target := 62)
        (by omega) hpc4 dec_57 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx7_val, getReg_x0, if_pos (by simp [hz]), hpc4]
            rw [show (20 : BitVec 13) = BitVec.ofNat 13 20 from rfl]
            exact congrArg s4.setPC (pc_branch_fwd (idx := 57) (target := 62) (off := 20) (by decide) (by decide)))
      obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 62)
        (rd := .x10) (val := 0#64) (by omega) hpc5 dec_62 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_ret_ex (regions := regions) (s := s6) (idx := 63) (target := ret)
        (by omega) hpc6 dec_63
        ((hr6 .x1 (by decide)).trans ((hr5 .x1).trans ((hr4 .x1 (by decide)).trans ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans ((hr1 .x1).trans hra)))))) hret
      refine ⟨s7, (GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).mono
        (by omega) (by simp only [instructionCycles]; omega), hpc7,
        hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
        fun r hr h10 => (hr7 r).trans ((hr6 r h10).trans ((hr5 r).trans ((hr4 r hr.2.2.1).trans ((hr3 r hr.2.1).trans ((hr2 r hr.2.1).trans (hr1 r)))))),
        by rw [(hr7 .x10).trans hx10_6, if_neg (fun h => hz (h i le_rfl hi))]⟩

theorem run_bi_is_zero {regions : MemoryRegions} {s : State} {pa L ret : Nat}
    (hpa : BufOk regions pa L false) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_is_zero))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pa)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (4 + 8 * L) (4 + 8 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      s'.mem = s.mem ∧
      (∀ r, IsNotLeafTemp r → r ≠ .x10 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = (if getU s pa L = 0 then 1#64 else 0#64) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 52)
    (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc dec_52 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨sf, rf, hpcf, hmf, hregf, hx10f⟩ := biiz_loop hpa hL hret L 0 s1 (by omega) hpc1
    ((hr1 .x1 (by decide)).trans hra) hx5_1
    ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
  have hiff : (∀ j, 0 ≤ j → j < L → rdW s1 (pa + 8 * j) = 0#64) ↔ getU s pa L = 0 := by
    rw [getU_eq_zero_iff]
    simp_rw [show ∀ a, rdW s1 a = rdW s a from fun a => by simp [rdW, MachineState.getMem, hm1]]
    exact ⟨fun h j hj => h j (by omega) hj, fun h j _ hj => h j hj⟩
  refine ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf, hmf.trans hm1,
    fun r hr h10 => (hregf r hr h10).trans (hr1 r hr.1),
    by rw [hx10f]; exact if_congr hiff rfl rfl⟩

-- =====================================================================
-- 8. bi_cmp_u_body (208..223) shared by bi_cmp_u and bi_cmp_s!
-- =====================================================================
private theorem bicu_loop {regions : MemoryRegions} {pa pb L ret lp eqIdx ltIdx gtIdx : Nat}
    (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hlp_lt : lp + 2048 < 2 ^ 40)
    (hd0 : (image.code[lp]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (BitVec.ofNat 13 (4 * (eqIdx - lp))))))
    (hd1 : (image.code[lp + 1]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))))
    (hd2 : (image.code[lp + 2]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x6)))
    (hd3 : (image.code[lp + 3]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))))
    (hd4 : (image.code[lp + 4]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)))
    (hd5 : (image.code[lp + 5]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))))
    (hd6 : (image.code[lp + 6]?).bind decodeInstruction = some (.base (.BLTU .x7 .x28 (BitVec.ofNat 13 (4 * (ltIdx - (lp + 6)))))))
    (hd7 : (image.code[lp + 7]?).bind decodeInstruction = some (.base (.BLTU .x28 .x7 (BitVec.ofNat 13 (4 * (gtIdx - (lp + 7)))))))
    (hd8 : (image.code[lp + 8]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))))
    (hd9 : (image.code[lp + 9]?).bind decodeInstruction = some (.base (.JAL .x0 (BitVec.ofNat 21 (2097152 - 36)))))
    (heq_off : 4 * (eqIdx - lp) < 4096 ∧ lp ≤ eqIdx)
    (hlt_off : 4 * (ltIdx - (lp + 6)) < 4096 ∧ lp + 6 ≤ ltIdx)
    (hgt_off : 4 * (gtIdx - (lp + 7)) < 4096 ∧ lp + 7 ≤ gtIdx)
    (hdeq0 : (image.code[eqIdx]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))))
    (hdeq1 : (image.code[eqIdx + 1]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))))
    (hdlt0 : (image.code[ltIdx]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4095 : BitVec 12))))
    (hdlt1 : (image.code[ltIdx + 1]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))))
    (hdgt0 : (image.code[gtIdx]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))))
    (hdgt1 : (image.code[gtIdx + 1]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12)))) :
    ∀ (n : Nat) (s : State),
      n ≤ L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lp) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = (if n = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (n - 1)) →
      s.getReg .x10 = BitVec.ofNat 64 pa →
      s.getReg .x11 = BitVec.ofNat 64 pb →
      ∃ s' : State, GuardedRunsLe regions s s' (3 + 10 * n) (3 + 10 * n) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        s'.mem = s.mem ∧
        (∀ r, IsNotLeafTemp r → r ≠ .x10 → s'.getReg r = s.getReg r) ∧
        s'.getReg .x10 = (if getU s pa n < getU s pb n then BitVec.ofInt 64 (-1)
                          else if getU s pb n < getU s pa n then 1#64 else 0#64) := by
  intro n
  induction n with
  | zero =>
    intro s _ hpc hra hx5 _ _
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := eqIdx)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, getReg_x0, if_pos (by simp [bv64_blt_neg1_zero]), hpc]
          exact congrArg s.setPC (pc_branch_fwd heq_off.1 (by omega)))
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := eqIdx)
      (rd := .x10) (val := 0#64) (by omega) hpc1 hdeq0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_ret_ex (regions := regions) (s := s2) (idx := eqIdx + 1) (target := ret)
      (by omega) hpc2 hdeq1 ((hr2 .x1 (by decide)).trans ((hr1 .x1).trans hra)) hret
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by simp only [instructionCycles]; omega), hpc3,
      hm3.trans (hm2.trans hm1), fun r _ h10 => (hr3 r).trans ((hr2 r h10).trans (hr1 r)),
      by rw [(hr3 .x10).trans hx10_2]; simp [getU]⟩
  | succ n ih =>
    intro s hn hpc hra hx5 hx10 hx11
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at hx5
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := lp + 1)
      (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, getReg_x0, bv64_blt_zero_false (by omega)]; simp only [Bool.false_eq_true, ite_false, hpc]; exact congrArg s.setPC (pc_add4 lp))
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := lp + 1)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * n)) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := lp + 2)
      (rd := .x7) (val := BitVec.ofNat 64 (pa + 8 * n)) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10), hx6_2, bv64_add]) (by decide)
    have hwa := hpa.word (show n < L by omega)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := lp + 3)
      (addr := pa + 8 * n) (by omega) hpc3 hd3 (by rw [hx7_3, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := lp + 4)
      (rd := .x28) (val := BitVec.ofNat 64 (pb + 8 * n)) (by omega) hpc4 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx11_4 : s4.getReg .x11 = BitVec.ofNat 64 pb :=
          (hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11)))
        have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 (8 * n) :=
          (hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2)
        rw [hx11_4, hx6_4, bv64_add]) (by decide)
    have hwb := hpb.word (show n < L by omega)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := lp + 5)
      (addr := pb + 8 * n) (by omega) hpc5 hd5 (by rw [hx28_5, sext12_zero, BitVec.add_zero]) hwb.1 hwb.2.1 hwb.2.2 (by decide)
    let wa := rdW s (pa + 8 * n)
    let wb := rdW s (pb + 8 * n)
    have hwa6 : s6.getReg .x7 = wa := by
      rw [(hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans hx7_4)]
      simp [wa, rdW, MachineState.getMem, hm3, hm2, hm1]
    have hwb6 : s6.getReg .x28 = wb := by
      rw [hx28_6]; simp [wb, rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]
    have hm6_eq : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hkeep6 : ∀ r, IsNotLeafTemp r → s6.getReg r = s.getReg r := fun r hr =>
      (hr6 r hr.2.2.2.1).trans ((hr5 r hr.2.2.2.1).trans ((hr4 r hr.2.2.1).trans ((hr3 r hr.2.2.1).trans ((hr2 r hr.2.1).trans (hr1 r)))))
    by_cases hlt1 : wa.toNat < wb.toNat
    · obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_br_ex (regions := regions) (s := s6) (idx := lp + 6) (target := ltIdx)
        (by omega) hpc6 hd6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hwa6, hwb6, if_pos (by simp [BitVec.ult, hlt1]), hpc6]
            exact congrArg s6.setPC (pc_branch_fwd hlt_off.1 (by omega)))
      obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := ltIdx)
        (rd := .x10) (val := BitVec.ofInt 64 (-1)) (by omega) hpc7 hdlt0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_neg1, BitVec.zero_add]) (by decide)
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_ret_ex (regions := regions) (s := s8) (idx := ltIdx + 1) (target := ret)
        (by omega) hpc8 hdlt1 ((hr8 .x1 (by decide)).trans ((hr7 .x1).trans ((hkeep6 .x1 (by decide)).trans hra))) hret
      have hUlt : getU s pa (n + 1) < getU s pb (n + 1) :=
        (getU_lt_iff_top_lt (Nat.succ_pos n)).mpr (Or.inl (by simpa [wa, wb] using hlt1))
      refine ⟨s9, (GuardedRunsLe.of_exact ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)).mono
        (by omega) (by simp only [instructionCycles]; omega), hpc9, hm9.trans (hm8.trans (hm7.trans hm6_eq)),
        fun r hr h10 => (hr9 r).trans ((hr8 r h10).trans ((hr7 r).trans (hkeep6 r hr))),
        by rw [(hr9 .x10).trans hx10_8, if_pos hUlt]⟩
    · obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_br_ex (regions := regions) (s := s6) (idx := lp + 6) (target := lp + 7)
        (by omega) hpc6 hd6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hwa6, hwb6, if_neg (by simp [BitVec.ult, hlt1]), hpc6, pc_add4])
      by_cases hlt2 : wb.toNat < wa.toNat
      · obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_br_ex (regions := regions) (s := s7) (idx := lp + 7) (target := gtIdx)
          (by omega) hpc7 hd7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hr7 .x28).trans hwb6, (hr7 .x7).trans hwa6,
                if_pos (by simp [BitVec.ult, hlt2]), hpc7]
              exact congrArg s7.setPC (pc_branch_fwd hgt_off.1 (by omega)))
        obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := gtIdx)
          (rd := .x10) (val := 1#64) (by omega) hpc8 hdgt0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
          (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one]; rfl) (by decide)
        obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_ret_ex (regions := regions) (s := s9) (idx := gtIdx + 1) (target := ret)
          (by omega) hpc9 hdgt1 ((hr9 .x1 (by decide)).trans ((hr8 .x1).trans ((hr7 .x1).trans ((hkeep6 .x1 (by decide)).trans hra)))) hret
        have hUgt : getU s pb (n + 1) < getU s pa (n + 1) :=
          (getU_lt_iff_top_lt (Nat.succ_pos n)).mpr (Or.inl (by simpa [wa, wb] using hlt2))
        have hUnotlt : ¬(getU s pa (n + 1) < getU s pb (n + 1)) := by omega
        refine ⟨s10, (GuardedRunsLe.of_exact (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)).mono
          (by omega) (by simp only [instructionCycles]; omega), hpc10, hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6_eq))),
          fun r hr h10 => (hr10 r).trans ((hr9 r h10).trans ((hr8 r).trans ((hr7 r).trans (hkeep6 r hr)))),
          by rw [(hr10 .x10).trans hx10_9, if_neg hUnotlt, if_pos hUgt]⟩
      · have heq_w : wa = wb := BitVec.eq_of_toNat_eq (by omega)
        obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_br_ex (regions := regions) (s := s7) (idx := lp + 7) (target := lp + 8)
          (by omega) hpc7 hd7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [(hr7 .x28).trans hwb6, (hr7 .x7).trans hwa6,
                if_neg (by simp [BitVec.ult, hlt2]), hpc7, pc_add4])
        let nxt5 : BitVec 64 := if n = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (n - 1)
        obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := lp + 8)
          (rd := .x5) (val := nxt5) (by omega) hpc8 hd8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
          (by
            dsimp only [execInstrBr]
            have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 n :=
              (hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
                ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)))))))
            rw [hx5_8]
            by_cases h0 : n = 0
            · dsimp only [nxt5]; rw [if_pos h0, h0]; rw [show BitVec.ofNat 64 0 + signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) from bv64_zero_sub_one]
            · dsimp only [nxt5]; rw [if_neg h0]; rw [bv64_sub_one (i := n) (by omega) (by omega)]) (by decide)
        obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (regions := regions) (s := s9) (idx := lp + 9) (target := lp)
          (by omega) hpc9 hd9 (pc_jal_bwd (off := 2097116) (by decide) (by decide) (by omega) (by omega))
        have hkeep10 : ∀ r, IsNotLeafTemp r → s10.getReg r = s.getReg r := fun r hr =>
          (hr10 r).trans ((hr9 r hr.1).trans ((hr8 r).trans ((hr7 r).trans (hkeep6 r hr))))
        have hm10_eq : s10.mem = s.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6_eq)))
        obtain ⟨sf, rf, hpcf, hmf, hregf, hx10f⟩ := ih s10 (by omega) hpc10
          ((hkeep10 .x1 (by decide)).trans hra) ((hr10 .x5).trans hx5_9)
          ((hkeep10 .x10 (by decide)).trans hx10) ((hkeep10 .x11 (by decide)).trans hx11)
        have hUa : getU s10 pa n = getU s pa n := getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm10_eq]
        have hUb : getU s10 pb n = getU s pb n := getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm10_eq]
        have heq_lt1 : getU s pa (n + 1) < getU s pb (n + 1) ↔ getU s pa n < getU s pb n := by
          rw [getU_lt_iff_top_lt (Nat.succ_pos n)]; simp [wa, wb] at heq_w; simp [heq_w]
        have heq_lt2 : getU s pb (n + 1) < getU s pa (n + 1) ↔ getU s pb n < getU s pa n := by
          rw [getU_lt_iff_top_lt (Nat.succ_pos n)]; simp [wa, wb] at heq_w; simp [heq_w]
        have r_body := (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)
        refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
          hmf.trans hm10_eq, fun r hr h10 => (hregf r hr h10).trans (hkeep10 r hr),
          by rw [hx10f, hUa, hUb]; simp only [heq_lt1, heq_lt2]⟩

theorem run_bi_cmp_u {regions : MemoryRegions} {s : State} {pa pb L ret : Nat}
    (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_cmp_u))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pa)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (4 + 10 * L) (4 + 10 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      s'.mem = s.mem ∧
      (∀ r, IsNotLeafTemp r → r ≠ .x10 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = (if getU s pa L < getU s pb L then BitVec.ofInt 64 (-1)
                        else if getU s pb L < getU s pa L then 1#64 else 0#64) := by
  let init5 : BitVec 64 := if L = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (L - 1)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 90)
    (rd := .x5) (val := init5) (by omega) hpc dec_90 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx12]
        by_cases h0 : L = 0
        · dsimp only [init5]; rw [if_pos h0, h0]; rw [show BitVec.ofNat 64 0 + signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) from bv64_zero_sub_one]
        · dsimp only [init5]; rw [if_neg h0]; rw [bv64_sub_one (i := L) (by omega) (by omega)]) (by decide)
  obtain ⟨sf, rf, hpcf, hmf, hregf, hx10f⟩ :=
    bicu_loop hpa hpb hL hret (lp := 91) (eqIdx := 105) (ltIdx := 101) (gtIdx := 103)
      (by omega) dec_91 dec_92 dec_93 dec_94 dec_95 dec_96 dec_97 dec_98 dec_99 dec_100
      ⟨by decide, by omega⟩ ⟨by decide, by omega⟩ ⟨by decide, by omega⟩
      dec_105 dec_106 dec_101 dec_102 dec_103 dec_104
      L s1 le_rfl hpc1 ((hr1 .x1 (by decide)).trans hra) hx5_1
      ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
  have hUa : getU s1 pa L = getU s pa L := getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm1]
  have hUb : getU s1 pb L = getU s pb L := getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm1]
  refine ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf, hmf.trans hm1,
    fun r hr h10 => (hregf r hr h10).trans (hr1 r hr.1), by rw [hx10f, hUa, hUb]⟩

-- =====================================================================
-- 9. bi_cmp_s (181..206): signed comparison -> -1 / 0 / 1
-- =====================================================================
theorem run_bi_cmp_s {regions : MemoryRegions} {s : State} {pa pb L ret : Nat}
    (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hLpos : 0 < L) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_cmp_s))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pa)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pb)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (14 + 10 * L) (14 + 10 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      s'.mem = s.mem ∧
      (∀ r, IsNotLeafTemp r → r ≠ .x10 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = (if getS s pa L < getS s pb L then BitVec.ofInt 64 (-1)
                        else if getS s pb L < getS s pa L then 1#64 else 0#64) := by
  let m := L - 1
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 64)
    (rd := .x5) (val := BitVec.ofNat 64 m) (by omega) hpc dec_64 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx12, bv64_sub_one hLpos (by omega)]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 65) (target := 66)
    (by omega) hpc1 dec_65 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_1, getReg_x0, bv64_blt_zero_false (by omega)]; simp [hpc1, pc_add4])
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 66)
    (rd := .x6) (val := BitVec.ofNat 64 (8 * m)) (by omega) hpc2 dec_66 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr2 .x5).trans hx5_1, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 67)
    (rd := .x7) (val := BitVec.ofNat 64 (pa + 8 * m)) (by omega) hpc3 dec_67 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((hr1 .x10 (by decide)).trans hx10)), hx6_3, bv64_add]) (by decide)
  have hwa := hpa.word (show m < L by omega)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 68)
    (addr := pa + 8 * m) (by omega) hpc4 dec_68 (by rw [hx7_4, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 69)
    (rd := .x28) (val := BitVec.ofNat 64 (pb + 8 * m)) (by omega) hpc5 dec_69 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 pb :=
          (hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((hr1 .x11 (by decide)).trans hx11))))
        have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (8 * m) :=
          (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3)
        rw [hx11_5, hx6_5, bv64_add]) (by decide)
  have hwb := hpb.word (show m < L by omega)
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6) (idx := 70)
    (addr := pb + 8 * m) (by omega) hpc6 dec_70 (by rw [hx28_6, sext12_zero, BitVec.add_zero]) hwb.1 hwb.2.1 hwb.2.2 (by decide)
  let wa := rdW s (pa + 8 * m)
  let wb := rdW s (pb + 8 * m)
  have hwa7 : s7.getReg .x7 = wa := by
    rw [(hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5)]
    simp [wa, rdW, MachineState.getMem, hm4, hm3, hm2, hm1]
  have hwb7 : s7.getReg .x28 = wb := by
    rw [hx28_7]; simp [wb, rdW, MachineState.getMem, hm6, hm5, hm4, hm3, hm2, hm1]
  have hm7_eq : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hkeep7 : ∀ r, IsNotLeafTemp r → s7.getReg r = s.getReg r := fun r hr =>
    (hr7 r hr.2.2.2.1).trans ((hr6 r hr.2.2.2.1).trans ((hr5 r hr.2.2.1).trans ((hr4 r hr.2.2.1).trans ((hr3 r hr.2.1).trans ((hr2 r).trans (hr1 r hr.1))))))
  have r_pre := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)
  by_cases hlt1 : wa.toInt < wb.toInt
  · obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_br_ex (regions := regions) (s := s7) (idx := 71) (target := 84)
      (by omega) hpc7 dec_71 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hwa7, hwb7, if_pos (by simp [(bv64_slt_iff wa wb).mpr hlt1]), hpc7]
          rw [show (52 : BitVec 13) = BitVec.ofNat 13 52 from rfl]
          exact congrArg s7.setPC (pc_branch_fwd (idx := 71) (target := 84) (off := 52) (by decide) (by decide)))
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 84)
      (rd := .x10) (val := BitVec.ofInt 64 (-1)) (by omega) hpc8 dec_84 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_neg1, BitVec.zero_add]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_ret_ex (regions := regions) (s := s9) (idx := 85) (target := ret)
      (by omega) hpc9 dec_85 ((hr9 .x1 (by decide)).trans ((hr8 .x1).trans ((hkeep7 .x1 (by decide)).trans hra))) hret
    have hSlt : getS s pa L < getS s pb L := (getS_lt_iff_top_lt hLpos).mpr (Or.inl hlt1)
    refine ⟨s10, (GuardedRunsLe.of_exact (((r_pre.thenDo r8).thenDo r9).thenDo r10)).mono (by omega) (by simp only [instructionCycles]; omega),
      hpc10, hm10.trans (hm9.trans (hm8.trans hm7_eq)),
      fun r hr h10 => (hr10 r).trans ((hr9 r h10).trans ((hr8 r).trans (hkeep7 r hr))),
      by rw [(hr10 .x10).trans hx10_9, if_pos hSlt]⟩
  · have hnf1 : wa.slt wb = false := by
      cases hb : wa.slt wb
      · rfl
      · exact (hlt1 ((bv64_slt_iff wa wb).mp hb)).elim
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_br_ex (regions := regions) (s := s7) (idx := 71) (target := 72)
      (by omega) hpc7 dec_71 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hwa7, hwb7, hnf1]; simp [hpc7, pc_add4])
    by_cases hlt2 : wb.toInt < wa.toInt
    · obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8) (idx := 72) (target := 86)
        (by omega) hpc8 dec_72 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr8 .x28).trans hwb7, (hr8 .x7).trans hwa7,
              if_pos (by simp [(bv64_slt_iff wb wa).mpr hlt2]), hpc8]
            rw [show (56 : BitVec 13) = BitVec.ofNat 13 56 from rfl]
            exact congrArg s8.setPC (pc_branch_fwd (idx := 72) (target := 86) (off := 56) (by decide) (by decide)))
      obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 86)
        (rd := .x10) (val := 1#64) (by omega) hpc9 dec_86 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one]; rfl) (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_ret_ex (regions := regions) (s := s10) (idx := 87) (target := ret)
        (by omega) hpc10 dec_87 ((hr10 .x1 (by decide)).trans ((hr9 .x1).trans ((hr8 .x1).trans ((hkeep7 .x1 (by decide)).trans hra)))) hret
      have hSgt : getS s pb L < getS s pa L := (getS_lt_iff_top_lt hLpos).mpr (Or.inl hlt2)
      have hSnotlt : ¬(getS s pa L < getS s pb L) := by omega
      refine ⟨s11, (GuardedRunsLe.of_exact ((((r_pre.thenDo r8).thenDo r9).thenDo r10).thenDo r11)).mono (by omega) (by simp only [instructionCycles]; omega),
        hpc11, hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7_eq))),
        fun r hr h10 => (hr11 r).trans ((hr10 r h10).trans ((hr9 r).trans ((hr8 r).trans (hkeep7 r hr)))),
        by rw [(hr11 .x10).trans hx10_10, if_neg hSnotlt, if_pos hSgt]⟩
    · have hnf2 : wb.slt wa = false := by
        cases hb : wb.slt wa
        · rfl
        · exact (hlt2 ((bv64_slt_iff wb wa).mp hb)).elim
      have heq_w : wa = wb := BitVec.eq_of_toInt_eq (by omega)
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8) (idx := 72) (target := 73)
        (by omega) hpc8 dec_72 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr8 .x28).trans hwb7, (hr8 .x7).trans hwa7, hnf2]; simp [hpc8, pc_add4])
      let init5 : BitVec 64 := if m = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (m - 1)
      obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 73)
        (rd := .x5) (val := init5) (by omega) hpc9 dec_73 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by
          dsimp only [execInstrBr]
          have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 m :=
            (hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
              ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans hx5_1)))))))
          rw [hx5_9]
          by_cases h0 : m = 0
          · dsimp only [init5]; rw [if_pos h0, h0]; rw [show BitVec.ofNat 64 0 + signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) from bv64_zero_sub_one]
          · dsimp only [init5]; rw [if_neg h0]; rw [bv64_sub_one (i := m) (by omega) (by omega)]) (by decide)
      have hkeep10 : ∀ r, IsNotLeafTemp r → s10.getReg r = s.getReg r := fun r hr =>
        (hr10 r hr.1).trans ((hr9 r).trans ((hr8 r).trans (hkeep7 r hr)))
      have hm10_eq : s10.mem = s.mem := hm10.trans (hm9.trans (hm8.trans hm7_eq))
      obtain ⟨sf, rf, hpcf, hmf, hregf, hx10f⟩ :=
        bicu_loop hpa hpb hL hret (lp := 74) (eqIdx := 88) (ltIdx := 84) (gtIdx := 86)
          (by omega) dec_74 dec_75 dec_76 dec_77 dec_78 dec_79 dec_80 dec_81 dec_82 dec_83
          ⟨by decide, by omega⟩ ⟨by decide, by omega⟩ ⟨by decide, by omega⟩
          dec_88 dec_89 dec_84 dec_85 dec_86 dec_87
          m s10 (by omega) hpc10 ((hkeep10 .x1 (by decide)).trans hra) hx5_10
          ((hkeep10 .x10 (by decide)).trans hx10) ((hkeep10 .x11 (by decide)).trans hx11)
      have hUa : getU s10 pa m = getU s pa m := getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm10_eq]
      have hUb : getU s10 pb m = getU s pb m := getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm10_eq]
      have heq_lt1 : getS s pa L < getS s pb L ↔ getU s pa m < getU s pb m := by
        rw [getS_lt_iff_top_lt hLpos]; simp [wa, wb, m] at heq_w; simp [m, heq_w]
      have heq_lt2 : getS s pb L < getS s pa L ↔ getU s pb m < getU s pa m := by
        rw [getS_lt_iff_top_lt hLpos]; simp [wa, wb, m] at heq_w; simp [m, heq_w]
      refine ⟨sf, ((GuardedRunsLe.of_exact (((r_pre.thenDo r8).thenDo r9).thenDo r10)).thenDo rf).mono
        (by omega) (by simp only [instructionCycles]; omega), hpcf, hmf.trans hm10_eq,
        fun r hr h10 => (hregf r hr h10).trans (hkeep10 r hr),
        by rw [hx10f, hUa, hUb]; simp only [heq_lt1, heq_lt2]⟩

-- =====================================================================
-- 10. bi_mul_small (757..772): dst[0..L2-1] := pa * m (mod 2^(64*L2), in-place safe)
-- =====================================================================

end HermiteSVP.Gen
