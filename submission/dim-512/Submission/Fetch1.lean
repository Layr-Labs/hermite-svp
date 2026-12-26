import Submission.Fetch0

section _mod_Submission_BigIntLeaf2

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
      s.pc = BitVec.ofNat 64 (4096 + 4 * 135) →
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
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 135) (target := 150)
      (by omega) hpc dec_135 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 135) (target := 150) (off := 60) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 150) (target := ret)
      (by omega) hpc1 dec_150 ((hr1 .x1).trans hra) hret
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
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 135) (target := 136)
      (by omega) hpc dec_135 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hlt]; simp [hpc, pc_add4])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 136)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_136 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 137)
      (rd := .x28) (val := BitVec.ofNat 64 (pa + 8 * i)) (by omega) hpc2 dec_137 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx6_2, bv64_add]) (by decide)
    have hwa := hpa.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 138)
      (addr := pa + 8 * i) (by omega) hpc3 dec_138
      (by rw [hx28_3, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
    have hx28_wa : s4.getReg .x28 = wa := by
      rw [hx28_4, show rdW s3 (pa + 8 * i) = rdW s (pa + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact ha_eq i le_rfl hi
    obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 139)
      (rd := .x29) (val := BitVec.ofNat 64 (pb + 8 * i)) (by omega) hpc4 dec_139 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx12_4 : s4.getReg .x12 = BitVec.ofNat 64 pb :=
          (hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)))
        have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 (8 * i) :=
          (hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2)
        rw [hx12_4, hx6_4, bv64_add]) (by decide)
    have hwb := hpb.word hi
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 140)
      (addr := pb + 8 * i) (by omega) hpc5 dec_140
      (by rw [hx29_5, sext12_zero, BitVec.add_zero]) hwb.1 hwb.2.1 hwb.2.2 (by decide)
    have hx29_wb : s6.getReg .x29 = wb := by
      rw [hx29_6, show rdW s5 (pb + 8 * i) = rdW s (pb + 8 * i) by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]]
      exact hb_eq i le_rfl hi
    have hx28_6 : s6.getReg .x28 = wa := (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_wa)
    obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 141)
      (rd := .x30) (val := w1) (by omega) hpc6 dec_141 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_6, hx29_wb]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx31_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 142)
      (rd := .x31) (val := BitVec.ofNat 64 c1) (by omega) hpc7 dec_142 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]; rw [hx30_7, (hr7 .x28 (by decide)).trans hx28_6]
        rw [BitVec.ult]; by_cases h : w1.toNat < wa.toNat <;> simp [c1, h]) (by decide)
    have hx7_8 : s8.getReg .x7 = BitVec.ofNat 64 c :=
      (hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans
        ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans
          ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 143)
      (rd := .x28) (val := w2) (by omega) hpc8 dec_143 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr8 .x30 (by decide)).trans hx30_7, hx7_8]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 144)
      (rd := .x7) (val := BitVec.ofNat 64 c2) (by omega) hpc9 dec_144 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]; rw [hx28_9, (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans hx30_7)]
        rw [BitVec.ult]; by_cases h : w2.toNat < w1.toNat <;> simp [c2, h]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 145)
      (rd := .x7) (val := BitVec.ofNat 64 c') (by omega) hpc10 dec_145 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx31_10 : s10.getReg .x31 = BitVec.ofNat 64 c1 :=
          (hr10 .x31 (by decide)).trans ((hr9 .x31 (by decide)).trans hx31_8)
        rw [hx31_10, hx7_10]
        dsimp [c']; rw [← BitVec.toNat_or, BitVec.ofNat_toNat]; rfl) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 146)
      (rd := .x29) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc11 dec_146 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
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
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12) (idx := 147)
      (addr := dst + 8 * i) (by omega) hpc12 dec_147
      (by rw [hx29_12, sext12_zero, BitVec.add_zero]) hwd.1 hwd.2.1 hwd.2.2
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 148)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc13 dec_148 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 i :=
          (hr13 .x5).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans
            ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
              ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
                ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))))))
        rw [hx5_13, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_j_ex (regions := regions) (s := s14) (idx := 149) (target := 135)
      (by omega) hpc14 dec_149 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by omega))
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
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 133)
    (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc dec_133 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 134)
    (rd := .x7) (val := BitVec.ofNat 64 0) (by omega) hpc1 dec_134 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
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
private theorem bis_loop {regions : MemoryRegions} {dst pa pb L ret : Nat}
    (hdst : BufOk regions dst L true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hal_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hal_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i b : Nat) (s0 s : State),
      i + rem = L → b ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 153) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 b →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 pa →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x13 = BitVec.ofNat 64 L →
      (∀ j, i ≤ j → j < L → rdW s (pa + 8 * j) = rdW s0 (pa + 8 * j)) →
      (∀ j, i ≤ j → j < L → rdW s (pb + 8 * j) = rdW s0 (pb + 8 * j)) →
      getU s dst i + getU s0 pb i = getU s0 pa i + b * 2 ^ (64 * i) →
      ∃ s' : State, GuardedRunsLe regions s s' (2 + 15 * rem) (2 + 15 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (dst + 8 * i) (dst + 8 * L) ∧
        (∃ bf : Nat, bf ≤ 1 ∧ getU s' dst L + getU s0 pb L = getU s0 pa L + bf * 2 ^ (64 * L)) := by
  intro rem
  induction rem with
  | zero =>
    intro i b s0 s hsum hb hpc hra hx5 _ _ _ _ hx13 _ _ hinv
    have hi : i = L := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 153) (target := 168)
      (by omega) hpc dec_153 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (60 : BitVec 13) = BitVec.ofNat 13 60 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 153) (target := 168) (off := 60) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 168) (target := ret)
      (by omega) hpc1 dec_168 ((hr1 .x1).trans hra) hret
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r _ => (hr2 r).trans (hr1 r), MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _, b, hb, ?_⟩
    have hUeq : getU s2 dst i = getU s dst i :=
      getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm2, hm1]
    rw [hUeq]; exact hinv
  | succ rem ih =>
    intro i b s0 s hsum hb hpc hra hx5 hx7 hx10 hx11 hx12 hx13 ha_eq hb_eq hinv
    have hi : i < L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    let wa : BitVec 64 := rdW s0 (pa + 8 * i)
    let wb : BitVec 64 := rdW s0 (pb + 8 * i)
    let b1 : Nat := if wa.toNat < wb.toNat then 1 else 0
    let w1 : BitVec 64 := wa - wb
    let b2 : Nat := if w1.toNat < b then 1 else 0
    let w2 : BitVec 64 := w1 - BitVec.ofNat 64 b
    let b' : Nat := (BitVec.ofNat 64 b1 ||| BitVec.ofNat 64 b2).toNat
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 153) (target := 154)
      (by omega) hpc dec_153 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hlt]; simp [hpc, pc_add4])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 154)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_154 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 155)
      (rd := .x28) (val := BitVec.ofNat 64 (pa + 8 * i)) (by omega) hpc2 dec_155 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx6_2, bv64_add]) (by decide)
    have hwa := hpa.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 156)
      (addr := pa + 8 * i) (by omega) hpc3 dec_156
      (by rw [hx28_3, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
    have hx28_wa : s4.getReg .x28 = wa := by
      rw [hx28_4, show rdW s3 (pa + 8 * i) = rdW s (pa + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact ha_eq i le_rfl hi
    obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 157)
      (rd := .x29) (val := BitVec.ofNat 64 (pb + 8 * i)) (by omega) hpc4 dec_157 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx12_4 : s4.getReg .x12 = BitVec.ofNat 64 pb :=
          (hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)))
        have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 (8 * i) :=
          (hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2)
        rw [hx12_4, hx6_4, bv64_add]) (by decide)
    have hwb := hpb.word hi
    obtain ⟨s6, r6, hpc6, hm6, hx29_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5) (idx := 158)
      (addr := pb + 8 * i) (by omega) hpc5 dec_158
      (by rw [hx29_5, sext12_zero, BitVec.add_zero]) hwb.1 hwb.2.1 hwb.2.2 (by decide)
    have hx29_wb : s6.getReg .x29 = wb := by
      rw [hx29_6, show rdW s5 (pb + 8 * i) = rdW s (pb + 8 * i) by simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]]
      exact hb_eq i le_rfl hi
    have hx28_6 : s6.getReg .x28 = wa := (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_wa)
    obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 159)
      (rd := .x31) (val := BitVec.ofNat 64 b1) (by omega) hpc6 dec_159 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]; rw [hx28_6, hx29_wb]
        rw [BitVec.ult]; by_cases h : wa.toNat < wb.toNat <;> simp [b1, h]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 160)
      (rd := .x30) (val := w1) (by omega) hpc7 dec_160 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr7 .x28 (by decide)).trans hx28_6, (hr7 .x29 (by decide)).trans hx29_wb]) (by decide)
    have hx7_8 : s8.getReg .x7 = BitVec.ofNat 64 b :=
      (hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans
        ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans
          ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 161)
      (rd := .x28) (val := BitVec.ofNat 64 b2) (by omega) hpc8 dec_161 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]; rw [hx30_8, hx7_8]
        rw [BitVec.ult, bv64_toNat_eq (by omega)]
        by_cases h : w1.toNat < b <;> simp [b2, h]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx30_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 162)
      (rd := .x30) (val := w2) (by omega) hpc9 dec_162 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr9 .x30 (by decide)).trans hx30_8, (hr9 .x7 (by decide)).trans hx7_8]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 163)
      (rd := .x7) (val := BitVec.ofNat 64 b') (by omega) hpc10 dec_163 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx31_10 : s10.getReg .x31 = BitVec.ofNat 64 b1 :=
          (hr10 .x31 (by decide)).trans ((hr9 .x31 (by decide)).trans ((hr8 .x31 (by decide)).trans hx31_7))
        rw [hx31_10, (hr10 .x28 (by decide)).trans hx28_9]
        dsimp [b']; rw [← BitVec.toNat_or, BitVec.ofNat_toNat]; rfl) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 164)
      (rd := .x29) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc11 dec_164 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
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
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12) (idx := 165)
      (addr := dst + 8 * i) (by omega) hpc12 dec_165
      (by rw [hx29_12, sext12_zero, BitVec.add_zero]) hwd.1 hwd.2.1 hwd.2.2
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 166)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc13 dec_166 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 i :=
          (hr13 .x5).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans
            ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
              ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
                ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))))))
        rw [hx5_13, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_j_ex (regions := regions) (s := s14) (idx := 167) (target := 153)
      (by omega) hpc14 dec_167 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s15 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s15 a = rdW s13 a by simp [rdW, MachineState.getMem, hm15, hm14]]
      rw [hfr13 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_w2 : rdW s15 (dst + 8 * i) = w2 := by
      rw [show rdW s15 (dst + 8 * i) = rdW s13 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm15, hm14], hwr13]
      exact (hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans hx30_10)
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
    have hdst_lt := hdst.lt_pow64
    have hpa_lt := hpa.lt_pow64
    have hpb_lt := hpb.lt_pow64
    have hinv' : getU s15 dst (i + 1) + getU s0 pb (i + 1) = getU s0 pa (i + 1) + b' * 2 ^ (64 * (i + 1)) := by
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
      have : getU s dst i + w2.toNat * 2 ^ (64 * i) + (getU s0 pb i + wb.toNat * 2 ^ (64 * i)) =
          getU s0 pa i + wa.toNat * 2 ^ (64 * i) + (b1 + b2) * (2 ^ 64 * 2 ^ (64 * i)) := by
        have := hinv; linarith
      exact this
    have hkeep : ∀ r, IsNotLeafTemp r → s15.getReg r = s.getReg r := fun r hr => by
      obtain ⟨h5, h6, h7, h28, h29, h30, h31⟩ := hr
      exact (hr15 r).trans ((hr14 r h5).trans ((hr13 r).trans ((hr12 r h29).trans ((hr11 r h7).trans
        ((hr10 r h30).trans ((hr9 r h28).trans ((hr8 r h30).trans ((hr7 r h31).trans ((hr6 r h29).trans
          ((hr5 r h29).trans ((hr4 r h28).trans ((hr3 r h28).trans ((hr2 r h6).trans (hr1 r))))))))))))))
    have r_body := ((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) b' s0 s15 (by omega) hb'_eq.2 hpc15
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

theorem run_bi_sub {regions : MemoryRegions} {s : State} {dst pa pb L ret : Nat}
    (hdst : BufOk regions dst L true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hal_a : dst = pa ∨ dst + 8 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hal_b : dst = pb ∨ dst + 8 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_sub))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (4 + 15 * L) (4 + 15 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      ((getU s' dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 ^ (64 * L) : Int) = 0 := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 151)
    (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc dec_151 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 152)
    (rd := .x7) (val := BitVec.ofNat 64 0) (by omega) hpc1 dec_152 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨sf, rf, hpcf, hregf, hmemf, bf, _, hsum⟩ := bis_loop hdst hpa hpb hal_a hal_b hL hret L 0 0 s s2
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
  have hmod : ((getU sf dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 ^ (64 * L) : Int) = 0 := by
    have hZ : (getU sf dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int)) = (bf : Int) * (2 ^ (64 * L) : Int) := by
      have : (getU sf dst L : Int) + (getU s pb L : Int) = (getU s pa L : Int) + (bf : Int) * (2 ^ (64 * L) : Int) := by
        exact_mod_cast hsum
      omega
    rw [hZ]; simp
  refine ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r hr).trans ((hr2 r hr.2.2.1).trans (hr1 r hr.1)),
    (MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _).trans (by simpa using hmemf), hmod⟩

-- =====================================================================
-- 7. bi_is_zero (169..180): returns a0 = 1 if getU = 0 else 0
-- =====================================================================
private theorem biiz_loop {regions : MemoryRegions} {pa L ret : Nat}
    (hpa : BufOk regions pa L false) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s : State),
      i + rem = L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 170) →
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
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 170) (target := 177)
      (by omega) hpc dec_170 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx11, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (28 : BitVec 13) = BitVec.ofNat 13 28 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 170) (target := 177) (off := 28) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 177)
      (rd := .x10) (val := 1#64) (by omega) hpc1 dec_177 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one]; rfl) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_ret_ex (regions := regions) (s := s2) (idx := 178) (target := ret)
      (by omega) hpc2 dec_178 ((hr2 .x1 (by decide)).trans ((hr1 .x1).trans hra)) hret
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by simp only [instructionCycles]; omega), hpc3,
      hm3.trans (hm2.trans hm1),
      fun r _ h10 => (hr3 r).trans ((hr2 r h10).trans (hr1 r)),
      by rw [(hr3 .x10).trans hx10_2, if_pos fun j h1 h2 => by omega]⟩
  | succ rem ih =>
    intro i s hsum hpc hra hx5 hx10 hx11
    have hi : i < L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 170) (target := 171)
      (by omega) hpc dec_170 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx11, hlt]; simp [hpc, pc_add4])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 171)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_171 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 172)
      (rd := .x6) (val := BitVec.ofNat 64 (pa + 8 * i)) (by omega) hpc2 dec_172 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10), hx6_2, bv64_add]) (by decide)
    have hw := hpa.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 173)
      (addr := pa + 8 * i) (by omega) hpc3 dec_173
      (by rw [hx6_3, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2 (by decide)
    have hx7_val : s4.getReg .x7 = rdW s (pa + 8 * i) := by
      rw [hx7_4]; simp [rdW, MachineState.getMem, hm3, hm2, hm1]
    by_cases hz : rdW s (pa + 8 * i) = 0#64
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4) (idx := 174) (target := 175)
        (by omega) hpc4 dec_174 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx7_val, hz, getReg_x0]; simp [hpc4, pc_add4])
      obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 175)
        (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc5 dec_175 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by
          dsimp only [execInstrBr]
          have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 i :=
            (hr5 .x5).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))
          rw [hx5_5, bv64_add_one (by omega)]) (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_j_ex (regions := regions) (s := s6) (idx := 176) (target := 170)
        (by omega) hpc6 dec_176 (pc_jal_bwd (off := 2097128) (by decide) (by decide) (by omega) (by omega))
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
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4) (idx := 174) (target := 179)
        (by omega) hpc4 dec_174 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx7_val, getReg_x0, if_pos (by simp [hz]), hpc4]
            rw [show (20 : BitVec 13) = BitVec.ofNat 13 20 from rfl]
            exact congrArg s4.setPC (pc_branch_fwd (idx := 174) (target := 179) (off := 20) (by decide) (by decide)))
      obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 179)
        (rd := .x10) (val := 0#64) (by omega) hpc5 dec_179 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_ret_ex (regions := regions) (s := s6) (idx := 180) (target := ret)
        (by omega) hpc6 dec_180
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
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 169)
    (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc dec_169 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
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
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 207)
    (rd := .x5) (val := init5) (by omega) hpc dec_207 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx12]
        by_cases h0 : L = 0
        · dsimp only [init5]; rw [if_pos h0, h0]; rw [show BitVec.ofNat 64 0 + signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) from bv64_zero_sub_one]
        · dsimp only [init5]; rw [if_neg h0]; rw [bv64_sub_one (i := L) (by omega) (by omega)]) (by decide)
  obtain ⟨sf, rf, hpcf, hmf, hregf, hx10f⟩ :=
    bicu_loop hpa hpb hL hret (lp := 208) (eqIdx := 222) (ltIdx := 218) (gtIdx := 220)
      (by omega) dec_208 dec_209 dec_210 dec_211 dec_212 dec_213 dec_214 dec_215 dec_216 dec_217
      ⟨by decide, by omega⟩ ⟨by decide, by omega⟩ ⟨by decide, by omega⟩
      dec_222 dec_223 dec_218 dec_219 dec_220 dec_221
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
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 181)
    (rd := .x5) (val := BitVec.ofNat 64 m) (by omega) hpc dec_181 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx12, bv64_sub_one hLpos (by omega)]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 182) (target := 183)
    (by omega) hpc1 dec_182 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_1, getReg_x0, bv64_blt_zero_false (by omega)]; simp [hpc1, pc_add4])
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 183)
    (rd := .x6) (val := BitVec.ofNat 64 (8 * m)) (by omega) hpc2 dec_183 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr2 .x5).trans hx5_1, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 184)
    (rd := .x7) (val := BitVec.ofNat 64 (pa + 8 * m)) (by omega) hpc3 dec_184 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        rw [(hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((hr1 .x10 (by decide)).trans hx10)), hx6_3, bv64_add]) (by decide)
  have hwa := hpa.word (show m < L by omega)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 185)
    (addr := pa + 8 * m) (by omega) hpc4 dec_185 (by rw [hx7_4, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 186)
    (rd := .x28) (val := BitVec.ofNat 64 (pb + 8 * m)) (by omega) hpc5 dec_186 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]
        have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 pb :=
          (hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((hr1 .x11 (by decide)).trans hx11))))
        have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (8 * m) :=
          (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3)
        rw [hx11_5, hx6_5, bv64_add]) (by decide)
  have hwb := hpb.word (show m < L by omega)
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6) (idx := 187)
    (addr := pb + 8 * m) (by omega) hpc6 dec_187 (by rw [hx28_6, sext12_zero, BitVec.add_zero]) hwb.1 hwb.2.1 hwb.2.2 (by decide)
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
  · obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_br_ex (regions := regions) (s := s7) (idx := 188) (target := 201)
      (by omega) hpc7 dec_188 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hwa7, hwb7, if_pos (by simp [(bv64_slt_iff wa wb).mpr hlt1]), hpc7]
          rw [show (52 : BitVec 13) = BitVec.ofNat 13 52 from rfl]
          exact congrArg s7.setPC (pc_branch_fwd (idx := 188) (target := 201) (off := 52) (by decide) (by decide)))
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 201)
      (rd := .x10) (val := BitVec.ofInt 64 (-1)) (by omega) hpc8 dec_201 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_neg1, BitVec.zero_add]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_ret_ex (regions := regions) (s := s9) (idx := 202) (target := ret)
      (by omega) hpc9 dec_202 ((hr9 .x1 (by decide)).trans ((hr8 .x1).trans ((hkeep7 .x1 (by decide)).trans hra))) hret
    have hSlt : getS s pa L < getS s pb L := (getS_lt_iff_top_lt hLpos).mpr (Or.inl hlt1)
    refine ⟨s10, (GuardedRunsLe.of_exact (((r_pre.thenDo r8).thenDo r9).thenDo r10)).mono (by omega) (by simp only [instructionCycles]; omega),
      hpc10, hm10.trans (hm9.trans (hm8.trans hm7_eq)),
      fun r hr h10 => (hr10 r).trans ((hr9 r h10).trans ((hr8 r).trans (hkeep7 r hr))),
      by rw [(hr10 .x10).trans hx10_9, if_pos hSlt]⟩
  · have hnf1 : wa.slt wb = false := by
      cases hb : wa.slt wb
      · rfl
      · exact (hlt1 ((bv64_slt_iff wa wb).mp hb)).elim
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_br_ex (regions := regions) (s := s7) (idx := 188) (target := 189)
      (by omega) hpc7 dec_188 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hwa7, hwb7, hnf1]; simp [hpc7, pc_add4])
    by_cases hlt2 : wb.toInt < wa.toInt
    · obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8) (idx := 189) (target := 203)
        (by omega) hpc8 dec_189 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr8 .x28).trans hwb7, (hr8 .x7).trans hwa7,
              if_pos (by simp [(bv64_slt_iff wb wa).mpr hlt2]), hpc8]
            rw [show (56 : BitVec 13) = BitVec.ofNat 13 56 from rfl]
            exact congrArg s8.setPC (pc_branch_fwd (idx := 189) (target := 203) (off := 56) (by decide) (by decide)))
      obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 203)
        (rd := .x10) (val := 1#64) (by omega) hpc9 dec_203 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one]; rfl) (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_ret_ex (regions := regions) (s := s10) (idx := 204) (target := ret)
        (by omega) hpc10 dec_204 ((hr10 .x1 (by decide)).trans ((hr9 .x1).trans ((hr8 .x1).trans ((hkeep7 .x1 (by decide)).trans hra)))) hret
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
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_br_ex (regions := regions) (s := s8) (idx := 189) (target := 190)
        (by omega) hpc8 dec_189 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [(hr8 .x28).trans hwb7, (hr8 .x7).trans hwa7, hnf2]; simp [hpc8, pc_add4])
      let init5 : BitVec 64 := if m = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (m - 1)
      obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 190)
        (rd := .x5) (val := init5) (by omega) hpc9 dec_190 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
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
        bicu_loop hpa hpb hL hret (lp := 191) (eqIdx := 205) (ltIdx := 201) (gtIdx := 203)
          (by omega) dec_191 dec_192 dec_193 dec_194 dec_195 dec_196 dec_197 dec_198 dec_199 dec_200
          ⟨by decide, by omega⟩ ⟨by decide, by omega⟩ ⟨by decide, by omega⟩
          dec_205 dec_206 dec_201 dec_202 dec_203 dec_204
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
private theorem bims_loop {regions : MemoryRegions} {dst pa L2 ret : Nat} {m : BitVec 64}
    (hdst : BufOk regions dst L2 true) (hpa : BufOk regions pa L2 false)
    (halias : dst = pa ∨ dst + 8 * L2 ≤ pa ∨ pa + 8 * L2 ≤ dst)
    (hL : L2 < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i c : Nat) (s0 s : State),
      i + rem = L2 → c < 2 ^ 64 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 759) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 pa →
      s.getReg .x12 = m →
      s.getReg .x13 = BitVec.ofNat 64 L2 →
      (∀ j, i ≤ j → j < L2 → rdW s (pa + 8 * j) = rdW s0 (pa + 8 * j)) →
      getU s dst i + c * 2 ^ (64 * i) = getU s0 pa i * m.toNat →
      ∃ s' : State, GuardedRunsLe regions s s' (2 + 13 * rem) (2 + 15 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (dst + 8 * i) (dst + 8 * L2) ∧
        (∃ cf : Nat, getU s' dst L2 + cf * 2 ^ (64 * L2) = getU s0 pa L2 * m.toNat) := by
  intro rem
  induction rem with
  | zero =>
    intro i c s0 s hsum _ hpc hra hx5 _ _ _ _ hx13 _ hinv
    have hi : i = L2 := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 759) (target := 772)
      (by omega) hpc dec_759 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (52 : BitVec 13) = BitVec.ofNat 13 52 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 759) (target := 772) (off := 52) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 772) (target := ret)
      (by omega) hpc1 dec_772 ((hr1 .x1).trans hra) hret
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r _ => (hr2 r).trans (hr1 r), MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _, c, ?_⟩
    have hUeq : getU s2 dst i = getU s dst i :=
      getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm2, hm1]
    rw [hUeq]; exact hinv
  | succ rem ih =>
    intro i c s0 s hsum hc hpc hra hx5 hx7 hx10 hx11 hx12 hx13 ha_eq hinv
    have hi : i < L2 := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L2) hi (by omega)
    let wa : BitVec 64 := rdW s0 (pa + 8 * i)
    let lo : BitVec 64 := wa * m
    let hi_w : BitVec 64 := BitVec.ofNat 64 ((wa.toNat * m.toNat) / 2 ^ 64)
    let w : BitVec 64 := lo + BitVec.ofNat 64 c
    let c1 : Nat := if w.toNat < lo.toNat then 1 else 0
    let c' : Nat := (hi_w + BitVec.ofNat 64 c1).toNat
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 759) (target := 760)
      (by omega) hpc dec_759 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx13, hlt]; simp [hpc, pc_add4])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 760)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_760 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 761)
      (rd := .x28) (val := BitVec.ofNat 64 (pa + 8 * i)) (by omega) hpc2 dec_761 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx6_2, bv64_add]) (by decide)
    have hwa := hpa.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 762)
      (addr := pa + 8 * i) (by omega) hpc3 dec_762 (by rw [hx28_3, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
    have hx28_wa : s4.getReg .x28 = wa := by
      rw [hx28_4, show rdW s3 (pa + 8 * i) = rdW s (pa + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact ha_eq i le_rfl hi
    have hx12_4 : s4.getReg .x12 = m :=
      (hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)))
    obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 763)
      (rd := .x29) (val := lo) (by omega) hpc4 dec_763 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx28_wa, hx12_4]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 764)
      (rd := .x30) (val := hi_w) (by omega) hpc5 dec_764 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr5 .x28 (by decide)).trans hx28_wa, (hr5 .x12 (by decide)).trans hx12_4]
          rw [rv64_mulhu_eq]) (by decide)
    have hx7_6 : s6.getReg .x7 = BitVec.ofNat 64 c :=
      (hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans
        ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))
    obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 765)
      (rd := .x31) (val := w) (by omega) hpc6 dec_765 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr6 .x29 (by decide)).trans hx29_5, hx7_6]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 766)
      (rd := .x29) (val := BitVec.ofNat 64 c1) (by omega) hpc7 dec_766 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx31_7, (hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans hx29_5)]
          rw [BitVec.ult]; by_cases h : w.toNat < lo.toNat <;> simp [c1, h]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 767)
      (rd := .x7) (val := BitVec.ofNat 64 c') (by omega) hpc8 dec_767 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans hx30_6), hx29_8]
          dsimp [c']; rw [← BitVec.toNat_add, BitVec.ofNat_toNat]; rfl) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 768)
      (rd := .x28) (val := BitVec.ofNat 64 (dst + 8 * i)) (by omega) hpc9 dec_768 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx10_9 : s9.getReg .x10 = BitVec.ofNat 64 dst :=
          (hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans
            ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans
              ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10))))))))
        have hx6_9 : s9.getReg .x6 = BitVec.ofNat 64 (8 * i) :=
          (hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans
            ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans
              ((hr3 .x6 (by decide)).trans hx6_2))))))
        rw [hx10_9, hx6_9, bv64_add]) (by decide)
    have hwd := hdst.word hi
    obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (regions := regions) (s := s10) (idx := 769)
      (addr := dst + 8 * i) (by omega) hpc10 dec_769 (by rw [hx28_10, sext12_zero, BitVec.add_zero]) hwd.1 hwd.2.1 hwd.2.2
    obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 770)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc11 dec_770 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx5_11 : s11.getReg .x5 = BitVec.ofNat 64 i :=
          (hr11 .x5).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans
            ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
              ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))))
        rw [hx5_11, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (s := s12) (idx := 771) (target := 759)
      (by omega) hpc12 dec_771 (pc_jal_bwd (off := 2097104) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s13 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s13 a = rdW s11 a by simp [rdW, MachineState.getMem, hm13, hm12]]
      rw [hfr11 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_w : rdW s13 (dst + 8 * i) = w := by
      rw [show rdW s13 (dst + 8 * i) = rdW s11 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm13, hm12], hwr11]
      exact (hr10 .x31 (by decide)).trans ((hr9 .x31 (by decide)).trans ((hr8 .x31 (by decide)).trans hx31_7))
    have hdst_lt := hdst.lt_pow64
    have hpa_lt := hpa.lt_pow64
    have hinv' : getU s13 dst (i + 1) + c' * 2 ^ (64 * (i + 1)) = getU s0 pa (i + 1) * m.toNat := by
      rw [getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_w]
      have hwa_lt := wa.isLt; have hm_lt := m.isLt
      have hprod_lt : wa.toNat * m.toNat < 2 ^ 128 := by nlinarith
      have hhi_t : hi_w.toNat = (wa.toNat * m.toNat) / 2 ^ 64 := by
        rw [bv64_toNat_eq (by omega)]
      have hlo_t : lo.toNat = (wa.toNat * m.toNat) % 2 ^ 64 := BitVec.toNat_mul wa m
      have hwc : w.toNat + c1 * 2 ^ 64 = lo.toNat + c := by
        have : w.toNat = (lo.toNat + c) % 2 ^ 64 := by simp [w, BitVec.toNat_add, bv64_toNat_eq hc]
        have := lo.isLt; dsimp [c1]; split_ifs <;> omega
      have hsum_hi : hi_w.toNat + c1 < 2 ^ 64 := by
        have hc1_le : c1 ≤ 1 := by dsimp [c1]; split_ifs <;> omega
        have : (wa.toNat * m.toNat) ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hc'_t : c' = hi_w.toNat + c1 := by
        have hc1_lt : c1 < 2 ^ 64 := by dsimp [c1]; split_ifs <;> omega
        dsimp [c']; rw [bv64_toNat_eq hc1_lt]; omega
      have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
        rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
      rw [hpow, hc'_t]
      have hl_w : w.toNat * 2 ^ (64 * i) + c1 * (2 ^ 64 * 2 ^ (64 * i)) = (lo.toNat + c) * 2 ^ (64 * i) := by
        rw [← hwc]; ring
      have hl_m : lo.toNat * 2 ^ (64 * i) + hi_w.toNat * (2 ^ 64 * 2 ^ (64 * i)) = (wa.toNat * m.toNat) * 2 ^ (64 * i) := by
        have hm1 : lo.toNat + hi_w.toNat * 2 ^ 64 = wa.toNat * m.toNat := by omega
        calc lo.toNat * 2 ^ (64 * i) + hi_w.toNat * (2 ^ 64 * 2 ^ (64 * i))
            = (lo.toNat + hi_w.toNat * 2 ^ 64) * 2 ^ (64 * i) := by ring
          _ = (wa.toNat * m.toNat) * 2 ^ (64 * i) := by rw [hm1]
      have : getU s dst i + w.toNat * 2 ^ (64 * i) + (hi_w.toNat + c1) * (2 ^ 64 * 2 ^ (64 * i)) =
          (getU s0 pa i + wa.toNat * 2 ^ (64 * i)) * m.toNat := by
        have := hinv; linarith
      exact this
    have hkeep : ∀ r, IsNotLeafTemp r → s13.getReg r = s.getReg r := fun r hr => by
      obtain ⟨h5, h6, h7, h28, h29, h30, h31⟩ := hr
      exact (hr13 r).trans ((hr12 r h5).trans ((hr11 r).trans ((hr10 r h28).trans ((hr9 r h7).trans
        ((hr8 r h29).trans ((hr7 r h31).trans ((hr6 r h30).trans ((hr5 r h29).trans ((hr4 r h28).trans
          ((hr3 r h28).trans ((hr2 r h6).trans (hr1 r))))))))))))
    have hc'_lt : c' < 2 ^ 64 := (hi_w + BitVec.ofNat 64 c1).isLt
    have r_body := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) c' s0 s13 (by omega) hc'_lt hpc13
      ((hkeep .x1 (by decide)).trans hra) ((hr13 .x5).trans hx5_12)
      ((hr13 .x7).trans ((hr12 .x7 (by decide)).trans ((hr11 .x7).trans ((hr10 .x7 (by decide)).trans hx7_9))))
      ((hkeep .x10 (by decide)).trans hx10) ((hkeep .x11 (by decide)).trans hx11)
      ((hkeep .x12 (by decide)).trans hx12) ((hkeep .x13 (by decide)).trans hx13)
      (fun j hj1 hj2 => by
        rw [hmem_step.rdW_eq (by omega) (by
          rcases halias with h | h | h
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl (by omega))]
        exact ha_eq j (by omega) hj2)
      hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hregf r hr).trans (hkeep r hr),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hex⟩

theorem run_bi_mul_small {regions : MemoryRegions} {s : State} {dst pa L2 ret : Nat} {m : BitVec 64}
    (hdst : BufOk regions dst L2 true) (hpa : BufOk regions pa L2 false)
    (halias : dst = pa ∨ dst + 8 * L2 ≤ pa ∨ pa + 8 * L2 ≤ dst)
    (hL : L2 < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_mul_small))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = m)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L2) :
    ∃ s' : State, GuardedRunsLe regions s s' (4 + 13 * L2) (4 + 15 * L2) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L2) ∧
      getU s' dst L2 = (getU s pa L2 * m.toNat) % 2 ^ (64 * L2) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 757)
    (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc dec_757 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 758)
    (rd := .x7) (val := BitVec.ofNat 64 0) (by omega) hpc1 dec_758 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨sf, rf, hpcf, hregf, hmemf, cf, hsum⟩ := bims_loop hdst hpa halias hL hret L2 0 0 s s2
    (by omega) (by decide) hpc2
    ((hr2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra))
    ((hr2 .x5 (by decide)).trans hx5_1) hx7_2
    ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))
    ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))
    ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))
    ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))
    (fun _ _ _ => by simp [rdW, MachineState.getMem, hm2, hm1])
    (by simp [getU])
  have hlt := getU_lt sf dst L2
  have hU : getU sf dst L2 = (getU s pa L2 * m.toNat) % 2 ^ (64 * L2) := by
    rw [← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r hr).trans ((hr2 r hr.2.2.1).trans (hr1 r hr.1)),
    (MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _).trans (by simpa using hmemf), hU⟩

end HermiteSVP.Gen

end _mod_Submission_BigIntLeaf2

section _mod_Submission_BigIntMul

/-!
# Verified Multi-Limb Multiplication (`bi_mul_u`, `bi_mul_s`, Universal in `L`)

- `bi_mul_u` (224..268): unsigned schoolbook `L × L → 2L` multiplication (uses header slots `32, 128..159`).
- `bi_mul_s` (269..336): signed two's-complement `L × L → 2L` multiplication (uses `T_SA`, `T_SB`, header `24, 128..159, 208..215`).
  Exact for ALL signed `L`-limb inputs (even `-2^(64*L - 1)`!).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Callee-saved registers preserved by every non-leaf `bi_*` routine: `ra, s0..s11`. -/
def IsCalleeSaved (r : Reg) : Prop :=
  r = .x1 ∨ r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨
  r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

/-- Generalized memory frame: agrees between `s` and `s'` outside predicate `P`. -/
def MemExcept (s s' : State) (P : Nat → Prop) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → ¬P a → rdW s' a = rdW s a

theorem MemExcept.refl (s : State) (P : Nat → Prop) : MemExcept s s P := fun _ _ _ => rfl

theorem MemExcept.of_mem_eq {s s' : State} (h : s'.mem = s.mem) (P : Nat → Prop) :
    MemExcept s s' P := fun a _ _ => by simp [rdW, MachineState.getMem, h]

theorem MemExcept.of_memOnlyIn {s s' : State} {lo hi : Nat} {P : Nat → Prop}
    (h : MemOnlyIn s s' lo hi) (hsub : ∀ a, lo ≤ a → a < hi → P a) : MemExcept s s' P :=
  fun a ha hnot => h a ha (by by_contra h' ; push Not at h'; exact hnot (hsub a h'.1 h'.2))

theorem MemExcept.trans {s0 s1 s2 : State} {P : Nat → Prop}
    (h1 : MemExcept s0 s1 P) (h2 : MemExcept s1 s2 P) : MemExcept s0 s2 P :=
  fun a ha hnot => (h2 a ha hnot).trans (h1 a ha hnot)

theorem MemExcept.mono {s s' : State} {P Q : Nat → Prop}
    (h : MemExcept s s' P) (hsub : ∀ a, P a → Q a) : MemExcept s s' Q :=
  fun a ha hnot => h a ha (fun hp => hnot (hsub a hp))

theorem MemExcept.getU_eq {s s' : State} {P : Nat → Prop} {ptr L : Nat}
    (h : MemExcept s s' P) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ∀ j, j < L → ¬P (ptr + 8 * j)) : getU s' ptr L = getU s ptr L :=
  getU_congr fun j hj => h (ptr + 8 * j) (by omega) (hdisj j hj)

theorem MemExcept.getS_eq {s s' : State} {P : Nat → Prop} {ptr L : Nat}
    (h : MemExcept s s' P) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ∀ j, j < L → ¬P (ptr + 8 * j)) : getS s' ptr L = getS s ptr L := by
  unfold getS; rw [h.getU_eq hptr hdisj]

/-- Common globals frame for `Gen` routines (`sb`, `temps_base`, `stride_d`). -/
def InRange (a lo hi : Nat) : Prop := lo ≤ a ∧ a < hi

/-- `sb` header is writable (32 doublewords = 256 bytes). -/
abbrev HdrOk (regions : MemoryRegions) (sb : Nat) : Prop :=
  BufOk regions sb 32 true

theorem bv64_slli1 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_srli63_msb (w : BitVec 64) :
    w >>> (63 : BitVec 6).toNat = (if w.toNat < 2 ^ 63 then 0#64 else 1#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 by decide, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  split_ifs with h <;> (norm_num; omega)

/-- Helper: `getU` of `dst` updated at limb `k` (`k < M`) increases by `(w_new - w_old) * 2^(64*k)`. -/
theorem getU_update_limb {s s' : State} {dst M k : Nat} (hk : k < M)
    (hother : ∀ j, j < M → j ≠ k → rdW s' (dst + 8 * j) = rdW s (dst + 8 * j)) :
    getU s' dst M + (rdW s (dst + 8 * k)).toNat * 2 ^ (64 * k) =
      getU s dst M + (rdW s' (dst + 8 * k)).toNat * 2 ^ (64 * k) := by
  unfold getU
  have hmem : k ∈ Finset.range M := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase (Finset.range M) (fun i => (rdW s' (dst + 8 * i)).toNat * 2 ^ (64 * i)) hmem,
      ← Finset.add_sum_erase (Finset.range M) (fun i => (rdW s (dst + 8 * i)).toNat * 2 ^ (64 * i)) hmem]
  have heq : ∑ i ∈ (Finset.range M).erase k, (rdW s' (dst + 8 * i)).toNat * 2 ^ (64 * i) =
      ∑ i ∈ (Finset.range M).erase k, (rdW s (dst + 8 * i)).toNat * 2 ^ (64 * i) :=
    Finset.sum_congr rfl fun i hi => by
      have ⟨hne, hm⟩ := Finset.mem_erase.mp hi
      rw [hother i (Finset.mem_range.mp hm) hne]
  rw [heq]; omega

/-- Helper: exact unsigned partial sum after completing outer iterations `0..i-1` of schoolbook mul. -/
theorem mul_outer_eq (s0 : State) (pa pb i L : Nat) :
    getU s0 pa (i + 1) * getU s0 pb L =
      getU s0 pa i * getU s0 pb L + (rdW s0 (pa + 8 * i)).toNat * getU s0 pb L * 2 ^ (64 * i) := by
  rw [getU_succ]; ring

-- =====================================================================
-- 1. bi_mul_u (224..268): dst[0..2L-1] := pa[0..L-1] * pb[0..L-1]
--    Pre: dst disjoint from pa, pb, and header [sb, sb+256).
-- =====================================================================
private theorem mu_inner {regions : MemoryRegions} {dst pa pb L i ret : Nat} {ai : BitVec 64}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hi : i < L) (hL : L < 2 ^ 59) :
    ∀ (rem j c : Nat) (s0 s : State),
      j + rem = L → c < 2 ^ 64 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 242) →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x13 = BitVec.ofNat 64 L →
      s.getReg .x14 = BitVec.ofNat 64 i →
      s.getReg .x15 = BitVec.ofNat 64 j →
      s.getReg .x16 = BitVec.ofNat 64 c →
      s.getReg .x17 = ai →
      (∀ t, t < L → rdW s (pb + 8 * t) = rdW s0 (pb + 8 * t)) →
      (∀ t, i + L ≤ t → t < 2 * L → rdW s (dst + 8 * t) = 0#64) →
      getU s dst (2 * L) + c * 2 ^ (64 * (i + j)) =
        getU s0 pa i * getU s0 pb L + ai.toNat * getU s0 pb j * 2 ^ (64 * i) →
      ∃ s' : State, GuardedRunsLe regions s s' (5 + 19 * rem) (5 + 21 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * 265) ∧
        (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
        s'.getReg .x10 = BitVec.ofNat 64 dst ∧
        s'.getReg .x11 = s.getReg .x11 ∧
        s'.getReg .x12 = BitVec.ofNat 64 pb ∧
        s'.getReg .x13 = BitVec.ofNat 64 L ∧
        s'.getReg .x14 = BitVec.ofNat 64 i ∧
        MemOnlyIn s s' (dst + 8 * (i + j)) (dst + 8 * (i + L + 1)) ∧
        getU s' dst (2 * L) = getU s0 pa i * getU s0 pb L + ai.toNat * getU s0 pb L * 2 ^ (64 * i) := by
  have _ := hpa; have _ := hdisj_a
  have hdst_lt := hdst.lt_pow64
  have hpb_lt := hpb.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro j c s0 s hsum hc hpc hx10 hx12 hx13 hx14 hx15 hx16 hx17 _ hzero hinv
    have hj : j = L := by omega
    subst hj
    have hge := bv64_bge_true_of_ge (i := j) (L := j) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 242) (target := 261)
      (by omega) hpc dec_242 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx15, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (76 : BitVec 13) = BitVec.ofNat 13 76 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 242) (target := 261) (off := 76) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 261)
      (rd := .x5) (val := BitVec.ofNat 64 (i + j)) (by omega) hpc1 dec_261 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x14).trans hx14, (hr1 .x13).trans hx13, bv64_add]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 262)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * (i + j))) (by omega) hpc2 dec_262 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_2, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 263)
      (rd := .x5) (val := BitVec.ofNat 64 (dst + 8 * (i + j))) (by omega) hpc3 dec_263 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)), hx5_3, bv64_add]) (by decide)
    have hwd := hdst.word (show i + j < 2 * j by omega)
    obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := 264)
      (addr := dst + 8 * (i + j)) (by omega) hpc4 dec_264 (by rw [hx5_4, sext12_zero, BitVec.add_zero]) hwd.1 hwd.2.1 hwd.2.2
    have hzero_old : rdW s (dst + 8 * (i + j)) = 0#64 :=
      hzero (i + j) le_rfl (by omega)
    have hU : getU s5 dst (2 * j) = getU s0 pa i * getU s0 pb j + ai.toNat * getU s0 pb j * 2 ^ (64 * i) := by
      have hupd := getU_update_limb (s := s4) (s' := s5) (dst := dst) (M := 2 * j) (k := i + j) (by omega)
        (fun t _ hne => hfr5 (dst + 8 * t) (by omega) (by omega))
      have h4eq : getU s4 dst (2 * j) = getU s dst (2 * j) :=
        getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]
      have hw4 : rdW s4 (dst + 8 * (i + j)) = 0#64 := by
        rw [show rdW s4 (dst + 8 * (i + j)) = rdW s (dst + 8 * (i + j)) by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]]
        exact hzero_old
      have hw5 : rdW s5 (dst + 8 * (i + j)) = BitVec.ofNat 64 c :=
        hwr5.trans ((hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16).trans hx16))))
      rw [h4eq, hw4, hw5, bv64_toNat_eq hc] at hupd
      simp at hupd; omega
    have hkeep : ∀ r, r ≠ .x5 → s5.getReg r = s.getReg r := fun r hr =>
      (hr5 r).trans ((hr4 r hr).trans ((hr3 r hr).trans ((hr2 r hr).trans (hr1 r))))
    refine ⟨s5, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).mono (by omega) (by simp only [instructionCycles]; omega),
      hpc5, fun r hr => hkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
      (hkeep .x10 (by decide)).trans hx10, hkeep .x11 (by decide), (hkeep .x12 (by decide)).trans hx12,
      (hkeep .x13 (by decide)).trans hx13, (hkeep .x14 (by decide)).trans hx14,
      fun a ha hd => by rw [hfr5 a ha (by omega)]; simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1], hU⟩
  | succ rem ih =>
    intro j c s0 s hsum hc hpc hx10 hx12 hx13 hx14 hx15 hx16 hx17 hb_eq hzero hinv
    have hj : j < L := by omega
    have hlt := bv64_bge_false_of_lt (i := j) (L := L) hj (by omega)
    let bj : BitVec 64 := rdW s0 (pb + 8 * j)
    let lo : BitVec 64 := ai * bj
    let hi_w : BitVec 64 := BitVec.ofNat 64 ((ai.toNat * bj.toNat) / 2 ^ 64)
    let dold : BitVec 64 := rdW s (dst + 8 * (i + j))
    let w1 : BitVec 64 := lo + dold
    let c1 : Nat := if w1.toNat < lo.toNat then 1 else 0
    let w2 : BitVec 64 := w1 + BitVec.ofNat 64 c
    let c2 : Nat := if w2.toNat < w1.toNat then 1 else 0
    let c' : Nat := (hi_w + BitVec.ofNat 64 c1 + BitVec.ofNat 64 c2).toNat
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 242) (target := 243)
      (by omega) hpc dec_242 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx15, hx13, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 243)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * j)) (by omega) hpc1 dec_243 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x15).trans hx15, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 244)
      (rd := .x5) (val := BitVec.ofNat 64 (pb + 8 * j)) (by omega) hpc2 dec_244 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12), hx5_2, bv64_add]) (by decide)
    have hwb := hpb.word hj
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 245)
      (addr := pb + 8 * j) (by omega) hpc3 dec_245 (by rw [hx5_3, sext12_zero, BitVec.add_zero]) hwb.1 hwb.2.1 hwb.2.2 (by decide)
    have hx6_bj : s4.getReg .x6 = bj := by
      rw [hx6_4, show rdW s3 (pb + 8 * j) = rdW s (pb + 8 * j) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact hb_eq j hj
    have hx17_4 : s4.getReg .x17 = ai := (hr4 .x17 (by decide)).trans ((hr3 .x17 (by decide)).trans ((hr2 .x17 (by decide)).trans ((hr1 .x17).trans hx17)))
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 246)
      (rd := .x7) (val := lo) (by omega) hpc4 dec_246 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx17_4, hx6_bj]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 247)
      (rd := .x28) (val := hi_w) (by omega) hpc5 dec_247 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr5 .x17 (by decide)).trans hx17_4, (hr5 .x6 (by decide)).trans hx6_bj, rv64_mulhu_eq]) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 248)
      (rd := .x5) (val := BitVec.ofNat 64 (i + j)) (by omega) hpc6 dec_248 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have h14 : s6.getReg .x14 = BitVec.ofNat 64 i := (hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14).trans hx14)))))
          have h15 : s6.getReg .x15 = BitVec.ofNat 64 j := (hr6 .x15 (by decide)).trans ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15).trans hx15)))))
          rw [h14, h15, bv64_add]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 249)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * (i + j))) (by omega) hpc7 dec_249 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_7, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 250)
      (rd := .x5) (val := BitVec.ofNat 64 (dst + 8 * (i + j))) (by omega) hpc8 dec_250 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have h10 : s8.getReg .x10 = BitVec.ofNat 64 dst := (hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)))))))
          rw [h10, hx5_8, bv64_add]) (by decide)
    have hwd := hdst.word (show i + j < 2 * L by omega)
    have hwdr := hdst.toRead.word (show i + j < 2 * L by omega)
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9) (idx := 251)
      (addr := dst + 8 * (i + j)) (by omega) hpc9 dec_251 (by rw [hx5_9, sext12_zero, BitVec.add_zero]) hwdr.1 hwdr.2.1 hwdr.2.2 (by decide)
    have hx29_d : s10.getReg .x29 = dold := by
      rw [hx29_10]; simp [dold, rdW, MachineState.getMem, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hx7_10 : s10.getReg .x7 = lo := (hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans ((hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5))))
    obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10) (idx := 252)
      (rd := .x30) (val := w1) (by omega) hpc10 dec_252 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx7_10, hx29_d]) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx31_12, hr12⟩ := step_alu_ex (regions := regions) (s := s11) (idx := 253)
      (rd := .x31) (val := BitVec.ofNat 64 c1) (by omega) hpc11 dec_253 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_11, (hr11 .x7 (by decide)).trans hx7_10]
          rw [BitVec.ult]; by_cases h : w1.toNat < lo.toNat <;> simp [c1, h]) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 254)
      (rd := .x28) (val := hi_w + BitVec.ofNat 64 c1) (by omega) hpc12 dec_254 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          have h28 : s12.getReg .x28 = hi_w := (hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans hx28_6)))))
          rw [h28, hx31_12]) (by decide)
    have h16_13 : s13.getReg .x16 = BitVec.ofNat 64 c :=
      (hr13 .x16 (by decide)).trans ((hr12 .x16 (by decide)).trans ((hr11 .x16 (by decide)).trans ((hr10 .x16 (by decide)).trans
        ((hr9 .x16 (by decide)).trans ((hr8 .x16 (by decide)).trans ((hr7 .x16 (by decide)).trans ((hr6 .x16 (by decide)).trans
          ((hr5 .x16 (by decide)).trans ((hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16).trans hx16))))))))))))
    have h30_13 : s13.getReg .x30 = w1 := (hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans hx30_11)
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_alu_ex (regions := regions) (s := s13) (idx := 255)
      (rd := .x7) (val := w2) (by omega) hpc13 dec_255 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [h30_13, h16_13]) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx31_15, hr15⟩ := step_alu_ex (regions := regions) (s := s14) (idx := 256)
      (rd := .x31) (val := BitVec.ofNat 64 c2) (by omega) hpc14 dec_256 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx7_14, (hr14 .x30 (by decide)).trans h30_13]
          rw [BitVec.ult]; by_cases h : w2.toNat < w1.toNat <;> simp [c2, h]) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx16_16, hr16⟩ := step_alu_ex (regions := regions) (s := s15) (idx := 257)
      (rd := .x16) (val := BitVec.ofNat 64 c') (by omega) hpc15 dec_257 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans hx28_13), hx31_15]
          dsimp [c']; apply congrArg (fun v => (s15.setReg .x16 v).setPC (s15.pc + 4#64))
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]) (by decide)
    obtain ⟨s17, r17, hpc17, hwr17, hfr17, hr17⟩ := step_sd_ex (regions := regions) (s := s16) (idx := 258)
      (addr := dst + 8 * (i + j)) (by omega) hpc16 dec_258
      (by
        have h5_16 : s16.getReg .x5 = BitVec.ofNat 64 (dst + 8 * (i + j)) :=
          (hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans
            ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9))))))
        rw [h5_16, sext12_zero, BitVec.add_zero]) hwd.1 hwd.2.1 hwd.2.2
    obtain ⟨s18, r18, hpc18, hm18, hx15_18, hr18⟩ := step_alu_ex (regions := regions) (s := s17) (idx := 259)
      (rd := .x15) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpc17 dec_259 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have h15_17 : s17.getReg .x15 = BitVec.ofNat 64 j :=
          (hr17 .x15).trans ((hr16 .x15 (by decide)).trans ((hr15 .x15 (by decide)).trans ((hr14 .x15 (by decide)).trans
            ((hr13 .x15 (by decide)).trans ((hr12 .x15 (by decide)).trans ((hr11 .x15 (by decide)).trans ((hr10 .x15 (by decide)).trans
              ((hr9 .x15 (by decide)).trans ((hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans
                ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15).trans hx15))))))))))))))))
        rw [h15_17, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (s := s18) (idx := 260) (target := 242)
      (by omega) hpc18 dec_260 (pc_jal_bwd (off := 2097080) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s19 (dst + 8 * (i + j)) (dst + 8 * (i + j + 1)) := fun a ha hd => by
      rw [show rdW s19 a = rdW s17 a by simp [rdW, MachineState.getMem, hm19, hm18]]
      rw [hfr17 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hwr_w2 : rdW s19 (dst + 8 * (i + j)) = w2 := by
      rw [show rdW s19 (dst + 8 * (i + j)) = rdW s17 (dst + 8 * (i + j)) by simp [rdW, MachineState.getMem, hm19, hm18], hwr17]
      exact (hr16 .x7 (by decide)).trans ((hr15 .x7 (by decide)).trans hx7_14)
    have hc'_exact : c' = hi_w.toNat + c1 + c2 ∧ c' < 2 ^ 64 := by
      have hai_lt := ai.isLt; have hbj_lt := bj.isLt
      have hc1_le : c1 ≤ 1 := by dsimp [c1]; split_ifs <;> omega
      have hc2_le : c2 ≤ 1 := by dsimp [c2]; split_ifs <;> omega
      have hprod_le : ai.toNat * bj.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hlo_t : lo.toNat = (ai.toNat * bj.toNat) % 2 ^ 64 := BitVec.toNat_mul ai bj
      have hhi_t : hi_w.toNat = (ai.toNat * bj.toNat) / 2 ^ 64 := by
        dsimp [hi_w]; exact bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ai.isLt bj.isLt))
      have hsum_lt : hi_w.toNat + c1 + c2 < 2 ^ 64 := by
        have hhi_le : hi_w.toNat ≤ 2 ^ 64 - 2 := by
          rw [hhi_t]; exact (Nat.div_le_div_right hprod_le).trans (by decide)
        by_cases htop : hi_w.toNat = 2 ^ 64 - 2
        · have hlo_le : lo.toNat ≤ 1 := by
            have : lo.toNat + hi_w.toNat * 2 ^ 64 = ai.toNat * bj.toNat := by omega
            omega
          have h1 : w1.toNat + c1 * 2 ^ 64 = lo.toNat + dold.toNat := by
            have : w1.toNat = (lo.toNat + dold.toNat) % 2 ^ 64 := BitVec.toNat_add lo dold
            have := lo.isLt; have := dold.isLt; dsimp [c1]; split_ifs <;> omega
          have h2 : w2.toNat + c2 * 2 ^ 64 = w1.toNat + c := by
            have : w2.toNat = (w1.toNat + c) % 2 ^ 64 := by simp [w2, BitVec.toNat_add, bv64_toNat_eq hc]
            have := w1.isLt; dsimp [c2]; split_ifs <;> omega
          have := dold.isLt
          omega
        · omega
      have hc'_t : c' = hi_w.toNat + c1 + c2 := by
        dsimp [c']
        simp only [bv64_toNat_eq (by omega : c1 < 2 ^ 64), bv64_toNat_eq (by omega : c2 < 2 ^ 64)]
        omega
      exact ⟨hc'_t, by omega⟩
    have hinv' : getU s19 dst (2 * L) + c' * 2 ^ (64 * (i + (j + 1))) =
        getU s0 pa i * getU s0 pb L + ai.toNat * getU s0 pb (j + 1) * 2 ^ (64 * i) := by
      have hupd := getU_update_limb (s := s) (s' := s19) (dst := dst) (M := 2 * L) (k := i + j) (by omega)
        (fun t _ hne => hmem_step.rdW_eq (by omega) (by omega))
      have hold : rdW s (dst + 8 * (i + j)) = dold := rfl
      rw [hold, hwr_w2] at hupd
      have hlo_t : lo.toNat = (ai.toNat * bj.toNat) % 2 ^ 64 := BitVec.toNat_mul ai bj
      have hhi_t : hi_w.toNat = (ai.toNat * bj.toNat) / 2 ^ 64 := by
        dsimp [hi_w]; exact bv64_toNat_eq (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ai.isLt bj.isLt))
      have h1 : w1.toNat + c1 * 2 ^ 64 = lo.toNat + dold.toNat := by
        have : w1.toNat = (lo.toNat + dold.toNat) % 2 ^ 64 := BitVec.toNat_add lo dold
        have := lo.isLt; have := dold.isLt; dsimp [c1]; split_ifs <;> omega
      have h2 : w2.toNat + c2 * 2 ^ 64 = w1.toNat + c := by
        have : w2.toNat = (w1.toNat + c) % 2 ^ 64 := by simp [w2, BitVec.toNat_add, bv64_toNat_eq hc]
        have := w1.isLt; dsimp [c2]; split_ifs <;> omega
      have hmul : lo.toNat + hi_w.toNat * 2 ^ 64 = ai.toNat * bj.toNat := by omega
      have hp1 : 2 ^ (64 * (i + (j + 1))) = 2 ^ 64 * 2 ^ (64 * (i + j)) := by
        rw [show 64 * (i + (j + 1)) = 64 + 64 * (i + j) by omega, Nat.pow_add]
      have hp2 : 2 ^ (64 * (i + j)) = 2 ^ (64 * j) * 2 ^ (64 * i) := by
        rw [show 64 * (i + j) = 64 * j + 64 * i by omega, Nat.pow_add]
      rw [hp1, hc'_exact.1, getU_succ s0 pb j]
      have ha1 : w1.toNat * 2 ^ (64 * (i + j)) + c1 * (2 ^ 64 * 2 ^ (64 * (i + j))) = (lo.toNat + dold.toNat) * 2 ^ (64 * (i + j)) := by
        rw [← h1]; ring
      have ha2 : w2.toNat * 2 ^ (64 * (i + j)) + c2 * (2 ^ 64 * 2 ^ (64 * (i + j))) = (w1.toNat + c) * 2 ^ (64 * (i + j)) := by
        rw [← h2]; ring
      have ha3 : lo.toNat * 2 ^ (64 * (i + j)) + hi_w.toNat * (2 ^ 64 * 2 ^ (64 * (i + j))) = ai.toNat * bj.toNat * 2 ^ (64 * (i + j)) := by
        have : (lo.toNat + hi_w.toNat * 2 ^ 64) * 2 ^ (64 * (i + j)) = ai.toNat * bj.toNat * 2 ^ (64 * (i + j)) := by rw [hmul]
        linarith
      have hmid : ai.toNat * (getU s0 pb j + bj.toNat * 2 ^ (64 * j)) * 2 ^ (64 * i) =
          ai.toNat * getU s0 pb j * 2 ^ (64 * i) + ai.toNat * bj.toNat * 2 ^ (64 * (i + j)) := by
        rw [hp2]; ring
      linarith
    have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x15 → r ≠ .x16 → r ≠ .x28 →
        r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s19.getReg r = s.getReg r := fun r h5 h6 h7 h15 h16 h28 h29 h30 h31 =>
      (hr19 r).trans ((hr18 r h15).trans ((hr17 r).trans ((hr16 r h16).trans ((hr15 r h31).trans
        ((hr14 r h7).trans ((hr13 r h28).trans ((hr12 r h31).trans ((hr11 r h30).trans ((hr10 r h29).trans
          ((hr9 r h5).trans ((hr8 r h5).trans ((hr7 r h5).trans ((hr6 r h28).trans ((hr5 r h7).trans
            ((hr4 r h6).trans ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r))))))))))))))))))
    have r_body := ((((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19)
    obtain ⟨sf, rf, hpcf, hregf, hx10f, hx11f, hx12f, hx13f, hx14f, hmemf, hUf⟩ :=
      ih (j + 1) c' s0 s19 (by omega) hc'_exact.2 hpc19
        ((hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
        ((hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
        ((hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
        ((hkeep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14)
        ((hr19 .x15).trans hx15_18)
        ((hr19 .x16).trans ((hr18 .x16 (by decide)).trans ((hr17 .x16).trans hx16_16)))
        ((hkeep .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17)
        (fun t ht => by rw [hmem_step.rdW_eq (by omega) (by rcases hdisj_b with h | h <;> omega)]; exact hb_eq t ht)
        (fun t ht1 ht2 => by rw [hmem_step.rdW_eq (by omega) (by omega)]; exact hzero t ht1 ht2) hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hregf r hr).trans (by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      hx10f, hx11f.trans (hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      hx12f, hx13f, hx14f,
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hUf⟩

private theorem mu_outer {regions : MemoryRegions} {dst pa pb L sb ret : Nat}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hhdr : HdrOk regions sb)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hdisj_hdr : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s0 s : State),
      i + rem = L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 236) →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 pa →
      s.getReg .x12 = BitVec.ofNat 64 pb →
      s.getReg .x13 = BitVec.ofNat 64 L →
      s.getReg .x14 = BitVec.ofNat 64 i →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      rdW s (sb + 32) = BitVec.ofNat 64 (4096 + 4 * ret) →
      (∀ t, t < L → rdW s (pa + 8 * t) = rdW s0 (pa + 8 * t)) →
      (∀ t, t < L → rdW s (pb + 8 * t) = rdW s0 (pb + 8 * t)) →
      (∀ t, i + L ≤ t → t < 2 * L → rdW s (dst + 8 * t) = 0#64) →
      getU s dst (2 * L) = getU s0 pa i * getU s0 pb L →
      ∃ s' : State, GuardedRunsLe regions s s' (3 + rem * (13 + 19 * L)) (3 + rem * (13 + 21 * L)) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) ∧
        s'.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        MemOnlyIn s s' dst (dst + 16 * L) ∧
        getU s' dst (2 * L) = getU s0 pa L * getU s0 pb L := by
  have hdst_lt := hdst.lt_pow64
  have hpa_lt := hpa.lt_pow64
  have hpb_lt := hpb.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro i s0 s hsum hpc _ _ _ hx13 hx14 hx21 hsave _ _ _ hinv
    have hi : i = L := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 236) (target := 267)
      (by omega) hpc dec_236 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx14, hx13, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (124 : BitVec 13) = BitVec.ofNat 13 124 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 236) (target := 267) (off := 124) (by decide) (by decide)))
    have hhs := hhdr.toRead.word (show 4 < 32 by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx1_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 267)
      (addr := sb + 32) (by omega) hpc1 dec_267
      (by rw [(hr1 .x21).trans hx21, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (off := 32) (by decide)]) hhs.1 hhs.2.1 hhs.2.2 (by decide)
    have hra2 : s2.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
      hx1_2.trans ((by simp [rdW, MachineState.getMem, hm1] : rdW s1 (sb + 32) = rdW s (sb + 32)).trans hsave)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_ret_ex (regions := regions) (s := s2) (idx := 268) (target := ret)
      (by omega) hpc2 dec_268 hra2 hret
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega), hpc3,
      fun r _ hne => (hr3 r).trans ((hr2 r hne).trans (hr1 r)), (hr3 .x1).trans hra2,
      MemOnlyIn.of_mem_eq (hm3.trans (hm2.trans hm1)) _ _,
      by rw [show getU s3 dst (2 * i) = getU s dst (2 * i) from getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm3.trans (hm2.trans hm1)]]; exact hinv⟩
  | succ rem ih =>
    intro i s0 s hsum hpc hx10 hx11 hx12 hx13 hx14 hx21 hsave ha_eq hb_eq hzero hinv
    have hi : i < L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    let ai : BitVec 64 := rdW s0 (pa + 8 * i)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 236) (target := 237)
      (by omega) hpc dec_236 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx14, hx13, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 237)
      (rd := .x5) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_237 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x14).trans hx14, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 238)
      (rd := .x5) (val := BitVec.ofNat 64 (pa + 8 * i)) (by omega) hpc2 dec_238 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx5_2, bv64_add]) (by decide)
    have hwa := hpa.word hi
    obtain ⟨s4, r4, hpc4, hm4, hx17_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 239)
      (addr := pa + 8 * i) (by omega) hpc3 dec_239 (by rw [hx5_3, sext12_zero, BitVec.add_zero]) hwa.1 hwa.2.1 hwa.2.2 (by decide)
    have hx17_ai : s4.getReg .x17 = ai := by
      rw [hx17_4, show rdW s3 (pa + 8 * i) = rdW s (pa + 8 * i) by simp [rdW, MachineState.getMem, hm3, hm2, hm1]]
      exact ha_eq i hi
    obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 240)
      (rd := .x16) (val := BitVec.ofNat 64 0) (by omega) hpc4 dec_240 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 241)
      (rd := .x15) (val := BitVec.ofNat 64 0) (by omega) hpc5 dec_241 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    have hm6_eq : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hkeep6 : ∀ r, r ≠ .x5 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → s6.getReg r = s.getReg r := fun r h5 h15 h16 h17 =>
      (hr6 r h15).trans ((hr5 r h16).trans ((hr4 r h17).trans ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r)))))
    obtain ⟨s7, r7, hpc7, hreg7, hx10_7, hx11_7, hx12_7, hx13_7, hx14_7, hmem7, hU7⟩ :=
      mu_inner (ret := ret) hdst hpa hpb hdisj_a hdisj_b hi hL L 0 0 s0 s6 (by omega) (by decide) hpc6
        ((hkeep6 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10)
        ((hkeep6 .x12 (by decide) (by decide) (by decide) (by decide)).trans hx12)
        ((hkeep6 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
        ((hkeep6 .x14 (by decide) (by decide) (by decide) (by decide)).trans hx14)
        hx15_6 ((hr6 .x16 (by decide)).trans hx16_5)
        ((hr6 .x17 (by decide)).trans ((hr5 .x17 (by decide)).trans hx17_ai))
        (fun t ht => by simp [rdW, MachineState.getMem, hm6_eq]; exact hb_eq t ht)
        (fun t ht1 ht2 => by simp [rdW, MachineState.getMem, hm6_eq]; exact hzero t ht1 ht2)
        (by rw [show getU s6 dst (2 * L) = getU s dst (2 * L) from getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm6_eq]]
            simpa only [Nat.add_zero, Nat.zero_mul, Nat.mul_zero, getU_zero] using hinv)
    obtain ⟨s8, r8, hpc8, hm8, hx14_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 265)
      (rd := .x14) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc7 dec_265 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx14_7, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8) (idx := 266) (target := 236)
      (by omega) hpc8 dec_266 (pc_jal_bwd (off := 2097032) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s9 dst (dst + 16 * L) := fun a ha hd => by
      rw [show rdW s9 a = rdW s7 a by simp [rdW, MachineState.getMem, hm9, hm8]]
      rw [hmem7.rdW_eq ha (by omega)]
      simp [rdW, MachineState.getMem, hm6_eq]
    have hmem_hi : ∀ t, i + 1 + L ≤ t → t < 2 * L → rdW s9 (dst + 8 * t) = 0#64 := fun t ht1 ht2 => by
      rw [show rdW s9 (dst + 8 * t) = rdW s7 (dst + 8 * t) by simp [rdW, MachineState.getMem, hm9, hm8]]
      rw [hmem7.rdW_eq (by omega) (by omega)]
      simp [rdW, MachineState.getMem, hm6_eq]
      exact hzero t (by omega) ht2
    have hsave9 : rdW s9 (sb + 32) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      have hdisj_hdr' : sb + 32 < dst + 8 * (i + 0) ∨ dst + 8 * (i + L + 1) ≤ sb + 32 := by
        rcases hdisj_hdr with h | h <;> omega
      rw [show rdW s9 (sb + 32) = rdW s7 (sb + 32) by simp [rdW, MachineState.getMem, hm9, hm8]]
      rw [hmem7.rdW_eq (by have := hhdr.lt_pow64; omega) hdisj_hdr']
      simp [rdW, MachineState.getMem, hm6_eq]; exact hsave
    have hkeep9 : ∀ r, IsCalleeSaved r → s9.getReg r = s.getReg r := fun r hr => by
      have h14 : r ≠ .x14 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r).trans ((hr8 r h14).trans ((hreg7 r hr).trans (by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact hkeep6 _ (by decide) (by decide) (by decide) (by decide))))
    have hU9 : getU s9 dst (2 * L) = getU s0 pa (i + 1) * getU s0 pb L := by
      have hm9_7 : s9.mem = s7.mem := hm9.trans hm8
      rw [show getU s9 dst (2 * L) = getU s7 dst (2 * L) from getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm9_7], hU7, mul_outer_eq]
    obtain ⟨sf, rf, hpcf, hregf, hraf, hmemf, hUf⟩ := ih (i + 1) s0 s9 (by omega) hpc9
      ((hr9 .x10).trans ((hr8 .x10 (by decide)).trans hx10_7))
      ((hr9 .x11).trans ((hr8 .x11 (by decide)).trans (hx11_7.trans ((hkeep6 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11))))
      ((hr9 .x12).trans ((hr8 .x12 (by decide)).trans hx12_7))
      ((hr9 .x13).trans ((hr8 .x13 (by decide)).trans hx13_7))
      ((hr9 .x14).trans hx14_8)
      ((hkeep9 .x21 (by simp [IsCalleeSaved])).trans hx21) hsave9
      (fun t ht => by rw [hmem_step.rdW_eq (by omega) (by rcases hdisj_a with h | h <;> omega)]; exact ha_eq t ht)
      (fun t ht => by rw [hmem_step.rdW_eq (by omega) (by rcases hdisj_b with h | h <;> omega)]; exact hb_eq t ht)
      hmem_hi hU9
    have r_pre := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)
    refine ⟨sf, ((((GuardedRunsLe.of_exact r_pre).thenDo r7).thenDo (GuardedRunsLe.of_exact (r8.thenDo r9))).thenDo rf).mono
      (by simp only [Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega), hpcf,
      fun r hr hne => (hregf r hr hne).trans (hkeep9 r hr), hraf,
      hmem_step.trans hmemf, hUf⟩

/-- Header slots written by `bi_mul_u`: `sb + 32` and `sb + 128..159`. -/
def MulHdr (sb a : Nat) : Prop :=
  a = sb + 32 ∨ InRange a (sb + 128) (sb + 160)

theorem run_bi_mul_u {regions : MemoryRegions} {s : State} {dst pa pb L sb ret : Nat}
    (hdst : BufOk regions dst (2 * L) true) (hpa : BufOk regions pa L false) (hpb : BufOk regions pb L false)
    (hhdr : HdrOk regions sb)
    (hdisj_a : dst + 16 * L ≤ pa ∨ pa + 8 * L ≤ dst)
    (hdisj_b : dst + 16 * L ≤ pb ∨ pb + 8 * L ≤ dst)
    (hdisj_hdr_d : dst + 16 * L ≤ sb ∨ sb + 256 ≤ dst)
    (hdisj_hdr_a : pa + 8 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hdisj_hdr_b : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hL : L < 2 ^ 59) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_mul_u))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb) :
    ∃ s' : State, GuardedRunsLe regions s s' (18 + 12 * L + L * (13 + 19 * L)) (18 + 12 * L + L * (13 + 21 * L)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a dst (dst + 16 * L) ∨ MulHdr sb a) ∧
      getU s' dst (2 * L) = getU s pa L * getU s pb L ∧
      rdW s' (sb + 128) = BitVec.ofNat 64 dst ∧
      rdW s' (sb + 152) = BitVec.ofNat 64 L := by
  have hs32 := hhdr.word (show 4 < 32 by decide)
  have hs128 := hhdr.word (show 16 < 32 by decide)
  have hs136 := hhdr.word (show 17 < 32 by decide)
  have hs144 := hhdr.word (show 18 < 32 by decide)
  have hs152 := hhdr.word (show 19 < 32 by decide)
  have hs128r := hhdr.toRead.word (show 16 < 32 by decide)
  have hs136r := hhdr.toRead.word (show 17 < 32 by decide)
  have hs144r := hhdr.toRead.word (show 18 < 32 by decide)
  have hs152r := hhdr.toRead.word (show 19 < 32 by decide)
  have hsb_lt := hhdr.lt_pow64
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 224) (addr := sb + 32)
    (by omega) hpc dec_224 (by rw [hx21, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (off := 32) (by decide)]) hs32.1 hs32.2.1 hs32.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 225) (addr := sb + 128)
    (by omega) hpc1 dec_225 (by rw [(hr1 .x21).trans hx21, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128.1 hs128.2.1 hs128.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 226) (addr := sb + 136)
    (by omega) hpc2 dec_226 (by rw [(hr2 .x21).trans ((hr1 .x21).trans hx21), show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) hs136.1 hs136.2.1 hs136.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 227) (addr := sb + 144)
    (by omega) hpc3 dec_227 (by rw [(hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21)), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) hs144.1 hs144.2.1 hs144.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4) (idx := 228) (addr := sb + 152)
    (by omega) hpc4 dec_228 (by rw [(hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hx21))), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152.1 hs152.2.1 hs152.2.2
  have hkeep5 : ∀ r, s5.getReg r = s.getReg r := fun r =>
    (hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 229)
    (rd := .x11) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpc5 dec_229 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hkeep5 .x13).trans hx13, bv64_slli1 (by omega)]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6) (idx := 230) (target := lbl_bi_zero)
    (by omega) hpc6 dec_230 (pc_jal_bwd (off := 2096596) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  obtain ⟨s8, r8, hpc8, hreg8, hmem8, hz8⟩ := run_bi_zero hdst (by omega) (by omega) hpc7 hx1_7
    ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hkeep5 .x10).trans hx10)))
    ((hr7 .x11 (by decide)).trans hx11_6)
  have hmem_pre : MemExcept s s8 (fun a => InRange a dst (dst + 16 * L) ∨ MulHdr sb a) := by
    intro a ha hnot
    have h1 : ¬(dst ≤ a ∧ a < dst + 16 * L) := fun h => hnot (Or.inl h)
    have h2 : ¬MulHdr sb a := fun h => hnot (Or.inr h)
    simp only [MulHdr, InRange] at h2; push Not at h2
    rw [hmem8.rdW_eq ha (by omega)]
    rw [show rdW s7 a = rdW s5 a by simp [rdW, MachineState.getMem, hm7, hm6]]
    rw [hfr5 a ha (by omega), hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
  have hs5_rd : ∀ off, off = 32 ∨ off = 128 ∨ off = 136 ∨ off = 144 ∨ off = 152 →
      rdW s8 (sb + off) = rdW s5 (sb + off) := fun off hoff => by
    rw [hmem8.rdW_eq (by omega) (by rcases hdisj_hdr_d with h | h <;> rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega)]
    simp [rdW, MachineState.getMem, hm7, hm6]
  have h21_8 : s8.getReg .x21 = BitVec.ofNat 64 sb :=
    (hreg8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hkeep5 .x21).trans hx21)))
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8) (idx := 231) (addr := sb + 128)
    (by omega) hpc8 dec_231 (by rw [h21_8, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_sext12_nat (off := 128) (by decide)]) hs128r.1 hs128r.2.1 hs128r.2.2 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9) (idx := 232) (addr := sb + 136)
    (by omega) hpc9 dec_232 (by rw [(hr9 .x21 (by decide)).trans h21_8, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_sext12_nat (off := 136) (by decide)]) hs136r.1 hs136r.2.1 hs136r.2.2 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10) (idx := 233) (addr := sb + 144)
    (by omega) hpc10 dec_233 (by rw [(hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans h21_8), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_sext12_nat (off := 144) (by decide)]) hs144r.1 hs144r.2.1 hs144r.2.2 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11) (idx := 234) (addr := sb + 152)
    (by omega) hpc11 dec_234 (by rw [(hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans h21_8)), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_sext12_nat (off := 152) (by decide)]) hs152r.1 hs152r.2.1 hs152r.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx14_13, hr13⟩ := step_alu_ex (regions := regions) (s := s12) (idx := 235)
    (rd := .x14) (val := BitVec.ofNat 64 0) (by omega) hpc12 dec_235 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hm13_8 : s13.mem = s8.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))
  have hsave13 : rdW s13 (sb + 32) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [show rdW s13 (sb + 32) = rdW s8 (sb + 32) by simp [rdW, MachineState.getMem, hm13_8], hs5_rd 32 (Or.inl rfl)]
    rw [hfr5 (sb + 32) (by omega) (by omega), hfr4 (sb + 32) (by omega) (by omega),
        hfr3 (sb + 32) (by omega) (by omega), hfr2 (sb + 32) (by omega) (by omega), hwr1, hra]
  have hval_ld : ∀ off, rdW s8 (sb + off) = rdW s5 (sb + off) → True := fun _ _ => trivial
  have _ := hval_ld
  have hx10_13 : s13.getReg .x10 = BitVec.ofNat 64 dst :=
    (hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans
      (hx10_9.trans ((hs5_rd 128 (Or.inr (Or.inl rfl))).trans (by
        rw [hfr5 (sb + 128) (by omega) (by omega), hfr4 (sb + 128) (by omega) (by omega),
            hfr3 (sb + 128) (by omega) (by omega), hwr2, (hr1 .x10).trans hx10]))))))
  have hx11_13 : s13.getReg .x11 = BitVec.ofNat 64 pa :=
    (hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans
      (hx11_10.trans ((by simp [rdW, MachineState.getMem, hm9] : rdW s9 (sb + 136) = rdW s8 (sb + 136)).trans
        ((hs5_rd 136 (Or.inr (Or.inr (Or.inl rfl)))).trans (by
          rw [hfr5 (sb + 136) (by omega) (by omega), hfr4 (sb + 136) (by omega) (by omega),
              hwr3, (hr2 .x11).trans ((hr1 .x11).trans hx11)]))))))
  have hx12_13 : s13.getReg .x12 = BitVec.ofNat 64 pb :=
    (hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans
      (hx12_11.trans ((by simp [rdW, MachineState.getMem, hm10, hm9] : rdW s10 (sb + 144) = rdW s8 (sb + 144)).trans
        ((hs5_rd 144 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans (by
          rw [hfr5 (sb + 144) (by omega) (by omega), hwr4, (hr3 .x12).trans ((hr2 .x12).trans ((hr1 .x12).trans hx12))])))))
  have hx13_13 : s13.getReg .x13 = BitVec.ofNat 64 L :=
    (hr13 .x13 (by decide)).trans
      (hx13_12.trans ((by simp [rdW, MachineState.getMem, hm11, hm10, hm9] : rdW s11 (sb + 152) = rdW s8 (sb + 152)).trans
        ((hs5_rd 152 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans (by
          rw [hwr5, (hr4 .x13).trans ((hr3 .x13).trans ((hr2 .x13).trans ((hr1 .x13).trans hx13)))]))))
  have h21_13 : s13.getReg .x21 = BitVec.ofNat 64 sb :=
    (hr13 .x21 (by decide)).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans h21_8))))
  have hzero13 : ∀ t, 0 + L ≤ t → t < 2 * L → rdW s13 (dst + 8 * t) = 0#64 := fun t _ ht2 => by
    rw [show rdW s13 (dst + 8 * t) = rdW s8 (dst + 8 * t) by simp [rdW, MachineState.getMem, hm13_8]]
    exact (getU_eq_zero_iff s8 dst (2 * L)).mp hz8 t ht2
  obtain ⟨sf, rf, hpcf, hregf, hraf, hmemf, hUf⟩ :=
    mu_outer hdst hpa hpb hhdr hdisj_a hdisj_b hdisj_hdr_d hL hret L 0 s s13 (by omega) hpc13
      hx10_13 hx11_13 hx12_13 hx13_13 hx14_13 h21_13 hsave13
      (fun t ht => by
        rw [show rdW s13 (pa + 8 * t) = rdW s8 (pa + 8 * t) by simp [rdW, MachineState.getMem, hm13_8]]
        exact hmem_pre (pa + 8 * t) (by have := hpa.lt_pow64; omega) (by rcases hdisj_a with h1 | h1 <;> rcases hdisj_hdr_a with h2 | h2 <;> simp [MulHdr, InRange] <;> omega))
      (fun t ht => by
        rw [show rdW s13 (pb + 8 * t) = rdW s8 (pb + 8 * t) by simp [rdW, MachineState.getMem, hm13_8]]
        exact hmem_pre (pb + 8 * t) (by have := hpb.lt_pow64; omega) (by rcases hdisj_b with h1 | h1 <;> rcases hdisj_hdr_b with h2 | h2 <;> simp [MulHdr, InRange] <;> omega))
      hzero13 (by rw [show getU s13 dst (2 * L) = getU s8 dst (2 * L) from getU_congr fun t _ => by simp [rdW, MachineState.getMem, hm13_8], hz8, getU_zero, Nat.zero_mul])
  have r_pre1 := ((((GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).thenDo
    (GuardedRunsLe.of_exact (r6.thenDo r7))).thenDo r8).thenDo
    (GuardedRunsLe.of_exact ((((r9.thenDo r10).thenDo r11).thenDo r12).thenDo r13)))
  refine ⟨sf, (r_pre1.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => by
      by_cases h1 : r = .x1
      · subst h1; exact hraf.trans hra.symm
      · have hnot : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        have h13 : s13.getReg r = s8.getReg r :=
          (hr13 r hnot.2.2.2.2).trans ((hr12 r hnot.2.2.2.1).trans ((hr11 r hnot.2.2.1).trans ((hr10 r hnot.2.1).trans (hr9 r hnot.1))))
        have h8 : s8.getReg r = s.getReg r :=
          (hreg8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans
            ((hr7 r h1).trans ((hr6 r hnot.2.1).trans (hkeep5 r)))
        exact (hregf r hr h1).trans (h13.trans h8),
    (hmem_pre.trans (MemExcept.of_mem_eq hm13_8 _)).trans (MemExcept.of_memOnlyIn hmemf fun a h1 h2 => Or.inl ⟨h1, h2⟩),
    hUf,
    (hmemf.rdW_eq (by omega) (by rcases hdisj_hdr_d with h | h <;> omega)).trans
      ((by simp [rdW, MachineState.getMem, hm13_8] : rdW s13 (sb + 128) = rdW s8 (sb + 128)).trans
        ((hs5_rd 128 (Or.inr (Or.inl rfl))).trans (by
          rw [hfr5 (sb + 128) (by omega) (by omega), hfr4 (sb + 128) (by omega) (by omega),
              hfr3 (sb + 128) (by omega) (by omega), hwr2, (hr1 .x10).trans hx10]))),
    (hmemf.rdW_eq (by omega) (by rcases hdisj_hdr_d with h | h <;> omega)).trans
      ((by simp [rdW, MachineState.getMem, hm13_8] : rdW s13 (sb + 152) = rdW s8 (sb + 152)).trans
        ((hs5_rd 152 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans (by
          rw [hwr5, (hr4 .x13).trans ((hr3 .x13).trans ((hr2 .x13).trans ((hr1 .x13).trans hx13)))])))⟩

end HermiteSVP.Gen

end _mod_Submission_BigIntMul
