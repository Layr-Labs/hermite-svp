import Submission.BigIntLeaf

-- Adapted from grittygrease (1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd) multi-limb RV64IM library.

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
