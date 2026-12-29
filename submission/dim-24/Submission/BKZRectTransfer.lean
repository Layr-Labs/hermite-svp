import Submission.BKZRectCholCert
import Submission.BKZFetch
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0
private theorem fl_rect_ldtmp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) (B : Fin (k+1) → Fin k → Int)
    {i : Nat} (hi : i < k+1) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2004) →
      RectRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ r j (hr : r < k+1) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) →
      (∀ t (ht : t < c), getS s (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * (25 + (7 + 9 * FP_L_BTMP)) + 2) (rem * (25 + (7 + 9 * FP_L_BTMP)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2022) ∧
        RectRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) lay.dBase) ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs h64 h232 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2004) (addr := lay.sb + 232) (by omega) hpc dec_2004
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 2005) (target := 2022) (by omega) hpc1 dec_2005
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 2005) (off := 68) (target := 2022) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _]
        exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hc hpc hregs h64 h232 hB_mem hdone
    have hck : c < k := by omega
    have hbtmp_ok := lay.btmpAddr_ok hck
    have hb_ok := lay.bAddr_ok hi hck
    -- 990: LD x5, 232(x21)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2004) (addr := lay.sb + 232) (by omega) hpc dec_2004
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    -- 991: BGE x5, x8, fl_rect_ldtmp_d (not taken)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 2005) (target := 2006) (by omega) hpc1 dec_2005
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    -- 992..994: x10 = btmpAddr c
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (idx := 2006) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpc2 dec_2006 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 2007) (rd := .x6)
      (by omega) hpc3 dec_2007 ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))) hx6_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 2008) (rd := .x10)
      (by omega) hpc4 dec_2008 ((hr4 .x20 (by decide)).trans ((hr3 .x20 (by decide)).trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans hregs.hx20)))) hx6_4 (by decide)
    -- 995..1000: x11 = bAddr i c
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 2009) (addr := lay.sb + 64) (by omega) hpc5 dec_2009
      (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_5 : rdW s5 (lay.sb + 64) = BitVec.ofNat 64 i := by
      simp only [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]; exact h64
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_mul_nat_ex (idx := 2010) (rd := .x7)
      (by omega) hpc6 dec_2010 (hx7_6.trans h64_5)
      ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27)))))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_add_nat_ex (idx := 2011) (rd := .x7)
      (by omega) hpc7 dec_2011
      ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))))))
      hx7_7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_li_nat_ex (idx := 2012) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc8 dec_2012 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_mul_nat_ex (idx := 2013) (rd := .x28)
      (by omega) hpc9 dec_2013
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232)))))))))
      hx28_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (idx := 2014) (rd := .x11)
      (by omega) hpc10 dec_2014 ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans hx7_8)) hx28_10 (by decide)
    -- 1001..1003: bi_sext(btmpAddr c, bAddr i c, FP_L_B, FP_L_BTMP)
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 2015) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc11 dec_2015 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (idx := 2016) (rd := .x13) (rd_nat := FP_L_BTMP)
      (by omega) hpc12 dec_2016 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 2017) (target := 773) (rd := .x1) (by omega) hpc13 dec_2017
      (pc_jal_bwd (idx := 2017) (off := 2092176) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    have hdisj : lay.bAddr i c + 8 * FP_L_B ≤ lay.btmpAddr c := by
      have hrc : i * k + c + 1 ≤ (k+1) * k := by
        have : i * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
        omega
      have h1 : (i * k + c + 1) * FP_L_B ≤ (k+1) * k * FP_L_B := Nat.mul_le_mul_right _ hrc
      have heq1 : lay.bAddr i c + 8 * FP_L_B = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
        simp only [RectLayout.bAddr, RectLayout.bStride]; ring
      have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
        simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
      simp only [RectLayout.btmpAddr]; omega
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := s14)
      (dst := lay.btmpAddr c) (src := lay.bAddr i c) (Ls := FP_L_B) (Ld := FP_L_BTMP) (ret := 2018)
      hbtmp_ok hb_ok.toRead (Or.inr (Or.inr hdisj)) p.hLB_pos (by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega)
      (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega)
      (by have := p.hLBtmp_le_W; have := p.hW_lt; omega) (by omega) hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)))))))))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
      ((hr14 .x13 (by decide)).trans hx13_13)
    have hregs14 : RectRegs lay s14 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr14 r hne.2.2.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.1).trans
          ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.2.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.2.2.2.2.1).trans
            ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans
              ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans
                ((hr2 r).trans (hr1 r hne.1)))))))))))))) hregs
    have hregs15 : RectRegs lay s15 := RectRegs.of_leaf hreg15 hregs14
    -- 1004..1007: c := c + 1; J fl_rect_ldtmp
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
      (idx := 2018) (addr := lay.sb + 232) (by omega) hpc15 dec_2018
      (by rw [hregs15.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_15 : rdW s15 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem15.rdW_eq (by omega) (by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
        show rdW s14 (lay.sb + 232) = rdW s (lay.sb + 232) from by simp [rdW, MachineState.getMem, hm14_s], h232]
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_addi_nat_ex (idx := 2019) (rd := .x5) (off := 1)
      (by omega) hpc16 dec_2019 (hx5_16.trans h232_15) (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
      (idx := 2020) (addr := lay.sb + 232) (by omega) hpc17 dec_2020
      (by rw [(hr17 .x21 (by decide)).trans ((hr16 .x21 (by decide)).trans hregs15.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (s := s18)
      (idx := 2021) (target := 2004) (by omega) hpc18 dec_2021
      (pc_jal_bwd (idx := 2021) (off := 2097084) (target := 2004) (by decide) (by decide) (by omega) (by omega))
    have hregs19 : RectRegs lay s19 :=
      RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r).trans ((hr17 r hne5).trans (hr16 r hne5)))) hregs15
    have hmem_step : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) := by
      have h1 : MemExcept s s15 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) :=
        (MemExcept.of_mem_eq hm14_s _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun a ha => by
          right; simp only [InRange, RectLayout.btmpAddr, Nat.add_mul, one_mul] at ha ⊢; omega)
      have h2 : MemExcept s15 s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) :=
        ((MemExcept.of_mem_eq (hm17.trans hm16) _).trans
          (fun a halt hnot => hfr18 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hm19 _)
      exact h1.trans h2
    have hbtmp_c : getS s19 (lay.btmpAddr c) FP_L_BTMP = B ⟨i, hi⟩ ⟨c, hck⟩ := by
      have heq1 : getS s19 (lay.btmpAddr c) FP_L_BTMP = getS s15 (lay.btmpAddr c) FP_L_BTMP := by
        apply getS_congr; intro t ht
        have h18 := hfr18 (lay.btmpAddr c + 8 * t) (by have := hbtmp_ok.lt_pow64; omega)
          (by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hm19, hm17, hm16] at h18 ⊢; exact h18
      rw [heq1, hsext15 p.hLB_lt_Btmp.le]
      rw [show getS s14 (lay.bAddr i c) FP_L_B = getS s (lay.bAddr i c) FP_L_B from
        getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s]]
      exact hB_mem i c hi hck
    have hmem_step_wide : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) lay.dBase) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, RectLayout.btmpAddr, RectLayout.dBase] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ hck
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s19 (by omega) hpc19 hregs19
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega), h64])
      (by rw [show rdW s19 (lay.sb + 232) = rdW s18 (lay.sb + 232) from by simp [rdW, MachineState.getMem, hm19], hwr18, hx5_17])
      (fun r j hr hj => by
        rw [hmem_step.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => by
          intro h; rcases h with h|h
          · simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h; omega
          · have hrc : r * k + j + 1 ≤ (k+1) * k := by
              have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
              omega
            have h1 : (r * k + j) * FP_L_B + t < (k+1) * k * FP_L_B := by
              have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
            have hhi : lay.bAddr r j + 8 * t < lay.btmpBase := by
              have heq1 : lay.bAddr r j + 8 * t = lay.bBase + 8 * ((r * k + j) * FP_L_B + t) := by
                simp only [RectLayout.bAddr, RectLayout.bStride]; ring
              have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
                simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
              omega
            simp only [InRange, RectLayout.btmpAddr] at h; omega)]
        exact hB_mem r j hr hj)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hbtmp_c
        · rw [hmem_step.getS_eq (lay.btmpAddr_ok (by omega)).lt_pow64 (fun w hw => by
            intro h; rcases h with h|h
            · simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
            · simp only [InRange, RectLayout.btmpAddr] at h
              have h1 : (t + 1) * (8 * FP_L_BTMP) ≤ c * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hmax : max FP_L_B FP_L_BTMP = FP_L_BTMP := Nat.max_eq_right p.hLB_lt_Btmp.le
    have hr_pre := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hr_post := (((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hr_body := (hr_pre.thenDo r15).thenDo hr_post
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul] at *; omega) (by rw [hmax, add_mul, one_mul] at *; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, RectLayout.btmpAddr, Nat.add_mul, one_mul] at ha ⊢; omega),
      hdonef⟩

/-- Full verified `fl_rect_ldtmp` (`988..1007` -> `1008`): loads `B[i][0..k-1]` into `B_tmp[0..k-1]`. -/
theorem run_fl_rect_ldtmp {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) (B : Fin (k+1) → Fin k → Int)
    {s : State} {i : Nat} (hi : i < k+1)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2002))
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (hB_mem : ∀ r j (hr : r < k+1) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPLdtmp k) (cyFPLdtmp k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2022) ∧
      RectRegs lay sf ∧
      MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.dBase) ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs232w := lay.hdr_ok.word (show 29 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 2002) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_2002 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2003) (addr := lay.sb + 232) (by omega) hpc1 dec_2003
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs2 : RectRegs lay s2 :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.dBase) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt (fun heq => hnot (by subst heq; left; rfl)))
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := fl_rect_ldtmp_loop lay p B hi k 0 s2 (by omega) hpc2 hregs2
    (by rw [hmem2 (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega), h64])
    (hwr2.trans hx5_1)
    (fun r j hr hj => by
      rw [hmem2.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => by
        intro h; rcases h with h|h
        · simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h; omega
        · have hrc : r * k + j + 1 ≤ (k+1) * k := by
            have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
            omega
          have h1 : (r * k + j) * FP_L_B + t < (k+1) * k * FP_L_B := by
            have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
          have hhi : lay.bAddr r j + 8 * t < lay.btmpBase := by
            have heq1 : lay.bAddr r j + 8 * t = lay.bBase + 8 * ((r * k + j) * FP_L_B + t) := by
              simp only [RectLayout.bAddr, RectLayout.bStride]; ring
            have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
              simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
            omega
          simp only [InRange] at h; omega)]
      exact hB_mem r j hr hj)
    (fun t ht => by omega)
  have hmemf' : MemExcept s2 sf (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.dBase) :=
    hmemf.mono fun a ha => by
      rcases ha with rfl | ha; · left; rfl
      · right; simpa only [RectLayout.btmpAddr, zero_mul, add_zero] using ha
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPLdtmp; omega) (by unfold cyFPLdtmp; omega), hpcf, hregsf, hmem2.trans hmemf', hdonef⟩

private theorem fl_rect_sttmp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) (rowI : Fin k → Int)
    {i : Nat} (hi : i < k+1)
    (hrow_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ rowI c ∧ rowI c < 2 ^ (64 * FP_L_B - 1)) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2158) →
      RectRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = rowI ⟨t, ht⟩) →
      (∀ t (ht : t < c), getS s (lay.bAddr i t) FP_L_B = rowI ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * (25 + (7 + 9 * FP_L_BTMP)) + 2) (rem * (25 + (7 + 9 * FP_L_BTMP)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2176) ∧
        RectRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bBase + (i + 1) * lay.bStride)) ∧
        (∀ t (ht : t < k), getS sf (lay.bAddr i t) FP_L_B = rowI ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hBtmp_pos : 0 < FP_L_BTMP := by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs _ h232 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2158) (addr := lay.sb + 232) (by omega) hpc dec_2158
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 2159) (target := 2176) (by omega) hpc1 dec_2159
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 2159) (off := 68) (target := 2176) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hc hpc hregs h64 h232 hbtmp hdone
    have hck : c < k := by omega
    have hb_ok := lay.bAddr_ok hi hck
    have hbtmp_ok := lay.btmpAddr_ok hck
    -- 1144..1145: LD x5, 232(x21); BGE x5, x8, fl_rect_sttmp_d (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2158) (addr := lay.sb + 232) (by omega) hpc dec_2158
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 2159) (target := 2160) (by omega) hpc1 dec_2159
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    -- 1146..1151: x10 = lay.bAddr i c
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2160) (addr := lay.sb + 64) (by omega) hpc2 dec_2160
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_2 : rdW s2 (lay.sb + 64) = BitVec.ofNat 64 i := by rw [rdW_of_mem_eq (hm2.trans hm1), h64]
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (idx := 2161) (rd := .x7)
      (by omega) hpc3 dec_2161 (hx7_3.trans h64_2) ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 2162) (rd := .x7)
      (by omega) hpc4 dec_2162 ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))) hx7_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_li_nat_ex (idx := 2163) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc5 dec_2163 (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_mul_nat_ex (idx := 2164) (rd := .x28)
      (by omega) hpc6 dec_2164 ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232)))))) hx28_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (idx := 2165) (rd := .x10)
      (by omega) hpc7 dec_2165 ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5)) hx28_7 (by decide)
    -- 1152..1157: bi_sext(bAddr i c, btmpAddr c, FP_L_BTMP, FP_L_B)
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_li_nat_ex (idx := 2166) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpc8 dec_2166 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_mul_nat_ex (idx := 2167) (rd := .x6)
      (by omega) hpc9 dec_2167 ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))))))))) hx6_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (idx := 2168) (rd := .x11)
      (by omega) hpc10 dec_2168 ((hr10 .x20 (by decide)).trans ((hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans ((hr3 .x20 (by decide)).trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans hregs.hx20)))))))))) hx6_10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 2169) (rd := .x12) (rd_nat := FP_L_BTMP)
      (by omega) hpc11 dec_2169 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (idx := 2170) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc12 dec_2170 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 2171) (target := 773) (rd := .x1) (by omega) hpc13 dec_2171
      (pc_jal_bwd (idx := 2171) (off := 2091560) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    have hdisj : lay.bAddr i c + 8 * FP_L_B ≤ lay.btmpAddr c := by
      have hrc : i * k + c + 1 ≤ (k+1) * k := by
        have : i * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
        omega
      have h1 : (i * k + c + 1) * FP_L_B ≤ (k+1) * k * FP_L_B := Nat.mul_le_mul_right _ hrc
      have heq1 : lay.bAddr i c + 8 * FP_L_B = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
        simp only [RectLayout.bAddr, RectLayout.bStride]; ring
      have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
        simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
      simp only [RectLayout.btmpAddr]; omega
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, _, _, htrunc15⟩ := run_bi_sext (regions := regions) (s := s14)
      (dst := lay.bAddr i c) (src := lay.btmpAddr c) (Ls := FP_L_BTMP) (Ld := FP_L_B) (ret := 2172)
      hb_ok hbtmp_ok.toRead (Or.inr (Or.inl hdisj)) hBtmp_pos p.hLB_pos
      (by have := p.hLBtmp_le_W; have := p.hW_lt; omega) (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega)
      (by omega) hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
      ((hr14 .x13 (by decide)).trans hx13_13)
    have hregs14 : RectRegs lay s14 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr14 r hne.2.2.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.1).trans
          ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.1).trans ((hr9 r hne.2.1).trans
            ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.2.2.1).trans
              ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.2.1).trans
                ((hr2 r).trans (hr1 r hne.1)))))))))))))) hregs
    have hregs15 : RectRegs lay s15 := RectRegs.of_leaf hreg15 hregs14
    -- 1158..1161: c := c + 1; J fl_rect_sttmp
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
      (idx := 2172) (addr := lay.sb + 232) (by omega) hpc15 dec_2172
      (by rw [hregs15.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_15 : rdW s15 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem15.rdW_eq (by omega) (by simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb]; omega),
        rdW_of_mem_eq hm14_s, h232]
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_addi_nat_ex (idx := 2173) (rd := .x5) (off := 1)
      (by omega) hpc16 dec_2173 (hx5_16.trans h232_15) (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
      (idx := 2174) (addr := lay.sb + 232) (by omega) hpc17 dec_2174
      (by rw [(hr17 .x21 (by decide)).trans ((hr16 .x21 (by decide)).trans hregs15.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (s := s18)
      (idx := 2175) (target := 2158) (by omega) hpc18 dec_2175
      (pc_jal_bwd (idx := 2175) (off := 2097084) (target := 2158) (by decide) (by decide) (by omega) (by omega))
    have hregs19 : RectRegs lay s19 :=
      RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r).trans ((hr17 r hne5).trans (hr16 r hne5)))) hregs15
    have hmem_step : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) := by
      have h1 : MemExcept s s15 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) :=
        (MemExcept.of_mem_eq hm14_s _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun a ha => by
          right; simp only [InRange, RectLayout.bAddr, Nat.add_mul, one_mul] at ha ⊢; omega)
      have h2 : MemExcept s15 s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) :=
        ((MemExcept.of_mem_eq (hm17.trans hm16) _).trans
          (fun a halt hnot => hfr18 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hm19 _)
      exact h1.trans h2
    have hb_ic_new : getS s19 (lay.bAddr i c) FP_L_B = rowI ⟨c, hck⟩ := by
      have h1 : getS s19 (lay.bAddr i c) FP_L_B = getS s15 (lay.bAddr i c) FP_L_B := by
        apply getS_congr; intro t ht
        have h18 := hfr18 (lay.bAddr i c + 8 * t) (by have := hb_ok.lt_pow64; omega)
          (by simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hm19, hm17, hm16] at h18 ⊢; exact h18
      have hsrc_val : getS s14 (lay.btmpAddr c) FP_L_BTMP = rowI ⟨c, hck⟩ := by
        rw [getS_of_mem_eq hm14_s]; exact hbtmp c hck
      rw [h1, htrunc15 p.hLB_lt_Btmp (by rw [hsrc_val]; exact (hrow_fit ⟨c, hck⟩).1) (by rw [hsrc_val]; exact (hrow_fit ⟨c, hck⟩).2), hsrc_val]
    have hmem_step_wide : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bBase + (i + 1) * lay.bStride)) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, RectLayout.bAddr, RectLayout.bStride] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
          have h2 : lay.bBase + (i + 1) * (8 * FP_L_B * k) = lay.bBase + i * (8 * FP_L_B * k) + k * (8 * FP_L_B) := by ring
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s19 (by omega) hpc19 hregs19
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.bAddr, RectLayout.bBase, RectLayout.tb]; omega), h64])
      (by rw [rdW_of_mem_eq hm19, hwr18, hx5_17])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by
          intro h; rcases h with h|h
          · simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · have hhi : lay.bAddr i (c + 1) ≤ lay.btmpBase := by
              have hrc : i * k + c + 1 ≤ (k+1) * k := by
                have : i * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
                omega
              have h1 : (i * k + c + 1) * FP_L_B ≤ (k+1) * k * FP_L_B := Nat.mul_le_mul_right _ hrc
              have heq1 : lay.bAddr i (c + 1) = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
                simp only [RectLayout.bAddr, RectLayout.bStride]; ring
              have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
                simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
              omega
            simp only [InRange, RectLayout.btmpAddr] at h; omega)]
        exact hbtmp t ht)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hb_ic_new
        · rw [hmem_step.getS_eq (lay.bAddr_ok hi (by omega)).lt_pow64 (fun w hw => by
            intro h; rcases h with h|h
            · simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h; omega
            · simp only [InRange, RectLayout.bAddr] at h
              have h1 : (t + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hmax : max FP_L_BTMP FP_L_B = FP_L_BTMP := Nat.max_eq_left p.hLB_lt_Btmp.le
    have hr_pre := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hr_post := (((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hr_body := (hr_pre.thenDo r15).thenDo hr_post
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul]; omega) (by rw [hmax, add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, RectLayout.bAddr, Nat.add_mul, one_mul] at ha ⊢; omega),
      hdonef⟩

/-- Full verified `fl_rect_sttmp` (`1142..1161` -> `1162`): writes `B_tmp` (`FP_L_BTMP`) back into row `i` of `B` (`FP_L_B`). -/
theorem run_fl_rect_sttmp {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams) (rowI : Fin k → Int)
    {s : State} {i : Nat} (hi : i < k+1)
    (hrow_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ rowI c ∧ rowI c < 2 ^ (64 * FP_L_B - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2156))
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (hbtmp : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = rowI ⟨t, ht⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPSttmp k) (cyFPSttmp k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2176) ∧
      RectRegs lay sf ∧
      MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) ∧
      (∀ t (ht : t < k), getS sf (lay.bAddr i t) FP_L_B = rowI ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs232w := lay.hdr_ok.word (show 29 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 2156) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_2156 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2157) (addr := lay.sb + 232) (by omega) hpc1 dec_2157
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs2 : RectRegs lay s2 :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 232) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_rect_sttmp_loop lay p rowI hi hrow_fit k 0 s2 (by omega) hpc2 hregs2
      (by rw [hmem2 (lay.sb + 64) (by omega) (by omega), h64])
      (hwr2.trans hx5_1)
      (fun t ht => by rw [hmem2.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [RectLayout.btmpAddr, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]; exact hbtmp t ht)
      (fun t ht => by omega)
  have hmemf' : MemExcept s2 sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) :=
    hmemf.mono fun a ha => by
      rcases ha with rfl | ha; · left; rfl
      · right; simpa only [RectLayout.bAddr, zero_mul, add_zero] using ha
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPSttmp; omega) (by unfold cyFPSttmp; omega), hpcf, hregsf,
    (hmem2.mono fun _ h => Or.inl h).trans hmemf', hdonef⟩


#print axioms run_fl_rect_ldtmp
#print axioms run_fl_rect_sttmp
end HermiteSVP.Gen
