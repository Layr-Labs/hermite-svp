import Submission.BKZRectSize
import Submission.GenFPLLL
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0
private theorem int_abs_lt_pow2_of_rat' {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    |x| < (2 : Int) ^ n := by exact_mod_cast h
def RectLLPLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 64 ∨ a = lay.sb + 88 ∨ RectCholMod lay a ∨ InRange a lay.bBase lay.sbEnd

private theorem fl_rect_cmu_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (MU_row : Nat → Int) {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (hMU_fit : ∀ t < i, -(2 ^ (64 * FP_L_MU - 1) : Int) ≤ MU_row t ∧ MU_row t < 2 ^ (64 * FP_L_MU - 1)) :
    ∀ (rem j : Nat) (s : State),
      (hjr : j + rem = i) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2304) →
      RectRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 j →
      (∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) →
      (∀ t < j, getS s (lay.muAddr i t) FP_L_MU = MU_row t) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (25 + (7 + 9 * FP_L_W)) + 3) (rem * (25 + (7 + 9 * FP_L_W)) + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2323) ∧
        RectRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i i)) ∧
        (∀ t < i, getS sf (lay.muAddr i t) FP_L_MU = MU_row t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs80r := hhdr.toRead.word (show 10 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hi_lt63 : i < 2 ^ 63 := by have := lay.hkRows; have := p.hN_lt; omega
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hMU_pos : 0 < FP_L_MU := by have := p.hP_words_pos; have := p.hP_lt_LMU; omega
  have hMU_le_W : FP_L_MU ≤ FP_L_W := p.hLMU_le_W
  have hmax : max FP_L_W FP_L_MU = FP_L_W := Nat.max_eq_left hMU_le_W
  intro rem
  induction rem with
  | zero =>
    intro j s hjr hpc hregs h64 h80 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2304) (addr := lay.sb + 80) (by omega) hpc dec_2304
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2305) (addr := lay.sb + 64) (by omega) hpc1 dec_2305
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 2306) (target := 2323) (by omega) hpc2 dec_2306
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2, rdW_of_mem_eq hm1 _, h64,
          bv64_bge_true_of_ge (i := j) (L := i) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 2306) (off := 68) (target := 2323) (by decide) (by omega)))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : RectRegs lay s3 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 r).trans ((hr2 r hne.2).trans (hr1 r hne.1))) hregs
    refine ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, hregs3, MemExcept.of_mem_eq hm3_s _,
      fun t ht => by rw [getS_of_mem_eq hm3_s _ _]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro j s hjr hpc hregs h64 h80 hMUr hdone
    have hji : j < i := by omega
    have hmu_ok := lay.muAddr_ok hi hji
    have hmur_ok := (lay.muRowAddr_ok (by omega : j < k+1)).toRead
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 2304) (addr := lay.sb + 80) (by omega) hpc dec_2304
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2305) (addr := lay.sb + 64) (by omega) hpc1 dec_2305
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 j := (hr2 .x5 (by decide)).trans (hx5_1.trans h80)
    have hx6_2' : s2.getReg .x6 = BitVec.ofNat 64 i := hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h64)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 2306) (target := 2307) (by omega) hpc2 dec_2306
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_2, hx6_2', bv64_bge_false_of_lt hji hi_lt63, hpc2, pc_add4]; rfl)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg1_ex (idx := 2307) (rd := .x7)
      (by omega) hpc3 dec_2307 ((hr3 .x6).trans hx6_2') hi1 (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_mul_nat_ex (idx := 2308) (rd := .x7)
      (by omega) hpc4 dec_2308 ((hr4 .x6 (by decide)).trans ((hr3 .x6).trans hx6_2')) hx7_4 (by decide)
    have hprod_lt64 : i * (i - 1) < 2 ^ 64 := by
      have h1 : i < 2 ^ 20 := by have := lay.hkRows; have := p.hN_lt; omega
      have : i * (i - 1) ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_srli1_nat_ex (idx := 2309) (rd := .x7)
      (by omega) hpc5 dec_2309 hx7_5 hprod_lt64 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_add_nat_ex (idx := 2310) (rd := .x7)
      (by omega) hpc6 dec_2310 hx7_6
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2)))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (idx := 2311) (rd := .x10) (rd_nat := 8 * FP_L_MU)
      (by omega) hpc7 dec_2311 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_mul_nat_ex (idx := 2312) (rd := .x7)
      (by omega) hpc8 dec_2312 ((hr8 .x7 (by decide)).trans hx7_7) hx10_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_add_nat_ex (idx := 2313) (rd := .x10)
      (by omega) hpc9 dec_2313
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26)))))))))
      hx7_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_mul_nat_ex (idx := 2314) (rd := .x28)
      (by omega) hpc10 dec_2314
      ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2))))))))
      ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))))))))) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (idx := 2315) (rd := .x11)
      (by omega) hpc11 dec_2315
      ((hr11 .x25 (by decide)).trans ((hr10 .x25 (by decide)).trans ((hr9 .x25 (by decide)).trans ((hr8 .x25 (by decide)).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans hregs.hx25)))))))))))
      hx28_11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_li_nat_ex (idx := 2316) (rd := .x12) (rd_nat := FP_L_W)
      (by omega) hpc12 dec_2316 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_li_nat_ex (idx := 2317) (rd := .x13) (rd_nat := FP_L_MU)
      (by omega) hpc13 dec_2317 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regions) (s := s14)
      (idx := 2318) (target := 773) (rd := .x1) (by omega) hpc14 dec_2318
      (pc_jal_bwd (idx := 2318) (off := 2090972) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm15_s : s15.mem = s.mem :=
      hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))))
    have hregs15 : RectRegs lay s15 :=
      RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr15 r hne.2.2.2.2.2.2.2.2).trans ((hr14 r hne.2.2.2.2.2.2.1).trans ((hr13 r hne.2.2.2.2.2.1).trans
          ((hr12 r hne.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans
            ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans
              ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.2.1).trans ((hr3 r).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))))))))))))) hregs
    have hmur_hi : lay.muRowAddr j + 8 * FP_L_W ≤ lay.muAddr i j := by
      have h1 : (j + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1
      simp only [RectLayout.muRowAddr, RectLayout.muAddr, RectLayout.muBase]; omega
    obtain ⟨s16, r16, hpc16, hreg16, hmem16, _, hsext16_le, hsext16_lt⟩ := run_bi_sext (regions := regions) (s := s15)
      (dst := lay.muAddr i j) (src := lay.muRowAddr j) (Ls := FP_L_W) (Ld := FP_L_MU) (ret := 2319)
      hmu_ok hmur_ok (Or.inr (Or.inr hmur_hi)) hW_pos hMU_pos (by have := p.hW_lt; omega) (by have := p.hW_lt; omega) (by omega)
      hpc15 hx1_15
      (((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10))))).trans (by simp [RectLayout.muAddr, RectLayout.muTriIdx]))
      (((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans hx11_12))).trans (by simp [RectLayout.muRowAddr]))
      ((hr15 .x12 (by decide)).trans ((hr14 .x12 (by decide)).trans hx12_13))
      ((hr15 .x13 (by decide)).trans hx13_14)
    have hregs16 : RectRegs lay s16 := RectRegs.of_leaf hreg16 hregs15
    have hmu_val16 : getS s16 (lay.muAddr i j) FP_L_MU = MU_row j := by
      have hsrc : getS s15 (lay.muRowAddr j) FP_L_W = MU_row j := by
        rw [getS_of_mem_eq hm15_s _ _]; exact hMUr j hji
      by_cases heq : FP_L_W ≤ FP_L_MU
      · rw [hsext16_le heq, hsrc]
      · rw [hsext16_lt (by omega) (by rw [hsrc]; exact (hMU_fit j hji).1) (by rw [hsrc]; exact (hMU_fit j hji).2), hsrc]
    -- 1305..1308: f_j := j + 1; J fl_cmu (1290)
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
      (idx := 2319) (addr := lay.sb + 80) (by omega) hpc16 dec_2319
      (by rw [hregs16.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_16 : rdW s16 (lay.sb + 80) = BitVec.ofNat 64 j := by
      rw [hmem16.rdW_eq (by omega) (Or.inl (by simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)),
          rdW_of_mem_eq hm15_s _, h80]
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_addi_nat_ex (idx := 2320) (rd := .x5) (off := 1)
      (by omega) hpc17 dec_2320 (hx5_17.trans h80_16) (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hwr19, hfr19, hr19⟩ := step_sd_ex (regions := regions) (s := s18)
      (idx := 2321) (addr := lay.sb + 80) (by omega) hpc18 dec_2321
      (by rw [(hr18 .x21 (by decide)).trans ((hr17 .x21 (by decide)).trans hregs16.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨s20, r20, hpc20, hm20, hr20⟩ := step_j_ex (regions := regions) (s := s19)
      (idx := 2322) (target := 2304) (by omega) hpc19 dec_2322
      (pc_jal_bwd (idx := 2322) (off := 2097080) (target := 2304) (by decide) (by decide) (by omega) (by omega))
    have hregs20 : RectRegs lay s20 :=
      RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr20 r).trans ((hr19 r).trans ((hr18 r hne5).trans (hr17 r hne5)))) hregs16
    have hmem_step : MemExcept s s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) := by
      have h1 : MemExcept s s16 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) :=
        (MemExcept.of_mem_eq hm15_s _).trans ((MemExcept.of_memOnlyIn_range hmem16).mono fun a ha => by
          right; simp only [InRange, RectLayout.muAddr, RectLayout.muTriIdx] at ha ⊢
          have heq : (i * (i - 1) / 2 + (j + 1)) * (8 * FP_L_MU) = (i * (i - 1) / 2 + j) * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
          omega)
      have h2 : MemExcept s16 s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) :=
        ((MemExcept.of_mem_eq (hm18.trans hm17) _).trans
          (fun a halt hnot => hfr19 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
          (MemExcept.of_mem_eq hm20 _)
      exact h1.trans h2
    have hmu_val20 : getS s20 (lay.muAddr i j) FP_L_MU = MU_row j := by
      have h1 : getS s20 (lay.muAddr i j) FP_L_MU = getS s16 (lay.muAddr i j) FP_L_MU := by
        apply getS_congr; intro w hw
        rw [rdW_of_mem_eq hm20 _, hfr19 (lay.muAddr i j + 8 * w) (by have := hmu_ok.lt_pow64; omega)
          (by simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
          rdW_of_mem_eq (hm18.trans hm17) _]
      rw [h1, hmu_val16]
    have hmem_step_wide : MemExcept s s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i i)) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, RectLayout.muAddr, RectLayout.muTriIdx] at ha ⊢
          have h1 : (i * (i - 1) / 2 + (j + 1)) * (8 * FP_L_MU) ≤ (i * (i - 1) / 2 + i) * (8 * FP_L_MU) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (j + 1) s20 (by omega) hpc20 hregs20
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega), h64])
      (by rw [rdW_of_mem_eq hm20 _, hwr19, hx5_18])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h | h
          · simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · have h1 : (t + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, RectLayout.muRowAddr, RectLayout.muAddr, RectLayout.muBase] at h; omega)]
        exact hMUr t ht)
      (fun t ht => by
        by_cases htj : t = j
        · subst htj; exact hmu_val20
        · rw [hmem_step.getS_eq (lay.muAddr_ok hi (by omega)).lt_pow64 (fun w hw h => by
            rcases h with h | h
            · simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
            · simp only [InRange, RectLayout.muAddr, RectLayout.muTriIdx] at h
              have h1 : (i * (i - 1) / 2 + t + 1) * (8 * FP_L_MU) ≤ (i * (i - 1) / 2 + j) * (8 * FP_L_MU) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hr1_15 := ((((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)
    have hr17_20 := (((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)
    have hr_body := (hr1_15.thenDo r16).thenDo hr17_20
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul]; omega) (by rw [hmax, add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, RectLayout.muAddr, RectLayout.muTriIdx] at ha ⊢
          have h1 : (i * (i - 1) / 2 + j) * (8 * FP_L_MU) ≤ (i * (i - 1) / 2 + (j + 1)) * (8 * FP_L_MU) :=
            Nat.mul_le_mul_right _ (by omega)
          omega),
      hdonef⟩

/-- Full verified `fl_rect_pass` (`1288..1318` -> `983` `fl_lp`): stores `MU[i][0..i-1]`, copies `R[i] -> D[i]`,
advances `i -> i + 1`, and extends `DepCholeskyInv` to `i + 1`! -/
theorem run_fl_rect_pass {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (R_i : Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k+1)
    (inv : DepCholeskyInv B MU D i FP_P p.alpha)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000)
    (hlov_i : gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi)
    (hR_err : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      (8 : ℚ) ^ i / (2 : ℚ) ^ FP_P * gsSqQ B i hi)
    (hMUr_err : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i l hi (by omega)| ≤
        4 * ((8 : ℚ) ^ l / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2302))
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ (⟨c, hc⟩ : Fin k).castSucc)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b)
    (hRi_mem : getS s (lay.rAddr i) FP_L_W = R_i)
    (hMUr_mem : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    let MU' : Nat → Nat → Int := fun a b => if a = i ∧ b < i then MU_row b else MU a b
    let D' : Nat → Int := fun a => if a = i then R_i else D a
    ∃ sf : State, GuardedRunsLe regions s sf (cyPass k) (cyPass k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1997) ∧
      RectRegs lay sf ∧
      MemExcept s sf (RectLLPLoopMod lay) ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 (i + 1) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      DepCholeskyInv B MU' D' (i + 1) FP_P p.alpha ∧
      (∀ r c (hr : r < k+1) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ (⟨c, hc⟩ : Fin k).castSucc) ∧
      (∀ a < i + 1, getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < i + 1 → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU' a b) := by
  intro MU' D'
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkRows
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hMU_fit : ∀ t < i, -(2 ^ (64 * FP_L_MU - 1) : Int) ≤ MU_row t ∧ MU_row t < 2 ^ (64 * FP_L_MU - 1) := by
    intro t ht
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have h8 : (8 : ℚ) ^ t ≤ (8 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : 4 * ((8 : ℚ) ^ t / (2 : ℚ) ^ FP_P) ≤ 1 / 1000 := by
      rw [← mul_div_assoc, div_le_iff₀ hP_pos]; linarith [p.hP_big]
    have hq : |(MU_row t : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by
      have h1 := hMUr_err t ht
      have h2 := hmu_i t ht
      have htri := abs_sub_abs_le_abs_sub ((MU_row t : ℚ) / (2 : ℚ) ^ FP_P) (gsMuQ B i t hi (by omega))
      linarith
    have hmu_le : |(MU_row t : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hq; linarith
    have hlt : |(MU_row t : ℚ)| < (2 : ℚ) ^ (64 * FP_L_MU - 1) := by linarith [p.hMU_store_fit]
    have hI := int_abs_lt_pow2_of_rat' hlt
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  -- 1288..1289: LI x5, 0; SD x5, 80(x21)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (regions := regions) (s := s) (idx := 2302) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_2302 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2303) (addr := lay.sb + 80) (by omega) hpc1 dec_2303
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hs80w.1 hs80w.2.1 hs80w.2.2
  have hregs2 : RectRegs lay s2 :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 80) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨s3, r3, hpc3, hregs3, hmem3, hMU_i3⟩ := fl_rect_cmu_loop lay p MU_row hi1 hi hMU_fit i 0 s2 (by omega) hpc2 hregs2
    (by rw [hmem2 (lay.sb + 64) (by omega) (by omega), h64])
    (hwr2.trans hx5_1)
    (fun t ht => by
      rw [hmem2.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [RectLayout.muRowAddr, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)]
      exact hMUr_mem t ht)
    (fun t ht => by omega)
  have hmem3_s : MemExcept s s3 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i 0) (lay.muAddr i i)) :=
    (hmem2.mono fun _ h => Or.inl h).trans hmem3
  -- 1309..1314: bi_copy(dAddr i, rAddr i, FP_L_W)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 2323) (addr := lay.sb + 64) (by omega) hpc3 dec_2323
    (by rw [hregs3.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_3 : rdW s3 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem3_s (lay.sb + 64) (by omega) (by simp only [InRange, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega), h64]
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4) (idx := 2324) (rd := .x5)
    (by omega) hpc4 dec_2324 (hx5_4.trans h64_3) ((hr4 .x18 (by decide)).trans hregs3.hx18) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5) (idx := 2325) (rd := .x10)
    (by omega) hpc5 dec_2325 ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans hregs3.hx23)) hx5_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6) (idx := 2326) (rd := .x11)
    (by omega) hpc6 dec_2326 ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans hregs3.hx24)))
    ((hr6 .x5 (by decide)).trans hx5_5) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7) (idx := 2327) (rd := .x12) (off := 0)
    (by omega) hpc7 dec_2327
    ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hregs3.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 2328) (target := 99) (rd := .x1) (by omega) hpc8 dec_2328
    (pc_jal_bwd (idx := 2328) (off := 2088236) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm9_3 : s9.mem = s3.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4))))
  have hregs9 : RectRegs lay s9 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r hne.2.2.2.2).trans ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.1).trans
        ((hr6 r hne.2.1).trans ((hr5 r hne.1).trans (hr4 r hne.1)))))) hregs3
  have hdi_ok := lay.dAddr_ok hi
  have hri_ok := (lay.rAddr_ok hi).toRead
  have hdi_lt_ri : lay.dAddr i + 8 * FP_L_W ≤ lay.rAddr i := by
    have h1 : (i + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at h1
    simp only [RectLayout.dAddr, RectLayout.rAddr, RectLayout.rBase]; omega
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hcp10⟩ := run_bi_copy (regions := regions) (s := s9)
    (dst := lay.dAddr i) (src := lay.rAddr i) (L := FP_L_W) (ret := 2329)
    hdi_ok hri_ok (Or.inr (Or.inl hdi_lt_ri)) (by have := p.hW_lt; omega) (by omega) hpc9 hx1_9
    (((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6))).trans (by simp [RectLayout.dAddr]))
    (((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7)).trans (by simp [RectLayout.rAddr]))
    ((hr9 .x12 (by decide)).trans (by simpa using hx12_8))
  have hregs10 : RectRegs lay s10 := RectRegs.of_leaf hreg10 hregs9
  -- 1315..1318: f_i := i + 1; J fl_lp (983)
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
    (idx := 2329) (addr := lay.sb + 64) (by omega) hpc10 dec_2329
    (by rw [hregs10.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_10 : rdW s10 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem10.rdW_eq (by omega) (Or.inl (by simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega)),
        rdW_of_mem_eq hm9_3 _, h64_3]
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11) (idx := 2330) (rd := .x5) (off := 1)
    (by omega) hpc11 dec_2330 (hx5_11.trans h64_10) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
    (idx := 2331) (addr := lay.sb + 64) (by omega) hpc12 dec_2331
    (by rw [(hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans hregs10.hx21),
      show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := s13)
    (idx := 2332) (target := 1997) (by omega) hpc13 dec_2332
    (pc_jal_bwd (idx := 2332) (off := 2095812) (target := 1997) (by decide) (by decide) (by omega) (by omega))
  have hregs_f : RectRegs lay sf :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans ((hr13 r).trans ((hr12 r hne5).trans (hr11 r hne5)))) hregs10
  have hmem_s3_sf : MemExcept s3 sf (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) := by
    have h1 : MemExcept s3 s10 (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm9_3 _).trans ((MemExcept.of_memOnlyIn_range hmem10).mono fun _ ha => Or.inr ha)
    have h2 : MemExcept s10 sf (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
      ((MemExcept.of_mem_eq (hm12.trans hm11) _).trans
        (fun a halt hnot => hfr13 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
        (MemExcept.of_mem_eq hmf _)
    exact h1.trans h2
  have hmem_s_sf : MemExcept s sf (fun a => a = lay.sb + 64 ∨ a = lay.sb + 80 ∨
      InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W) ∨ InRange a (lay.muAddr i 0) (lay.muAddr i i)) :=
    (hmem3_s.mono fun a h => by rcases h with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))).trans
      (hmem_s3_sf.mono fun a h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)))
  have hmem_all : MemExcept s sf (RectLLPLoopMod lay) :=
    hmem_s_sf.mono fun a h => by
      rcases h with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · right; right; right
        have h1 : (i + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at h1
        simp only [InRange, RectLayout.dAddr, RectLayout.sbEnd, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase] at h ⊢; omega
      · right; right; right
        have htri : lay.muTriIdx i i ≤ (k+1) * k / 2 := by
          unfold RectLayout.muTriIdx
          have hstep : i * (i - 1) / 2 + i = (i + 1) * i / 2 := by
            have hprod : (i + 1) * i = i * (i - 1) + 2 * i := by
              cases i with | zero => omega | succ n => simp; ring
            rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
          rw [hstep]
          exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        have h1 : lay.muTriIdx i i * (8 * FP_L_MU) ≤ ((k+1) * k / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        simp only [InRange, RectLayout.muAddr, RectLayout.sbEnd, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase] at h ⊢; omega
  have hinv' : DepCholeskyInv B MU' D' (i + 1) FP_P p.alpha := {
    hi := by omega
    hpos := fun a ha => by
      by_cases h : a = i
      · subst a
        have hp := inv.hpos (i-1) (by omega)
        exact pos_of_mul_pos_right (hp.trans_le hlov_i) (by linarith [inv.halpha_ge])
      · exact inv.hpos a (by omega)
    hlo := fun {a} ha => by
      by_cases h : a = i
      · subst a
        have h := inv.hlo (a := i-1) (by omega)
        have hm := mul_le_mul_of_nonneg_left hlov_i (show 0 ≤ p.alpha^(i-1) from pow_nonneg (by linarith [inv.halpha_ge]) _)
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hi1] at hm
        exact h.trans hm
      · exact inv.hlo (by omega)
    halpha_ge := inv.halpha_ge
    halpha_le := inv.halpha_le
    hP_big := inv.hP_big
    hmu := fun a b ha hb => by
      by_cases hai : a = i
      · subst hai; exact hmu_i b hb
      · exact inv.hmu a b (by omega) hb
    hlov := fun a ha => by
      by_cases hai : a + 1 = i
      · have hae : a = i - 1 := by omega
        subst hae; simpa [Nat.sub_add_cancel hi1] using hlov_i
      · exact inv.hlov a (by omega)
    hD_err := fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hR_err
      · simp only [hai, ite_false]; exact inv.hD_err a (by omega)
    hMU_err := fun a b ha hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]; exact hMUr_err b hb
      · simp only [hai, false_and, ite_false]; exact inv.hMU_err a b (by omega) hb }
  have hdi_val : getS sf (lay.dAddr i) FP_L_W = R_i := by
    have h1 : getS sf (lay.dAddr i) FP_L_W = getS s10 (lay.dAddr i) FP_L_W := by
      apply getS_congr; intro w hw
      rw [rdW_of_mem_eq hmf _, hfr13 (lay.dAddr i + 8 * w) (by have := hdi_ok.lt_pow64; omega)
        (by simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
        rdW_of_mem_eq (hm12.trans hm11) _]
    have hri_3 : getS s3 (lay.rAddr i) FP_L_W = R_i := by
      rw [hmem3_s.getS_eq hri_ok.lt_pow64 (fun w hw h => by
        rcases h with h|h
        · simp only [RectLayout.rAddr, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
        · have h1 : (i + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
          rw [Nat.add_mul, one_mul] at h1
          simp only [InRange, RectLayout.rAddr, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase] at h; omega),
        hRi_mem]
    rw [h1, hcp10.2, getS_of_mem_eq hm9_3 _ _, hri_3]
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3
  have hr_mid := (((((((GuardedRunsLe.of_exact r4).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10)
  have hr_post := (((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact rf)
  have hi_le_k : i ≤ k := by omega
  have hcy_i : i * (25 + (7 + 9 * FP_L_W)) ≤ k * (25 + (7 + 9 * FP_L_W)) := Nat.mul_le_mul_right _ hi_le_k
  refine ⟨sf, ((hr_pre.thenDo hr_mid).thenDo hr_post).mono (by unfold cyPass; omega) (by unfold cyPass; omega),
    hpcf, hregs_f, hmem_all,
    by rw [rdW_of_mem_eq hmf _, hwr13, hx5_12],
    by rw [hmem_s_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun w hw h => by
          rcases h with h|h|h|h
          · simp only [RectLayout.slot, RectLayout.tb] at h; omega
          · simp only [RectLayout.slot, RectLayout.tb] at h; omega
          · simp only [InRange, RectLayout.slot, RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at h; omega
          · simp only [InRange, RectLayout.slot, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase] at h; omega), htone],
    hinv',
    fun r c hr hc => by
      rw [hmem_s_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
        have hrc : r * k + c + 1 ≤ (k+1) * k := by
          have : r * k + k ≤ (k+1) * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
          omega
        have h1 : (r * k + c) * FP_L_B + w < (k+1) * k * FP_L_B := by
          have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
        have hhi : lay.bAddr r c + 8 * w < lay.dBase := by
          have heq1 : lay.bAddr r c + 8 * w = lay.bBase + 8 * ((r * k + c) * FP_L_B + w) := by
            simp only [RectLayout.bAddr, RectLayout.bStride]; ring
          have heq2 : lay.btmpBase = lay.bBase + 8 * ((k+1) * k * FP_L_B) := by
            simp only [RectLayout.btmpBase, RectLayout.bStride]; ring
          simp only [RectLayout.dBase]; omega
        rcases h with h|h|h|h
        · simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h; omega
        · simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb] at h; omega
        · simp only [InRange, RectLayout.dAddr] at h; omega
        · simp only [InRange, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase] at h; omega), hB_mem r c hr hc],
    fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hdi_val
      · simp only [hai, ite_false]
        rw [hmem_s_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · simp only [InRange, RectLayout.dAddr] at h
            have h1 : (a + 1) * (8 * FP_L_W) ≤ i * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          · have h1 : (a + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, RectLayout.dAddr, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase] at h; omega),
          hD_mem a (by omega)],
    fun a b ha hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]
        rw [hmem_s3_sf.getS_eq (lay.muAddr_ok hi hb).lt_pow64 (fun w hw h => by
          rcases h with h|h
          · simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · have h1 : (i + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, RectLayout.dAddr, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase] at h; omega),
          hMU_i3 b hb]
      · simp only [hai, false_and, ite_false]
        rw [hmem_s_sf.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · simp only [RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb] at h; omega
          · have h1 : (i + 1) * (8 * FP_L_W) ≤ (k+1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, RectLayout.dAddr, RectLayout.muAddr, RectLayout.muBase, RectLayout.muRowBase, RectLayout.rBase] at h; omega
          · have htri : lay.muTriIdx a b + 1 ≤ lay.muTriIdx i 0 := by
              unfold RectLayout.muTriIdx
              have hstep : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
                have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
                  cases a with | zero => omega | succ n => simp; ring
                rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
              have hle : (a + 1) * a / 2 ≤ i * (i - 1) / 2 :=
                Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
              omega
            have h1 : (lay.muTriIdx a b + 1) * (8 * FP_L_MU) ≤ lay.muTriIdx i 0 * (8 * FP_L_MU) :=
              Nat.mul_le_mul_right _ htri
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, RectLayout.muAddr] at h; omega),
          hMU_mem a b (by omega) hb]⟩


#print axioms run_fl_rect_pass
end HermiteSVP.Gen
