import Submission.BKZRectBridge
import Submission.BKZRectCholCert
import Submission.BKZFetch

namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

def RectEntryMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 0 ∨ RectGramMod lay a ∨ a = lay.sb + 64 ∨
    InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)

/-- Initialize the cloned dependent LLL routine at the actual entry 1981. -/
theorem run_rect_lll_entry {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B0 : Fin (k+1) → Fin k → Int) {s : State} {ret : Nat}
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hrows0_S1 : ∀ r (hr : r < k+1), rowSqQ (padRows B0) r hr ≤ p.S1^2)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1981))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : RectRegs lay s)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPGram k + 100) (cyFPGram k + 100) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1997) ∧
      RectRegs lay sf ∧ MemExcept s sf (RectEntryMod lay) ∧
      rdW sf (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 1 ∧
      getS sf (lay.dAddr 0) FP_L_W = rectGramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int)^FP_P ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k+1) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hentry : ∀ (r : Fin (k+1)) (c : Fin k), |B0 r c| ≤ (p.S1_nat : Int) := by
    intro r c
    have hh := p.entry_abs_le hrows0_S1 r c.castSucc
    simpa [padRows, c.isLt] using hh
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hk1 := lay.hk1
  have hhdr := lay.hdr_ok
  have hs0w := hhdr.word (show 0 < 32 by decide)
  have hs0r := hhdr.toRead.word (show 0 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  -- 1981..1984: SD x1, 0(x21); fp_gram_dot(0, 0)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s)
    (idx := 1981) (addr := lay.sb + 0) (by omega) hpc dec_1981
    (by rw [hregs.hx21, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)])
    hs0w.1 hs0w.2.1 hs0w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_li_nat_ex (idx := 1982) (rd := .x10) (rd_nat := 0)
    (by omega) hpc1 dec_1982 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_li_nat_ex (idx := 1983) (rd := .x11) (rd_nat := 0)
    (by omega) hpc2 dec_1983 (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regions) (s := s3)
    (idx := 1984) (target := 792) (rd := .x1) (by omega) hpc3 dec_1984
    (pc_jal_bwd (idx := 1984) (off := 2092384) (target := 792) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs4 : RectRegs lay s4 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r hne.2.2).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r)))) hregs
  have hmem4_s : MemExcept s s4 (fun a => a = lay.sb + 0) := by
    have h1 : MemExcept s s1 (fun a => a = lay.sb + 0) := fun a halt hnot => hfr1 a halt hnot
    exact h1.trans (MemExcept.of_mem_eq (hm4.trans (hm3.trans hm2)) _)
  have h0_4 : rdW s4 (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [rdW_of_mem_eq (hm4.trans (hm3.trans hm2)) _, hwr1, hra]
  obtain ⟨s5, r5, hpc5, hregs5, hmem5, hgram5⟩ := run_rect_gram_dot lay B0 (ra := 0) (rb := 0) (ret := 1985)
    (by omega) (by omega) (by omega) (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
    hentry (p.gram_sum_fit_k hkN) hpc4 hx1_4
    ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))
    ((hr4 .x11 (by decide)).trans hx11_3) hregs4
    (fun r c hr hc => by rw [hmem4_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [RectLayout.bAddr, RectLayout.bBase, RectLayout.tb]; omega)]; exact hB_mem r c hr hc)
  -- 1985..1987: bi_zero(dAddr 0, FP_P_WORDS)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_addi_nat_ex (idx := 1985) (rd := .x10) (off := 0)
    (by omega) hpc5 dec_1985 hregs5.hx23 (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_li_nat_ex (idx := 1986) (rd := .x11) (rd_nat := FP_P_WORDS)
    (by omega) hpc6 dec_1986 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
    (idx := 1987) (target := 91) (rd := .x1) (by omega) hpc7 dec_1987
    (pc_jal_bwd (idx := 1987) (off := 2089568) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hd0_ok := lay.dAddr_ok (by omega : 0 < k+1)
  have hd0_lo_ok : BufOk regions (lay.dAddr 0) FP_P_WORDS true := by
    simpa using hd0_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
  have hregs8 : RectRegs lay s8 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r hne.1))) hregs5
  obtain ⟨s9, r9, hpc9, hreg9, hmem9, hzero9⟩ := run_bi_zero (regions := regions) (s := s8)
    (dst := lay.dAddr 0) (L := FP_P_WORDS) (ret := 1988) hd0_lo_ok (by have := p.hW_lt; omega) (by omega) hpc8 hx1_8
    (((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6)).trans (by simp [RectLayout.dAddr]))
    ((hr8 .x11 (by decide)).trans hx11_7)
  have hregs9 : RectRegs lay s9 := RectRegs.of_leaf hreg9 hregs8
  have hm8_5 : s8.mem = s5.mem := hm8.trans (hm7.trans hm6)
  -- 1988..1994: bi_copy(dAddr 0 + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_li_nat_ex (idx := 1988) (rd := .x5) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc9 dec_1988 (by decide) (by decide) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_add_nat_ex (idx := 1989) (rd := .x10)
    (by omega) hpca1 dec_1989 ((hra1 .x23 (by decide)).trans hregs9.hx23) hx5_a1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li_nat_ex (idx := 1990) (rd := .x11) (rd_nat := 15)
    (by omega) hpca2 dec_1990 (by decide) (by decide) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_mul_nat_ex (idx := 1991) (rd := .x11)
    (by omega) hpca3 dec_1991 hx11_a3
    ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hregs9.hx18))) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_add_nat_ex (idx := 1992) (rd := .x11)
    (by omega) hpca4 dec_1992
    ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hregs9.hx22)))) hx11_a4 (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_li_nat_ex (idx := 1993) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
    (by omega) hpca5 dec_1993 (by decide) (by decide) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6)
    (idx := 1994) (target := 99) (rd := .x1) (by omega) hpca6 dec_1994
    (pc_jal_bwd (idx := 1994) (off := 2089572) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hma7_9 : a7.mem = s9.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
  have hregs_a7 : RectRegs lay a7 :=
    RectRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hra7 r hne.2.2.2.2).trans ((hra6 r hne.2.2.2.1).trans ((hra5 r hne.2.2.1).trans
        ((hra4 r hne.2.2.1).trans ((hra3 r hne.2.2.1).trans ((hra2 r hne.2.1).trans (hra1 r hne.1))))))) hregs9
  have hd0_hi_ok : BufOk regions (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
    hd0_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
  have hsf_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
  have hsf_sub_ok : BufOk regions (lay.slot 15) (FP_L_W - FP_P_WORDS) false := by
    simpa using (hsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)).toRead
  obtain ⟨a8, ra8, hpca8, hreg_a8, hmem_a8, hcp_a8⟩ := run_bi_copy (regions := regions) (s := a7)
    (dst := lay.dAddr 0 + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 1995)
    hd0_hi_ok hsf_sub_ok (Or.inr (Or.inr (by simp only [RectLayout.slot, RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpca7 hx1_a7
    (((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))))).trans (by simp [RectLayout.dAddr]))
    ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans hx11_a5))
    ((hra7 .x12 (by decide)).trans hx12_a6)
  have hregs_a8 : RectRegs lay a8 := RectRegs.of_leaf hreg_a8 hregs_a7
  -- 1995..1996: sb+64 := 1
  obtain ⟨a9, ra9, hpca9, hma9, hx5_a9, hra9⟩ := step_li_nat_ex (idx := 1995) (rd := .x5) (rd_nat := 1)
    (by omega) hpca8 dec_1995 (by decide) (by decide) (by decide)
  obtain ⟨a10, ra10, hpca10, hwr_a10, hfr_a10, hra10⟩ := step_sd_ex (regions := regions) (s := a9)
    (idx := 1996) (addr := lay.sb + 64) (by omega) hpca9 dec_1996
    (by rw [(hra9 .x21 (by decide)).trans hregs_a8.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  have hregs_a10 : RectRegs lay a10 :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hra10 r).trans (hra9 r hne5)) hregs_a8
  have hmem_s4_a10 : MemExcept s4 a10 (fun a => RectGramMod lay a ∨ a = lay.sb + 64 ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)) := by
    let P1 : Nat → Prop := fun a => RectGramMod lay a ∨ a = lay.sb + 64 ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)
    have h1 : MemExcept s4 s5 P1 := hmem5.mono fun _ h => Or.inl h
    have h2 : MemExcept s8 s9 P1 := (MemExcept.of_memOnlyIn_range hmem9).mono fun a ha => by
      right; right; simp only [InRange] at ha ⊢; omega
    have h3 : MemExcept a7 a8 P1 := (MemExcept.of_memOnlyIn_range hmem_a8).mono fun a ha => by
      right; right; simp only [InRange] at ha ⊢; omega
    have h4 : MemExcept a8 a10 P1 := (MemExcept.of_mem_eq hma9 _).trans
      (fun a halt hnot => hfr_a10 a halt (fun heq => hnot (by subst heq; right; left; rfl)))
    exact ((h1.trans ((MemExcept.of_mem_eq hm8_5 _).trans h2)).trans ((MemExcept.of_mem_eq hma7_9 _).trans h3)).trans h4
  have hd0_val : getS a10 (lay.dAddr 0) FP_L_W = rectGramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P := by
    have hlo : getU a8 (lay.dAddr 0) FP_P_WORDS = 0 := by
      rw [hmem_a8.getU_eq (by have := hd0_ok.lt_pow64; omega) (by omega),
          getU_eq_of_rdW_eq fun _ _ => rdW_of_mem_eq hma7_9 _, hzero9]
    have hsf_a7 : getS a7 (lay.slot 15) FP_L_W = rectGramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [getS_of_mem_eq hma7_9 _ _,
          hmem9.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [RectLayout.slot, RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase]; omega)),
          getS_of_mem_eq hm8_5 _ _, hgram5]
    have hg_fit : -(2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) : Int) ≤ rectGramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
        rectGramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
      have h1 := p.gramMat_abs_le hrows0_S1 ⟨0, by omega⟩ ⟨0, by omega⟩
      rw [← rectGram_eq_pad B0] at h1
      have h2 : |(rectGramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ)| < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
        have h3 : (k+1 : ℚ) * p.S1 ^ 2 < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
          unfold FPParams.S1; exact_mod_cast p.gram_shift_fit_k lay.hkRows
        exact lt_of_le_of_lt h1 (by simpa only [Nat.cast_add,Nat.cast_one] using h3)
      have hI : |rectGramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩| < (2 : Int) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by exact_mod_cast h2
      exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
    have hhi : getS a8 (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = rectGramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [hcp_a8.2, ← hsf_a7]
      exact getS_trunc_eq (by omega) (by omega) (fun _ _ => rfl) (by rw [hsf_a7]; exact hg_fit.1) (by rw [hsf_a7]; exact hg_fit.2)
    have heq_a10 : getS a10 (lay.dAddr 0) FP_L_W = getS a8 (lay.dAddr 0) FP_L_W := by
      apply getS_congr; intro w hw
      rw [hfr_a10 (lay.dAddr 0 + 8 * w) (by have := hd0_ok.lt_pow64; omega)
        (by simp only [RectLayout.dAddr, RectLayout.dBase, RectLayout.btmpBase, RectLayout.bBase, RectLayout.tb]; omega),
        rdW_of_mem_eq hma9 _]
    rw [heq_a10, getS_mul_pow2_eq hPW_lt_W hlo, hhi, ← p.hP_eq]
  have hmem : MemExcept s a10 (RectEntryMod lay) :=
    (hmem4_s.mono fun a h => Or.inl h).trans (hmem_s4_a10.mono fun a h => Or.inr h)
  have hout : rdW a10 (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_s4_a10 _ (by omega) (fun h => by
      rcases h with h | h | h
      · exact not_rectLovMod_hdr lay (Or.inl rfl) (Or.inr (Or.inl (Or.inr (Or.inl h))))
      · omega
      · simp only [InRange,RectLayout.dAddr,RectLayout.dBase,RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb] at h; omega), h0_4]
  have hr_init1 := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo r5)
  have hr_init2 := (((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r9
  have hr_init3 := (((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo ra8).thenDo ((GuardedRunsLe.of_exact ra9).thenDo (GuardedRunsLe.of_exact ra10)))
  have hr_all := (hr_init1.thenDo hr_init2).thenDo hr_init3
  refine ⟨a10, hr_all.mono (by norm_num [FP_L_W, FP_P_WORDS, instructionCycles] <;> omega) (by norm_num [FP_L_W, FP_P_WORDS, instructionCycles] <;> omega), hpca10, hregs_a10, hmem, hout,
    hwr_a10.trans hx5_a9, hd0_val, ?_, ?_⟩
  · have hbuf : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
    rw [hmem.getS_eq hbuf.lt_pow64 (fun w hw h => by
      rcases h with h|h|h|h
      · simp only [RectLayout.slot,RectLayout.tb] at h; omega
      · exact not_rectLovMod_tone lay hw (Or.inr (Or.inl (Or.inr (Or.inl h))))
      · simp only [RectLayout.slot,RectLayout.tb] at h; omega
      · simp only [InRange,RectLayout.slot,RectLayout.dAddr,RectLayout.dBase,RectLayout.btmpBase,RectLayout.bBase] at h; omega), htone]
  · intro r c hr hc
    rw [hmem.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
      rcases h with h|h|h|h
      · simp only [RectLayout.bAddr,RectLayout.bBase,RectLayout.tb] at h; omega
      · exact not_rectLovMod_bAddr lay hr hc hw (Or.inr (Or.inl (Or.inr (Or.inl h))))
      · simp only [RectLayout.bAddr,RectLayout.bBase,RectLayout.tb] at h; omega
      · have hb := lay.bAddr_ok hr hc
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
        simp only [InRange,RectLayout.dAddr] at h; omega), hB_mem r c hr hc]

#print axioms run_rect_lll_entry
end HermiteSVP.Gen
