import Submission.BKZRectLayout
import Submission.GenFPGram

/-!
# Verified Exact Multi-Limb Gram Inner Product (`fp_gram_dot`, 792..849)

Computes `getS s' (lay.slot 15) FP_L_W = rectGramMat B ⟨a, ha⟩ ⟨b, hb⟩` using narrow `FP_L_B × FP_L_B`
signed multiplications accumulated in `2 * FP_L_B + 1` limbs and sign-extended to `FP_L_W` limbs.
Parameterized strictly by `FP_*` constants so it compiles unchanged across all Layer 1 tracks.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Memory footprint modified inside `rect_fg_lp_loop` (excludes `sb + 16` saved `ra`). -/
def RectGramLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 216 ∨ a = lay.sb + 224 ∨ a = lay.sb + 232 ∨
  MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 11) ∨
  InRange a (lay.slot 15) (lay.slot 18)

/-- Memory footprint modified by `fp_gram_dot` (disjoint from `B`, `Btmp`, `D`, `R_row`, `MU_row`, `MU`, `T_ONE`,
and header slots `0, 8, 64..120`). -/
def RectGramMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 16 ∨ RectGramLoopMod lay a

private theorem not_rectGramLoopMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {r c t : Nat} (_hr : r < k+1) (_hc : c < k) (_ht : t < FP_L_B) :
    ¬RectGramLoopMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hge : lay.bBase ≤ lay.bAddr r c + 8 * t := by
    simp only [RectLayout.bAddr]; omega
  simp only [RectGramLoopMod, MulsHdr, InRange, RectLayout.slot, RectLayout.bBase, RectLayout.tb] at h hge
  rcases h with h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_rectGramLoopMod_sb16 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) : ¬RectGramLoopMod lay (lay.sb + 16) := by
  intro h
  simp only [RectGramLoopMod, MulsHdr, InRange, RectLayout.slot, RectLayout.tb] at h
  rcases h with h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_rectGramMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {r c t : Nat} (hr : r < k+1) (hc : c < k) (ht : t < FP_L_B) :
    ¬RectGramMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  rcases h with h | h
  · have hge : lay.bBase ≤ lay.bAddr r c + 8 * t := by simp only [RectLayout.bAddr]; omega
    simp only [RectLayout.bBase, RectLayout.tb] at hge; omega
  · exact not_rectGramLoopMod_bAddr lay hr hc ht h

private theorem rect_fg_lp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (B : Fin (k+1) → Fin k → Int)
    {ra rb : Nat} (hra_lt : ra < k+1) (hrb_lt : rb < k+1)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r : Fin (k+1)) (c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1)) :
    ∀ (rem c : Nat) (s : State),
      c + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fg_lp) →
      RectRegs lay s →
      rdW s (lay.sb + 216) = BitVec.ofNat 64 (lay.bBase + ra * lay.bStride) →
      rdW s (lay.sb + 224) = BitVec.ofNat 64 (lay.bBase + rb * lay.bStride) →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ r j (hr : r < k+1) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) →
      getS s (lay.slot 15) (2 * FP_L_B + 1) =
        ∑ t ∈ Finset.range c, (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyFPGramStep + 2) (rem * cyFPGramStep + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fg_done) ∧
        RectRegs lay sf ∧
        MemExcept s sf (RectGramLoopMod lay) ∧
        getS sf (lay.slot 15) (2 * FP_L_B + 1) = rectGramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs216 := hhdr.toRead.word (show 27 < 32 by decide)
  have hs224 := hhdr.toRead.word (show 28 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hLB_le_W : FP_L_B ≤ FP_L_W := by decide
  have h2LB1_le_W : 2 * FP_L_B + 1 ≤ FP_L_W := by decide
  have hLB_pos : 0 < FP_L_B := by decide
  have hk_lt63 : k < 2 ^ 63 := lt_of_le_of_lt lay.hkN (by decide)
  have hsf_ok : BufOk regions (lay.slot 15) (2 * FP_L_B + 1) true :=
    (lay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 2 * FP_L_B + 1) (by omega)
  have htg_2LB_ok : BufOk regions (lay.slot 16) (2 * FP_L_B) true :=
    (lay.slot_ok (idx := 16) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_B) (by omega)
  have htg_2LB1_ok : BufOk regions (lay.slot 16) (2 * FP_L_B + 1) true :=
    (lay.slot_ok (idx := 16) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_B + 1) (by omega)
  have hsa_ok : BufOk regions (lay.tb + 9 * (8 * FP_L_B)) FP_L_B true := by
    have h := lay.hsb_ok.sub (off := 32 + 9 * FP_L_B) (n := FP_L_B) (by omega)
    have ha : lay.sb + 8 * (32 + 9 * FP_L_B) = lay.tb + 9 * (8 * FP_L_B) := by simp only [RectLayout.tb]; ring
    rwa [ha] at h
  have hsb_ok : BufOk regions (lay.tb + 10 * (8 * FP_L_B)) FP_L_B true := by
    have h := lay.hsb_ok.sub (off := 32 + 10 * FP_L_B) (n := FP_L_B) (by omega)
    have ha : lay.sb + 8 * (32 + 10 * FP_L_B) = lay.tb + 10 * (8 * FP_L_B) := by simp only [RectLayout.tb]; ring
    rwa [ha] at h
  intro rem
  induction rem with
  | zero =>
    intro c s hck hpc hregs _ _ h232 _ hacc
    -- 806: LD x5, 232(x21)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 806) (addr := lay.sb + 232) (by omega) hpc dec_806
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    -- 807: BGE x5, x8, fg_done (841) (taken since c = k)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 807) (target := 841) (by omega) hpc1 dec_807
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 807) (off := 136) (target := 841) (by decide) (by omega)))
    have hregs2 : RectRegs lay s2 :=
      { hx2 := (hr2 .x2).trans ((hr1 .x2 (by decide)).trans hregs.hx2)
        hx3 := (hr2 .x3).trans ((hr1 .x3 (by decide)).trans hregs.hx3)
        hx4 := (hr2 .x4).trans ((hr1 .x4 (by decide)).trans hregs.hx4)
        hx8 := (hr2 .x8).trans ((hr1 .x8 (by decide)).trans hregs.hx8)
        hx9 := (hr2 .x9).trans ((hr1 .x9 (by decide)).trans hregs.hx9)
        hx18 := (hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18)
        hx19 := (hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)
        hx20 := (hr2 .x20).trans ((hr1 .x20 (by decide)).trans hregs.hx20)
        hx21 := (hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)
        hx22 := (hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)
        hx23 := (hr2 .x23).trans ((hr1 .x23 (by decide)).trans hregs.hx23)
        hx24 := (hr2 .x24).trans ((hr1 .x24 (by decide)).trans hregs.hx24)
        hx25 := (hr2 .x25).trans ((hr1 .x25 (by decide)).trans hregs.hx25)
        hx26 := (hr2 .x26).trans ((hr1 .x26 (by decide)).trans hregs.hx26)
        hx27 := (hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27) }
    have hgram : ∑ t ∈ Finset.range c, (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) =
        rectGramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
      have hce : c = k := by omega
      rw [hce]
      unfold rectGramMat
      simp only [Matrix.of_apply]
      have hconv : ∑ t : Fin k, B ⟨ra, hra_lt⟩ t * B ⟨rb, hrb_lt⟩ t =
          ∑ t : Fin k, (if ht : t.val < k then B ⟨ra, hra_lt⟩ ⟨t.val, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t.val, ht⟩ else 0) :=
        Finset.sum_congr rfl fun t _ => by simp [t.isLt]
      rw [hconv, Fin.sum_univ_eq_sum_range (fun t => if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) k]
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, hregs2, MemExcept.of_mem_eq (hm2.trans hm1) _, ?_⟩
    have hm_eq : getS s2 (lay.slot 15) (2 * FP_L_B + 1) = getS s (lay.slot 15) (2 * FP_L_B + 1) :=
      getS_of_mem_eq (hm2.trans hm1) _ _
    rw [hm_eq, hacc, hgram]
  | succ rem ih =>
    intro c s hck hpc hregs h216 h224 h232 hB_mem hacc
    have hck_lt : c < k := by omega
    have hpa_ok := (lay.bAddr_ok hra_lt hck_lt).toRead
    have hpb_ok := (lay.bAddr_ok hrb_lt hck_lt).toRead
    -- 806: LD x5, 232(x21) -> c
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 806) (addr := lay.sb + 232) (by omega) hpc dec_806
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    -- 807: BGE x5, x8, fg_done (not taken since c < k)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 807) (target := 808) (by omega) hpc1 dec_807
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck_lt hk_lt63, hpc1, pc_add4]; rfl)
    -- 808: ADDI x6, x0, 8*FP_L_B
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (idx := 808) (rd := .x6) (rd_nat := 8 * FP_L_B)
      (by omega) hpc2 dec_808 (by decide) (by decide) (by decide)
    -- 809: MUL x6, x5, x6 -> c * (8 * FP_L_B)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 809) (rd := .x6)
      (by omega) hpc3 dec_809 ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))) hx6_3 (by decide)
    -- 810: LD x7, 216(x21)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 810) (addr := lay.sb + 216) (by omega) hpc4 dec_810
      (by rw [(hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21))),
        show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
      hs216.1 hs216.2.1 hs216.2.2 (by decide)
    -- 811: ADD x11, x7, x6 -> lay.bAddr ra c
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_add_nat_ex (idx := 811) (rd := .x11)
      (by omega) hpc5 dec_811 (by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), h216])
      ((hr5 .x6 (by decide)).trans hx6_4) (by decide)
    -- 812: LD x7, 224(x21)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 812) (addr := lay.sb + 224) (by omega) hpc6 dec_812
      (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21))))),
        show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
      hs224.1 hs224.2.1 hs224.2.2 (by decide)
    -- 813: ADD x12, x7, x6 -> lay.bAddr rb c
    obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_add_nat_ex (idx := 813) (rd := .x12)
      (by omega) hpc7 dec_813 (by rw [hx7_7, rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), h224])
      ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans hx6_4))) (by decide)
    -- 814..816: taddr(x10, 16) -> lay.slot 16
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_li_nat_ex (idx := 814) (rd := .x10) (rd_nat := 16)
      (by omega) hpc8 dec_814 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_mul_nat_ex (idx := 815) (rd := .x10)
      (by omega) hpc9 dec_815 hx10_9
      ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))))))))
      (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_add_nat_ex (idx := 816) (rd := .x10)
      (by omega) hpc10 dec_816
      ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))))))))
      hx10_10 (by decide)
    -- 817: ADDI x13, x0, FP_L_B
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (idx := 817) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc11 dec_817 (by decide) (by decide) (by decide)
    -- 818: ADDI x18, x0, 8*FP_L_B
    obtain ⟨s13, r13, hpc13, hm13, hx18_13, hr13⟩ := step_li_nat_ex (idx := 818) (rd := .x18) (rd_nat := 8 * FP_L_B)
      (by omega) hpc12 dec_818 (by decide) (by decide) (by decide)
    -- 819: JAL x1, bi_mul_s (269)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 819) (target := 269) (rd := .x1) (by omega) hpc13 dec_819
      (pc_jal_bwd (idx := 819) (off := 2094952) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    have hregs14_keep : ∀ r, IsCalleeSaved r → r ≠ .x18 → r ≠ .x1 → s14.getReg r = s.getReg r := fun r hr h18 h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr14 r h1).trans ((hr13 r h18).trans ((hr12 r hne.2.2.2.2.2.2).trans ((hr11 r hne.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.2.1).trans ((hr8 r hne.2.2.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1)))))))))))))
    -- Call bi_mul_s(lay.slot 16, lay.bAddr ra c, lay.bAddr rb c, FP_L_B)
    have hbA_ge : lay.bBase ≤ lay.bAddr ra c := by simp only [RectLayout.bAddr]; omega
    have hbB_ge : lay.bBase ≤ lay.bAddr rb c := by simp only [RectLayout.bAddr]; omega
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, hmul15⟩ := run_bi_mul_s (regions := regions) (s := s14)
      (dst := lay.slot 16) (pa := lay.bAddr ra c) (pb := lay.bAddr rb c) (L := FP_L_B)
      (sb := lay.sb) (tb := lay.tb) (ret := 820)
      htg_2LB_ok hpa_ok hpb_ok hsa_ok hsb_ok hhdr hLB_pos (by decide) (by omega)
      (Or.inr (by simp only [RectLayout.slot]; omega))
      (Or.inl (by simp only [RectLayout.bBase] at hbA_ge; omega))
      (Or.inl (by simp only [RectLayout.bBase] at hbB_ge; omega))
      (Or.inl (by simp only [RectLayout.bBase] at hbB_ge; omega))
      (Or.inr (by simp only [RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.slot, RectLayout.tb]; omega))
      (Or.inr (by simp only [RectLayout.bBase, RectLayout.tb] at hbA_ge; omega))
      (Or.inr (by simp only [RectLayout.bBase, RectLayout.tb] at hbB_ge; omega))
      hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11)))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans hx11_6))))))))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans hx12_8))))))
      ((hr14 .x13 (by decide)).trans ((hr13 .x13 (by decide)).trans hx13_12))
      ((hr14 .x18 (by decide)).trans hx18_13)
      ((hregs14_keep .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx21)
      ((hregs14_keep .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx22)
    -- 820: SLLI x18, x9, 3 -> restores s2 = 8 * FP_L_W!
    obtain ⟨s16, r16, hpc16, hm16, hx18_16, hr16⟩ := step_slli3_nat_ex (idx := 820) (rd := .x18)
      (by omega) hpc15 dec_820 ((hreg15 .x9 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx9))
      (by decide) (by decide)
    have hregs16 : RectRegs lay s16 :=
      { hx2 := (hr16 .x2 (by decide)).trans ((hreg15 .x2 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x2 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx2))
        hx3 := (hr16 .x3 (by decide)).trans ((hreg15 .x3 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x3 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx3))
        hx4 := (hr16 .x4 (by decide)).trans ((hreg15 .x4 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x4 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx4))
        hx8 := (hr16 .x8 (by decide)).trans ((hreg15 .x8 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx8))
        hx9 := (hr16 .x9 (by decide)).trans ((hreg15 .x9 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx9))
        hx18 := hx18_16
        hx19 := (hr16 .x19 (by decide)).trans ((hreg15 .x19 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx19))
        hx20 := (hr16 .x20 (by decide)).trans ((hreg15 .x20 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x20 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx20))
        hx21 := (hr16 .x21 (by decide)).trans ((hreg15 .x21 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx21))
        hx22 := (hr16 .x22 (by decide)).trans ((hreg15 .x22 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx22))
        hx23 := (hr16 .x23 (by decide)).trans ((hreg15 .x23 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x23 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx23))
        hx24 := (hr16 .x24 (by decide)).trans ((hreg15 .x24 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x24 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx24))
        hx25 := (hr16 .x25 (by decide)).trans ((hreg15 .x25 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x25 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx25))
        hx26 := (hr16 .x26 (by decide)).trans ((hreg15 .x26 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x26 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx26))
        hx27 := (hr16 .x27 (by decide)).trans ((hreg15 .x27 (by simp [IsCalleeSaved])).trans ((hregs14_keep .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs.hx27)) }
    -- 821..827: bi_sext(slot 16, slot 16, 2*FP_L_B, 2*FP_L_B + 1)
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_li_nat_ex (idx := 821) (rd := .x10) (rd_nat := 16)
      (by omega) hpc16 dec_821 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_mul_nat_ex (idx := 822) (rd := .x10)
      (by omega) hpc17 dec_822 hx10_17 ((hr17 .x18 (by decide)).trans hregs16.hx18) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_add_nat_ex (idx := 823) (rd := .x10)
      (by omega) hpc18 dec_823 ((hr18 .x22 (by decide)).trans ((hr17 .x22 (by decide)).trans hregs16.hx22)) hx10_18 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 824) (rd := .x11) (off := 0)
      (by omega) hpc19 dec_824 hx10_19 (by decide) (by decide) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_li_nat_ex (idx := 825) (rd := .x12) (rd_nat := 2 * FP_L_B)
      (by omega) hpc20 dec_825 (by decide) (by decide) (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_li_nat_ex (idx := 826) (rd := .x13) (rd_nat := 2 * FP_L_B + 1)
      (by omega) hpc21 dec_826 (by decide) (by decide) (by decide)
    obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (regions := regions) (s := s22)
      (idx := 827) (target := 773) (rd := .x1) (by omega) hpc22 dec_827
      (pc_jal_bwd (idx := 827) (off := 2096936) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    obtain ⟨s24, r24, hpc24, hreg24, hmem24, _, hsext24, _⟩ := run_bi_sext (regions := regions) (s := s23)
      (dst := lay.slot 16) (src := lay.slot 16) (Ls := 2 * FP_L_B) (Ld := 2 * FP_L_B + 1) (ret := 828)
      htg_2LB1_ok htg_2LB_ok.toRead (Or.inl rfl) (by omega) (by omega) (by decide) (by decide) (by omega)
      hpc23 hx1_23
      ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19))))
      ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans (by simpa only [RectLayout.slot, add_zero] using hx11_20))))
      ((hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans hx12_21))
      ((hr23 .x13 (by decide)).trans hx13_22)
    have hregs24 : RectRegs lay s24 :=
      RectRegs.of_leaf hreg24
        (RectRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr23 r hne.2.2.2.2).trans ((hr22 r hne.2.2.2.1).trans ((hr21 r hne.2.2.1).trans ((hr20 r hne.2.1).trans ((hr19 r hne.1).trans ((hr18 r hne.1).trans (hr17 r hne.1))))))) hregs16)
    -- 828..836: bi_add(slot 15, slot 15, slot 16, 2*FP_L_B + 1)
    obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_li_nat_ex (idx := 828) (rd := .x10) (rd_nat := 15)
      (by omega) hpc24 dec_828 (by decide) (by decide) (by decide)
    obtain ⟨s26, r26, hpc26, hm26, hx10_26, hr26⟩ := step_mul_nat_ex (idx := 829) (rd := .x10)
      (by omega) hpc25 dec_829 hx10_25 ((hr25 .x18 (by decide)).trans hregs24.hx18) (by decide)
    obtain ⟨s27, r27, hpc27, hm27, hx10_27, hr27⟩ := step_add_nat_ex (idx := 830) (rd := .x10)
      (by omega) hpc26 dec_830 ((hr26 .x22 (by decide)).trans ((hr25 .x22 (by decide)).trans hregs24.hx22)) hx10_26 (by decide)
    obtain ⟨s28, r28, hpc28, hm28, hx11_28, hr28⟩ := step_addi_nat_ex (idx := 831) (rd := .x11) (off := 0)
      (by omega) hpc27 dec_831 hx10_27 (by decide) (by decide) (by decide)
    obtain ⟨s29, r29, hpc29, hm29, hx12_29, hr29⟩ := step_li_nat_ex (idx := 832) (rd := .x12) (rd_nat := 16)
      (by omega) hpc28 dec_832 (by decide) (by decide) (by decide)
    obtain ⟨s30, r30, hpc30, hm30, hx12_30, hr30⟩ := step_mul_nat_ex (idx := 833) (rd := .x12)
      (by omega) hpc29 dec_833 hx12_29
      ((hr29 .x18 (by decide)).trans ((hr28 .x18 (by decide)).trans ((hr27 .x18 (by decide)).trans ((hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans hregs24.hx18))))) (by decide)
    obtain ⟨s31, r31, hpc31, hm31, hx12_31, hr31⟩ := step_add_nat_ex (idx := 834) (rd := .x12)
      (by omega) hpc30 dec_834
      ((hr30 .x22 (by decide)).trans ((hr29 .x22 (by decide)).trans ((hr28 .x22 (by decide)).trans ((hr27 .x22 (by decide)).trans ((hr26 .x22 (by decide)).trans ((hr25 .x22 (by decide)).trans hregs24.hx22))))))
      hx12_30 (by decide)
    obtain ⟨s32, r32, hpc32, hm32, hx13_32, hr32⟩ := step_li_nat_ex (idx := 835) (rd := .x13) (rd_nat := 2 * FP_L_B + 1)
      (by omega) hpc31 dec_835 (by decide) (by decide) (by decide)
    obtain ⟨s33, r33, hpc33, hm33, hx1_33, hr33⟩ := step_jal_ex (regions := regions) (s := s32)
      (idx := 836) (target := 133) (rd := .x1) (by omega) hpc32 dec_836
      (pc_jal_bwd (idx := 836) (off := 2094340) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
    obtain ⟨s34, r34, hpc34, hreg34, hmem34, hadd34⟩ := run_bi_add (regions := regions) (s := s33)
      (dst := lay.slot 15) (pa := lay.slot 15) (pb := lay.slot 16) (L := 2 * FP_L_B + 1) (ret := 837)
      hsf_ok hsf_ok.toRead htg_2LB1_ok.toRead (Or.inl rfl)
      (Or.inr (Or.inl (by simp only [RectLayout.slot, RectLayout.tb]; omega))) (by decide) (by omega)
      hpc33 hx1_33
      ((hr33 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans ((hr29 .x10 (by decide)).trans ((hr28 .x10 (by decide)).trans hx10_27))))))
      ((hr33 .x11 (by decide)).trans ((hr32 .x11 (by decide)).trans ((hr31 .x11 (by decide)).trans ((hr30 .x11 (by decide)).trans ((hr29 .x11 (by decide)).trans (by simpa only [RectLayout.slot, add_zero] using hx11_28))))))
      ((hr33 .x12 (by decide)).trans ((hr32 .x12 (by decide)).trans hx12_31))
      ((hr33 .x13 (by decide)).trans hx13_32)
    have hregs34 : RectRegs lay s34 :=
      RectRegs.of_leaf hreg34
        (RectRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr33 r hne.2.2.2.2).trans ((hr32 r hne.2.2.2.1).trans ((hr31 r hne.2.2.1).trans ((hr30 r hne.2.2.1).trans ((hr29 r hne.2.2.1).trans ((hr28 r hne.2.1).trans ((hr27 r hne.1).trans ((hr26 r hne.1).trans (hr25 r hne.1))))))))) hregs24)
    -- 837..840: c := c + 1; j fg_lp
    obtain ⟨s35, r35, hpc35, hm35, hx5_35, hr35⟩ := step_ld_ex (regions := regions) (s := s34)
      (idx := 837) (addr := lay.sb + 232) (by omega) hpc34 dec_837
      (by rw [hregs34.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s36, r36, hpc36, hm36, hx5_36, hr36⟩ := step_addi_nat_ex (idx := 838) (rd := .x5) (off := 1)
      (by omega) hpc35 dec_838 (by
        rw [hx5_35]
        have h232_15 : rdW s15 (lay.sb + 232) = rdW s14 (lay.sb + 232) :=
          hmem15 (lay.sb + 232) (by omega) (by
            simp only [InRange, MulsHdr, RectLayout.slot, RectLayout.tb]; intro h; rcases h with h|h|h
            · omega
            · rcases h with h|h|h|h <;> omega
            · omega)
        have h232_24 : rdW s24 (lay.sb + 232) = rdW s23 (lay.sb + 232) :=
          hmem24.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega)
        have h232_34 : rdW s34 (lay.sb + 232) = rdW s33 (lay.sb + 232) :=
          hmem34.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega)
        have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
        have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
        rw [h232_34, rdW_of_mem_eq hm33_24, h232_24, rdW_of_mem_eq hm23_15, h232_15, rdW_of_mem_eq hm14_s, h232])
      (by decide) (by decide) (by decide)
    obtain ⟨s37, r37, hpc37, hwr37, hfr37, hr37⟩ := step_sd_ex (regions := regions) (s := s36)
      (idx := 839) (addr := lay.sb + 232) (by omega) hpc36 dec_839
      (by rw [(hr36 .x21 (by decide)).trans ((hr35 .x21 (by decide)).trans hregs34.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s38, r38, hpc38, hm38, hr38⟩ := step_j_ex (regions := regions) (s := s37)
      (idx := 840) (target := 806) (by omega) hpc37 dec_840
      (pc_jal_bwd (idx := 840) (off := 2097016) (target := 806) (by decide) (by decide) (by omega) (by omega))
    -- Frame MemExcept s s38 (RectGramLoopMod lay)
    have hmem_step : MemExcept s s38 (RectGramLoopMod lay) := by
      have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
      have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
      have h15 : MemExcept s14 s15 (RectGramLoopMod lay) := hmem15.mono fun a ha => by
        simp only [RectGramLoopMod, InRange, RectLayout.slot, RectLayout.tb] at ha ⊢
        rcases ha with ha|ha|ha
        · right; right; right; right; right; omega
        · right; right; right; left; exact ha
        · right; right; right; right; left; omega
      have h24 : MemExcept s23 s24 (RectGramLoopMod lay) := (MemExcept.of_memOnlyIn_range hmem24).mono fun a ha => by
        simp only [RectGramLoopMod, InRange, RectLayout.slot, RectLayout.tb] at ha ⊢
        right; right; right; right; right; omega
      have h34 : MemExcept s33 s34 (RectGramLoopMod lay) := (MemExcept.of_memOnlyIn_range hmem34).mono fun a ha => by
        simp only [RectGramLoopMod, InRange, RectLayout.slot, RectLayout.tb] at ha ⊢
        right; right; right; right; right; omega
      have h37 : MemExcept s36 s37 (RectGramLoopMod lay) := fun a halt hnot =>
        hfr37 a halt (fun heq => hnot (by subst heq; right; right; left; rfl))
      exact (((MemExcept.of_mem_eq hm14_s _).trans h15).trans ((MemExcept.of_mem_eq hm23_15 _).trans h24)).trans
        (((MemExcept.of_mem_eq hm33_24 _).trans h34).trans
          (((MemExcept.of_mem_eq (hm36.trans hm35) _).trans h37).trans (MemExcept.of_mem_eq hm38 _)))
    -- Arithmetic value of updated accumulator at slot 15
    have hacc_next : getS s38 (lay.slot 15) (2 * FP_L_B + 1) =
        ∑ t ∈ Finset.range (c + 1), (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) := by
      have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
      have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
      have hpa_val : getS s14 (lay.bAddr ra c) FP_L_B = B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ := by
        rw [getS_of_mem_eq hm14_s]; exact hB_mem ra c hra_lt hck_lt
      have hpb_val : getS s14 (lay.bAddr rb c) FP_L_B = B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ := by
        rw [getS_of_mem_eq hm14_s]; exact hB_mem rb c hrb_lt hck_lt
      have htg_24 : getS s24 (lay.slot 16) (2 * FP_L_B + 1) = B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ * B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ := by
        rw [hsext24 (by omega), getS_of_mem_eq hm23_15, hmul15, hpa_val, hpb_val]
      have htg_33 : getS s33 (lay.slot 16) (2 * FP_L_B + 1) = B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ * B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ := by
        rw [getS_of_mem_eq hm33_24, htg_24]
      have hsf_33 : getS s33 (lay.slot 15) (2 * FP_L_B + 1) = getS s (lay.slot 15) (2 * FP_L_B + 1) := by
        rw [getS_of_mem_eq hm33_24]
        rw [hmem24.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [RectLayout.slot]; omega))]
        rw [getS_of_mem_eq hm23_15]
        rw [hmem15.getS_eq hsf_ok.lt_pow64 (fun t ht => by
          simp only [InRange, MulsHdr, RectLayout.slot, RectLayout.tb]; intro h; rcases h with h|h|h
          · omega
          · rcases h with h|h|h|h <;> omega
          · omega)]
        exact getS_of_mem_eq hm14_s _ _
      have hsum_abs : |getS s33 (lay.slot 15) (2 * FP_L_B + 1) + getS s33 (lay.slot 16) (2 * FP_L_B + 1)| ≤
          ((c + 1 : Nat) : Int) * Bmax ^ 2 := by
        rw [hsf_33, hacc, htg_33]
        have hstep_sum : (∑ t ∈ Finset.range c, (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0)) +
            B ⟨ra, hra_lt⟩ ⟨c, hck_lt⟩ * B ⟨rb, hrb_lt⟩ ⟨c, hck_lt⟩ =
            ∑ t ∈ Finset.range (c + 1), (if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0) := by
          rw [Finset.sum_range_succ]; simp [hck_lt]
        rw [hstep_sum]
        calc |∑ t ∈ Finset.range (c + 1), if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0|
            ≤ ∑ t ∈ Finset.range (c + 1), |if ht : t < k then B ⟨ra, hra_lt⟩ ⟨t, ht⟩ * B ⟨rb, hrb_lt⟩ ⟨t, ht⟩ else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ Finset.range (c + 1), Bmax ^ 2 := Finset.sum_le_sum fun t ht => by
              have htk : t < k := by have := Finset.mem_range.mp ht; omega
              simp only [htk, dite_true, abs_mul, sq]
              exact mul_le_mul (hB_bnd _ _) (hB_bnd _ _) (abs_nonneg _) hBmax_nn
          _ = ((c + 1 : Nat) : Int) * Bmax ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hck1 : ((c + 1 : Nat) : Int) * Bmax ^ 2 ≤ (k : Int) * Bmax ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show c + 1 ≤ k by omega)) (sq_nonneg _)
      have hfit := abs_le.mp (hsum_abs.trans (hck1.trans hsum_fit.le))
      have hlt_hi : getS s33 (lay.slot 15) (2 * FP_L_B + 1) + getS s33 (lay.slot 16) (2 * FP_L_B + 1) <
          2 ^ (64 * (2 * FP_L_B + 1) - 1) :=
        lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (hsum_abs.trans hck1) hsum_fit)
      have h34_eq := getS_add_of_bi_add (by omega) hadd34 (by linarith [hfit.1]) hlt_hi
      have h38_34 : getS s38 (lay.slot 15) (2 * FP_L_B + 1) = getS s34 (lay.slot 15) (2 * FP_L_B + 1) := by
        apply getS_congr; intro t ht
        have hne : lay.slot 15 + 8 * t ≠ lay.sb + 232 := by simp only [RectLayout.slot, RectLayout.tb]; omega
        simp only [rdW, MachineState.getMem, hm38]
        have := hfr37 (lay.slot 15 + 8 * t) (by have := hsf_ok.lt_pow64; omega) hne
        simp only [rdW, MachineState.getMem, hm36, hm35] at this ⊢
        exact this
      rw [h38_34, h34_eq, hsf_33, hacc, htg_33, Finset.sum_range_succ]
      simp [hck_lt]
    have hregs38 : RectRegs lay s38 :=
      RectRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr38 r).trans ((hr37 r).trans ((hr36 r hne5).trans (hr35 r hne5)))) hregs34
    have h216_38 : rdW s38 (lay.sb + 216) = BitVec.ofNat 64 (lay.bBase + ra * lay.bStride) := by
      have h15_eq : rdW s15 (lay.sb + 216) = rdW s14 (lay.sb + 216) :=
        hmem15 (lay.sb + 216) (by omega) (by simp only [InRange, MulsHdr, RectLayout.slot, RectLayout.tb]; rintro (h|h|h) <;> omega)
      have h24_eq : rdW s24 (lay.sb + 216) = rdW s23 (lay.sb + 216) :=
        hmem24.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega)
      have h34_eq : rdW s34 (lay.sb + 216) = rdW s33 (lay.sb + 216) :=
        hmem34.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega)
      have h37_eq : rdW s37 (lay.sb + 216) = rdW s36 (lay.sb + 216) := hfr37 (lay.sb + 216) (by omega) (by omega)
      have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
      have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
      rw [rdW_of_mem_eq hm38, h37_eq, rdW_of_mem_eq (hm36.trans hm35),
          h34_eq, rdW_of_mem_eq hm33_24, h24_eq, rdW_of_mem_eq hm23_15, h15_eq, rdW_of_mem_eq hm14_s, h216]
    have h224_38 : rdW s38 (lay.sb + 224) = BitVec.ofNat 64 (lay.bBase + rb * lay.bStride) := by
      have h15_eq : rdW s15 (lay.sb + 224) = rdW s14 (lay.sb + 224) :=
        hmem15 (lay.sb + 224) (by omega) (by simp only [InRange, MulsHdr, RectLayout.slot, RectLayout.tb]; rintro (h|h|h) <;> omega)
      have h24_eq : rdW s24 (lay.sb + 224) = rdW s23 (lay.sb + 224) :=
        hmem24.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega)
      have h34_eq : rdW s34 (lay.sb + 224) = rdW s33 (lay.sb + 224) :=
        hmem34.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega)
      have h37_eq : rdW s37 (lay.sb + 224) = rdW s36 (lay.sb + 224) := hfr37 (lay.sb + 224) (by omega) (by omega)
      have hm23_15 : s23.mem = s15.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans hm16))))))
      have hm33_24 : s33.mem = s24.mem := hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))))))
      rw [rdW_of_mem_eq hm38, h37_eq, rdW_of_mem_eq (hm36.trans hm35),
          h34_eq, rdW_of_mem_eq hm33_24, h24_eq, rdW_of_mem_eq hm23_15, h15_eq, rdW_of_mem_eq hm14_s, h224]
    have h232_38 : rdW s38 (lay.sb + 232) = BitVec.ofNat 64 (c + 1) := by
      rw [rdW_of_mem_eq hm38]; exact hwr37.trans hx5_36
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, haccf⟩ := ih (c + 1) s38 (by omega) hpc38 hregs38 h216_38 h224_38 h232_38
      (fun r j hr hj => by
        rw [hmem_step.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => not_rectGramLoopMod_bAddr lay hr hj ht)]
        exact hB_mem r j hr hj)
      hacc_next
    have hrun_pre := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hrun_mid := (((((((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)
    have hrun_add := ((((((((GuardedRunsLe.of_exact r25).thenDo (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)
    have hrun_tail := (((GuardedRunsLe.of_exact r35).thenDo (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo (GuardedRunsLe.of_exact r38)
    have hmax : max (2 * FP_L_B) (2 * FP_L_B + 1) = 2 * FP_L_B + 1 := by omega
    have hrun_body := (((((hrun_pre.thenDo r15).thenDo hrun_mid).thenDo r24).thenDo hrun_add).thenDo r34).thenDo hrun_tail
    refine ⟨sf, (hrun_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul]; unfold cyFPGramStep; omega) (by rw [hmax, add_mul, one_mul]; unfold cyFPGramStep; omega),
      hpcf, hregsf, hmem_step.trans hmemf, haccf⟩

/-- Full verified `fp_gram_dot` (792..849): writes exact `FP_L_W`-limb signed `rectGramMat B ⟨ra, _⟩ ⟨rb, _⟩`
into `lay.slot 15`, preserving `RectRegs lay` and framing all writes inside `RectGramMod lay`. -/
theorem run_rect_gram_dot {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (B : Fin (k+1) → Fin k → Int)
    {s : State} {ra rb ret : Nat} (hra_lt : ra < k+1) (hrb_lt : rb < k+1)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r : Fin (k+1)) (c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_gram_dot))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 ra)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rb)
    (hregs : RectRegs lay s)
    (hB_mem : ∀ r j (hr : r < k+1) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPGram k) (cyFPGram k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      RectRegs lay sf ∧
      MemExcept s sf (RectGramMod lay) ∧
      getS sf (lay.slot 15) FP_L_W = rectGramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs16w := hhdr.word (show 2 < 32 by decide)
  have hs16r := hhdr.toRead.word (show 2 < 32 by decide)
  have hs216w := hhdr.word (show 27 < 32 by decide)
  have hs224w := hhdr.word (show 28 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have h2LB1_le_W : 2 * FP_L_B + 1 ≤ FP_L_W := by decide
  have hsf_2LB1_ok : BufOk regions (lay.slot 15) (2 * FP_L_B + 1) true :=
    (lay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 2 * FP_L_B + 1) (by omega)
  have hsf_W_ok : BufOk regions (lay.slot 15) FP_L_W true :=
    lay.slot_ok (idx := 15) (w := 1) (by decide)
  -- 792: SD x1, 16(x21)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s)
    (idx := 792) (addr := lay.sb + 16) (by omega) hpc dec_792
    (by rw [hregs.hx21, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    hs16w.1 hs16w.2.1 hs16w.2.2
  -- 793..795: sb+216 := bBase + ra * bStride
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_mul_nat_ex (idx := 793) (rd := .x5)
    (by omega) hpc1 dec_793 ((hr1 .x10).trans hx10) ((hr1 .x27).trans hregs.hx27) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_add_nat_ex (idx := 794) (rd := .x5)
    (by omega) hpc2 dec_794 ((hr2 .x19 (by decide)).trans ((hr1 .x19).trans hregs.hx19)) hx5_2 (by decide)
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
    (idx := 795) (addr := lay.sb + 216) (by omega) hpc3 dec_795
    (by rw [(hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hregs.hx21)),
      show (216 : BitVec 12) = BitVec.ofNat 12 216 from rfl, bv64_add_sext12_nat (by decide)])
    hs216w.1 hs216w.2.1 hs216w.2.2
  -- 796..798: sb+224 := bBase + rb * bStride
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (idx := 796) (rd := .x5)
    (by omega) hpc4 dec_796
    ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11))))
    ((hr4 .x27).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27).trans hregs.hx27)))) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (idx := 797) (rd := .x5)
    (by omega) hpc5 dec_797
    ((hr5 .x19 (by decide)).trans ((hr4 .x19).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19).trans hregs.hx19)))))
    hx5_5 (by decide)
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
    (idx := 798) (addr := lay.sb + 224) (by omega) hpc6 dec_798
    (by rw [(hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21).trans hregs.hx21))))),
      show (224 : BitVec 12) = BitVec.ofNat 12 224 from rfl, bv64_add_sext12_nat (by decide)])
    hs224w.1 hs224w.2.1 hs224w.2.2
  have hregs7 : RectRegs lay s7 :=
    RectRegs.of_calleeSaved (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r).trans ((hr6 r hne5).trans ((hr5 r hne5).trans ((hr4 r).trans ((hr3 r hne5).trans ((hr2 r hne5).trans (hr1 r))))))) hregs
  -- 799..803: bi_zero(slot 15, 2*FP_L_B + 1)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (idx := 799) (rd := .x10) (rd_nat := 15)
    (by omega) hpc7 dec_799 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_mul_nat_ex (idx := 800) (rd := .x10)
    (by omega) hpc8 dec_800 hx10_8 ((hr8 .x18 (by decide)).trans hregs7.hx18) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_add_nat_ex (idx := 801) (rd := .x10)
    (by omega) hpc9 dec_801 ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans hregs7.hx22)) hx10_9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_li_nat_ex (idx := 802) (rd := .x11) (rd_nat := 2 * FP_L_B + 1)
    (by omega) hpc10 dec_802 (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
    (idx := 803) (target := 91) (rd := .x1) (by omega) hpc11 dec_803
    (pc_jal_bwd (idx := 803) (off := 2094304) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
  obtain ⟨s13, r13, hpc13, hreg13, hmem13, hzero13⟩ := run_bi_zero (regions := regions) (s := s12)
    (dst := lay.slot 15) (L := 2 * FP_L_B + 1) (ret := 804)
    hsf_2LB1_ok (by decide) (by omega) hpc12 hx1_12
    ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10))
    ((hr12 .x11 (by decide)).trans hx11_11)
  have hregs13 : RectRegs lay s13 :=
    RectRegs.of_leaf hreg13
      (RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 r hne.2.2).trans ((hr11 r hne.2.1).trans ((hr10 r hne.1).trans ((hr9 r hne.1).trans (hr8 r hne.1))))) hregs7)
  -- 804..805: sb+232 := 0
  obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_li_nat_ex (idx := 804) (rd := .x5) (rd_nat := 0)
    (by omega) hpc13 dec_804 (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14)
    (idx := 805) (addr := lay.sb + 232) (by omega) hpc14 dec_805
    (by rw [(hr14 .x21 (by decide)).trans hregs13.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs15 : RectRegs lay s15 :=
    RectRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr15 r).trans (hr14 r hne5)) hregs13
  have hm12_7 : s12.mem = s7.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))
  have hmem_pre : MemExcept s s15 (RectGramMod lay) := by
    have h1 : MemExcept s s1 (RectGramMod lay) := fun a halt hnot => hfr1 a halt (fun heq => hnot (by subst heq; left; rfl))
    have h4 : MemExcept s3 s4 (RectGramMod lay) := fun a halt hnot => hfr4 a halt (fun heq => hnot (by subst heq; right; left; rfl))
    have h7 : MemExcept s6 s7 (RectGramMod lay) := fun a halt hnot => hfr7 a halt (fun heq => hnot (by subst heq; right; right; left; rfl))
    have h13 : MemExcept s12 s13 (RectGramMod lay) := (MemExcept.of_memOnlyIn_range hmem13).mono fun a ha => by
      simp only [RectGramMod, RectGramLoopMod, InRange, RectLayout.slot, RectLayout.tb] at ha ⊢; right; right; right; right; right; right; omega
    have h15 : MemExcept s14 s15 (RectGramMod lay) := fun a halt hnot => hfr15 a halt (fun heq => hnot (by subst heq; right; right; right; left; rfl))
    exact (((h1.trans ((MemExcept.of_mem_eq (hm3.trans hm2) _).trans h4)).trans
      ((MemExcept.of_mem_eq (hm6.trans hm5) _).trans h7)).trans
      ((MemExcept.of_mem_eq hm12_7 _).trans h13)).trans ((MemExcept.of_mem_eq hm14 _).trans h15)
  have h16_15 : rdW s15 (lay.sb + 16) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr15 (lay.sb + 16) (by omega) (by omega), rdW_of_mem_eq hm14,
        hmem13.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega),
        rdW_of_mem_eq hm12_7, hfr7 (lay.sb + 16) (by omega) (by omega), rdW_of_mem_eq (hm6.trans hm5),
        hfr4 (lay.sb + 16) (by omega) (by omega), rdW_of_mem_eq (hm3.trans hm2), hwr1, hra]
  have h216_15 : rdW s15 (lay.sb + 216) = BitVec.ofNat 64 (lay.bBase + ra * lay.bStride) := by
    rw [hfr15 (lay.sb + 216) (by omega) (by omega), rdW_of_mem_eq hm14,
        hmem13.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega),
        rdW_of_mem_eq hm12_7, hfr7 (lay.sb + 216) (by omega) (by omega), rdW_of_mem_eq (hm6.trans hm5), hwr4, hx5_3]
  have h224_15 : rdW s15 (lay.sb + 224) = BitVec.ofNat 64 (lay.bBase + rb * lay.bStride) := by
    rw [hfr15 (lay.sb + 224) (by omega) (by omega), rdW_of_mem_eq hm14,
        hmem13.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega),
        rdW_of_mem_eq hm12_7, hwr7, hx5_6]
  have hacc0 : getS s15 (lay.slot 15) (2 * FP_L_B + 1) = 0 := by
    have h15_13 : getS s15 (lay.slot 15) (2 * FP_L_B + 1) = getS s13 (lay.slot 15) (2 * FP_L_B + 1) := by
      apply getS_congr; intro t ht
      have := hfr15 (lay.slot 15 + 8 * t) (by have := hsf_2LB1_ok.lt_pow64; omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega)
      simp only [rdW, MachineState.getMem, hm14] at this ⊢; exact this
    rw [h15_13]; unfold getS; rw [hzero13]; simp
  -- Run rect_fg_lp_loop!
  obtain ⟨s16, r16, hpc16, hregs16, hmem16, hgram16⟩ :=
    rect_fg_lp_loop lay B hra_lt hrb_lt hBmax_nn hB_bnd hsum_fit k 0 s15 (by omega) hpc15 hregs15
      h216_15 h224_15 (hwr15.trans hx5_14)
      (fun r j hr hj => by rw [hmem_pre.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => not_rectGramMod_bAddr lay hr hj ht)]; exact hB_mem r j hr hj)
      (by simpa using hacc0)
  -- 841..847: bi_sext(slot 15, slot 15, 2*FP_L_B + 1, FP_L_W)
  obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_li_nat_ex (idx := 841) (rd := .x10) (rd_nat := 15)
    (by omega) hpc16 dec_841 (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_mul_nat_ex (idx := 842) (rd := .x10)
    (by omega) hpc17 dec_842 hx10_17 ((hr17 .x18 (by decide)).trans hregs16.hx18) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_add_nat_ex (idx := 843) (rd := .x10)
    (by omega) hpc18 dec_843 ((hr18 .x22 (by decide)).trans ((hr17 .x22 (by decide)).trans hregs16.hx22)) hx10_18 (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 844) (rd := .x11) (off := 0)
    (by omega) hpc19 dec_844 hx10_19 (by decide) (by decide) (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_li_nat_ex (idx := 845) (rd := .x12) (rd_nat := 2 * FP_L_B + 1)
    (by omega) hpc20 dec_845 (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_addi_nat_ex (idx := 846) (rd := .x13) (off := 0)
    (by omega) hpc21 dec_846
    ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hregs16.hx9)))))
    (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (regions := regions) (s := s22)
    (idx := 847) (target := 773) (rd := .x1) (by omega) hpc22 dec_847
    (pc_jal_bwd (idx := 847) (off := 2096856) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
  obtain ⟨s24, r24, hpc24, hreg24, hmem24, _, hsext24, _⟩ := run_bi_sext (regions := regions) (s := s23)
    (dst := lay.slot 15) (src := lay.slot 15) (Ls := 2 * FP_L_B + 1) (Ld := FP_L_W) (ret := 848)
    hsf_W_ok hsf_2LB1_ok.toRead (Or.inl rfl) (by omega) (by decide) (by decide) (by decide) (by omega)
    hpc23 hx1_23
    ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19))))
    (((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_20))).trans (by simp [RectLayout.slot]))
    ((hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans hx12_21))
    ((hr23 .x13 (by decide)).trans (by simpa using hx13_22))
  have hregs24 : RectRegs lay s24 :=
    RectRegs.of_leaf hreg24
      (RectRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr23 r hne.2.2.2.2).trans ((hr22 r hne.2.2.2.1).trans ((hr21 r hne.2.2.1).trans ((hr20 r hne.2.1).trans ((hr19 r hne.1).trans ((hr18 r hne.1).trans (hr17 r hne.1))))))) hregs16)
  -- 848..849: LD x1, 16(x21); RET
  obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_ld_ex (regions := regions) (s := s24)
    (idx := 848) (addr := lay.sb + 16) (by omega) hpc24 dec_848
    (by rw [hregs24.hx21, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    hs16r.1 hs16r.2.1 hs16r.2.2 (by decide)
  have hm23_16 : s23.mem = s16.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))))
  have h16_24 : rdW s24 (lay.sb + 16) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem24.rdW_eq (by omega) (by simp only [RectLayout.slot, RectLayout.tb]; omega),
        rdW_of_mem_eq hm23_16,
        hmem16 (lay.sb + 16) (by omega) (not_rectGramLoopMod_sb16 lay), h16_15]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s25)
    (idx := 849) (target := ret) (by omega) hpc25 dec_849 (hx1_25.trans h16_24) hret
  have hregs_f : RectRegs lay sf :=
    RectRegs.of_sregs (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans (hr25 r hne1)) hregs24
  have hmem_all : MemExcept s sf (RectGramMod lay) := by
    have h16m : MemExcept s15 s16 (RectGramMod lay) := hmem16.mono fun _ ha => Or.inr ha
    have h24 : MemExcept s23 s24 (RectGramMod lay) := (MemExcept.of_memOnlyIn_range hmem24).mono fun a ha => by
      simp only [RectGramMod, RectGramLoopMod, InRange, RectLayout.slot, RectLayout.tb] at ha ⊢; right; right; right; right; right; right; omega
    exact ((hmem_pre.trans h16m).trans ((MemExcept.of_mem_eq hm23_16 _).trans h24)).trans (MemExcept.of_mem_eq (hmf.trans hm25) _)
  have hgram_f : getS sf (lay.slot 15) FP_L_W = rectGramMat B ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ := by
    rw [getS_of_mem_eq (hmf.trans hm25), hsext24 h2LB1_le_W, getS_of_mem_eq hm23_16, hgram16]
  have hrun_1 := (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
  have hrun_17_23 := ((((((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)
  have hrun_2 := (((((hrun_1.thenDo r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16).thenDo hrun_17_23).thenDo r24
  have hrun_all := (hrun_2.thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact rf)
  have hmax : max (2 * FP_L_B + 1) FP_L_W = FP_L_W := Nat.max_eq_right h2LB1_le_W
  exact ⟨sf, hrun_all.mono (by rw [hmax]; unfold cyFPGram cyFPGramStep; omega) (by rw [hmax]; unfold cyFPGram cyFPGramStep; omega),
    hpcf, hregs_f, hmem_all, hgram_f⟩

#print axioms run_rect_gram_dot
end HermiteSVP.Gen
