import Submission.GenFPSlideRunP1

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.Bkz.SlideDualCutTree
open HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.Gen.FPSlideDualCut106 HermiteSVP.Gen.FPSlideDualCut128 HermiteSVP.Gen.FPSlideDualCut137

-- =====================================================================
-- 4. Parameterized Generic Frame Engine (`ChildRunner` & `run_sd_frame`)
-- =====================================================================
/-- Verified Phase 2 loop (`lbl_sd_p2_lp = 2523..2547`): runs child calls for `i = rem + 1` down to `2`. -/
theorem run_sd_p2_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {mCap sp ret mode base stop b1 cut rep q1 q2 cySmall cyMid cyLarge dropIn childCleanNum : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1) (hq1_lo : 2 ≤ q1) (hq12 : q1 ≤ q2) (hq2_lt : q2 < b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ 2 * b1) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hcut : cut = if mode = 0 then base + b1 else stop - b1)
    (hdropIn_pos : 0 < dropIn) (hclean_ge : 9529 ≤ childCleanNum)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 mCap mode b1 sp q1 q2 cySmall cyMid cyLarge dropIn childCleanNum) :
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem + 1 ≤ b1 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (rem + 1) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (mode = 0 → PrimalCleanFP childCleanNum 10000 R base cut ∧
        (∀ r, b1 < r → r < stop - base → DualCleanFP childCleanNum 10000 R cut (base + r + 1)) ∧
        (∀ r, rem + 1 < r → r ≤ b1 → DualCleanFP childCleanNum 10000 R (base + 1) (base + r + 1))) →
      (mode = 1 → DualCleanFP childCleanNum 10000 R cut stop ∧
        (∀ r, b1 < r → r < stop - base → PrimalCleanFP childCleanNum 10000 R (stop - 1 - r) cut) ∧
        (∀ r, rem + 1 < r → r ≤ b1 → PrimalCleanFP childCleanNum 10000 R (stop - 1 - r) (stop - 1))) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (32 + cyLoopSplit3 rem q1 q2 cySmall cyMid cyLarge) (32 + cyLoopSplit3 rem q1 q2 cySmall cyMid cyLarge) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay dropIn 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
              (dropIn : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) ∧
            rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 ∧
            (mode = 0 → PrimalCleanFP childCleanNum 10000 Rf base cut ∧
              ∀ r, 2 ≤ r → r < stop - base → DualCleanFP childCleanNum 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
            (mode = 1 → DualCleanFP childCleanNum 10000 Rf cut stop ∧
              ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP childCleanNum 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha56] at hf_56w hf_56r; rw [ha64] at hf_64r
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hle hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3171) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3171
      (pc_jal_bwd (idx := 3171) (off := 2092148) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3172) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3172
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 3173) (rd := .x29) (rd_nat := 2) (by omega) hpc2 dec_3173 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (regions := regions) (idx := 3174) (target := lbl_sd_p3) (by omega) hpc3 dec_3174
      (Or.inl ⟨by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, hx29_3]; decide,
        pc_branch_fwd (idx := 3174) (off := 88) (target := 3196) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    refine ⟨s4, R, MU, D,
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by simp [cyLoopSplit3]) (by simp [cyLoopSplit3]),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s, hhdr.of_mem_eq hm4_s,
      MemExcept.of_mem_eq hm4_s _, hlat, hinv,
      fun _ _ => ⟨fun h => (rdW_of_mem_eq hm4_s _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm4_s _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩,
      fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      Or.inr ⟨hpc4, (rdW_of_mem_eq hm4_s _).trans hdir0, ?_, ?_⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
    · intro hm0; obtain ⟨hp0, hp1, hp2⟩ := hcl0 hm0
      refine ⟨hp0, fun r hr2 hrlt => ?_⟩
      by_cases hrb : r ≤ b1
      · simp only [hrb, ↓reduceIte]; exact hp2 r (by omega) hrb
      · simp only [hrb, ↓reduceIte]; rw [show base + b1 = cut by subst hm0; simp [hcut]]; exact hp1 r (by omega) hrlt
    · intro hm1; obtain ⟨hd0, hp1, hp2⟩ := hcl1 hm1
      refine ⟨hd0, fun u hu2 hult => ?_⟩
      by_cases hub : u ≤ b1
      · simp only [hub, ↓reduceIte]; exact hp2 u (by omega) hub
      · simp only [hub, ↓reduceIte]; rw [show stop - b1 = cut by subst hm1; simp [hcut]]; exact hp1 u (by omega) hult
  | succ rem' ih =>
    intro R MU D s hle hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    let i := rem' + 2
    have hi_ge2 : 2 ≤ i := by dsimp [i]; omega
    have hi_le : i ≤ b1 := by dsimp [i]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3171) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3171
      (pc_jal_bwd (idx := 3171) (off := 2092148) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3172) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3172
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 3173) (rd := .x29) (rd_nat := 2) (by omega) hpc2 dec_3173 (by decide) (by decide) (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 i := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (regions := regions) (idx := 3174) (target := 3175) (by omega) hpc3 dec_3174
      (Or.inr ⟨by rw [hx28_3, hx29_3]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mp hlt; omega, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 3175) (addr := dlay.frameAddr sp + 8) (by omega) hpc4 dec_3175
      (by rw [(hr4 .x6).trans hx6_3, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx7_5v : s5.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hmode]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.1).trans ((hr4 r).trans ((hr3 r hne.2.2).trans (hr2 r hne.2.1)))) hregs1
    -- Branch to setup child args `(cmode, ca, cstop)` reaching `lbl_sd_p2_call (2539)`
    let cmode : Nat := if mode = 0 then 1 else 0
    let ca : Nat := if mode = 0 then base + 1 else stop - 1 - i
    let cstop : Nat := if mode = 0 then base + i + 1 else stop - 1
    have hsetup : ∃ s11 : State, GuardedRunsLe regions s5 s11 8 8 ∧
        s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_call) ∧ s11.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s11 ∧
        s11.getReg .x10 = BitVec.ofNat 64 cmode ∧
        s11.getReg .x11 = BitVec.ofNat 64 ca ∧
        s11.getReg .x12 = BitVec.ofNat 64 cstop := by
      rcases hmode with rfl | rfl
      · -- mode = 0: 2528 not taken -> 2529..2534 -> 2539
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3176) (target := 3177) (by omega) hpc5 dec_3176
          (Or.inr ⟨by rw [hx7_5v, getReg_x0], rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3177) (rd := .x10) (rd_nat := 1) (by omega) hpct6 dec_3177 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3178) (addr := dlay.frameAddr sp + 16) (by omega) hpct7 dec_3178
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
          hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        have hx11_8v : t8.getReg .x11 = BitVec.ofNat 64 base := by rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hbase]
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_add_nat_ex (regions := regions) (idx := 3179) (by omega) hpct8 dec_3179 hx11_8v
          ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5))) (by decide)
        obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_addi_nat_ex (regions := regions) (idx := 3180) (rd := .x12) (off := 1) (by omega) hpct9 dec_3180 hx12_9 (by decide) (by decide) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx11_11, hrt11⟩ := step_addi_nat_ex (regions := regions) (idx := 3181) (rd := .x11) (off := 1) (by omega) hpct10 dec_3181
          ((hrt10 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans hx11_8v)) (by decide) (by decide) (by decide)
        obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ := step_j_ex (regions := regions) (idx := 3182) (target := lbl_sd_p2_call) (by omega) hpct11 dec_3182
          (pc_jal_fwd (idx := 3182) (off := 20) (target := 3187) (by decide) (by omega))
        have hregs12 : FPRegs dlay.toFPLayout t12 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt12 r).trans ((hrt11 r hne.2.1).trans ((hrt10 r hne.2.2).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r))))))) hregs5
        exact ⟨t12, (((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).thenDo
          (GuardedRunsLe.of_exact rt12)).mono (by omega) (by omega),
          hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))))), hregs12,
          (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)))),
          (hrt12 .x11).trans hx11_11,
          (hrt12 .x12).trans ((hrt11 .x12 (by decide)).trans hx12_10)⟩
      · -- mode = 1: 2528 taken -> 2535..2538 -> 2539
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3176) (target := lbl_sd_p2_dual) (by omega) hpc5 dec_3176
          (Or.inl ⟨by rw [hx7_5v, getReg_x0]; decide, pc_branch_fwd (idx := 3176) (off := 28) (target := 3183) (by decide) (by omega)⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3183) (rd := .x10) (rd_nat := 0) (by omega) hpct6 dec_3183 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx12_8, hrt8⟩ := step_ld_ex (idx := 3184) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3184
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3185) (a := stop) (off := 1) (by omega) hpct8 dec_3185
          (by rw [hx12_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hstop]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        obtain ⟨t10, rt10, hpct10, hmt10, hx11_10, hrt10⟩ := step_sub_nat_ex (regions := regions) (idx := 3186) (by omega) hpct9 dec_3186 hx12_9
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        have hregs10 : FPRegs dlay.toFPLayout t10 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt10 r hne.2.1).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.2).trans ((hrt7 r hne.1).trans (hrt6 r))))) hregs5
        exact ⟨t10, (((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).mono (by omega) (by omega),
          hpct10, hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))), hregs10,
          (hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)),
          hx11_10, (hrt10 .x12 (by decide)).trans hx12_9⟩
    obtain ⟨s11, r_setup, hpc11, hm11_5, hregs11, hx10_11, hx11_11, hx12_11⟩ := hsetup
    have hm11_s : s11.mem = s.mem := hm11_5.trans hm5_s
    -- 2539: ADDI x13, x0, 1; 2540: JAL x1, lbl_fp_slide_run (ret = 2541)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 3187) (rd := .x13) (rd_nat := 1) (by omega) hpc11 dec_3187 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 3188) (target := lbl_fp_slide_run) (by omega) hpc12 dec_3188
      (pc_jal_bwd (idx := 3188) (off := 2096800) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans (hr12 r hne.2)) hregs11
    have hdisj_c : StackDisjoint cmode ca cstop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
            · left; omega
            · right; left; omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · by_cases heq : i = b1
              · right; right; omega
              · right; left; omega
            · by_cases heq : i = b1
              · right; right; omega
              · left; omega)
    obtain ⟨s14, R1, MU1, D1, r14, hpc14, hregs14, hst14, hstk14, hmem14, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB14, hD14, hMU14⟩ :=
      hchild R MU D (cmode := cmode) (ca := ca) (cstop := cstop) (cret := 3189) (frs := frs')
        (by dsimp [cmode]; split_ifs <;> simp)
        (fun hcm => by dsimp [cmode] at hcm; rcases hmode with rfl | rfl <;> simp at hcm)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by omega) hdisj_c hlat hinv hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))
        ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
        ((hr13 .x13 (by decide)).trans hx13_12) hregs13
        (sdStatic_of_mem_eq hst hm13_s) (hasSDStack_of_mem_eq hstk hm13_s)
        (fun hsp0 => by subst hsp0; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun hsp1 => by subst hsp1; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun hsp2 => by subst hsp2; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun r c hr hc => by rw [getS_of_mem_eq hm13_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm13_s]; exact hD j hj)
        (fun r j hr hrj => by rw [getS_of_mem_eq hm13_s]; exact hMU r j hr hrj)
    have hmem_s_14 : MemExcept s s14 (SlideRunMod dlay (sp + 1)) := (MemExcept.of_mem_eq hm13_s _).trans hmem14
    have hhdr14 : FrameHdr dlay sp ret mode base stop b1 cut rep s14 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr hmem_s_14
    have h56_14 : rdW s14 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 i :=
      (hmem_s_14 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay (by omega) (by omega) (by decide))).trans (by simpa [i] using h56)
    -- 2541..2543: check dirty
    obtain ⟨s15, r15, hpc15, hm15, hregs15, _, hx6_15, _⟩ := call_load_fp dlay (idx := 3189) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc14 dec_3189
      (pc_jal_bwd (idx := 3189) (off := 2092076) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs14 hstk14.hsp_w
    have hx6_15v : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_15
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 3190) (addr := dlay.frameDirty sp) (by omega) hpc15 dec_3190
      (by rw [hx6_15v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr =>
      hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs15
    have hdt_s_14 : DirtyTrack dlay dropIn 1000 (sp + 1) frs' R R1 s s14 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm13_s _) hdt1
    have hdt_s_14_p : DirtyTrack dlay dropIn 1000 sp frs R R1 s s14 := fun sl hsl => by
      have h := hdt_s_14 sl (by omega); rwa [hfrs_lt sl hsl] at h
    have hcut_le : cut ≤ k := by
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hcase =>
      hbD1 m hm (by
        dsimp [cmode, ca, cstop]
        rcases hmode with rfl | rfl <;> rcases hcase with h | h | h | h <;>
          simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · by_cases heq : i = b1
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · by_cases heq : i = b1
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega)))
    have hdir_br := dirty_branch_of_track hdropIn_pos hinv.hdet hinv1.hdet hsp (by omega) hcut_le hstop hfrs_sp hdir0 hdt_s_14
      (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    have hcsize : cstop - ca = rem' + 2 := by
      dsimp [ca, cstop, i]
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hrun_step : GuardedRunsLe regions s s16 (69 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge)
        (69 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge) := by
      rw [hcsize] at r14
      have h1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_setup).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
      exact ((h1.thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
    by_cases hdz : rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- Clean (`dirty = 0`): decrement `fp[56]`, loop back to `2523`, apply `ih`!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3191) (target := 3192) (by omega) hpc16 dec_3191
        (Or.inr ⟨by rw [hx7_16, rdW_of_mem_eq hm15, hdz, getReg_x0], rfl⟩)
      have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr17 .x6).trans ((hr16 .x6 (by decide)).trans hx6_15v)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 3192) (addr := dlay.frameAddr sp + 56) (by omega) hpc17 dec_3192
        (by rw [hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3193) (a := i) (off := 1) (by omega) hpc18 dec_3193
        (by rw [hx28_18, rdW_of_mem_eq (hm17.trans hm16_14), h56_14]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 3194) (addr := dlay.frameAddr sp + 56) (by omega) hpc19 dec_3194
        (by rw [hr19 .x6 (by decide), hr18 .x6 (by decide), hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (idx := 3195) (target := lbl_sd_p2_lp) (by omega) hpc20 dec_3195
        (pc_jal_bwd (idx := 3195) (off := 2097056) (target := 3171) (by decide) (by decide) (by omega) (by omega))
      have hm19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans hm16_14))
      have hmem_14_21 : MemExcept s14 s21 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [rdW_of_mem_eq hm21, hsd20_ne a ha hne, rdW_of_mem_eq hm19_14]
      have hmem_s_21 : MemExcept s s21 (SlideRunMod dlay sp) :=
        (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans
          (hmem_14_21.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))
      have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans ((hr18 r hne).trans (hr17 r))))) hregs16
      have hst21 : SDStatic dlay s21 := sdStatic_of_loopMod hst14 (hmem_14_21.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk21 : HasSDStack dlay (sp + 1) frs' s21 := by
        have hkeep : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s21 a = rdW s14 a := fun a hne ha => hmem_14_21 a ha hne
        exact ⟨hstk14.hsp_le,
          (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk14.hsp_w,
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hbase sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hstop sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hcut sl hsl)⟩
      have hhdr21 : FrameHdr dlay sp ret mode base stop b1 cut rep s21 := by
        have hkeep : ∀ off < 56, rdW s21 (dlay.frameAddr sp + off) = rdW s14 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_14_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hkeep 0 (by decide)).trans hhdr14.hret, (hkeep 8 (by decide)).trans hhdr14.hmode,
               (hkeep 16 (by decide)).trans hhdr14.hbase, (hkeep 24 (by decide)).trans hhdr14.hstop,
               (hkeep 32 (by decide)).trans hhdr14.hb1, (hkeep 40 (by decide)).trans hhdr14.hcut,
               (hkeep 48 (by decide)).trans hhdr14.hrep⟩
      have hdir21 : rdW s21 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz
      -- Domino preservation for P0, P1, AND earlier P2!
      obtain ⟨⟨_, hspB⟩, ⟨_, hspC⟩, ⟨_, hspS⟩⟩ := hdir_br.1 hdz
      have hcl0_next : mode = 0 → PrimalCleanFP childCleanNum 10000 R1 base cut ∧
          (∀ r, b1 < r → r < stop - base → DualCleanFP childCleanNum 10000 R1 cut (base + r + 1)) ∧
          (∀ r, rem' + 1 < r → r ≤ b1 → DualCleanFP childCleanNum 10000 R1 (base + 1) (base + r + 1)) := fun hm0 => by
        subst hm0; obtain ⟨hp0, hp1, hp2⟩ := hcl0 rfl
        have hcut0 : cut = base + b1 := by simp [hcut]
        -- 1. P0 primal domino gives BOTH P0 preservation AND PrefixSpanEqB at `base + 1`!
        have hp0_dom := fp_primal_domino_step_ge hclean_ge hinv.hdet hinv1.hdet (by omega) (by omega) hspB hspC hp0
          (hsod1 (base + 1) (by omega) (Or.inl (by simp only [ca, ↓reduceIte]; omega)))
        -- 2. P1 downward dual domino gives BOTH P1 preservation AND PrefixSpanEqB at `cut + 1`!
        have hp1_dom := fp_dual_domino_down_ge hclean_ge hinv.hdet hinv1.hdet (lo := cut) (rLo := cut + 1) (rHi := stop)
          (by omega) (by omega) hstop hspC hspS
          (fun m hm1 hm2 => by
            have := hp1 (m - base) (by omega) (by omega)
            simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
          (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; dsimp [i]; omega)))
        have hspC1 : PrefixSpanEqB R R1 (cut + 1) (by omega) := hp1_dom.1 (cut + 1) le_rfl (by omega)
        refine ⟨hp0_dom.2, fun r hr1 hr2 => hp1_dom.2 (base + r) (by omega) (by omega), fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, ↓reduceIte] using hcl1_1 rfl
        · -- `i < r ≤ b1`, so `i < b1` and `base + i + 1 < cut + 1`!
          have hp2_dom := fp_dual_domino_down_ge hclean_ge hinv.hdet hinv1.hdet (lo := base + 1) (rLo := base + i + 1) (rHi := cut + 1)
            (by omega) (by dsimp [i] at hr1 hri ⊢; omega) (by omega) hp0_dom.1.2 hspC1
            (fun m hm1 hm2 => by
              have := hp2 (m - base) (by dsimp [i] at hm1 ⊢; omega) (by omega)
              simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
            (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; omega)))
          exact hp2_dom.2 (base + r) (by dsimp [i] at hr1 hri ⊢; omega) (by omega)
      have hcl1_next : mode = 1 → DualCleanFP childCleanNum 10000 R1 cut stop ∧
          (∀ r, b1 < r → r < stop - base → PrimalCleanFP childCleanNum 10000 R1 (stop - 1 - r) cut) ∧
          (∀ r, rem' + 1 < r → r ≤ b1 → PrimalCleanFP childCleanNum 10000 R1 (stop - 1 - r) (stop - 1)) := fun hm1 => by
        subst hm1; obtain ⟨hd0, hp1, hp2⟩ := hcl1 rfl
        have hcut1 : cut = stop - b1 := by simp [hcut]
        -- 1. D0 dual domino gives BOTH D0 preservation AND PrefixSpanEqB at `stop - 1`!
        have hd0_dom := fp_dual_domino_step_ge hclean_ge hinv.hdet hinv1.hdet (by omega) hstop hspC hspS hd0
          (hsod1 (stop - 1) (by omega) (Or.inr (by simp only [cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
        -- 2. P1 upward primal domino gives BOTH P1 preservation AND PrefixSpanEqB at `cut - 1`!
        have hp1_dom := fp_primal_domino_up_ge hclean_ge hinv.hdet hinv1.hdet (rLo := base) (rHi := cut - 1) (hi := cut)
          (by omega) (by omega) (by omega) hspB hspC
          (fun m hm1 hm2 => by
            have := hp1 (stop - 1 - m) (by omega) (by omega)
            simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
          (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; dsimp [i]; omega)))
        have hspCm1 : PrefixSpanEqB R R1 (cut - 1) (by omega) := hp1_dom.1 (cut - 1) (by omega) le_rfl
        refine ⟨hd0_dom.2, fun r hr1 hr2 => hp1_dom.2 (stop - 1 - r) (by omega) (by omega), fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl0_1 rfl
        · have hp2_dom := fp_primal_domino_up_ge hclean_ge hinv.hdet hinv1.hdet (rLo := cut - 1) (rHi := stop - 1 - i) (hi := stop - 1)
            (by dsimp [i] at hr1 hri ⊢; omega) (by omega) (by omega) hspCm1 hd0_dom.1.2
            (fun m hm1 hm2 => by
              have := hp2 (stop - 1 - m) (by dsimp [i] at hm2 ⊢; omega) (by omega)
              simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
            (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
          exact hp2_dom.2 (stop - 1 - r) (by omega) (by dsimp [i] at hr1 hri ⊢; omega)
      have h56_21 : rdW s21 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (rem' + 1) := by
        have hsub : i - 1 = rem' + 1 := rfl
        rw [rdW_of_mem_eq hm21, hsd20_eq, hx28_19, hsub]
      obtain ⟨sf, Rf, MUf, Df, rf, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, houtf, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s21 (by omega) hlat1 hinv1 hpc21 hregs21 hst21 hstk21 hhdr21 h56_21 hdir21 hcl0_next hcl1_next
          (fun r c hr hc => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB14 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD14 j hj))
          (fun r j hr hrj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.muAddr_ok hr hrj).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hr hrj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU14 r j hr hrj))
      have hdt_s_21 : DirtyTrack dlay dropIn 1000 sp frs R R1 s s21 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun sl hsl => by
          have hne : dlay.frameDirty sl.val ≠ dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
          have heq := hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hiter := (((((hrun_step.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).mono
        (by omega : _ ≤ 75 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge)
        (by omega : _ ≤ 75 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge)
      have hcy_all : (75 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge) + (32 + cyLoopSplit3 rem' q1 q2 cySmall cyMid cyLarge) ≤
          32 + cyLoopSplit3 (rem' + 1) q1 q2 cySmall cyMid cyLarge := by
        have hs := cyLoopSplit3_succ rem' q1 q2 cySmall cyMid cyLarge hq1_lo hq12; omega
      refine ⟨sf, Rf, MUf, Df, (hiter.thenDo rf).mono hcy_all hcy_all, hregsf, hstf, hstkf, hhdrf, hmem_s_21.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdt_s_21 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1_all m hm hc), ?_, hBf, hDf, hMUf⟩
      rcases houtf with ⟨hpc_r, hdrop_f⟩ | hdone
      · left; refine ⟨hpc_r, ?_⟩
        have hb1 := hbD1_all base (by omega) (Or.inl le_rfl)
        have hc1 := hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
        have hs1 := hbD1_all stop hstop (Or.inr (Or.inl le_rfl))
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul hb1 hc1 (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            hs1 (bD_gram_pos R1 hinv1.hdet hstop).le (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        have hmul := mul_le_mul_of_nonneg_left hprod1 (by omega : (0 : Int) ≤ (dropIn : Int))
        linarith
      · exact Or.inr hdone
    · -- Dirty (`dirty ≠ 0`): 2543 taken -> `lbl_sd_frame_start (2477)`
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3191) (target := lbl_sd_frame_start) (by omega) hpc16 dec_3191
        (Or.inl ⟨by rw [hx7_16, rdW_of_mem_eq hm15, getReg_x0]; exact hdz,
          pc_branch_bwd (idx := 3191) (off := 7928) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm17_14 : s17.mem = s14.mem := hm17.trans hm16_14
      have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r _ => hr17 r) hregs16
      have hcy_d : (69 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge) + 1 ≤ 32 + cyLoopSplit3 (rem' + 1) q1 q2 cySmall cyMid cyLarge := by
        have h1 := cyLoopSplit3_single_le rem' q1 q2 cySmall cyMid cyLarge hq1_lo hq12; omega
      exact ⟨s17, R1, MU1, D1, (hrun_step.thenDo (GuardedRunsLe.of_exact r17)).mono hcy_d hcy_d,
        hregs17, sdStatic_of_mem_eq hst14 hm17_14, hasSDStack_of_mem_eq hstk14 hm17_14,
        hhdr14.of_mem_eq hm17_14, (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans (MemExcept.of_mem_eq hm17_14 _),
        hlat1, hinv1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm17_14 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm17_14 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega),
        hbD1_all, Or.inl ⟨hpc17, hdir_br.2 hdz⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm17_14]; exact hB14 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm17_14]; exact hD14 j hj,
        fun r j hr hrj => by rw [getS_of_mem_eq hm17_14]; exact hMU14 r j hr hrj⟩


end HermiteSVP.Gen
