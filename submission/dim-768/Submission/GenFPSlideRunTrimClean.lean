import Submission.GenFPSlideRunP2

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
/-- Verified Frame Pop (`lbl_sd_pop = 2668..2673`). -/
theorem run_sd_pop {regions : MemoryRegions} {k inL outL sp ret mode base stop b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs frs' : Fin 3 → SDBoundaries} {s : State}
    (hsp : sp < 3) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop))
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay (sp + 1) frs' s)
    (hhdr : FrameHdr dlay sp ret mode base stop b1 cut rep s) :
    ∃ sf : State, GuardedRunsLe regions s sf 30 30 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay sp frs sf ∧
      MemExcept s sf (fun a => a = dlay.db + 192) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb24w := dlay.dbHdr_ok.word (show 24 < 62 by decide)
  have hdb24r := dlay.dbHdr_ok.toRead.word (show 24 < 62 by decide)
  have hf_0r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 0 < 62 by omega)
  have ha0 : dlay.db + 8 * (32 + 10 * sp + 0) = dlay.frameAddr sp + 0 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha0] at hf_0r
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hx6_1, _⟩ := call_load_fp dlay (idx := 3317) (sp := sp + 1)
    (by omega) (by omega) (by omega) hpc dec_3317
    (pc_jal_bwd (idx := 3317) (off := 2091564) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
  have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
  obtain ⟨s2, r2, hpc2, hm2, hx1_2, hr2⟩ := step_ld_ex (idx := 3318) (addr := dlay.frameAddr sp + 0) (by omega) hpc1 dec_3318
    (by rw [hx6_1v, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]) hf_0r.1 hf_0r.2.1 hf_0r.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 3319) (addr := dlay.db + 192) (by omega) hpc2 dec_3319
    (by rw [hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3320) (a := sp + 1) (off := 1) (by omega) hpc3 dec_3320
    (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hstk.hsp_w]) (by decide) rfl (by decide) (by decide) (by omega) (by omega)
  obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3321) (addr := dlay.db + 192) (by omega) hpc4 dec_3321
    (by rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24w.1 hdb24w.2.1 hdb24w.2.2
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_ret_ex (regions := regions) (idx := 3322) (target := ret) (by omega) hpc5 dec_3322
    (by rw [hr5 .x1, hr4 .x1 (by decide), hr3 .x1 (by decide), hx1_2, rdW_of_mem_eq hm1, hhdr.hret]) hret
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hmem_s_6 : MemExcept s s6 (fun a => a = dlay.db + 192) := fun a ha hne => by
    rw [rdW_of_mem_eq hm6, hsd5_ne a ha hne, rdW_of_mem_eq hm4_s]
  have hregs6 : FPRegs dlay.toFPLayout s6 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 r).trans ((hr5 r).trans ((hr4 r hne.2).trans ((hr3 r hne.2).trans (hr2 r hne.1))))) hregs1
  have hstk6 : HasSDStack dlay sp frs s6 := by
    refine ⟨by omega, by rw [rdW_of_mem_eq hm6, hsd5_eq, hx7_4, show sp + 1 - 1 = sp by omega], ?_, ?_, ?_⟩
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hbase sl (by omega))
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hstop sl (by omega))
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hcut sl (by omega))
  exact ⟨s6, (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega),
    hpc6, hregs6, sdStatic_of_loopMod hst (hmem_s_6.mono fun _ h => by rw [h]; exact slideRunMod_to_sdLoopMod dlay (sp := sp) (Or.inr (Or.inl rfl))),
    hstk6, hmem_s_6⟩

theorem sdThresh_final {regions : MemoryRegions} {k inL outL sp mode b1 s' finalKap : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s : State}
    (hsp : sp < 3) (hfin_kap : (sp < 2 → finalKap = 992) ∧ (sp = 2 → finalKap = 953))
    (hs'_lo : b1 < s') (hb1 : rdW s (dlay.frameAddr sp + 32) = BitVec.ofNat 64 b1) :
    SDThresh dlay (sp + 1) mode s' finalKap s := by
  have hsp_cases : sp = 0 ∨ sp = 1 ∨ sp = 2 := by omega
  rcases hsp_cases with rfl | rfl | rfl
  · rw [hfin_kap.1 (by omega)]
    exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inr ⟨b1, hs'_lo, by simpa [FPSlideDualLayout.frameAddr] using hb1⟩⟩)⟩
  · rw [hfin_kap.1 (by omega)]
    exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, b1, hs'_lo, by simpa [FPSlideDualLayout.frameAddr] using hb1⟩)⟩
  · rw [hfin_kap.2 rfl]
    exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨by decide, b1, hs'_lo, by simpa [FPSlideDualLayout.frameAddr] using hb1⟩)⟩)

/-- Helper for `lbl_sd_trim_clean (3312) → 3706..3708 → lbl_sd_after_final (3313)` when `rep = 0` (4 steps, no memory writes). -/
theorem run_sd_trim_clean_rep0 {regions : MemoryRegions} {k inL outL sp ret mode base stop b1 cut : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s : State}
    (hsp : sp < 3)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp))
    (hregs : FPRegs dlay.toFPLayout s)
    (hhdr : FrameHdr dlay sp ret mode base stop b1 cut 0 s) :
    ∃ s' : State, GuardedRunsLe regions s s' 4 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 0 ∧ FPRegs dlay.toFPLayout s' := by
  have hf_48r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 6 < 62 by omega)
  have ha48 : dlay.db + 8 * (32 + 10 * sp + 6) = dlay.frameAddr sp + 48 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha48] at hf_48r
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_j_ex (regions := regions) (idx := 3312) (target := 3706) (by omega) hpc dec_3312
    (pc_jal_fwd (idx := 3312) (off := 1576) (target := 3706) (by decide) (by omega))
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3706) (rd := .x10) (rd_nat := 0)
    (by omega) hpc1 dec_3706 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 3707) (addr := dlay.frameAddr sp + 48) (by omega) hpc2 dec_3707
    (by rw [hr2 .x6 (by decide), hr1 .x6, hx6, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (regions := regions) (idx := 3708) (target := lbl_sd_after_final) (by omega) hpc3 dec_3708
    (Or.inl ⟨by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hrep, getReg_x0],
      pc_branch_bwd (idx := 3708) (off := 6612) (target := 3313) (by decide) (by decide) (by omega) (by omega)⟩)
  have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x7 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr4 r).trans ((hr3 r hne.1).trans ((hr2 r hne.2).trans (hr1 r)))) hregs
  exact ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
    hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), (hr4 .x10).trans ((hr3 .x10 (by decide)).trans hx10_2), hregs4⟩

/-- Helper for `lbl_sd_trim_clean (3312) → 3706..3726 → lbl_sd_after_final (3313)` when `rep = 1` (`1 ≤ sp < 3`):
temporarily sets `frame[sp].b1 := 0`, runs one `fp_direct_step` on `[base, cut)` (primal) or `[cut, stop)` (dual)
at `finalKap` (`992` for `sp = 1`, `953` for `sp = 2`), and restores `frame[sp].b1 := b1`. -/
theorem run_sd_trim_clean_rep1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (R1 : Fin k → Fin k → Int) (MU1 : Nat → Nat → Int) (D1 : Nat → Int)
    {sp ret mode base stop b1 nodeCapP3 finalKap dropOut : Nat}
    {frs frs' : Fin 3 → SDBoundaries} {s : State}
    (hsp1 : 1 ≤ sp) (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1)
    (hb1_2 : 2 ≤ b1) (hs_lo : b1 < stop - base) (hb1_maxQ : b1 ≤ FP_MAX_Q) (hstop : stop ≤ k)
    (hfin_kap : (sp < 2 → finalKap = 992) ∧ (sp = 2 → finalKap = 953))
    (hdropOut_eq : dropOut = finalKap + 1) (hdropOut_ge : 954 ≤ dropOut)
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hlat1 : SameRowLat R1 B0) (hinv1 : FPCholeskyInv R1 MU1 D1 k FP_P p.alpha)
    (hprof : let a_sub := if mode = 0 then base else stop - b1
             ChernoffProfileProvider b1 nodeCapP3
               (if mode = 0 then (fun j => gsSqR R1 (a_sub + j) / gsSqR R1 a_sub)
                else (fun j => gsSqR R1 (a_sub + (b1 - 1)) / gsSqR R1 (a_sub + (b1 - 1 - j)))) ∧
             (∀ j < b1, gsLoBound b1 ≤
               if mode = 0 then gsSqR R1 (a_sub + j) / gsSqR R1 a_sub
               else gsSqR R1 (a_sub + (b1 - 1)) / gsSqR R1 (a_sub + (b1 - 1 - j))))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp))
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay (sp + 1) frs' s)
    (hhdr : FrameHdr dlay sp ret mode base stop b1 (if mode = 0 then base + b1 else stop - b1) 1 s)
    (hB1 : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩)
    (hD1 : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D1 j)
    (hMU1 : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU1 i j) :
    let cut := if mode = 0 then base + b1 else stop - b1
    ∃ (sa : State) (passed : Bool) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
      GuardedRunsLe regions s sa
        (45 + cyDirectStep k b1 maxSwaps BuP BuD nodeCapP3)
        (45 + cyDirectStep k b1 maxSwaps BuP BuD nodeCapP3) ∧
      sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧
      sa.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      FPRegs dlay.toFPLayout sa ∧ SDStatic dlay sa ∧ HasSDStack dlay (sp + 1) frs' sa ∧
      FrameHdr dlay sp ret mode base stop b1 cut 1 sa ∧
      MemExcept s sa (SlideRunMod dlay sp) ∧ SameRowLat R2 B0 ∧ FPCholeskyInv R2 MU2 D2 k FP_P p.alpha ∧
      DirtyTrack dlay dropOut 1000 sp frs R1 R2 s sa ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R1 R2 m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R2) m ≤ bD (gramMat R1) m) ∧
      (passed = false → R2 = R1 ∧
        (mode = 0 → PrimalCleanFP (10 * finalKap - 1) 10000 R2 base cut) ∧
        (mode = 1 → DualCleanFP (10 * finalKap - 1) 10000 R2 cut stop)) ∧
      (passed = true → (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
        (dropOut : Int) * bD (gramMat R1) (if mode = 0 then base + 1 else stop - 1)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sa (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sa (dlay.dAddr j) FP_L_W = D2 j) ∧
      (∀ i j, i < k → j < i → getS sa (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
  intro cut
  have hdb_lt := dlay.db_lt_pow64
  have hf_r : ∀ off, off < 7 → (dlay.frameAddr sp + 8 * off) + 8 ≤ MEMORY_BYTES ∧
      (dlay.frameAddr sp + 8 * off) % 8 = 0 ∧ regions.permits image (dlay.frameAddr sp + 8 * off) 8 false = true := fun off hoff => by
    have h := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + off < 62 by omega)
    have ha : dlay.db + 8 * (32 + 10 * sp + off) = dlay.frameAddr sp + 8 * off := by unfold FPSlideDualLayout.frameAddr; omega
    rwa [ha] at h
  have hf_32w : (dlay.frameAddr sp + 32) + 8 ≤ MEMORY_BYTES ∧
      (dlay.frameAddr sp + 32) % 8 = 0 ∧ regions.permits image (dlay.frameAddr sp + 32) 8 true = true := by
    have h := dlay.dbHdr_ok.word (show 32 + 10 * sp + 4 < 62 by omega)
    have ha : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
    rwa [ha] at h
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_j_ex (regions := regions) (idx := 3312) (target := 3706) (by omega) hpc dec_3312
    (pc_jal_fwd (idx := 3312) (off := 1576) (target := 3706) (by decide) (by omega))
  obtain ⟨s2, r2, hpc2, hm2, _, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3706) (rd := .x10) (rd_nat := 0)
    (by omega) hpc1 dec_3706 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 3707) (addr := dlay.frameAddr sp + 48) (by omega) hpc2 dec_3707
    (by rw [hr2 .x6 (by decide), hr1 .x6, hx6, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    (hf_r 6 (by decide)).1 (hf_r 6 (by decide)).2.1 (hf_r 6 (by decide)).2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (regions := regions) (idx := 3708) (target := 3709) (by omega) hpc3 dec_3708
    (Or.inr ⟨by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hrep, getReg_x0]; decide, rfl⟩)
  have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) :=
    (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))
  obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3709) (addr := dlay.frameAddr sp + 32) (by omega) hpc4 dec_3709
    (by rw [hx6_4, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    hf_32w.1 hf_32w.2.1 hf_32w.2.2
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hmem_s_5 : MemExcept s s5 (fun a => a = dlay.frameAddr sp + 32) := fun a ha hne => by
    rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_s]
  have hmem_s_5_sr : MemExcept s s5 (SlideRunMod dlay sp) :=
    hmem_s_5.mono fun a h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩)
  have hzero_5 : rdW s5 (dlay.frameAddr sp + 32) = BitVec.ofNat 64 0 := by rw [hsd5_eq, getReg_x0]
  have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6).trans hx6_4
  have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x7 ∧ r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr5 r).trans ((hr4 r).trans ((hr3 r hne.1).trans ((hr2 r hne.2).trans (hr1 r))))) hregs
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_ld_ex (idx := 3710) (addr := dlay.frameAddr sp + 8) (by omega) hpc5 dec_3710
    (by rw [hx6_5, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    (hf_r 1 (by decide)).1 (hf_r 1 (by decide)).2.1 (hf_r 1 (by decide)).2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_ld_ex (idx := 3711) (addr := dlay.frameAddr sp + 16) (by omega) hpc6 dec_3711
    (by rw [hr6 .x6 (by decide), hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    (hf_r 2 (by decide)).1 (hf_r 2 (by decide)).2.1 (hf_r 2 (by decide)).2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_ld_ex (idx := 3712) (addr := dlay.frameAddr sp + 40) (by omega) hpc7 dec_3712
    (by rw [hr7 .x6 (by decide), hr6 .x6 (by decide), hx6_5, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    (hf_r 5 (by decide)).1 (hf_r 5 (by decide)).2.1 (hf_r 5 (by decide)).2.2 (by decide)
  have hm8_5 : s8.mem = s5.mem := hm8.trans (hm7.trans hm6)
  have hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) :=
    (hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5))
  have hx10_8 : s8.getReg .x10 = BitVec.ofNat 64 mode :=
    (hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans (by rw [hx10_6, hmem_s_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega), hhdr.hmode]))
  have hx11_8 : s8.getReg .x11 = BitVec.ofNat 64 base :=
    (hr8 .x11 (by decide)).trans (by rw [hx11_7, rdW_of_mem_eq hm6, hmem_s_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega), hhdr.hbase])
  have hx12_8v : s8.getReg .x12 = BitVec.ofNat 64 cut := by
    rw [hx12_8, rdW_of_mem_eq (hm7.trans hm6), hmem_s_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega), hhdr.hcut]
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r hne.1))) hregs5
  let a_sub := if mode = 0 then base else cut
  let stop_sub := if mode = 0 then cut else stop
  have hargs : ∃ s9 : State, GuardedRunsLe regions s8 s9 3 3 ∧
      s9.pc = BitVec.ofNat 64 (4096 + 4 * 3716) ∧ s9.mem = s8.mem ∧
      FPRegs dlay.toFPLayout s9 ∧
      s9.getReg .x10 = BitVec.ofNat 64 mode ∧
      s9.getReg .x11 = BitVec.ofNat 64 a_sub ∧
      s9.getReg .x12 = BitVec.ofNat 64 stop_sub := by
    rcases hmode with rfl | rfl
    · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3713) (target := 3716) (by omega) hpc8 dec_3713
        (Or.inl ⟨by rw [hx10_8, getReg_x0], pc_branch_fwd (idx := 3713) (off := 12) (target := 3716) (by decide) (by omega)⟩)
      exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1, hmt1,
        FPRegs.of_sregs (fun r _ => hrt1 r) hregs8, (hrt1 .x10).trans hx10_8,
        (hrt1 .x11).trans hx11_8, (hrt1 .x12).trans hx12_8v⟩
    · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3713) (target := 3714) (by omega) hpc8 dec_3713
        (Or.inr ⟨by rw [hx10_8, getReg_x0]; decide, rfl⟩)
      obtain ⟨t2, rt2, hpct2, hmt2, hx11_t2, hrt2⟩ := step_addi_nat_ex (regions := regions) (idx := 3714) (rd := .x11) (off := 0)
        (by omega) hpct1 dec_3714 ((hrt1 .x12).trans hx12_8v) (by decide) (by decide) (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx12_t3, hrt3⟩ := step_ld_ex (idx := 3715) (addr := dlay.frameAddr sp + 24) (by omega) hpct2 dec_3715
        (by rw [hrt2 .x6 (by decide), hrt1 .x6, hx6_8, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        (hf_r 3 (by decide)).1 (hf_r 3 (by decide)).2.1 (hf_r 3 (by decide)).2.2 (by decide)
      have hregs_t3 : FPRegs dlay.toFPLayout t3 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrt3 r hne.2).trans ((hrt2 r hne.1).trans (hrt1 r))) hregs8
      exact ⟨t3, (((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).mono (by omega) (by omega),
        hpct3, hmt3.trans (hmt2.trans hmt1), hregs_t3,
        (hrt3 .x10 (by decide)).trans ((hrt2 .x10 (by decide)).trans ((hrt1 .x10).trans hx10_8)),
        (hrt3 .x11 (by decide)).trans (by simpa [a_sub] using hx11_t2),
        by dsimp [stop_sub]; rw [hx12_t3, rdW_of_mem_eq (hmt2.trans (hmt1.trans hm8_5)), hmem_s_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega), hhdr.hstop]⟩
  obtain ⟨s9, r_args, hpc9, hm9_8, hregs9, hx10_9, hx11_9, hx12_9⟩ := hargs
  obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (idx := 3716) (target := lbl_fp_direct_step) (by omega) hpc9 dec_3716
    (pc_jal_bwd (idx := 3716) (off := 2094076) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm10_5 : s10.mem = s5.mem := hm10.trans (hm9_8.trans hm8_5)
  have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun r hr =>
    hr10 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs9
  have hsub_len : stop_sub - a_sub = b1 := by dsimp [a_sub, stop_sub, cut]; rcases hmode with rfl | rfl <;> simp <;> omega
  have hsub_stop : stop_sub ≤ k := by dsimp [stop_sub, cut]; rcases hmode with rfl | rfl <;> simp <;> omega
  have hsub_tgt : (if mode = 0 then a_sub + 1 else stop_sub - 1) = (if mode = 0 then base + 1 else stop - 1) := by
    dsimp [a_sub, stop_sub]; rcases hmode with rfl | rfl <;> simp
  have hdisj_sub : StackDisjoint mode a_sub stop_sub sp frs' := fun sl hsl => by
    rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
    have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = if mode = 0 then base + 1 else stop - 1) →
        x ≤ a_sub ∨ stop_sub ≤ x ∨ x = if mode = 0 then a_sub + 1 else stop_sub - 1 := fun x hx => by
      dsimp [a_sub, stop_sub, cut] at *; rcases hmode with rfl | rfl <;> simp at hx ⊢ <;> omega
    exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
  have hprof_sub : ChernoffProfileProvider (stop_sub - a_sub) nodeCapP3
      (if mode = 0 then (fun j => gsSqR R1 (a_sub + j) / gsSqR R1 a_sub)
       else (fun j => gsSqR R1 (a_sub + (stop_sub - a_sub - 1)) / gsSqR R1 (a_sub + (stop_sub - a_sub - 1 - j)))) ∧
      (∀ j < stop_sub - a_sub, gsLoBound (stop_sub - a_sub) ≤
        if mode = 0 then gsSqR R1 (a_sub + j) / gsSqR R1 a_sub
        else gsSqR R1 (a_sub + (stop_sub - a_sub - 1)) / gsSqR R1 (a_sub + (stop_sub - a_sub - 1 - j))) := by
    have ha_eq : a_sub = (if mode = 0 then base else stop - b1) := by dsimp [a_sub, cut]; rcases hmode with rfl | rfl <;> simp
    simpa only [hsub_len, ← ha_eq] using hprof
  have hkap_sub : SDThresh dlay (sp + 1) mode (stop_sub - a_sub) finalKap s10 := by
    rw [hsub_len]
    have hz10 : rdW s10 (dlay.frameAddr sp + 32) = BitVec.ofNat 64 0 := (rdW_of_mem_eq hm10_5 _).trans hzero_5
    have hsp_cases : sp = 1 ∨ sp = 2 := by omega
    rcases hsp_cases with rfl | rfl
    · rw [hfin_kap.1 (by omega)]
      exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, 0, by omega, by simpa [FPSlideDualLayout.frameAddr] using hz10⟩)⟩
    · rw [hfin_kap.2 rfl]
      exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨by decide, 0, by omega, by simpa [FPSlideDualLayout.frameAddr] using hz10⟩)⟩)
  have hst10 : SDStatic dlay s10 := sdStatic_of_mem_eq (sdStatic_of_loopMod hst (hmem_s_5_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)) hm10_5
  have hstk10 : HasSDStack dlay (sp + 1) frs' s10 := by
    refine ⟨hstk.hsp_le, ((rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hstk.hsp_w,
      fun sl hsl => ((rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hbase sl hsl),
      fun sl hsl => ((rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hstop sl hsl),
      fun sl hsl => ((rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hcut sl hsl)⟩
  have hlt_db : ∀ a < dlay.db, a ≠ dlay.frameAddr sp + 32 := fun a hlt => by unfold FPSlideDualLayout.frameAddr; omega
  obtain ⟨s11, passed, R2, MU2, D2, r11, hpc11, hx10_11, hregs11, hst11, hstk11, hmem11, _, _, _,
      hlat2, hinv2, hdt11, hsod11, hbD11, hcl11, hpass11, hB11, hD11, hMU11⟩ :=
    run_fp_direct_step dlay p B0 hA R1 MU1 D1 hmode (by omega) (by omega) hsub_stop (by omega)
      (by omega : sp ≤ sp + 1) hdisj_sub hdropOut_ge (Or.inl (by omega))
      hlat1 hinv1 hprof_sub.1 hprof_sub.2 hpc10 hx1_10
      ((hr10 .x10 (by decide)).trans hx10_9) ((hr10 .x11 (by decide)).trans hx11_9) ((hr10 .x12 (by decide)).trans hx12_9)
      hregs10 hst10 hstk10 hkap_sub
      (fun r c hr hc => (getS_congr fun l hl => (rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
          have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          omega
        have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
        simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)))).trans (hB1 r c hr hc))
      (fun j hj => (getS_congr fun l hl => (rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
        have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
        simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase]; omega)))).trans (hD1 j hj))
      (fun i j hi hij => (getS_congr fun l hl => (rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
        have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega)))).trans (hMU1 i j hi hij))
  obtain ⟨s12, r12, hpc12, hm12, hregs12, _, hx6_12, hr12⟩ := call_load_fp dlay (idx := 3717) (sp := sp + 1)
    (by omega) (by omega) (by omega) hpc11 dec_3717
    (pc_jal_bwd (idx := 3717) (off := 2089964) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs11 hstk11.hsp_w
  have hx6_12v : s12.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_12
  have hx10_12 : s12.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) :=
    (hr12 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10_11
  have hkeep_hdr11 : ∀ off, off < 56 → off ≠ 32 → rdW s11 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff hne32 => by
    have h1 := hmem11 (dlay.frameAddr sp + off) (by unfold FPSlideDualLayout.frameAddr; omega)
      (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
        (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
    exact h1.trans ((rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)))
  obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_ld_ex (idx := 3718) (addr := dlay.frameAddr sp + 40) (by omega) hpc12 dec_3718
    (by rw [hx6_12v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    (hf_r 5 (by decide)).1 (hf_r 5 (by decide)).2.1 (hf_r 5 (by decide)).2.2 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx28_14, hr14⟩ := step_ld_ex (idx := 3719) (addr := dlay.frameAddr sp + 16) (by omega) hpc13 dec_3719
    (by rw [hr13 .x6 (by decide), hx6_12v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    (hf_r 2 (by decide)).1 (hf_r 2 (by decide)).2.1 (hf_r 2 (by decide)).2.2 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx29_15, hr15⟩ := step_ld_ex (idx := 3720) (addr := dlay.frameAddr sp + 8) (by omega) hpc14 dec_3720
    (by rw [hr14 .x6 (by decide), hr13 .x6 (by decide), hx6_12v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    (hf_r 1 (by decide)).1 (hf_r 1 (by decide)).2.1 (hf_r 1 (by decide)).2.2 (by decide)
  have hm15_11 : s15.mem = s11.mem := hm15.trans (hm14.trans (hm13.trans hm12))
  have hx6_15 : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) :=
    (hr15 .x6 (by decide)).trans ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans hx6_12v))
  have hx10_15 : s15.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) :=
    (hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans hx10_12))
  have hx7_15 : s15.getReg .x7 = BitVec.ofNat 64 cut :=
    (hr15 .x7 (by decide)).trans ((hr14 .x7 (by decide)).trans (by rw [hx7_13, rdW_of_mem_eq hm12, hkeep_hdr11 40 (by decide) (by decide), hhdr.hcut]))
  have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 base :=
    (hr15 .x28 (by decide)).trans (by rw [hx28_14, rdW_of_mem_eq (hm13.trans hm12), hkeep_hdr11 16 (by decide) (by decide), hhdr.hbase])
  have hx29_15v : s15.getReg .x29 = BitVec.ofNat 64 mode := by
    rw [hx29_15, rdW_of_mem_eq (hm14.trans (hm13.trans hm12)), hkeep_hdr11 8 (by decide) (by decide), hhdr.hmode]
  have hregs15 : FPRegs dlay.toFPLayout s15 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr15 r hne.2.2).trans ((hr14 r hne.2.1).trans (hr13 r hne.1))) hregs12
  have hrest_args : ∃ s16 : State, GuardedRunsLe regions s15 s16 3 3 ∧
      s16.pc = BitVec.ofNat 64 (4096 + 4 * 3724) ∧ s16.mem = s15.mem ∧
      FPRegs dlay.toFPLayout s16 ∧
      s16.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
      s16.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      s16.getReg .x7 = BitVec.ofNat 64 (if mode = 0 then cut else stop) ∧
      s16.getReg .x28 = BitVec.ofNat 64 (if mode = 0 then base else cut) := by
    rcases hmode with rfl | rfl
    · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3721) (target := 3724) (by omega) hpc15 dec_3721
        (Or.inl ⟨by rw [hx29_15v, getReg_x0], pc_branch_fwd (idx := 3721) (off := 12) (target := 3724) (by decide) (by omega)⟩)
      exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1, hmt1,
        FPRegs.of_sregs (fun r _ => hrt1 r) hregs15, (hrt1 .x6).trans hx6_15, (hrt1 .x10).trans hx10_15,
        (hrt1 .x7).trans hx7_15, (hrt1 .x28).trans hx28_15⟩
    · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3721) (target := 3722) (by omega) hpc15 dec_3721
        (Or.inr ⟨by rw [hx29_15v, getReg_x0]; decide, rfl⟩)
      obtain ⟨t2, rt2, hpct2, hmt2, hx7_t2, hrt2⟩ := step_ld_ex (idx := 3722) (addr := dlay.frameAddr sp + 24) (by omega) hpct1 dec_3722
        (by rw [hrt1 .x6, hx6_15, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        (hf_r 3 (by decide)).1 (hf_r 3 (by decide)).2.1 (hf_r 3 (by decide)).2.2 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx28_t3, hrt3⟩ := step_ld_ex (idx := 3723) (addr := dlay.frameAddr sp + 40) (by omega) hpct2 dec_3723
        (by rw [hrt2 .x6 (by decide), hrt1 .x6, hx6_15, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
        (hf_r 5 (by decide)).1 (hf_r 5 (by decide)).2.1 (hf_r 5 (by decide)).2.2 (by decide)
      have hregs_t3 : FPRegs dlay.toFPLayout t3 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x7 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrt3 r hne.2).trans ((hrt2 r hne.1).trans (hrt1 r))) hregs15
      exact ⟨t3, (((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).mono (by omega) (by omega),
        hpct3, hmt3.trans (hmt2.trans hmt1), hregs_t3,
        (hrt3 .x6 (by decide)).trans ((hrt2 .x6 (by decide)).trans ((hrt1 .x6).trans hx6_15)),
        (hrt3 .x10 (by decide)).trans ((hrt2 .x10 (by decide)).trans ((hrt1 .x10).trans hx10_15)),
        (hrt3 .x7 (by decide)).trans (by simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [hx7_t2, rdW_of_mem_eq (hmt1.trans hm15_11), hkeep_hdr11 24 (by decide) (by decide), hhdr.hstop]),
        by simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [hx28_t3, rdW_of_mem_eq (hmt2.trans (hmt1.trans hm15_11)), hkeep_hdr11 40 (by decide) (by decide), hhdr.hcut]⟩
  obtain ⟨s16, r_rargs, hpc16, hm16_15, hregs16, hx6_16, hx10_16, hx7_16, hx28_16⟩ := hrest_args
  obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_sub_nat_ex (regions := regions) (idx := 3724) (by omega) hpc16 dec_3724 hx7_16 hx28_16
    (by dsimp [cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
    (by dsimp [cut]; have := dlay.hkN; unfold FP_N at this; rcases hmode with rfl | rfl <;> simp <;> omega) (by decide)
  have hx7_17v : s17.getReg .x7 = BitVec.ofNat 64 b1 := by
    rw [hx7_17]; congr 1
  obtain ⟨s18, r18, hpc18, hsd18_eq, hsd18_ne, hr18⟩ := step_sd_ex (idx := 3725) (addr := dlay.frameAddr sp + 32) (by omega) hpc17 dec_3725
    (by rw [hr17 .x6 (by decide), hx6_16, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    hf_32w.1 hf_32w.2.1 hf_32w.2.2
  obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (idx := 3726) (target := lbl_sd_after_final) (by omega) hpc18 dec_3726
    (pc_jal_bwd (idx := 3726) (off := 2095500) (target := 3313) (by decide) (by decide) (by omega) (by omega))
  have hm17_11 : s17.mem = s11.mem := hm17.trans (hm16_15.trans hm15_11)
  have hmem_11_19 : MemExcept s11 s19 (fun a => a = dlay.frameAddr sp + 32) := fun a ha hne => by
    rw [rdW_of_mem_eq hm19, hsd18_ne a ha hne, rdW_of_mem_eq hm17_11]
  have hmem_11_19_sr : MemExcept s11 s19 (SlideRunMod dlay sp) :=
    hmem_11_19.mono fun a h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩)
  have hmem_s_19 : MemExcept s s19 (SlideRunMod dlay sp) :=
    ((hmem_s_5_sr.trans (MemExcept.of_mem_eq hm10_5 _)).trans (hmem11.mono fun _ => directStepMod_to_slideRunMod dlay)).trans hmem_11_19_sr
  have hregs19 : FPRegs dlay.toFPLayout s19 := FPRegs.of_sregs (fun r hr =>
    (hr19 r).trans ((hr18 r).trans (hr17 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hregs16
  have hst19 : SDStatic dlay s19 := sdStatic_of_loopMod hst11 (hmem_11_19_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
  have hstk19 : HasSDStack dlay (sp + 1) frs' s19 :=
    ⟨hstk11.hsp_le,
     (hmem_11_19 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk11.hsp_w,
     fun sl hsl => (hmem_11_19 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk11.hbase sl hsl),
     fun sl hsl => (hmem_11_19 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk11.hstop sl hsl),
     fun sl hsl => (hmem_11_19 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk11.hcut sl hsl)⟩
  have hhdr19 : FrameHdr dlay sp ret mode base stop b1 cut 1 s19 := by
    have hk : ∀ off, off < 56 → off ≠ 32 → rdW s19 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff hne32 =>
      (hmem_11_19 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans (hkeep_hdr11 off hoff hne32)
    exact ⟨(hk 0 (by decide) (by decide)).trans hhdr.hret, (hk 8 (by decide) (by decide)).trans hhdr.hmode,
           (hk 16 (by decide) (by decide)).trans hhdr.hbase, (hk 24 (by decide) (by decide)).trans hhdr.hstop,
           (rdW_of_mem_eq hm19 _).trans (hsd18_eq.trans hx7_17v),
           (hk 40 (by decide) (by decide)).trans hhdr.hcut, (hk 48 (by decide) (by decide)).trans hhdr.hrep⟩
  have hdt_s_19 : DirtyTrack dlay dropOut 1000 sp frs R1 R2 s s19 := fun sl hsl => by
    have h1 := (dirtyTrack_of_mem_right
      (dirtyTrack_of_mem_left (fun sl' _ => (rdW_of_mem_eq hm10_5 _).trans (hmem_s_5 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl'.isLt; omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))) hdt11)
      (fun sl' _ => hmem_11_19 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl'.isLt; omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))) sl hsl
    rwa [hfrs_lt sl hsl] at h1
  have hrun_all : GuardedRunsLe regions s s19
      (45 + cyDirectStep k b1 maxSwaps BuP BuD nodeCapP3)
      (45 + cyDirectStep k b1 maxSwaps BuP BuD nodeCapP3) := by
    have ha := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r_args).thenDo (GuardedRunsLe.of_exact r10)
    have hb := (((((((r12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo r_rargs).thenDo (GuardedRunsLe.of_exact r17)).thenDo
      (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19))
    have h11' : GuardedRunsLe regions s10 s11 (cyDirectStep k b1 maxSwaps BuP BuD nodeCapP3) (cyDirectStep k b1 maxSwaps BuP BuD nodeCapP3) := by
      simpa only [hsub_len] using r11
    exact ((ha.thenDo h11').thenDo hb).mono (by omega) (by omega)
  exact ⟨s19, passed, R2, MU2, D2, hrun_all, hpc19,
    (hr19 .x10).trans ((hr18 .x10).trans ((hr17 .x10 (by decide)).trans hx10_16)),
    hregs19, hst19, hstk19, hhdr19, hmem_s_19, hlat2, hinv2, hdt_s_19,
    fun m hm ho => hsod11 m hm (by dsimp [a_sub, stop_sub, cut]; rcases hmode with rfl | rfl <;> simp <;> rcases ho with h | h <;> omega),
    fun m hm hc => hbD11 m hm (by rw [hsub_tgt]; dsimp [a_sub, stop_sub, cut]; rcases hmode with rfl | rfl <;> (simp at hc ⊢; rcases hc with h | h | h <;> omega)),
    fun hp0 => by
      obtain ⟨rfl, h0, h1⟩ := hcl11 hp0
      exact ⟨rfl, fun hm0 => by simpa [a_sub, stop_sub, hm0] using h0 hm0, fun hm1 => by simpa [a_sub, stop_sub, hm1] using h1 hm1⟩,
    fun hp1 => by have h := (hpass11 hp1).1; rw [hsub_tgt, ← hdropOut_eq] at h; exact h,
    fun r c hr hc => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db _ (by
      have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
        have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
        have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
        have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
        omega
      have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
      simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans (hB11 r c hr hc),
    fun j hj => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db _ (by
      have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
      have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
      simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD11 j hj),
    fun i j hi hij => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db _ (by
      have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
      have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
      have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
      simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU11 i j hi hij)⟩


end HermiteSVP.Gen
