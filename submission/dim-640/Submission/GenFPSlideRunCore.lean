import Submission.GenFPSlideRunInner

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

/-- Verified Outer Loop (`3125..3322` + `3706..3726`): runs `Inner → Tail-Trim → Final/TrimClean → AfterFinal`
until clean (`rep = 1`) or exits after at most ONE `Final` (`rep = 0`)! -/
private theorem run_sd_outer_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    {sp ret mode base stop b1 pbCap maxS rep q1 q2 cySmall cyMid cyLarge nodeCapP3 nodeCapFinal : Nat}
    {dropIn dropOut fuelIn childCleanNum childSLK p3Kap p3CleanNum finalKap finalCleanNum : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hsp0_m0 : sp = 0 → mode = 0) (hrep : rep = 0 ∨ rep = 1)
    (hsp_rep0 : rep = 0 → sp = 0) (hrep1_sp : rep = 1 → 1 ≤ sp)
    (htrim_ce : rep = 0 → checkTrimCE childCleanNum b1 (stop - base) = true)
    (hb1_2 : 2 ≤ b1) (hb1_106 : b1 ≤ 114) (hq1_lo : 2 ≤ q1) (hq12 : q1 ≤ q2) (hq2_lt : q2 < b1) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_104 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdropIn_pos : 0 < dropIn) (hdropIn_ge : 954 ≤ dropIn) (hdropIn_le_out : dropIn ≤ dropOut)
    (hdropOut_eq : dropOut = finalKap + 1)
    (hp3_kap : (sp < 2 → p3Kap = 953) ∧ (sp = 2 → p3Kap = 953))
    (hfin_kap : (sp < 2 → finalKap = 992) ∧ (sp = 2 → finalKap = 953))
    (hp3_drop : p3Kap + 1 ≤ dropIn) (hp3_clean : p3CleanNum = 10 * p3Kap - 1)
    (hfin_clean : finalCleanNum = 10 * finalKap - 1) (hfin_le_9930 : finalCleanNum ≤ 9930)
    (hnc_p3_le : nodeCapP3 ≤ nodeCapFinal)
    (hfuelIn : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      ∀ b1 b2 b3, b1 ≤ mCap → b2 ≤ mCap → b3 ≤ mCap → b1 ≤ k → b2 ≤ k → b3 ≤ k →
        (dropIn : Int) ^ fuelIn * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) < (1000 : Int) ^ fuelIn)
    (hcPos : 9529 ≤ childCleanNum) (hp3Pos : 0 < p3CleanNum)
    (hlogC : Real.log ((10000 : ℝ) / (childCleanNum : ℝ)) ≤ (childSLK : ℝ) / 16777216)
    (hlogP3 : Real.log ((10000 : ℝ) / (p3CleanNum : ℝ)) ≤ (pbSlackOf childSLK : ℝ) / 16777216)
    (hcert : ∀ (s : Nat) (gsRatio : Nat → ℝ), b1 < s → s ≤ maxS → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfileU s b1 pbCap 6059441 childSLK (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCapFinal gsRatio ∧
      (∀ j < s, gsLoBound s ≤ gsRatio j))
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q →
      q ≤ (if rep = 1 then b1 else min (2 * b1 - 1) (stop - base) - (b1 - 1)) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat114 j + childSLK) : Nat) : ℝ) / 16777216) →
      (∃ ch : RMChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 mCap mode b1 sp q1 q2 cySmall cyMid cyLarge dropIn childCleanNum) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let cyOne := 40 + (fuelIn + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 +
        cySDTail k maxS maxSwaps BuP BuD nodeCapFinal
    ∀ (rem1 : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (rep = 1 → (dropOut : Int) ^ rem1 * bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) < (1000 : Int) ^ rem1) →
      (rep = 0 → rem1 = 0) →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (30 + (rem1 + 1) * cyOne) (30 + (rem1 + 1) * cyOne) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay sp frs sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay dropOut 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (rep = 1 → (mode = 0 → PrimalCleanFP finalCleanNum 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP finalCleanNum 10000 Rf base stop)) ∧
        (rep = 0 → mode = 0 → PrimalBlockCE R Rf base stop) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut cyOne
  have hdropOut_ge : 954 ≤ dropOut := le_trans hdropIn_ge hdropIn_le_out
  have hdropOut_pos : 0 < dropOut := by omega
  have hp3_prof_in : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat114 j + childSLK) : Nat) : ℝ) / 16777216) →
      (∃ ch : RMChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j) := fun q g hq2 hqle =>
    hp3_prof q g hq2 (by split_ifs <;> omega)
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_48r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 6 < 62 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha48 : dlay.db + 8 * (32 + 10 * sp + 6) = dlay.frameAddr sp + 48 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha48] at hf_48r; rw [ha56] at hf_56w hf_56r
  intro rem1
  induction rem1 with
  | zero =>
    intro R MU D s hpow1 _ hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    by_cases hrep1 : rep = 1
    · exfalso
      have h1 := hpow1 hrep1; simp at h1
      have hidx_le : (if mode = 0 then base + 1 else stop - 1) ≤ k := by rcases hmode with rfl|rfl <;> simp <;> omega
      have hpos := bD_gram_pos R hinv.hdet hidx_le
      omega
    · have hrep0 : rep = 0 := by rcases hrep with h | h; exact h; exact absurd h hrep1
      have hsp0 : sp = 0 := hsp_rep0 hrep0
      -- Run `run_sd_inner_lp` -> `Trim` -> `Final` -> `lbl_sd_after_final (3313)` -> ALWAYS exits to `lbl_sd_pop (3317)` since `rep = 0`!
      obtain ⟨s1, R1, MU1, D1, r1, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hdt1_in, hsod1, hbD1, hcl0_1, hcl1_1, hB1, hD1, hMU1⟩ :=
        run_sd_inner_lp dlay p B0 hA hsp hmode hsp0_m0 hb1_2 hq1_lo hq12 hq2_lt hs_lo hs_hi hmaxS_le hmaxS_104 hstop hstop_mCap
          hdropIn_pos hdropIn_ge hp3_kap hp3_drop hp3_clean hcPos hlogC hp3_prof_in hfrs_lt hfrs_sp hdisj_p hchild
          fuelIn R MU D s (hfuelIn R MU D hlat hinv base cut stop (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop_mCap (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop)
          hlat hinv hpc hregs hst hstk hhdr hB hD hMU
      have hdt1 : DirtyTrack dlay dropOut 1000 sp frs R R1 s s1 := dirtyTrack_mono_num hinv.hdet hdropIn_le_out hdt1_in
      -- 3219: LD x7, 8(x6)
      obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 3219) (addr := dlay.frameAddr sp + 8) (by omega) hpc1 dec_3219
        (by rw [hx6_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
      have hx7_2v : s2.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_2, hhdr1.hmode]
      have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6 (by decide)).trans hx6_1
      have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r hr =>
        hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs1
      -- Execute Trim + Final reaching `lbl_sd_after_final (3313)` with `passed` in `x10`!
      have htail : ∃ (sa : State) (passed : Bool) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
          GuardedRunsLe regions s2 sa (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) ∧
          sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧
          sa.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
          FPRegs dlay.toFPLayout sa ∧ SDStatic dlay sa ∧ HasSDStack dlay (sp + 1) frs' sa ∧
          FrameHdr dlay sp ret mode base stop b1 cut rep sa ∧
          MemExcept s1 sa (SlideRunMod dlay sp) ∧ SameRowLat R2 B0 ∧ FPCholeskyInv R2 MU2 D2 k FP_P p.alpha ∧
          DirtyTrack dlay dropOut 1000 sp frs R1 R2 s1 sa ∧
          (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R1 R2 m hm) ∧
          (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat R2) m ≤ bD (gramMat R1) m) ∧
          (mode = 0 → PrimalBlockCE R1 R2 base stop) ∧
          (∀ r c (hr : r < k) (hc : c < k), getS sa (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ j < k, getS sa (dlay.dAddr j) FP_L_W = D2 j) ∧
          (∀ i j, i < k → j < i → getS sa (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
        rcases hmode with rfl | rfl
        · -- PRIMAL (`mode = 0`, `sp = 0`): 3220 not taken -> 3221..3222 -> `run_sd_trim_p` -> `lbl_sd_trim_clean` or `lbl_sd_final_p`!
          obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := 3221) (by omega) hpc2 dec_3220
            (Or.inr ⟨by rw [hx7_2v, getReg_x0], rfl⟩)
          obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3221) (addr := dlay.frameAddr sp + 24) (by omega) hpc3 dec_3221
            (by rw [(hr3 .x6).trans hx6_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
          obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3222) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3222
            (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
          have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
          have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
          have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
          have hhdr5 : FrameHdr dlay sp ret 0 base stop b1 cut rep s5 := by
            have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
            (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
          obtain ⟨s6, trimStop, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
            run_sd_trim_p dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
              (hA.hD_err R1 MU1 D1 hlat1 hinv1) (stop - cut) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
              (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hstop, show cut + (stop - cut) = stop by dsimp [cut]; omega])
              (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
                (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
          have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) :=
            (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
          have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
          have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
          have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
            have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
              hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
            exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
          have hhdr6 : FrameHdr dlay sp ret 0 base stop b1 cut rep s6 := by
            have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hdt_1_6 : DirtyTrack dlay dropOut 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
            have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
                (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
          have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
          have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
          have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
          have htrim_stop : ∀ j, trimStop ≤ j → j < stop → (993 / 1000 : ℝ) * gsSqR R1 base ≤ gsSqR R1 j := fun j h1 h2 =>
            htr6 j h1 (by dsimp [cut] at *; omega)
          have hcy_trim : 3 + (35 + (stop - cut) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
            unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
          rcases hout6 with ⟨rfl, hpc6_cl, hx6_6⟩ | ⟨hgt_cut, hpc6_fin, hgs_trim⟩
          · -- Trimmed all the way to `cut`: `3312 → 3706..3708 → 3313` (`rep = 0`)!
            obtain ⟨s7, r7, hpc7, hm7, hx10_7, hregs7⟩ :=
              run_sd_trim_clean_rep0 dlay hsp hpc6_cl hx6_6 hregs6 (by rwa [hrep0] at hhdr6)
            have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo r7
            exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
              hpc7, hx10_7, hregs7, sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
              hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
              DirtyTrack.trans (by decide : 0 < 1000) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
              fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
              fun _ => primalBlockCE_of_trim_to_cut hinv1.hdet (by omega) hb1_2 hs_lo hstop (hcl0_1 rfl).1 htrim_stop (htrim_ce hrep0),
              fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
          · -- `cut < trimStop ≤ stop`: run `lbl_sd_final_p (3260..3265)` with `hcert`!
            obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3260) (sp := sp + 1)
              (by omega) (by omega) (by omega) hpc6_fin dec_3260
              (pc_jal_bwd (idx := 3260) (off := 2091792) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
            have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
            obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3261) (rd := .x10) (rd_nat := 0) (by omega) hpc7 dec_3261 (by decide) (by decide) (by decide)
            obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3262) (addr := dlay.frameAddr sp + 16) (by omega) hpc8 dec_3262
              (by rw [hr8 .x6 (by decide), hx6_7v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
            obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3263) (addr := dlay.frameAddr sp + 56) (by omega) hpc9 dec_3263
              (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
            obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3264) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3264
              (pc_jal_bwd (idx := 3264) (off := 2095884) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
            have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
            have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
            let s' := trimStop - base
            have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
            have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
            have hts_le : trimStop ≤ stop := by dsimp [cut] at hthi; omega
            have hprof_sd := slideDualProfileU_of_cleanFP R1 hinv1.hdet base s' b1 pbCap childCleanNum p3CleanNum childSLK
              (by omega) hp3Pos hlogC hlogP3 hb1_2 hb1_106 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
              (fun j hj => (hinv1.hlov (base + j) (by dsimp [s'] at hj; omega)).trans
                (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (base + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
              (by simpa only [cut, ↓reduceIte] using (hcl0_1 rfl).1)
              (primalCleanFP_shrink_right (a := base + (b1 - 1)) (stop' := base + min pbCap s')
                (stop := base + min (2 * b1 - 1) (stop - base)) (by dsimp [s']; omega) (by dsimp [s']; omega) (by omega)
                (by simpa only [cut, ↓reduceIte, show base + b1 - 1 = base + (b1 - 1) by omega] using (hcl0_1 rfl).2.1))
              (fun i hi2 his => (hcl0_1 rfl).2.2 i hi2 (by dsimp [s'] at his; omega))
              (by simpa only [show base + (s' - 1) = trimStop - 1 by dsimp [s']; omega] using hgs_trim)
            obtain ⟨hch_prov, hch_73⟩ :=
              hcert s' (fun u => if u < s' then gsSqR R1 (base + u) / gsSqR R1 base else 1) hs'_lo hs'_hi
                (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
                hprof_sd
            have hprof_fin : ChernoffProfileProvider (trimStop - base) nodeCapFinal (fun j => gsSqR R1 (base + j) / gsSqR R1 base) ∧
              (∀ j < trimStop - base, gsLoBound (trimStop - base) ≤ gsSqR R1 (base + j) / gsSqR R1 base) :=
              ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
                fun j hj => (by have := hch_73 j hj; simpa [s', hj] using this)⟩
            have hdisj_fin : StackDisjoint 0 base trimStop sp frs := fun sl hsl => by
              have hp := hdisj_p sl hsl
              have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = base + 1) → x ≤ base ∨ trimStop ≤ x ∨ x = base + 1 := fun x hx => by
                rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)
              exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
            have hdisj_fin' : StackDisjoint 0 base trimStop sp frs' := fun sl hsl => by rw [hfrs_lt sl hsl]; exact hdisj_fin sl hsl
            have hfk992 : finalKap = 992 := hfin_kap.1 (by omega)
            obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
                hlat2, hinv2, _hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
              run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inl rfl) (by dsimp [cut] at *; omega) (by omega) (by omega) (by omega)
                (by omega : sp ≤ sp + 1) hdisj_fin' hdropOut_ge (Or.inl (by omega)) hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
                ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
                ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), hhdr6.hbase])))
                ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), h56_6])) hregs11
                (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
                (sdThresh_final hsp hfin_kap hs'_lo ((rdW_of_mem_eq hm11_6 _).trans hhdr6.hb1))
                (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
                (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
                (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
            obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3265) (target := lbl_sd_after_final) (by omega) hpc12 dec_3265
              (pc_jal_fwd (idx := 3265) (off := 192) (target := 3313) (by decide) (by omega))
            have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
              ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
            have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
              hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
            have hhdr13 : FrameHdr dlay sp ret 0 base stop b1 cut rep s13 := by
              have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
                hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                  (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                    (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
              exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                     (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                     (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
            have hdt_1_13 : DirtyTrack dlay dropOut 1000 sp frs R1 R2 s1 s13 := fun sl hsl => by
              rw [hsp0] at hsl; exact absurd hsl (Nat.not_lt_zero _)
            have hce_fin : PrimalBlockCE R1 R2 base stop := by
              cases passed
              · obtain ⟨rfl, hcl0, _⟩ := hcl2 rfl
                have hcl0' : PrimalCleanFP 9919 10000 R2 base trimStop := by simpa [hfk992] using hcl0 rfl
                exact primalBlockCE_of_clean hinv2.hdet (primalCleanFP_extend_of_trim_R (by decide) hinv2.hdet (by dsimp [cut] at *; omega) hts_le hstop hcl0' htrim_stop)
              · exact primalBlockCE_of_postMin hinv1.hdet (primalPostMin_extend_of_trim hinv1.hdet (by dsimp [cut] at *; omega) hts_le hstop ((hpass2 rfl).2 rfl) htrim_stop)
            have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
              have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
                r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
                (GuardedRunsLe.of_exact r11)).thenDo r12
              have h13 : GuardedRunsLe regions s12 s13 1 1 := GuardedRunsLe.of_exact r13
              have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
              dsimp only [s'] at hstep_le
              exact (h1.thenDo h13).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
            exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
              FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
              hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
              fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (le_trans hts_le h)),
              fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)),
              fun _ => hce_fin,
              fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
        · -- DUAL (`mode = 1`): impossible when `rep = 0` since `sp = 0 → mode = 0`!
          exfalso; have := hsp0_m0 hsp0; omega
      obtain ⟨sa, passed, R2, MU2, D2, r_tail, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hdt2, hsod2, hbD2, hce2, hBa, hDa, hMUa⟩ := htail
      -- 3313..3316: since `rep = 0`, BOTH `passed = false` AND `passed = true` reach `lbl_sd_pop (3317)`!
      have hto_pop : ∃ spop : State, GuardedRunsLe regions sa spop 28 28 ∧
          spop.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop) ∧ spop.mem = sa.mem ∧ FPRegs dlay.toFPLayout spop := by
        cases passed
        · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := lbl_sd_pop) (by omega) hpca dec_3313
            (Or.inl ⟨by rw [hx10a, getReg_x0]; rfl, pc_branch_fwd (idx := 3313) (off := 16) (target := 3317) (by decide) (by omega)⟩)
          exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1, hmt1, FPRegs.of_sregs (fun r _ => hrt1 r) hregsa⟩
        · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := 3314) (by omega) hpca dec_3313
            (Or.inr ⟨by rw [hx10a, getReg_x0]; decide, rfl⟩)
          obtain ⟨t2, rt2, hpct2, hmt2, hregst2, _, hx6_t2, _⟩ := call_load_fp dlay (idx := 3314) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpct1 dec_3314
            (pc_jal_bwd (idx := 3314) (off := 2091576) (target := 1920) (by decide) (by decide) (by omega) (by omega))
            (FPRegs.of_sregs (fun r _ => hrt1 r) hregsa) ((rdW_of_mem_eq hmt1 _).trans hstka.hsp_w)
          obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_ld_ex (idx := 3315) (addr := dlay.frameAddr sp + 48) (by omega) hpct2 dec_3315
            (by rw [show t2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) by simpa using hx6_t2,
                    show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
          obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_ex (regions := regions) (idx := 3316) (target := lbl_sd_pop) (by omega) hpct3 dec_3316
            (Or.inr ⟨by rw [hx7_t3, rdW_of_mem_eq (hmt2.trans hmt1), hhdra.hrep, hrep0, getReg_x0], rfl⟩)
          exact ⟨t4, ((((GuardedRunsLe.of_exact rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)).mono (by omega) (by omega),
            hpct4, hmt4.trans (hmt3.trans (hmt2.trans hmt1)),
            FPRegs.of_sregs (fun r hr => (hrt4 r).trans (hrt3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregst2⟩
      obtain ⟨spop, r_to_pop, hpc_pop, hm_pop, hregs_pop⟩ := hto_pop
      obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ :=
        run_sd_pop dlay hsp hret hfrs_lt hpc_pop hregs_pop (sdStatic_of_mem_eq hsta hm_pop)
          (hasSDStack_of_mem_eq hstka hm_pop) (hhdra.of_mem_eq hm_pop)
      have hmem_a_f : MemExcept sa sf (fun a => a = dlay.db + 192) := (MemExcept.of_mem_eq hm_pop _).trans hmem_pop
      have hmem_s_f : MemExcept s sf (SlideRunMod dlay sp) :=
        (hmem1.trans hmema).trans (hmem_a_f.mono fun _ h => Or.inr (Or.inl h))
      have hdt_s_f : DirtyTrack dlay dropOut 1000 sp frs R R2 s sf :=
        DirtyTrack.trans (by decide : 0 < 1000) (fun _ _ => le_rfl) (dirtyTrack_compose_frame hdisj_p hdt1 hdt2 hbD2) (fun sl _ => by
          have heq := hmem_a_f (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      have hcy_all : (fuelIn + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 + 1 +
          cySDTail k maxS maxSwaps BuP BuD nodeCapFinal + 28 + 30 ≤ 30 + (0 + 1) * cyOne := by
        dsimp [cyOne]; omega
      exact ⟨sf, R2, MU2, D2, ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo r_to_pop).thenDo r_pop).mono hcy_all hcy_all,
        hpcf, hregsf, hstf, hstkf, hmem_s_f, hlat2, hinv2, hdt_s_f,
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm ho) (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbD2 m hm hc).trans (hbD1 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun h => absurd h hrep1,
        fun _ hm0 => primalBlockCE_of_pre_le hinv1.hdet (hbD1 base (by omega) (Or.inl le_rfl)) (hbD1 stop hstop (Or.inr (Or.inl le_rfl))) (hce2 hm0),
        fun r c hr hc => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl
          have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
            have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
            have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            omega
          have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
          simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)).trans (hBa r c hr hc),
        fun j hj => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
          have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
          simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase]; omega)).trans (hDa j hj),
        fun i j hi hij => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
          have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
          have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
          simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega)).trans (hMUa i j hi hij)⟩
  | succ rem1' ih =>
    intro R MU D s hpow1 hrep0_z hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    have hrep1 : rep = 1 := by rcases hrep with h | h; exact absurd (hrep0_z h) (by omega); exact h
    have hsp1 : 1 ≤ sp := hrep1_sp hrep1
    -- Run `run_sd_inner_lp` -> `Trim` -> `Final/TrimClean`: if `passed = false`, pop; if `passed = true`, loop back with strict `bD[tgt]` drop!
    obtain ⟨s1, R1, MU1, D1, r1, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hdt1_in, hsod1, hbD1, hcl0_1, hcl1_1, hB1, hD1, hMU1⟩ :=
      run_sd_inner_lp dlay p B0 hA hsp hmode hsp0_m0 hb1_2 hq1_lo hq12 hq2_lt hs_lo hs_hi hmaxS_le hmaxS_104 hstop hstop_mCap
        hdropIn_pos hdropIn_ge hp3_kap hp3_drop hp3_clean hcPos hlogC hp3_prof_in hfrs_lt hfrs_sp hdisj_p hchild
        fuelIn R MU D s (hfuelIn R MU D hlat hinv base cut stop (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop_mCap (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop)
        hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    have hdt1 : DirtyTrack dlay dropOut 1000 sp frs R R1 s s1 := dirtyTrack_mono_num hinv.hdet hdropIn_le_out hdt1_in
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 3219) (addr := dlay.frameAddr sp + 8) (by omega) hpc1 dec_3219
      (by rw [hx6_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hx7_2v : s2.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_2, hhdr1.hmode]
    have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6 (by decide)).trans hx6_1
    have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r hr =>
      hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs1
    -- Execute Trim + Final/TrimClean reaching `lbl_sd_after_final (3313)` with CleanFP (if `passed = false`) or strict `bD[tgt]` drop (if `passed = true`)!
    have htail : ∃ (sa : State) (passed : Bool) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
        GuardedRunsLe regions s2 sa (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) ∧
        sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧
        sa.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
        FPRegs dlay.toFPLayout sa ∧ SDStatic dlay sa ∧ HasSDStack dlay (sp + 1) frs' sa ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sa ∧
        MemExcept s1 sa (SlideRunMod dlay sp) ∧ SameRowLat R2 B0 ∧ FPCholeskyInv R2 MU2 D2 k FP_P p.alpha ∧
        DirtyTrack dlay dropOut 1000 sp frs R1 R2 s1 sa ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R1 R2 m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat R2) m ≤ bD (gramMat R1) m) ∧
        (passed = false → (mode = 0 → PrimalCleanFP finalCleanNum 10000 R2 base stop) ∧ (mode = 1 → DualCleanFP finalCleanNum 10000 R2 base stop)) ∧
        (passed = true → (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
          (dropOut : Int) * bD (gramMat R1) (if mode = 0 then base + 1 else stop - 1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sa (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sa (dlay.dAddr j) FP_L_W = D2 j) ∧
        (∀ i j, i < k → j < i → getS sa (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
      rcases hmode with rfl | rfl
      · -- PRIMAL (`mode = 0`)
        obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := 3221) (by omega) hpc2 dec_3220
          (Or.inr ⟨by rw [hx7_2v, getReg_x0], rfl⟩)
        obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3221) (addr := dlay.frameAddr sp + 24) (by omega) hpc3 dec_3221
          (by rw [(hr3 .x6).trans hx6_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3222) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3222
          (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
        have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
        have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
        have hhdr5 : FrameHdr dlay sp ret 0 base stop b1 cut rep s5 := by
          have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
          (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
        obtain ⟨s6, trimStop, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
          run_sd_trim_p dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
            (hA.hD_err R1 MU1 D1 hlat1 hinv1) (stop - cut) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
            (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hstop, show cut + (stop - cut) = stop by dsimp [cut]; omega])
            (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
              (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
        have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
        have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
        have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
        have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
          have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
            hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
          exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
        have hhdr6 : FrameHdr dlay sp ret 0 base stop b1 cut rep s6 := by
          have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hdt_1_6 : DirtyTrack dlay dropOut 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
          have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
        have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
        have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
        have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
        have htrim_stop : ∀ j, trimStop ≤ j → j < stop → (993 / 1000 : ℝ) * gsSqR R1 base ≤ gsSqR R1 j := fun j h1 h2 =>
          htr6 j h1 (by dsimp [cut] at *; omega)
        have hcy_trim : 3 + (35 + (stop - cut) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
          unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
        rcases hout6 with ⟨rfl, hpc6_cl, hx6_6⟩ | ⟨hgt_cut, hpc6_fin, hgs_trim⟩
        · -- Trimmed to `cut` (`rep = 1`): run `run_sd_trim_clean_rep1` on `[base, cut)` at `finalKap`!
          have hprof_tc : (∃ ch : RMChernoffProfile b1 (fun j => gsSqR R1 (base + j) / gsSqR R1 base),
                ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
              (∀ j < b1, gsLoBound b1 ≤ gsSqR R1 (base + j) / gsSqR R1 base) := by
            exact hp3_prof b1 _ hb1_2 (by simp [hrep1])
              (fun j hj => div_pos (gsSqR_pos R1 hinv1.hdet (by omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
              (by rw [Nat.add_zero, div_self (gsSqR_pos R1 hinv1.hdet (by omega)).ne'])
              (lll_gsRatio_ge_200_287 hinv1 hA.halpha_287_200 (by omega))
              (fun j hj2 hjlt => by
                have hcl_d := (hcl0_1 rfl).2.2 j hj2 (by omega)
                have hjle : j ≤ b1 := by omega
                simp only [hjle, ↓reduceIte] at hcl_d
                have hlog := log_dual_of_cleanFP_slk hinv1.hdet (by omega) hlogC (base := base) (start := 1) (i := j)
                  (by omega) (by omega) (by omega) (by unfold FP_MAX_Q at hmaxS_104; omega)
                  hcl_d (gsSqR_pos R1 hinv1.hdet (by omega))
                  (fun u => Real.log (gsSqR R1 (base + u) / gsSqR R1 base)) (fun _ _ => rfl)
                simpa only [show j + 1 - 1 = j by omega] using hlog)
          obtain ⟨sa, passed, R2, MU2, D2, r7, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hdt7, hsod7, hbD7, hcl7, hpass7, hBa, hDa, hMUa⟩ :=
            run_sd_trim_clean_rep1 dlay p B0 hA R1 MU1 D1 hsp1 hsp (Or.inl rfl) hb1_2 hs_lo (by omega) hstop
              hfin_kap hdropOut_eq hdropOut_ge hfrs_lt hdisj_p hlat1 hinv1
              ⟨rmChernoffProfileProvider_of_unclamped hprof_tc.1, hprof_tc.2⟩
              hpc6_cl hx6_6 hregs6 hst6 hstk6 (by rwa [hrep1] at hhdr6) hB6 hD6 hMU6
          have hstep_le := cyDirectStep_mono_q_nc (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (by omega : b1 ≤ maxS) hnc_p3_le
          have hrun_2_a := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo r7
          exact ⟨sa, passed, R2, MU2, D2, hrun_2_a.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
            hpca, hx10a, hregsa, hsta, hstka, by rwa [← hrep1] at hhdra,
            hmem_1_6_sr.trans hmema, hlat2, hinv2,
            dirtyTrack_compose_frame hdisj_p hdt_1_6 hdt7 hbD7, hsod7, hbD7,
            fun hp0 => by
              obtain ⟨rfl, h0, _⟩ := hcl7 hp0
              have h0' : PrimalCleanFP finalCleanNum 10000 R2 base cut := by rw [hfin_clean]; exact h0 rfl
              exact ⟨fun _ => primalCleanFP_extend_of_trim_R hfin_le_9930 hinv2.hdet (by dsimp [cut]; omega) (by dsimp [cut]; omega) hstop h0' htrim_stop, fun h => by omega⟩,
            hpass7, hBa, hDa, hMUa⟩
        · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3260) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc6_fin dec_3260
            (pc_jal_bwd (idx := 3260) (off := 2091792) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
          have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
          obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3261) (rd := .x10) (rd_nat := 0) (by omega) hpc7 dec_3261 (by decide) (by decide) (by decide)
          obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3262) (addr := dlay.frameAddr sp + 16) (by omega) hpc8 dec_3262
            (by rw [hr8 .x6 (by decide), hx6_7v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
          obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3263) (addr := dlay.frameAddr sp + 56) (by omega) hpc9 dec_3263
            (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
          obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3264) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3264
            (pc_jal_bwd (idx := 3264) (off := 2095884) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
          have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
          let s' := trimStop - base
          have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
          have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
          have hts_le : trimStop ≤ stop := by dsimp [cut] at hthi; omega
          have hprof_sd := slideDualProfileU_of_cleanFP R1 hinv1.hdet base s' b1 pbCap childCleanNum p3CleanNum childSLK
            (by omega) hp3Pos hlogC hlogP3 hb1_2 hb1_106 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
            (fun j hj => (hinv1.hlov (base + j) (by dsimp [s'] at hj; omega)).trans
              (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (base + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
            (by simpa only [cut, ↓reduceIte] using (hcl0_1 rfl).1)
            (primalCleanFP_shrink_right (a := base + (b1 - 1)) (stop' := base + min pbCap s')
              (stop := base + min (2 * b1 - 1) (stop - base)) (by dsimp [s']; omega) (by dsimp [s']; omega) (by omega)
              (by simpa only [cut, ↓reduceIte, show base + b1 - 1 = base + (b1 - 1) by omega] using (hcl0_1 rfl).2.1))
            (fun i hi2 his => (hcl0_1 rfl).2.2 i hi2 (by dsimp [s'] at his; omega))
            (by simpa only [show base + (s' - 1) = trimStop - 1 by dsimp [s']; omega] using hgs_trim)
          obtain ⟨hch_prov, hch_73⟩ :=
            hcert s' (fun u => if u < s' then gsSqR R1 (base + u) / gsSqR R1 base else 1) hs'_lo hs'_hi
              (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
              hprof_sd
          have hprof_fin : ChernoffProfileProvider (trimStop - base) nodeCapFinal (fun j => gsSqR R1 (base + j) / gsSqR R1 base) ∧
            (∀ j < trimStop - base, gsLoBound (trimStop - base) ≤ gsSqR R1 (base + j) / gsSqR R1 base) :=
            ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
              fun j hj => (by have := hch_73 j hj; simpa [s', hj] using this)⟩
          have hdisj_fin' : StackDisjoint 0 base trimStop sp frs' := fun sl hsl => by
            rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
            have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = base + 1) → x ≤ base ∨ trimStop ≤ x ∨ x = base + 1 := fun x hx => by
              rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)
            exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
          obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
              hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
            run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inl rfl) (by dsimp [cut] at *; omega) (by omega) (by omega) (by omega)
              (by omega : sp ≤ sp + 1) hdisj_fin' hdropOut_ge (Or.inl (by omega)) hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
              ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
              ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), hhdr6.hbase])))
              ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), h56_6])) hregs11
              (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
              (sdThresh_final hsp hfin_kap hs'_lo ((rdW_of_mem_eq hm11_6 _).trans hhdr6.hb1))
              (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
          obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3265) (target := lbl_sd_after_final) (by omega) hpc12 dec_3265
            (pc_jal_fwd (idx := 3265) (off := 192) (target := 3313) (by decide) (by omega))
          have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
            ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
          have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
            hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
          have hhdr13 : FrameHdr dlay sp ret 0 base stop b1 cut rep s13 := by
            have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                  (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
            exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                   (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                   (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
          have hdt_1_13 : DirtyTrack dlay dropOut 1000 sp frs R1 R2 s1 s13 :=
            dirtyTrack_compose_frame hdisj_p hdt_1_6
              (fun sl hsl => by
                have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                  (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
                rwa [hfrs_lt sl hsl] at h1)
              (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)))
          have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
            have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
              r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
              (GuardedRunsLe.of_exact r11)).thenDo r12
            have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
            dsimp only [s'] at hstep_le
            exact (h1.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
          exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
            FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
            hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
            fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (le_trans hts_le h)),
            fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)),
            fun hp0 => by
              obtain ⟨rfl, h0, _⟩ := hcl2 hp0
              have h0' : PrimalCleanFP finalCleanNum 10000 R2 base trimStop := by rw [hfin_clean]; exact h0 rfl
              exact ⟨fun _ => primalCleanFP_extend_of_trim_R hfin_le_9930 hinv2.hdet (by dsimp [cut] at *; omega) hts_le hstop h0' htrim_stop, fun h => by omega⟩,
            fun hp1 => by have h := (hpass2 hp1).1; rwa [← hdropOut_eq] at h,
            fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
      · -- DUAL (`mode = 1`)
        obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := lbl_sd_trim_d_init) (by omega) hpc2 dec_3220
          (Or.inl ⟨by rw [hx7_2v, getReg_x0]; decide, pc_branch_fwd (idx := 3220) (off := 184) (target := 3266) (by decide) (by omega)⟩)
        obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3266) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_3266
          (by rw [(hr3 .x6).trans hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3267) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3267
          (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
        have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
        have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
        have hhdr5 : FrameHdr dlay sp ret 1 base stop b1 cut rep s5 := by
          have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
          (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
        obtain ⟨s6, trimBase, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
          run_sd_trim_d dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
            (hA.hD_err R1 MU1 D1 hlat1 hinv1) (cut - base) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
            (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hbase, show cut - (cut - base) = base by dsimp [cut]; omega])
            (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
              (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
        have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
        have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
        have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
        have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
          have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
            hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
          exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
        have hhdr6 : FrameHdr dlay sp ret 1 base stop b1 cut rep s6 := by
          have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hdt_1_6 : DirtyTrack dlay dropOut 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
          have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
        have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
        have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
        have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
        have htrim_base : ∀ j, base ≤ j → j < trimBase → (993 / 1000 : ℝ) * gsSqR R1 j ≤ gsSqR R1 (stop - 1) := fun j h1 h2 =>
          htr6 j (by dsimp [cut] at *; omega) h2
        have hcy_trim : 3 + (35 + (cut - base) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
          unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
        rcases hout6 with ⟨rfl, hpc6_cl, hx6_6⟩ | ⟨hlt_cut, hpc6_fin, hgs_trim⟩
        · -- Trimmed to `cut` (`rep = 1`): run `run_sd_trim_clean_rep1` on `[cut, stop)` at `finalKap`!
          have hprof_tc : (∃ ch : RMChernoffProfile b1 (fun j => gsSqR R1 (stop - b1 + (b1 - 1)) / gsSqR R1 (stop - b1 + (b1 - 1 - j))),
                ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
              (∀ j < b1, gsLoBound b1 ≤ gsSqR R1 (stop - b1 + (b1 - 1)) / gsSqR R1 (stop - b1 + (b1 - 1 - j))) := by
            exact hp3_prof b1 _ hb1_2 (by simp [hrep1])
              (fun j hj => div_pos (gsSqR_pos R1 hinv1.hdet (by omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
              (by rw [Nat.sub_zero, div_self (gsSqR_pos R1 hinv1.hdet (by omega)).ne'])
              (lll_dualGsRatio_ge_200_287 hinv1 hA.halpha_287_200 (by omega))
              (fun j hj2 hjlt => by
                have hcLast : 0 < gsSqR R1 (stop - b1 + (b1 - 1)) := gsSqR_pos R1 hinv1.hdet (by omega)
                let dFwd : Nat → ℝ := fun r => Real.log (gsSqR R1 (stop - b1 + r) / gsSqR R1 (stop - b1 + (b1 - 1)))
                have hd_rev : ∀ t < b1, Real.log (gsSqR R1 (stop - b1 + (b1 - 1)) / gsSqR R1 (stop - b1 + (b1 - 1 - t))) = -dFwd (b1 - 1 - t) := fun t ht => by
                  have hp : 0 < gsSqR R1 (stop - b1 + (b1 - 1 - t)) := gsSqR_pos R1 hinv1.hdet (by omega)
                  dsimp only [dFwd]; rw [Real.log_div hcLast.ne' hp.ne', Real.log_div hp.ne' hcLast.ne']; ring
                have hcl_p := (hcl1_1 rfl).2.2 j hj2 (by omega)
                have hjle : j ≤ b1 := by omega
                simp only [hjle, ↓reduceIte] at hcl_p
                have hcl_p' : PrimalCleanFP childCleanNum 10000 R1 (stop - b1 + (b1 - 1 - j)) (stop - b1 + (b1 - 1)) := by
                  simpa only [show stop - b1 + (b1 - 1 - j) = stop - 1 - j by omega,
                    show stop - b1 + (b1 - 1) = stop - 1 by omega] using hcl_p
                have hlogP := log_primal_of_cleanFP_slk hinv1.hdet (by omega) hlogC (base := stop - b1) (i := b1 - 1 - j) (stop := b1 - 1)
                  (by omega) (by omega) (by omega) (by unfold FP_MAX_Q at hmaxS_104; omega)
                  hcl_p' hcLast dFwd (fun _ _ => rfl)
                have hsum_eq : ∑ u ∈ Finset.Ico 1 j, Real.log (gsSqR R1 (stop - b1 + (b1 - 1)) / gsSqR R1 (stop - b1 + (b1 - 1 - u))) =
                    - ∑ r ∈ Finset.Ico (b1 - 1 - j + 1) (b1 - 1), dFwd r := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_bij (fun u _ => b1 - 1 - u) ?_ ?_ ?_ ?_
                  · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
                  · intro u1 hu1 u2 hu2 heq; simp only [Finset.mem_Ico] at hu1 hu2; omega
                  · intro r hr; simp only [Finset.mem_Ico] at hr
                    exact ⟨b1 - 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro u hu; exact hd_rev u (by have := (Finset.mem_Ico.mp hu).2; omega)
                dsimp only [] at hlogP
                rw [show b1 - 1 - (b1 - 1 - j) = j by omega] at hlogP
                rw [hsum_eq, hd_rev j hjlt]
                linarith)
          obtain ⟨sa, passed, R2, MU2, D2, r7, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hdt7, hsod7, hbD7, hcl7, hpass7, hBa, hDa, hMUa⟩ :=
            run_sd_trim_clean_rep1 dlay p B0 hA R1 MU1 D1 hsp1 hsp (Or.inr rfl) hb1_2 hs_lo (by omega) hstop
              hfin_kap hdropOut_eq hdropOut_ge hfrs_lt hdisj_p hlat1 hinv1
              ⟨rmChernoffProfileProvider_of_unclamped hprof_tc.1, hprof_tc.2⟩
              hpc6_cl hx6_6 hregs6 hst6 hstk6 (by rwa [hrep1] at hhdr6) hB6 hD6 hMU6
          have hstep_le := cyDirectStep_mono_q_nc (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (by omega : b1 ≤ maxS) hnc_p3_le
          have hrun_2_a := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo r7
          exact ⟨sa, passed, R2, MU2, D2, hrun_2_a.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
            hpca, hx10a, hregsa, hsta, hstka, by cases hrep1; exact hhdra,
            hmem_1_6_sr.trans hmema, hlat2, hinv2,
            dirtyTrack_compose_frame hdisj_p hdt_1_6 hdt7 hbD7, hsod7, hbD7,
            fun hp0 => by
              obtain ⟨rfl, _, h1⟩ := hcl7 hp0
              have h1' : DualCleanFP finalCleanNum 10000 R2 cut stop := by rw [hfin_clean]; exact h1 rfl
              exact ⟨fun h => by omega, fun _ => dualCleanFP_extend_of_trim_R hfin_le_9930 hinv2.hdet (by dsimp [cut]; omega) (by dsimp [cut]; omega) hstop h1' htrim_base⟩,
            hpass7, hBa, hDa, hMUa⟩
        · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3306) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc6_fin dec_3306
            (pc_jal_bwd (idx := 3306) (off := 2091608) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
          have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
          obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3307) (rd := .x10) (rd_nat := 1) (by omega) hpc7 dec_3307 (by decide) (by decide) (by decide)
          obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3308) (addr := dlay.frameAddr sp + 56) (by omega) hpc8 dec_3308
            (by rw [hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
          obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3309) (addr := dlay.frameAddr sp + 24) (by omega) hpc9 dec_3309
            (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
          obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3310) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3310
            (pc_jal_bwd (idx := 3310) (off := 2095700) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
          have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
          let s' := stop - trimBase
          have htb_ge : base ≤ trimBase := by dsimp [cut] at htlo; omega
          have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
          have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
          have hprof_sd := slideDualProfileU_of_cleanFP_dualSlide R1 hinv1.hdet trimBase s' b1 pbCap childCleanNum p3CleanNum childSLK
            (by omega) hp3Pos hlogC hlogP3 hb1_2 hb1_106 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
            (fun j hj => (hinv1.hlov (trimBase + j) (by dsimp [s'] at hj; omega)).trans
              (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (trimBase + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
            (by simpa only [show trimBase + (s' - b1) = cut by dsimp [s', cut]; omega, show trimBase + s' = stop by dsimp [s']; omega] using (hcl1_1 rfl).1)
            (by
              have hdb := dualCleanFP_raise_left hinv1.hdet (a := stop - min (2 * b1 - 1) (stop - base))
                (a' := trimBase + (s' - min pbCap s')) (stop := cut + 1)
                (by dsimp [s']; omega) (by dsimp [s', cut]; omega) (by dsimp [cut]; omega) (hcl1_1 rfl).2.1
              simpa only [show trimBase + (s' - b1) + 1 = cut + 1 by dsimp [s', cut]; omega] using hdb)
            (fun u hu2 hus => by
              have h := (hcl1_1 rfl).2.2 u hu2 (by dsimp [s'] at hus; omega)
              simpa only [show trimBase + (s' - 1 - u) = stop - 1 - u by dsimp [s']; omega,
                show trimBase + (s' - if u ≤ b1 then 1 else b1) = stop - if u ≤ b1 then 1 else b1 by dsimp [s']; split_ifs <;> omega] using h)
            (by simpa only [show trimBase + (s' - 1) = stop - 1 by dsimp [s']; omega] using hgs_trim)
          obtain ⟨hch_prov, hch_73⟩ :=
            hcert s' (fun u => if u < s' then gsSqR R1 (trimBase + (s' - 1)) / gsSqR R1 (trimBase + (s' - 1 - u)) else 1) hs'_lo hs'_hi
              (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)))
              hprof_sd
          have hprof_fin : ChernoffProfileProvider (stop - trimBase) nodeCapFinal (fun j => gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) ∧
            (∀ j < stop - trimBase, gsLoBound (stop - trimBase) ≤ gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) :=
            ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
              fun j hj => (by have := hch_73 j hj; simpa [s', hj] using this)⟩
          have hdisj_fin' : StackDisjoint 1 trimBase stop sp frs' := fun sl hsl => by
            rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
            have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = stop - 1) → x ≤ trimBase ∨ stop ≤ x ∨ x = stop - 1 := fun x hx => by
              rcases hx with h | h | h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
            exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
          obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
              hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
            run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inr rfl) (by dsimp [cut] at *; omega) (by omega) hstop (by omega)
              (by omega : sp ≤ sp + 1) hdisj_fin' hdropOut_ge (Or.inl (by omega)) hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
              ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
              ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), h56_6])))
              ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), hhdr6.hstop])) hregs11
              (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
              (sdThresh_final hsp hfin_kap hs'_lo ((rdW_of_mem_eq hm11_6 _).trans hhdr6.hb1))
              (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
          obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3311) (target := lbl_sd_after_final) (by omega) hpc12 dec_3311
            (pc_jal_fwd (idx := 3311) (off := 8) (target := 3313) (by decide) (by omega))
          have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
            ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
          have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
            hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
          have hhdr13 : FrameHdr dlay sp ret 1 base stop b1 cut rep s13 := by
            have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                  (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
            exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                   (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                   (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
          have hdt_1_13 : DirtyTrack dlay dropOut 1000 sp frs R1 R2 s1 s13 :=
            dirtyTrack_compose_frame hdisj_p hdt_1_6
              (fun sl hsl => by
                have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                  (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
                rwa [hfrs_lt sl hsl] at h1)
              (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)))
          have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
            have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
              r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
              (GuardedRunsLe.of_exact r11)).thenDo r12
            have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
            dsimp only [s'] at hstep_le
            exact (h1.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
          exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
            FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
            hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
            fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr h),
            fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)),
            fun hp0 => by
              obtain ⟨rfl, _, h1⟩ := hcl2 hp0
              have h1' : DualCleanFP finalCleanNum 10000 R2 trimBase stop := by rw [hfin_clean]; exact h1 rfl
              exact ⟨fun h => by omega, fun _ => dualCleanFP_extend_of_trim_R hfin_le_9930 hinv2.hdet htb_ge (by dsimp [cut] at *; omega) hstop h1' htrim_base⟩,
            fun hp1 => by have h := (hpass2 hp1).1; rwa [← hdropOut_eq] at h,
            fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
    obtain ⟨sa, passed, R2, MU2, D2, r_tail, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hdrop2, hBa, hDa, hMUa⟩ := htail
    have hmem_s_a : MemExcept s sa (SlideRunMod dlay sp) := hmem1.trans hmema
    have hdt_s_a : DirtyTrack dlay dropOut 1000 sp frs R R2 s sa := dirtyTrack_compose_frame hdisj_p hdt1 hdt2 hbD2
    have hsod_s_a : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R2 m hm := fun m hm ho =>
      spanOrDropB_compose_le hm (hsod1 m hm ho) (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
    have hbD_s_a : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc =>
      (hbD2 m hm hc).trans (hbD1 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
    cases passed
    · -- Clean (`passed = false`): 3313 taken -> `run_sd_pop`!
      obtain ⟨spop, r_pop_br, hpc_pop, hm_pop, hr_pop_br⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := lbl_sd_pop) (by omega) hpca dec_3313
        (Or.inl ⟨by rw [hx10a, getReg_x0]; rfl, pc_branch_fwd (idx := 3313) (off := 16) (target := 3317) (by decide) (by omega)⟩)
      obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ :=
        run_sd_pop dlay hsp hret hfrs_lt hpc_pop (FPRegs.of_sregs (fun r _ => hr_pop_br r) hregsa)
          (sdStatic_of_mem_eq hsta hm_pop) (hasSDStack_of_mem_eq hstka hm_pop) (hhdra.of_mem_eq hm_pop)
      have hmem_a_f : MemExcept sa sf (fun a => a = dlay.db + 192) := (MemExcept.of_mem_eq hm_pop _).trans hmem_pop
      have hdt_s_f : DirtyTrack dlay dropOut 1000 sp frs R R2 s sf :=
        DirtyTrack.trans (by decide : 0 < 1000) (fun _ _ => le_rfl) hdt_s_a (fun sl _ => by
          have heq := hmem_a_f (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      have hcy_fin : (fuelIn + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 + 1 +
          cySDTail k maxS maxSwaps BuP BuD nodeCapFinal + 1 + 30 ≤ 30 + (rem1' + 1 + 1) * cyOne := by
        have h1 : 1 * cyOne ≤ (rem1' + 1 + 1) * cyOne := Nat.mul_le_mul_right _ (by omega)
        dsimp [cyOne] at h1 ⊢; omega
      exact ⟨sf, R2, MU2, D2, ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo (GuardedRunsLe.of_exact r_pop_br)).thenDo r_pop).mono hcy_fin hcy_fin,
        hpcf, hregsf, hstf, hstkf, hmem_s_a.trans (hmem_a_f.mono fun _ h => Or.inr (Or.inl h)),
        hlat2, hinv2, hdt_s_f, hsod_s_a, hbD_s_a, fun _ => hcl2 rfl,
        fun h => absurd h (by omega),
        fun r c hr hc => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
            have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
            have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            omega
          have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
          simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)).trans (hBa r c hr hc),
        fun j hj => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
          have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
          simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase]; omega)).trans (hDa j hj),
        fun i j hi hij => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
          have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
          have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
          simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega)).trans (hMUa i j hi hij)⟩
    · -- Progress (`passed = true`, `rep = 1`): 3313 not taken -> 3314..3316 taken -> jump to `3125` -> apply `ih`!
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := 3314) (by omega) hpca dec_3313
        (Or.inr ⟨by rw [hx10a, getReg_x0]; decide, rfl⟩)
      obtain ⟨t2, rt2, hpct2, hmt2, hregst2, _, hx6_t2, _⟩ := call_load_fp dlay (idx := 3314) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpct1 dec_3314
        (pc_jal_bwd (idx := 3314) (off := 2091576) (target := 1920) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hrt1 r) hregsa) ((rdW_of_mem_eq hmt1 _).trans hstka.hsp_w)
      obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_ld_ex (idx := 3315) (addr := dlay.frameAddr sp + 48) (by omega) hpct2 dec_3315
        (by rw [show t2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) by simpa using hx6_t2,
                show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_ex (regions := regions) (idx := 3316) (target := lbl_sd_frame_start) (by omega) hpct3 dec_3316
        (Or.inl ⟨by rw [hx7_t3, rdW_of_mem_eq (hmt2.trans hmt1), hhdra.hrep, hrep1, getReg_x0]; decide,
          pc_branch_bwd (idx := 3316) (off := 7428) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hmt4_a : t4.mem = sa.mem := hmt4.trans (hmt3.trans (hmt2.trans hmt1))
      have hregs_t4 : FPRegs dlay.toFPLayout t4 := FPRegs.of_sregs (fun r hr =>
        (hrt4 r).trans (hrt3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregst2
      have hdrop_tgt : (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
          (dropOut : Int) * bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) := by
        have h1 := hdrop2 rfl
        have h2 := hbD1 (if mode = 0 then base + 1 else stop - 1) (by split_ifs <;> omega) (Or.inr (Or.inr (Or.inr rfl)))
        have h3 := mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ (dropOut : Int))
        linarith
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
        ih R2 MU2 D2 t4 (fun _ => powDrop_step hdropOut_pos (hpow1 hrep1) hdrop_tgt) (fun h => by omega) hlat2 hinv2 hpct4 hregs_t4
          (sdStatic_of_mem_eq hsta hmt4_a) (hasSDStack_of_mem_eq hstka hmt4_a) (hhdra.of_mem_eq hmt4_a)
          (fun r c hr hc => by rw [getS_of_mem_eq hmt4_a]; exact hBa r c hr hc)
          (fun j hj => by rw [getS_of_mem_eq hmt4_a]; exact hDa j hj)
          (fun i j hi hij => by rw [getS_of_mem_eq hmt4_a]; exact hMUa i j hi hij)
      have hrun_one : GuardedRunsLe regions s t4 cyOne cyOne := by
        have h1 := (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo (GuardedRunsLe.of_exact rt1)).thenDo rt2).thenDo
          (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)
        exact h1.mono (by dsimp [cyOne]; omega) (by dsimp [cyOne]; omega)
      have hcy_rec : cyOne + (30 + (rem1' + 1) * cyOne) ≤ 30 + (rem1' + 1 + 1) * cyOne := by ring_nf; omega
      have hdt_s_t4 : DirtyTrack dlay dropOut 1000 sp frs R R2 s t4 :=
        DirtyTrack.trans (by decide : 0 < 1000) (fun _ _ => le_rfl) hdt_s_a (fun _ _ => ⟨fun h => (rdW_of_mem_eq hmt4_a _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hmt4_a _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      exact ⟨sf, Rf, MUf, Df, (hrun_one.thenDo rf).mono hcy_rec hcy_rec, hpcf, hregsf, hstf, hstkf,
        (hmem_s_a.trans (MemExcept.of_mem_eq hmt4_a _)).trans hmemf, hlatf, hinvf,
        dirtyTrack_compose_frame hdisj_p hdt_s_t4 hdtf hbDf,
        fun m hm ho => spanOrDropB_compose_le hm (hsod_s_a m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD_s_a m hm hc), hclf,
        fun h => absurd h (by omega),
        hBf, hDf, hMUf⟩

/-- Verified Frame Push + Outer Loop (`lbl_sd_cut_ok = 3110..3321`). -/
theorem run_sd_push_and_frame {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {sp ret mode base stop b1 pbCap maxS rep q1 q2 cySmall cyMid cyLarge nodeCapP3 nodeCapFinal : Nat}
    {dropIn dropOut fuelOut fuelIn childCleanNum childSLK p3Kap p3CleanNum finalKap finalCleanNum : Nat}
    {frs : Fin 3 → SDBoundaries} {s : State}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hsp0_m0 : sp = 0 → mode = 0) (hrep : rep = 0 ∨ rep = 1)
    (hsp_rep0 : rep = 0 → sp = 0) (hrep1_sp : rep = 1 → 1 ≤ sp)
    (htrim_ce : rep = 0 → checkTrimCE childCleanNum b1 (stop - base) = true)
    (hb1_2 : 2 ≤ b1) (hb1_106 : b1 ≤ 114) (hq1_lo : 2 ≤ q1) (hq12 : q1 ≤ q2) (hq2_lt : q2 < b1) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_104 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdropIn_pos : 0 < dropIn) (hdropIn_ge : 954 ≤ dropIn) (hdropIn_le_out : dropIn ≤ dropOut)
    (hdropOut_eq : dropOut = finalKap + 1)
    (hp3_kap : (sp < 2 → p3Kap = 953) ∧ (sp = 2 → p3Kap = 953))
    (hfin_kap : (sp < 2 → finalKap = 992) ∧ (sp = 2 → finalKap = 953))
    (hp3_drop : p3Kap + 1 ≤ dropIn) (hp3_clean : p3CleanNum = 10 * p3Kap - 1)
    (hfin_clean : finalCleanNum = 10 * finalKap - 1) (hfin_le_9930 : finalCleanNum ≤ 9930)
    (hnc_p3_le : nodeCapP3 ≤ nodeCapFinal)
    (hfuelOut : rep = 1 → ∀ m ≤ mCap, m ≤ k → (dropOut : Int) ^ fuelOut * bD (gramMat R) m < (1000 : Int) ^ fuelOut)
    (hfuelIn : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      ∀ b1 b2 b3, b1 ≤ mCap → b2 ≤ mCap → b3 ≤ mCap → b1 ≤ k → b2 ≤ k → b3 ≤ k →
        (dropIn : Int) ^ fuelIn * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) < (1000 : Int) ^ fuelIn)
    (hcPos : 9529 ≤ childCleanNum) (hp3Pos : 0 < p3CleanNum)
    (hlogC : Real.log ((10000 : ℝ) / (childCleanNum : ℝ)) ≤ (childSLK : ℝ) / 16777216)
    (hlogP3 : Real.log ((10000 : ℝ) / (p3CleanNum : ℝ)) ≤ (pbSlackOf childSLK : ℝ) / 16777216)
    (hcert : ∀ (s : Nat) (gsRatio : Nat → ℝ), b1 < s → s ≤ maxS → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfileU s b1 pbCap 6059441 childSLK (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCapFinal gsRatio ∧
      (∀ j < s, gsLoBound s ≤ gsRatio j))
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q →
      q ≤ (if rep = 1 then b1 else min (2 * b1 - 1) (stop - base) - (b1 - 1)) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat114 j + childSLK) : Nat) : ℝ) / 16777216) →
      (∃ ch : RMChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 mCap mode b1 sp q1 q2 cySmall cyMid cyLarge dropIn childCleanNum)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 b1)
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1))
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cySDFrame k maxS b1 q1 q2 maxSwaps BuP BuD fuelOut fuelIn cySmall cyMid cyLarge nodeCapP3 nodeCapFinal rep - 25)
        (cySDFrame k maxS b1 q1 q2 maxSwaps BuP BuD fuelOut fuelIn cySmall cyMid cyLarge nodeCapP3 nodeCapFinal rep - 25) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay dropOut 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP finalCleanNum 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP finalCleanNum 10000 Rf base stop)) ∧
      (rep = 0 → mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  let cut := if mode = 0 then base + b1 else stop - b1
  have hdb_lt := dlay.db_lt_pow64
  have hdb24w := dlay.dbHdr_ok.word (show 24 < 62 by decide)
  have hdb24r := dlay.dbHdr_ok.toRead.word (show 24 < 62 by decide)
  have hf_w : ∀ off, off < 7 → (dlay.frameAddr sp + 8 * off) + 8 ≤ MEMORY_BYTES ∧
      (dlay.frameAddr sp + 8 * off) % 8 = 0 ∧ regions.permits image (dlay.frameAddr sp + 8 * off) 8 true = true := fun off hoff => by
    have h := dlay.dbHdr_ok.word (show 32 + 10 * sp + off < 62 by omega)
    have ha : dlay.db + 8 * (32 + 10 * sp + off) = dlay.frameAddr sp + 8 * off := by unfold FPSlideDualLayout.frameAddr; omega
    rwa [ha] at h
  -- 3110..3124: push frame at `sp`, set `sd_sp := sp + 1`
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 3110) (by omega) hpc dec_3110
    (pc_jal_bwd (idx := 3110) (off := 2092340) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3111) (addr := dlay.db + 192) (by omega) hpc1 dec_3111
    (by rw [hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 sp := by rw [hx6_2, rdW_of_mem_eq hm1, hstk.hsp_w]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_nat_ex (regions := regions) (idx := 3112) (rd := .x7) (off := 1) (by omega) hpc2 dec_3112 hx6_2v (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 3113) (addr := dlay.db + 192) (by omega) hpc3 dec_3113
    (by rw [hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24w.1 hdb24w.2.1 hdb24w.2.2
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 3114) (rd := .x7) (rd_nat := 80) (by omega) hpc4 dec_3114 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_mul_nat_ex (idx := 3115) (by omega) hpc5 dec_3115 ((hr5 .x6 (by decide)).trans ((hr4 .x6).trans ((hr3 .x6 (by decide)).trans hx6_2v))) hx7_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3116) (by omega) hpc6 dec_3116
    ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1))))) hx6_6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_addi_nat_ex (regions := regions) (idx := 3117) (rd := .x6) (off := 256) (by omega) hpc7 dec_3117 hx6_7 (by decide) (by decide) (by decide)
  have hx6_8v : s8.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by
    rw [hx6_8]; congr 1; unfold FPSlideDualLayout.frameAddr; ring
  have hkeep_reg : ∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s8.getReg r = s.getReg r := fun r h3 h5 h6 h7 =>
    (hr8 r h6).trans ((hr7 r h6).trans ((hr6 r h6).trans ((hr5 r h7).trans ((hr4 r).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r h3 h5 h6)))))))
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x3 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hkeep_reg r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2) hregs
  have hm8_4 : s8.mem = s4.mem := hm8.trans (hm7.trans (hm6.trans hm5))
  -- 3118..3124: store 7 header words at `fp[0..48]`
  obtain ⟨s9, r9, hpc9, hsd9_eq, hsd9_ne, hr9⟩ := step_sd_ex (idx := 3118) (addr := dlay.frameAddr sp + 0) (by omega) hpc8 dec_3118
    (by rw [hx6_8v, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 0 (by decide)).1 (hf_w 0 (by decide)).2.1 (hf_w 0 (by decide)).2.2
  obtain ⟨s10, r10, hpc10, hsd10_eq, hsd10_ne, hr10⟩ := step_sd_ex (idx := 3119) (addr := dlay.frameAddr sp + 8) (by omega) hpc9 dec_3119
    (by rw [hr9 .x6, hx6_8v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 1 (by decide)).1 (hf_w 1 (by decide)).2.1 (hf_w 1 (by decide)).2.2
  obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 3120) (addr := dlay.frameAddr sp + 16) (by omega) hpc10 dec_3120
    (by rw [hr10 .x6, hr9 .x6, hx6_8v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 2 (by decide)).1 (hf_w 2 (by decide)).2.1 (hf_w 2 (by decide)).2.2
  obtain ⟨s12, r12, hpc12, hsd12_eq, hsd12_ne, hr12⟩ := step_sd_ex (idx := 3121) (addr := dlay.frameAddr sp + 24) (by omega) hpc11 dec_3121
    (by rw [hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 3 (by decide)).1 (hf_w 3 (by decide)).2.1 (hf_w 3 (by decide)).2.2
  obtain ⟨s13, r13, hpc13, hsd13_eq, hsd13_ne, hr13⟩ := step_sd_ex (idx := 3122) (addr := dlay.frameAddr sp + 32) (by omega) hpc12 dec_3122
    (by rw [hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 4 (by decide)).1 (hf_w 4 (by decide)).2.1 (hf_w 4 (by decide)).2.2
  obtain ⟨s14, r14, hpc14, hsd14_eq, hsd14_ne, hr14⟩ := step_sd_ex (idx := 3123) (addr := dlay.frameAddr sp + 40) (by omega) hpc13 dec_3123
    (by rw [hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 5 (by decide)).1 (hf_w 5 (by decide)).2.1 (hf_w 5 (by decide)).2.2
  obtain ⟨s15, r15, hpc15, hsd15_eq, hsd15_ne, hr15⟩ := step_sd_ex (idx := 3124) (addr := dlay.frameAddr sp + 48) (by omega) hpc14 dec_3124
    (by rw [hr14 .x6, hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 6 (by decide)).1 (hf_w 6 (by decide)).2.1 (hf_w 6 (by decide)).2.2
  have hmem_s_15_tight : MemExcept s s15 (fun a => a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) := fun a ha hne => by
    have hnot : ∀ off, off ≤ 48 → a ≠ dlay.frameAddr sp + off := fun off ho heq => hne (Or.inr (by rw [heq]; unfold InRange; omega))
    rw [hsd15_ne a ha (hnot 48 (by omega)), hsd14_ne a ha (hnot 40 (by omega)), hsd13_ne a ha (hnot 32 (by omega)),
        hsd12_ne a ha (hnot 24 (by omega)), hsd11_ne a ha (hnot 16 (by omega)), hsd10_ne a ha (hnot 8 (by omega)),
        hsd9_ne a ha (hnot 0 (by omega)), rdW_of_mem_eq hm8_4, hsd4_ne a ha (fun h => hne (Or.inl h)),
        rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
  have hmem_s_15 : MemExcept s s15 (SlideRunMod dlay sp) :=
    hmem_s_15_tight.mono fun a h => by
      rcases h with rfl | hrg
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange at hrg ⊢; omega⟩)
  have hregs15 : FPRegs dlay.toFPLayout s15 := FPRegs.of_sregs (fun r _ =>
    (hr15 r).trans ((hr14 r).trans ((hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans (hr9 r))))))) hregs8
  have hhdr15 : FrameHdr dlay sp ret mode base stop b1 cut rep s15 := by
    have hne : ∀ o1 o2 : Nat, o1 ≠ o2 → dlay.frameAddr sp + o1 ≠ dlay.frameAddr sp + o2 := fun _ _ h => by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 24 (by decide)),
          hsd11_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 16 (by decide)),
          hsd10_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 8 (by decide)),
          hsd9_eq, hkeep_reg .x1 (by decide) (by decide) (by decide) (by decide), hra]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 24 (by decide)),
          hsd11_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 16 (by decide)),
          hsd10_eq, hr9 .x10, hkeep_reg .x10 (by decide) (by decide) (by decide) (by decide), hx10]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 24 (by decide)),
          hsd11_eq, hr10 .x11, hr9 .x11, hkeep_reg .x11 (by decide) (by decide) (by decide) (by decide), hx11]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 32 (by decide)),
          hsd12_eq, hr11 .x12, hr10 .x12, hr9 .x12, hkeep_reg .x12 (by decide) (by decide) (by decide) (by decide), hx12]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 32 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 32 40 (by decide)),
          hsd13_eq, hr12 .x30, hr11 .x30, hr10 .x30, hr9 .x30, hkeep_reg .x30 (by decide) (by decide) (by decide) (by decide), hx30]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 40 48 (by decide)),
          hsd14_eq, hr13 .x31, hr12 .x31, hr11 .x31, hr10 .x31, hr9 .x31, hkeep_reg .x31 (by decide) (by decide) (by decide) (by decide), hx31]
    · rw [hsd15_eq, hr14 .x13, hr13 .x13, hr12 .x13, hr11 .x13, hr10 .x13, hr9 .x13, hkeep_reg .x13 (by decide) (by decide) (by decide) (by decide), hx13]
  have hk63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  let frs' : Fin 3 → SDBoundaries := fun sl =>
    if sl.val = sp then ⟨base, cut, stop, by omega, by dsimp [cut]; split_ifs <;> omega, by omega⟩
    else frs sl
  have hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl := fun sl hsl => by simp [frs', show sl.val ≠ sp by omega]
  have hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, by omega, by dsimp [cut]; split_ifs <;> omega, by omega⟩ := by simp [frs']
  have hstk15 : HasSDStack dlay (sp + 1) frs' s15 := by
    have hsp15 : rdW s15 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) := by
      have hne : ∀ off, off ≤ 48 → dlay.db + 192 ≠ dlay.frameAddr sp + off := fun _ _ => by unfold FPSlideDualLayout.frameAddr; omega
      rw [hsd15_ne _ (by omega) (hne 48 (by omega)), hsd14_ne _ (by omega) (hne 40 (by omega)),
          hsd13_ne _ (by omega) (hne 32 (by omega)), hsd12_ne _ (by omega) (hne 24 (by omega)),
          hsd11_ne _ (by omega) (hne 16 (by omega)), hsd10_ne _ (by omega) (hne 8 (by omega)),
          hsd9_ne _ (by omega) (hne 0 (by omega)), rdW_of_mem_eq hm8_4, hsd4_eq, hx7_3]
    refine ⟨by omega, hsp15, ?_, ?_, ?_⟩
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hbase
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hbase sl (by omega))
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hstop
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hstop sl (by omega))
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hcut
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hcut sl (by omega))
  have hst15 : SDStatic dlay s15 := sdStatic_of_loopMod hst (hmem_s_15.mono fun _ => slideRunMod_to_sdLoopMod dlay)
  have hlt_db : ∀ a < dlay.db, ¬ (a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) := fun a hlt h => by
    unfold InRange FPSlideDualLayout.frameAddr at h; rcases h with h | h <;> omega
  let rem1 := if rep = 0 then 0 else fuelOut
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_sd_outer_lp dlay p B0 hA hsp hmode hsp0_m0 hrep hsp_rep0 hrep1_sp htrim_ce hb1_2 hb1_106 hq1_lo hq12 hq2_lt hpb_lo hpb_hi hs_lo hs_hi hmaxS_le hmaxS_104 hstop hstop_mCap hret
      hdropIn_pos hdropIn_ge hdropIn_le_out hdropOut_eq hp3_kap hfin_kap hp3_drop hp3_clean hfin_clean hfin_le_9930 hnc_p3_le
      hfuelIn hcPos hp3Pos hlogC hlogP3 hcert hp3_prof hfrs_lt hfrs_sp hdisj_p hchild rem1 R MU D s15
      (fun hr1 => by simp only [rem1, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact hfuelOut hr1 _ (by split_ifs <;> omega) (by split_ifs <;> omega))
      (fun hr0 => by simp [rem1, hr0]) hlat hinv hpc15 hregs15 hst15 hstk15 hhdr15
      (fun r c hr hc => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
          have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          omega
        have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
        simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans (hB r c hr hc))
      (fun j hj => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
        have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
        simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD j hj))
      (fun i j hi hij => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
        have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU i j hi hij))
  have hrun_push : GuardedRunsLe regions s s15 35 35 := by
    have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hb := ((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)
    exact (ha.thenDo hb).mono (by omega) (by omega)
  have hcy_all : 35 + (30 + (rem1 + 1) * (40 + (fuelIn + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 +
      cySDTail k maxS maxSwaps BuP BuD nodeCapFinal)) ≤
      cySDFrame k maxS b1 q1 q2 maxSwaps BuP BuD fuelOut fuelIn cySmall cyMid cyLarge nodeCapP3 nodeCapFinal rep - 25 := by
    unfold cySDFrame; dsimp [rem1]; rcases hrep with rfl | rfl <;> simp <;> omega
  have hdt_s_f : DirtyTrack dlay dropOut 1000 sp frs R Rf s sf :=
    dirtyTrack_of_mem_left (fun sl _ => hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)) hdtf
  exact ⟨sf, Rf, MUf, Df, (hrun_push.thenDo rf).mono hcy_all hcy_all, hpcf, hregsf, hstf, hstkf,
    hmem_s_15.trans hmemf, hlatf, hinvf, hdt_s_f,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

-- =====================================================================
-- 5. Level-0, Level-1, Level-2 & Unified 3-Level `run_fp_slide_run` (`3100..3322`)
-- =====================================================================

private theorem step_nop_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12)))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstr s (.ADDI .x0 .x0 (0 : BitVec 12)),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · dsimp only [execInstr]; rw [pc_setPC, pc_setReg, hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1
  · dsimp only [execInstr]; rw [mem_setPC, mem_setReg]
  · intro r; dsimp only [execInstr]; rw [getReg_setPC]; cases r <;> rfl

/-- Helper for 3-level dispatch header `3100..3109` (calling `lbl_sd_b1 = 3532..3539`) when `22 ≤ stop - base ≤ 137`! -/
theorem run_sd_dispatch_ge22 {regions : MemoryRegions} {k inL outL mode base stop : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hs22 : 22 ≤ stop - base) (hs137 : stop - base ≤ 137) (hstop : stop ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s) :
    let b1 := if stop - base ≤ 42 then 21 else if stop - base ≤ 84 then 42 else 84
    ∃ s' : State, GuardedRunsLe regions s s' 18 18 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok) ∧ s'.mem = s.mem ∧
      FPRegs dlay.toFPLayout s' ∧
      s'.getReg .x30 = BitVec.ofNat 64 b1 ∧
      s'.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1) ∧
      (∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  intro b1
  have hk63 : stop - base < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_sub_nat_ex (regions := regions) (idx := 3100) (by omega) hpc dec_3100 hx12 hx11 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3101) (rd := .x29) (rd_nat := 22) (by omega) hpc1 dec_3101 (by decide) (by decide) (by decide)
  have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hr2 .x28 (by decide)).trans hx28_1
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (idx := 3102) (target := 3103) (by omega) hpc2 dec_3102
    (Or.inr ⟨by rw [hx28_2, hx29_2]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
  obtain ⟨s4, r4, hpc4, hm4, hx3_4, hr4⟩ := step_jal_ex (regions := regions) (idx := 3103) (target := lbl_sd_b1) (by omega) hpc3 dec_3103
    (pc_jal_fwd (idx := 3103) (off := 1716) (target := 3532) (by decide) (by omega)) (by decide)
  have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hr4 .x28 (by decide)).trans ((hr3 .x28).trans hx28_2)
  obtain ⟨t1, rt1, hpct1, hmt1, hx30_t1, hrt1⟩ := step_li_nat_ex (regions := regions) (idx := 3532) (rd := .x30) (rd_nat := 21) (by omega) hpc4 dec_3532 (by decide) (by decide) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx29_t2, hrt2⟩ := step_li_nat_ex (regions := regions) (idx := 3533) (rd := .x29) (rd_nat := 43) (by omega) hpct1 dec_3533 (by decide) (by decide) (by decide)
  have hx28_t2 : t2.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hrt2 .x28 (by decide)).trans ((hrt1 .x28 (by decide)).trans hx28_4)
  have hb1_body : ∃ tfin : State, GuardedRunsLe regions t2 tfin 5 5 ∧
      tfin.pc = BitVec.ofNat 64 (4096 + 4 * 3539) ∧ tfin.mem = t2.mem ∧
      tfin.getReg .x30 = BitVec.ofNat 64 b1 ∧
      (∀ r, r ≠ .x29 → r ≠ .x30 → tfin.getReg r = t2.getReg r) := by
    by_cases h42 : stop - base ≤ 42
    · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_blt_ex (regions := regions) (idx := 3534) (target := 3539) (by omega) hpct2 dec_3534
        (Or.inl ⟨by rw [hx28_t2, hx29_t2]; exact (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mpr (by omega),
          pc_branch_fwd (idx := 3534) (off := 20) (target := 3539) (by decide) (by omega)⟩)
      exact ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by omega) (by omega), hpcu1, hmu1,
        by rw [hru1 .x30, hrt2 .x30 (by decide), hx30_t1, show b1 = 21 by simp [b1, h42]], fun r _ _ => hru1 r⟩
    · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_blt_ex (regions := regions) (idx := 3534) (target := 3535) (by omega) hpct2 dec_3534
        (Or.inr ⟨by rw [hx28_t2, hx29_t2]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
      obtain ⟨u2, ru2, hpcu2, hmu2, hx30_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 3535) (rd := .x30) (rd_nat := 42) (by omega) hpcu1 dec_3535 (by decide) (by decide) (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hx29_u3, hru3⟩ := step_li_nat_ex (regions := regions) (idx := 3536) (rd := .x29) (rd_nat := 85) (by omega) hpcu2 dec_3536 (by decide) (by decide) (by decide)
      have hx28_u3 : u3.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hru3 .x28 (by decide)).trans ((hru2 .x28 (by decide)).trans ((hru1 .x28).trans hx28_t2))
      by_cases h84 : stop - base ≤ 84
      · obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_blt_ex (regions := regions) (idx := 3537) (target := 3539) (by omega) hpcu3 dec_3537
          (Or.inl ⟨by rw [hx28_u3, hx29_u3]; exact (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mpr (by omega),
            pc_branch_fwd (idx := 3537) (off := 8) (target := 3539) (by decide) (by omega)⟩)
        exact ⟨u4, ((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).mono (by omega) (by omega),
          hpcu4, hmu4.trans (hmu3.trans (hmu2.trans hmu1)),
          by rw [hru4 .x30, hru3 .x30 (by decide), hx30_u2, show b1 = 42 by simp [b1, h42, h84]],
          fun r h29 h30 => (hru4 r).trans ((hru3 r h29).trans ((hru2 r h30).trans (hru1 r)))⟩
      · obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_blt_ex (regions := regions) (idx := 3537) (target := 3538) (by omega) hpcu3 dec_3537
          (Or.inr ⟨by rw [hx28_u3, hx29_u3]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
        obtain ⟨u5, ru5, hpcu5, hmu5, hx30_u5, hru5⟩ := step_li_nat_ex (regions := regions) (idx := 3538) (rd := .x30) (rd_nat := 84) (by omega) hpcu4 dec_3538 (by decide) (by decide) (by decide)
        exact ⟨u5, (((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).mono (by omega) (by omega),
          hpcu5, hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))),
          by rw [hx30_u5, show b1 = 84 by simp [b1, h42, h84]],
          fun r h29 h30 => (hru5 r h30).trans ((hru4 r).trans ((hru3 r h29).trans ((hru2 r h30).trans (hru1 r))))⟩
  obtain ⟨tfin, r_body, hpctfin, hmtfin, hx30_tfin, hrtfin⟩ := hb1_body
  obtain ⟨tret, rtret, hpctret, hmtret, hrtret⟩ := step_jalr_reg_ex (regions := regions) (idx := 3539) (rs1 := .x3) (target := 3104) (by omega) hpctfin dec_3539
    ((hrtfin .x3 (by decide) (by decide)).trans ((hrt2 .x3 (by decide)).trans ((hrt1 .x3 (by decide)).trans hx3_4))) (by decide)
  obtain ⟨n1, rn1, hpcn1, hmn1, hrn1⟩ := step_nop_ex (regions := regions) (idx := 3104) (by omega) hpctret dec_3104
  obtain ⟨n2, rn2, hpcn2, hmn2, hrn2⟩ := step_nop_ex (regions := regions) (idx := 3105) (by omega) hpcn1 dec_3105
  obtain ⟨n3, rn3, hpcn3, hmn3, hrn3⟩ := step_nop_ex (regions := regions) (idx := 3106) (by omega) hpcn2 dec_3106
  have hkn3 : ∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → n3.getReg r = s.getReg r := fun r h3 h28 h29 h30 =>
    (hrn3 r).trans ((hrn2 r).trans ((hrn1 r).trans ((hrtret r).trans ((hrtfin r h29 h30).trans
      ((hrt2 r h29).trans ((hrt1 r h30).trans ((hr4 r h3).trans ((hr3 r).trans ((hr2 r h29).trans (hr1 r h28))))))))))
  have hx30_n3 : n3.getReg .x30 = BitVec.ofNat 64 b1 :=
    (hrn3 .x30).trans ((hrn2 .x30).trans ((hrn1 .x30).trans ((hrtret .x30).trans hx30_tfin)))
  obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3107) (by omega) hpcn3 dec_3107
    ((hkn3 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11) hx30_n3 (by decide)
  have hcut_step : ∃ s9 : State, GuardedRunsLe regions s7 s9 2 2 ∧
      s9.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok) ∧ s9.mem = s7.mem ∧
      s9.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1) ∧
      (∀ r, r ≠ .x31 → s9.getReg r = s7.getReg r) := by
    rcases hmode with rfl | rfl
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_beq_ex (regions := regions) (idx := 3108) (target := lbl_sd_cut_ok) (by omega) hpc7 dec_3108
        (Or.inl ⟨by rw [hr7 .x10 (by decide), hkn3 .x10 (by decide) (by decide) (by decide) (by decide), hx10, getReg_x0],
          pc_branch_fwd (idx := 3108) (off := 8) (target := 3110) (by decide) (by omega)⟩)
      exact ⟨t8, (GuardedRunsLe.of_exact rt8).mono (by omega) (by omega), hpct8, hmt8, (hrt8 .x31).trans hx31_7, fun r _ => hrt8 r⟩
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_beq_ex (regions := regions) (idx := 3108) (target := 3109) (by omega) hpc7 dec_3108
        (Or.inr ⟨by rw [hr7 .x10 (by decide), hkn3 .x10 (by decide) (by decide) (by decide) (by decide), hx10, getReg_x0]; decide, rfl⟩)
      obtain ⟨t9, rt9, hpct9, hmt9, hx31_9, hrt9⟩ := step_sub_nat_ex (regions := regions) (idx := 3109) (by omega) hpct8 dec_3109
        ((hrt8 .x12).trans ((hr7 .x12 (by decide)).trans ((hkn3 .x12 (by decide) (by decide) (by decide) (by decide)).trans hx12)))
        ((hrt8 .x30).trans ((hr7 .x30 (by decide)).trans hx30_n3)) (by dsimp [b1]; split_ifs <;> omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
      exact ⟨t9, ((GuardedRunsLe.of_exact rt8).thenDo (GuardedRunsLe.of_exact rt9)).mono (by omega) (by omega),
        hpct9, hmt9.trans hmt8, hx31_9, fun r hr => (hrt9 r hr).trans (hrt8 r)⟩
  obtain ⟨s9, r_cut, hpc9, hm9_7, hx31_9, hr9⟩ := hcut_step
  have hk9 : ∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s9.getReg r = s.getReg r := fun r h3 h28 h29 h30 h31 =>
    (hr9 r h31).trans ((hr7 r h31).trans (hkn3 r h3 h28 h29 h30))
  have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x3 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hk9 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2) hregs
  have hrun := ((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact rt1)).thenDo (GuardedRunsLe.of_exact rt2)).thenDo
    r_body).thenDo (GuardedRunsLe.of_exact rtret)).thenDo (GuardedRunsLe.of_exact rn1)).thenDo
    (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r_cut
  exact ⟨s9, hrun.mono (by omega) (by omega), hpc9,
    hm9_7.trans (hm7.trans (hmn3.trans (hmn2.trans (hmn1.trans (hmtret.trans (hmtfin.trans (hmt2.trans (hmt1.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))),
    hregs9, (hr9 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans hx30_n3), hx31_9, hk9⟩

end HermiteSVP.Gen
