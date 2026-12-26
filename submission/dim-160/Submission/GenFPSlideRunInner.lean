import Submission.GenFPSlideRunTrimClean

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

theorem cyDirectStep_mono_q_nc {k q₁ q₂ maxSwaps BuP BuD nc₁ nc₂ : Nat} (hq : q₁ ≤ q₂) (hnc : nc₁ ≤ nc₂) :
    cyDirectStep k q₁ maxSwaps BuP BuD nc₁ ≤ cyDirectStep k q₂ maxSwaps BuP BuD nc₂ := by
  have h1 : cyEn128Chernoff q₁ (fpNodeUB nc₁) ≤ cyEn128Chernoff q₂ (fpNodeUB nc₂) :=
    cyEn128Chernoff_mono hq (by unfold fpNodeUB; omega)
  have h2 : cyEuclidPrimal128 k q₁ BuP ≤ cyEuclidPrimal128 k q₂ BuP := by
    unfold cyEuclidPrimal128
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hq) 90) (Nat.mul_le_mul_right _ hq)
  have h3 : cyEuclidDual k q₁ BuD ≤ cyEuclidDual k q₂ BuD := by
    unfold cyEuclidDual cyEuclidDualRound
    have hr : 66 + 15 * q₁ + q₁ * cyEuclidDualRedStep k ≤ 66 + 15 * q₂ + q₂ * cyEuclidDualRedStep k :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 15 hq) 66) (Nat.mul_le_mul_right _ hq)
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 26 hq) 100) _)
      (Nat.mul_le_mul_left BuD hr)
  have h4 : cyDualSetup q₁ ≤ cyDualSetup q₂ := by
    unfold cyDualSetup cyDualSetupJ
    have hj : 165 + (7 + 9 * FP_L_W) + (4 + 11 * FP_L_W) + (3 + 8 * FP_L_MU) + q₁ * cyDualSetupT ≤
        165 + (7 + 9 * FP_L_W) + (4 + 11 * FP_L_W) + (3 + 8 * FP_L_MU) + q₂ * cyDualSetupT :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul hq (Nat.add_le_add_left (Nat.mul_le_mul hq hj) 70)) 120)
      (Nat.mul_le_mul_right _ hq)
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  exact max_le_max
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 _) h2) _)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h4 _) h1) h3) _)

theorem cyDirectStep_mono_q {k q₁ q₂ maxSwaps BuP BuD nc : Nat} (h : q₁ ≤ q₂) :
    cyDirectStep k q₁ maxSwaps BuP BuD nc ≤ cyDirectStep k q₂ maxSwaps BuP BuD nc :=
  cyDirectStep_mono_q_nc h le_rfl

theorem cyDirectRun_mono_q_nc {k q₁ q₂ maxSwaps BuP BuD fuel1 nc₁ nc₂ rep : Nat} (hq : q₁ ≤ q₂) (hnc : nc₁ ≤ nc₂) :
    cyDirectRun k q₁ maxSwaps BuP BuD fuel1 nc₁ rep ≤ cyDirectRun k q₂ maxSwaps BuP BuD fuel1 nc₂ rep := by
  have h1 := cyDirectStep_mono_q_nc (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) hq hnc
  unfold cyDirectRun
  split_ifs
  · omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)) _

theorem cyDirectRun_mono_q {k q₁ q₂ maxSwaps BuP BuD fuel1 nc rep : Nat} (h : q₁ ≤ q₂) :
    cyDirectRun k q₁ maxSwaps BuP BuD fuel1 nc rep ≤ cyDirectRun k q₂ maxSwaps BuP BuD fuel1 nc rep :=
  cyDirectRun_mono_q_nc h le_rfl

theorem lll_gsRatio_ge_200_287 {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 287 / 200)
    (haq : a + q ≤ k) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + j) / gsSqR R a := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.add_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hlov := hinv.hlov (a + j) (by omega)
    have hga : 0 < gsSqR R a := gsSqR_pos R hdet (by omega)
    have hstepQ : gsSqQ R (a + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (a + j + 1) (by omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha50 (bStar_props R hdet (a + j + 1) (by omega)).2.1.le)
    have hstepR : (200 / 287 : ℝ) * gsSqR R (a + j) ≤ gsSqR R (a + j + 1) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have hR : (gsSqQ R (a + j) (by omega) : ℝ) ≤ (287 / 200 : ℝ) * (gsSqQ R (a + j + 1) (by omega) : ℝ) := by
        have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
      linarith
    rw [pow_succ']
    calc (200 / 287 : ℝ) * ((200 / 287 : ℝ) ^ j)
        ≤ (200 / 287 : ℝ) * (gsSqR R (a + j) / gsSqR R a) := mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ = ((200 / 287 : ℝ) * gsSqR R (a + j)) / gsSqR R a := by ring
      _ ≤ gsSqR R (a + j + 1) / gsSqR R a := div_le_div_of_nonneg_right hstepR hga.le

theorem lll_dualGsRatio_ge_200_287 {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 287 / 200)
    (haq : a + q ≤ k) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.sub_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    let p := a + (q - 1 - (j + 1))
    have hp1 : p + 1 = a + (q - 1 - j) := by dsimp [p]; omega
    have hlov := hinv.hlov p (by dsimp [p]; omega)
    have hstepQ : gsSqQ R p (by dsimp [p]; omega) ≤ (287 / 200 : ℚ) * gsSqQ R (p + 1) (by dsimp [p]; omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha50 (bStar_props R hdet (p + 1) (by dsimp [p]; omega)).2.1.le)
    have hstepR : gsSqR R p ≤ (287 / 200 : ℝ) * gsSqR R (p + 1) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
    have hgp : 0 < gsSqR R p := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hgl : 0 < gsSqR R (a + (q - 1)) := gsSqR_pos R hdet (by omega)
    have hdiv_step : (200 / 287 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) ≤ gsSqR R (a + (q - 1)) / gsSqR R p := by
      rw [show (200 / 287 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) =
          gsSqR R (a + (q - 1)) / ((287 / 200 : ℝ) * gsSqR R (p + 1)) by field_simp]
      exact div_le_div_of_nonneg_left hgl.le hgp hstepR
    rw [← hp1] at hprev
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv_step

/-- Verified Phase 3 step (`lbl_sd_p3 = 3196..3219`): runs the final overlapping direct step in `run_sd_inner_lp`. -/
private theorem run_sd_p3_step {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    {sp ret mode base stop b1 maxS rep nodeCapP3 dropIn childCleanNum childSLK p3Kap p3CleanNum : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hsp0_m0 : sp = 0 → mode = 0)
    (hb1_2 : 2 ≤ b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_104 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hdropIn_pos : 0 < dropIn) (hdropIn_ge : 954 ≤ dropIn) (hdropIn_lt : dropIn < 1000)
    (hp3_kap : (sp < 2 → p3Kap = 953) ∧ (sp = 2 → p3Kap = 953))
    (hp3_drop : p3Kap + 1 ≤ dropIn) (hp3_clean : p3CleanNum = 10 * p3Kap - 1)
    (hcPos : 9529 ≤ childCleanNum)
    (hlogC : Real.log ((10000 : ℝ) / (childCleanNum : ℝ)) ≤ (childSLK : ℝ) / 16777216)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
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
    (R3 : Fin k → Fin k → Int) (MU3 : Nat → Nat → Int) (D3 : Nat → Int) (s23 : State) :
    let cut := if mode = 0 then base + b1 else stop - b1
    SameRowLat R3 B0 → FPCholeskyInv R3 MU3 D3 k FP_P p.alpha →
    s23.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) →
    FPRegs dlay.toFPLayout s23 → SDStatic dlay s23 → HasSDStack dlay (sp + 1) frs' s23 →
    FrameHdr dlay sp ret mode base stop b1 cut rep s23 →
    rdW s23 (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
    (mode = 0 → PrimalCleanFP childCleanNum 10000 R3 base cut ∧
      ∀ r, 2 ≤ r → r < stop - base → DualCleanFP childCleanNum 10000 R3 (base + if r ≤ b1 then 1 else b1) (base + r + 1)) →
    (mode = 1 → DualCleanFP childCleanNum 10000 R3 cut stop ∧
      ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP childCleanNum 10000 R3 (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) →
    (∀ r c (hr : r < k) (hc : c < k), getS s23 (dlay.bAddr r c) FP_L_B = R3 ⟨r, hr⟩ ⟨c, hc⟩) →
    (∀ j < k, getS s23 (dlay.dAddr j) FP_L_W = D3 j) →
    (∀ i j, i < k → j < i → getS s23 (dlay.muAddr i j) FP_L_MU = MU3 i j) →
    ∃ (sEnd : State) (R4 : Fin k → Fin k → Int) (MU4 : Nat → Nat → Int) (D4 : Nat → Int),
      GuardedRunsLe regions s23 sEnd
        (80 + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3)
        (80 + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) ∧
      FPRegs dlay.toFPLayout sEnd ∧ SDStatic dlay sEnd ∧ HasSDStack dlay (sp + 1) frs' sEnd ∧
      FrameHdr dlay sp ret mode base stop b1 cut rep sEnd ∧
      MemExcept s23 sEnd (SlideRunMod dlay (sp + 1)) ∧
      SameRowLat R4 B0 ∧ FPCholeskyInv R4 MU4 D4 k FP_P p.alpha ∧
      DirtyTrack dlay dropIn 1000 sp frs R3 R4 s23 sEnd ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R3 R4 m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R4) m ≤ bD (gramMat R3) m) ∧
      ( (sEnd.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧
         sEnd.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
         (mode = 0 → PrimalCleanFP childCleanNum 10000 R4 base cut ∧
           PrimalCleanFP p3CleanNum 10000 R4 (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
           ∀ r, 2 ≤ r → r < stop - base → DualCleanFP childCleanNum 10000 R4 (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
         (mode = 1 → DualCleanFP childCleanNum 10000 R4 cut stop ∧
           DualCleanFP p3CleanNum 10000 R4 (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
           ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP childCleanNum 10000 R4 (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)))
        ∨
        (sEnd.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
         (1000 : Int) * bD (gramMat R4) cut < (dropIn : Int) * bD (gramMat R3) cut) ) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sEnd (dlay.bAddr r c) FP_L_B = R4 ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sEnd (dlay.dAddr j) FP_L_W = D4 j) ∧
      (∀ i j, i < k → j < i → getS sEnd (dlay.muAddr i j) FP_L_MU = MU4 i j) := by
  intro cut hlat3 hinv3 hpc23_p3 hregs23 hst23 hstk23 hhdr23 hdir23 hcl0_23 hcl1_23 hB23 hD23 hMU23
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_32r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 4 < 62 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 62 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha64] at hf_64r
  obtain ⟨s24, r24, hpc24, hm24, hregs24, _, hx6_24, _⟩ := call_load_fp dlay (idx := 3196) (sp := sp + 1)
    (by omega) (by omega) (by omega) hpc23_p3 dec_3196
    (pc_jal_bwd (idx := 3196) (off := 2092048) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs23 hstk23.hsp_w
  have hx6_24v : s24.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_24
  obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_ld_ex (idx := 3197) (addr := dlay.frameAddr sp + 8) (by omega) hpc24 dec_3197
    (by rw [hx6_24v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := step_ld_ex (idx := 3198) (addr := dlay.frameAddr sp + 16) (by omega) hpc25 dec_3198
    (by rw [hr25 .x6 (by decide), hx6_24v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx29_27, hr27⟩ := step_ld_ex (idx := 3199) (addr := dlay.frameAddr sp + 24) (by omega) hpc26 dec_3199
    (by rw [hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx30_28, hr28⟩ := step_ld_ex (idx := 3200) (addr := dlay.frameAddr sp + 32) (by omega) hpc27 dec_3200
    (by rw [hr27 .x6 (by decide), hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx31_29, hr29⟩ := step_ld_ex (idx := 3201) (addr := dlay.frameAddr sp + 40) (by omega) hpc28 dec_3201
    (by rw [hr28 .x6 (by decide), hr27 .x6 (by decide), hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
  have hm29_23 : s29.mem = s23.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24))))
  have hx10_29 : s29.getReg .x10 = BitVec.ofNat 64 mode := by
    rw [hr29 .x10 (by decide), hr28 .x10 (by decide), hr27 .x10 (by decide), hr26 .x10 (by decide), hx10_25, rdW_of_mem_eq hm24, hhdr23.hmode]
  have hx28_29 : s29.getReg .x28 = BitVec.ofNat 64 base := by
    rw [hr29 .x28 (by decide), hr28 .x28 (by decide), hr27 .x28 (by decide), hx28_26, rdW_of_mem_eq (hm25.trans hm24), hhdr23.hbase]
  have hx29_29 : s29.getReg .x29 = BitVec.ofNat 64 stop := by
    rw [hr29 .x29 (by decide), hr28 .x29 (by decide), hx29_27, rdW_of_mem_eq (hm26.trans (hm25.trans hm24)), hhdr23.hstop]
  have hx30_29 : s29.getReg .x30 = BitVec.ofNat 64 b1 := by
    rw [hr29 .x30 (by decide), hx30_28, rdW_of_mem_eq (hm27.trans (hm26.trans (hm25.trans hm24))), hhdr23.hb1]
  have hx31_29v : s29.getReg .x31 = BitVec.ofNat 64 cut := by
    rw [hx31_29, rdW_of_mem_eq (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))), hhdr23.hcut]
  have hregs29 : FPRegs dlay.toFPLayout s29 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr29 r hne.2.2.2.2).trans ((hr28 r hne.2.2.2.1).trans ((hr27 r hne.2.2.1).trans ((hr26 r hne.2.1).trans (hr25 r hne.1))))) hregs24
  -- 2554..2558: `x7 := min (2*b1 - 1) (stop - base)`
  obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_sub_nat_ex (regions := regions) (idx := 3202) (by omega) hpc29 dec_3202 hx29_29 hx28_29 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx30_31, hr31⟩ := step_slli1_nat_ex (regions := regions) (idx := 3203) (by omega) hpc30 dec_3203 ((hr30 .x30 (by decide)).trans hx30_29) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s32, r32, hpc32, hm32, hx30_32, hr32⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3204) (a := 2 * b1) (off := 1) (by omega) hpc31 dec_3204 hx30_31 (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
  let p3len : Nat := min (2 * b1 - 1) (stop - base)
  have hp3len_setup : ∃ s34 : State, GuardedRunsLe regions s32 s34 2 2 ∧
      s34.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3_len_ok) ∧ s34.mem = s32.mem ∧
      s34.getReg .x7 = BitVec.ofNat 64 p3len ∧
      (∀ r, r ≠ .x7 → s34.getReg r = s32.getReg r) := by
    have hx7_32 : s32.getReg .x7 = BitVec.ofNat 64 (stop - base) := (hr32 .x7 (by decide)).trans ((hr31 .x7 (by decide)).trans hx7_30)
    by_cases hle : stop - base ≤ 2 * b1 - 1
    · have hge : ¬ BitVec.slt (s32.getReg .x30) (s32.getReg .x7) := by
        rw [hx30_32, hx7_32]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
      obtain ⟨t33, rt33, hpct33, hmt33, hrt33⟩ := step_bge_ex (regions := regions) (idx := 3205) (target := lbl_sd_p3_len_ok) (by omega) hpc32 dec_3205
        (Or.inl ⟨hge, pc_branch_fwd (idx := 3205) (off := 8) (target := 3207) (by decide) (by omega)⟩)
      exact ⟨t33, (GuardedRunsLe.of_exact rt33).mono (by omega) (by omega), hpct33, hmt33,
        by rw [hrt33 .x7, hx7_32, show p3len = stop - base by dsimp [p3len]; omega], fun r _ => hrt33 r⟩
    · have hlt : BitVec.slt (s32.getReg .x30) (s32.getReg .x7) = true := by
        rw [hx30_32, hx7_32]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr (by omega)
      obtain ⟨t33, rt33, hpct33, hmt33, hrt33⟩ := step_bge_ex (regions := regions) (idx := 3205) (target := 3206) (by omega) hpc32 dec_3205 (Or.inr ⟨hlt, rfl⟩)
      obtain ⟨t34, rt34, hpct34, hmt34, hx7_34, hrt34⟩ := step_mv_bv_ex (regions := regions) (idx := 3206) (by omega) hpct33 dec_3206 ((hrt33 .x30).trans hx30_32) (by decide)
      exact ⟨t34, ((GuardedRunsLe.of_exact rt33).thenDo (GuardedRunsLe.of_exact rt34)).mono (by omega) (by omega),
        hpct34, hmt34.trans hmt33, by rw [hx7_34, show p3len = 2 * b1 - 1 by dsimp [p3len]; omega], fun r hr => (hrt34 r hr).trans (hrt33 r)⟩
  obtain ⟨s34, r_p3len, hpc34, hm34_32, hx7_34, hr34⟩ := hp3len_setup
  have hm34_23 : s34.mem = s23.mem := hm34_32.trans (hm32.trans (hm31.trans (hm30.trans hm29_23)))
  have hx10_34 : s34.getReg .x10 = BitVec.ofNat 64 mode := (hr34 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans hx10_29)))
  have hx28_34 : s34.getReg .x28 = BitVec.ofNat 64 base := (hr34 .x28 (by decide)).trans ((hr32 .x28 (by decide)).trans ((hr31 .x28 (by decide)).trans ((hr30 .x28 (by decide)).trans hx28_29)))
  have hx29_34 : s34.getReg .x29 = BitVec.ofNat 64 stop := (hr34 .x29 (by decide)).trans ((hr32 .x29 (by decide)).trans ((hr31 .x29 (by decide)).trans ((hr30 .x29 (by decide)).trans hx29_29)))
  have hx31_34 : s34.getReg .x31 = BitVec.ofNat 64 cut := (hr34 .x31 (by decide)).trans ((hr32 .x31 (by decide)).trans ((hr31 .x31 (by decide)).trans ((hr30 .x31 (by decide)).trans hx31_29v)))
  have hregs34 : FPRegs dlay.toFPLayout s34 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x7 ∧ r ≠ .x30 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr34 r hne.1).trans ((hr32 r hne.2).trans ((hr31 r hne.2).trans (hr30 r hne.1)))) hregs29
  -- 2559..2564: setup `(p3a, p3stop)` -> `lbl_sd_p3_call (2565)`
  let p3a : Nat := if mode = 0 then cut - 1 else stop - p3len
  let p3stop : Nat := if mode = 0 then base + p3len else cut + 1
  have hp3_args : ∃ s37 : State, GuardedRunsLe regions s34 s37 4 4 ∧
      s37.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3_call) ∧ s37.mem = s34.mem ∧
      FPRegs dlay.toFPLayout s37 ∧
      s37.getReg .x10 = BitVec.ofNat 64 mode ∧
      s37.getReg .x11 = BitVec.ofNat 64 p3a ∧
      s37.getReg .x12 = BitVec.ofNat 64 p3stop := by
    rcases hmode with rfl | rfl
    · obtain ⟨t35, rt35, hpct35, hmt35, hrt35⟩ := step_bne_ex (regions := regions) (idx := 3207) (target := 3208) (by omega) hpc34 dec_3207
        (Or.inr ⟨by rw [hx10_34, getReg_x0], rfl⟩)
      obtain ⟨t36, rt36, hpct36, hmt36, hx11_36, hrt36⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3208) (a := cut) (off := 1)
        (by omega) hpct35 dec_3208 ((hrt35 .x31).trans hx31_34) (by decide) rfl (by decide) (by decide) (by dsimp [cut]; omega) (by dsimp [cut]; have := dlay.hkN; omega)
      obtain ⟨t37, rt37, hpct37, hmt37, hx12_37, hrt37⟩ := step_add_nat_ex (regions := regions) (idx := 3209) (by omega) hpct36 dec_3209
        ((hrt36 .x28 (by decide)).trans ((hrt35 .x28).trans hx28_34)) ((hrt36 .x7 (by decide)).trans ((hrt35 .x7).trans hx7_34)) (by decide)
      obtain ⟨t38, rt38, hpct38, hmt38, hrt38⟩ := step_j_ex (regions := regions) (idx := 3210) (target := lbl_sd_p3_call) (by omega) hpct37 dec_3210
        (pc_jal_fwd (idx := 3210) (off := 12) (target := 3213) (by decide) (by omega))
      have hregs38 : FPRegs dlay.toFPLayout t38 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrt38 r).trans ((hrt37 r hne.2).trans ((hrt36 r hne.1).trans (hrt35 r)))) hregs34
      exact ⟨t38, ((((GuardedRunsLe.of_exact rt35).thenDo (GuardedRunsLe.of_exact rt36)).thenDo (GuardedRunsLe.of_exact rt37)).thenDo (GuardedRunsLe.of_exact rt38)).mono (by omega) (by omega),
        hpct38, hmt38.trans (hmt37.trans (hmt36.trans hmt35)), hregs38,
        (hrt38 .x10).trans ((hrt37 .x10 (by decide)).trans ((hrt36 .x10 (by decide)).trans ((hrt35 .x10).trans hx10_34))),
        (hrt38 .x11).trans ((hrt37 .x11 (by decide)).trans hx11_36), (hrt38 .x12).trans hx12_37⟩
    · obtain ⟨t35, rt35, hpct35, hmt35, hrt35⟩ := step_bne_ex (regions := regions) (idx := 3207) (target := lbl_sd_p3_dual) (by omega) hpc34 dec_3207
        (Or.inl ⟨by rw [hx10_34, getReg_x0]; decide, pc_branch_fwd (idx := 3207) (off := 16) (target := 3211) (by decide) (by omega)⟩)
      obtain ⟨t36, rt36, hpct36, hmt36, hx11_36, hrt36⟩ := step_sub_nat_ex (regions := regions) (idx := 3211) (by omega) hpct35 dec_3211
        ((hrt35 .x29).trans hx29_34) ((hrt35 .x7).trans hx7_34) (by dsimp [p3len]; omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
      obtain ⟨t37, rt37, hpct37, hmt37, hx12_37, hrt37⟩ := step_addi_nat_ex (regions := regions) (idx := 3212) (rd := .x12) (off := 1)
        (by omega) hpct36 dec_3212 ((hrt36 .x31 (by decide)).trans ((hrt35 .x31).trans hx31_34)) (by decide) (by decide) (by decide)
      have hregs37 : FPRegs dlay.toFPLayout t37 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrt37 r hne.2).trans ((hrt36 r hne.1).trans (hrt35 r))) hregs34
      exact ⟨t37, (((GuardedRunsLe.of_exact rt35).thenDo (GuardedRunsLe.of_exact rt36)).thenDo (GuardedRunsLe.of_exact rt37)).mono (by omega) (by omega),
        hpct37, hmt37.trans (hmt36.trans hmt35), hregs37,
        (hrt37 .x10 (by decide)).trans ((hrt36 .x10 (by decide)).trans ((hrt35 .x10).trans hx10_34)),
        (hrt37 .x11 (by decide)).trans hx11_36, hx12_37⟩
  obtain ⟨s37, r_p3a, hpc37, hm37_34, hregs37, hx10_37, hx11_37, hx12_37⟩ := hp3_args
  -- 3213: ADDI x13, x0, 0; 3214: JAL x1, lbl_fp_direct_step (ret = 3215)
  obtain ⟨s37a, r37a, hpc37a, hm37a, _, hr37a⟩ := step_li_nat_ex (regions := regions) (idx := 3213) (rd := .x13) (rd_nat := 0) (by omega) hpc37 dec_3213 (by decide) (by decide) (by decide)
  obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (regions := regions) (idx := 3214) (target := lbl_fp_direct_step) (by omega) hpc37a dec_3214
    (pc_jal_bwd (idx := 3214) (off := 2096084) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm38_23 : s38.mem = s23.mem := hm38.trans (hm37a.trans (hm37_34.trans hm34_23))
  have hregs38 : FPRegs dlay.toFPLayout s38 := FPRegs.of_sregs (fun r hr =>
    (hr38 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      (hr37a r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs37
  have hp3q_eq : p3stop - p3a = p3len - (b1 - 1) := by
    dsimp [p3a, p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have hp3q_le_maxS : p3stop - p3a ≤ maxS := by rw [hp3q_eq]; dsimp [p3len]; omega
  have hdisj_p3 : StackDisjoint mode p3a p3stop (sp + 1) frs' :=
    stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
      (by dsimp [p3a, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega)
      (by dsimp [p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega)
      (by dsimp [p3a, p3stop, cut]; rcases hmode with rfl | rfl <;> simp
          · left; omega
          · right; left; omega)
      (by dsimp [p3a, p3stop, cut]; right; right; rcases hmode with rfl | rfl <;> simp <;> omega)
  have hprof3 : (∃ ch : RMChernoffProfile (p3stop - p3a)
        (if mode = 0 then (fun j => gsSqR R3 (p3a + j) / gsSqR R3 p3a)
         else (fun j => gsSqR R3 (p3a + (p3stop - p3a - 1)) / gsSqR R3 (p3a + (p3stop - p3a - 1 - j)))),
      ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < p3stop - p3a, gsLoBound (p3stop - p3a) ≤
      if mode = 0 then gsSqR R3 (p3a + j) / gsSqR R3 p3a
      else gsSqR R3 (p3a + (p3stop - p3a - 1)) / gsSqR R3 (p3a + (p3stop - p3a - 1 - j))) := by
    rcases hmode with rfl | rfl
    · rw [ite_eq_left rfl]; simp only [↓reduceIte]
      exact hp3_prof (p3stop - p3a) _ (by rw [hp3q_eq]; dsimp [p3len]; omega) (by rw [hp3q_eq])
        (fun j hj => div_pos (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, p3len] at *; omega))
          (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, cut] at *; omega)))
        (by rw [Nat.add_zero, div_self (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, cut] at *; omega)).ne'])
        (lll_gsRatio_ge_200_287 hinv3 hA.halpha_287_200 (by dsimp [p3a, p3stop, p3len] at *; omega))
        (fun j hj2 hjlt => by
          have hcl_d := (hcl0_23 rfl).2 (b1 - 1 + j) (by omega) (by dsimp [p3a, p3stop, cut, p3len] at *; omega)
          have hgt_b1 : ¬(b1 - 1 + j ≤ b1) := by omega
          simp only [hgt_b1, ↓reduceIte] at hcl_d
          have hcl_d' : DualCleanFP childCleanNum 10000 R3 (p3a + 1) (p3a + j + 1) := by
            simpa only [show p3a + 1 = base + b1 by dsimp [p3a, cut]; omega,
              show p3a + j + 1 = base + (b1 - 1 + j) + 1 by dsimp [p3a, cut]; omega] using hcl_d
          have hlog := log_dual_of_cleanFP_slk hinv3.hdet (by omega) hlogC (base := p3a) (start := 1) (i := j)
            (by dsimp [p3a, p3stop, cut, p3len] at *; omega) (by omega) (by omega)
            (by dsimp [p3a, p3stop, cut, p3len] at *; unfold FP_MAX_Q at hmaxS_104; omega)
            hcl_d' (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, cut] at *; omega))
            (fun u => Real.log (gsSqR R3 (p3a + u) / gsSqR R3 p3a)) (fun _ _ => rfl)
          simpa only [show j + 1 - 1 = j by omega] using hlog)
    · rw [ite_eq_right (by decide : (1 : Nat) ≠ 0)]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact hp3_prof (p3stop - p3a) _ (by rw [hp3q_eq]; dsimp [p3len]; omega) (by rw [hp3q_eq])
        (fun j hj => div_pos (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, cut, p3len] at *; omega))
          (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, cut, p3len] at *; omega)))
        (by rw [Nat.sub_zero, div_self (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, cut, p3len] at *; omega)).ne'])
        (lll_dualGsRatio_ge_200_287 hinv3 hA.halpha_287_200 (by dsimp [p3a, p3stop, cut, p3len] at *; omega))
        (fun j hj2 hjlt => by
          let q3 := p3stop - p3a
          have hcLast : 0 < gsSqR R3 (p3a + (q3 - 1)) := gsSqR_pos R3 hinv3.hdet (by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega)
          let dFwd : Nat → ℝ := fun r => Real.log (gsSqR R3 (p3a + r) / gsSqR R3 (p3a + (q3 - 1)))
          have hd_rev : ∀ t < q3, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - t))) = -dFwd (q3 - 1 - t) := fun t ht => by
            have hp : 0 < gsSqR R3 (p3a + (q3 - 1 - t)) := gsSqR_pos R3 hinv3.hdet (by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega)
            dsimp only [dFwd]; rw [Real.log_div hcLast.ne' hp.ne', Real.log_div hp.ne' hcLast.ne']; ring
          have hcl_p := (hcl1_23 rfl).2 (b1 - 1 + j) (by omega) (by dsimp [p3a, p3stop, cut, p3len] at *; omega)
          have hgt_b1 : ¬(b1 - 1 + j ≤ b1) := by omega
          simp only [hgt_b1, ↓reduceIte] at hcl_p
          have hcl_p' : PrimalCleanFP childCleanNum 10000 R3 (p3a + (q3 - 1 - j)) (p3a + (q3 - 1)) := by
            simpa only [show p3a + (q3 - 1 - j) = stop - 1 - (b1 - 1 + j) by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega,
              show p3a + (q3 - 1) = stop - b1 by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega] using hcl_p
          have hlogP := log_primal_of_cleanFP_slk hinv3.hdet (by omega) hlogC (base := p3a) (i := q3 - 1 - j) (stop := q3 - 1)
            (by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega) (by dsimp [q3] at *; omega)
            (by dsimp [q3] at *; omega) (by dsimp [q3, p3a, p3stop, cut, p3len] at *; unfold FP_MAX_Q at hmaxS_104; omega)
            hcl_p' hcLast dFwd (fun _ _ => rfl)
          have hL_eq : q3 - 1 - (q3 - 1 - j) = j := by dsimp [q3] at *; omega
          dsimp only [] at hlogP; rw [hL_eq] at hlogP
          have hsum_eq : (∑ u ∈ Finset.Ico 1 j, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - u)))) =
              -(∑ r ∈ Finset.Ico (q3 - 1 - j + 1) (q3 - 1), dFwd r) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun u _ => q3 - 1 - u)
              (fun u hu => by simp only [Finset.mem_Ico] at hu ⊢; dsimp [q3] at *; omega)
              (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; dsimp [q3] at *; omega)
              (fun r hr => ⟨q3 - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; dsimp [q3] at *; omega, by simp only [Finset.mem_Ico] at hr; dsimp [q3] at *; omega⟩)
              (fun u hu => hd_rev u (by have := (Finset.mem_Ico.mp hu).2; dsimp [q3] at *; omega))
          have hdj := hd_rev j hjlt
          change (∑ u ∈ Finset.Ico 1 j, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - u)))) -
              ((j - 1 : Nat) : ℝ) * Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - j))) ≤ _
          rw [hsum_eq, hdj]; linarith)
  obtain ⟨s39, passed3, R4, MU4, D4, r39, hpc39, hx10_39, hregs39, hst39, hstk39, hmem39, _, _, _,
      hlat4, hinv4, hdt4, hsod4, hbD4, hcl4, hpass4, hB39, hD39, hMU39⟩ :=
    run_fp_direct_step dlay p B0 hA R3 MU3 D3 hmode (by rw [hp3q_eq]; dsimp [p3len]; omega) (by omega)
      (by dsimp [p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) (by omega) le_rfl hdisj_p3
      hdropIn_ge (Or.inl hp3_drop)
      hlat3 hinv3 (rmChernoffProfileProvider_of_unclamped hprof3.1) hprof3.2 hpc38 hx1_38 ((hr38 .x10 (by decide)).trans ((hr37a .x10 (by decide)).trans hx10_37))
      ((hr38 .x11 (by decide)).trans ((hr37a .x11 (by decide)).trans hx11_37)) ((hr38 .x12 (by decide)).trans ((hr37a .x12 (by decide)).trans hx12_37)) hregs38
      (sdStatic_of_mem_eq hst23 hm38_23) (hasSDStack_of_mem_eq hstk23 hm38_23)
      (show SDThresh dlay (sp + 1) mode (p3stop - p3a) p3Kap s38 by
        have hq_le_b1 : p3stop - p3a ≤ b1 := by rw [hp3q_eq]; dsimp [p3len]; omega
        have hb1_63 : b1 < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
        have hsp_cases : sp = 0 ∨ sp = 1 ∨ sp = 2 := by omega
        rcases hsp_cases with rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨hp3_kap.1 (by decide), Or.inl ⟨rfl, hsp0_m0 rfl, b1, hq_le_b1, hb1_63,
            (rdW_of_mem_eq hm38_23 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr23.hb1)⟩⟩)
        · exact Or.inr (Or.inl ⟨hp3_kap.1 (by decide), Or.inr (Or.inl ⟨rfl, b1, hq_le_b1, hb1_63,
            (rdW_of_mem_eq hm38_23 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr23.hb1)⟩)⟩)
        · exact Or.inr (Or.inr ⟨hp3_kap.2 rfl, by decide, b1, hq_le_b1, hb1_63,
            (rdW_of_mem_eq hm38_23 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr23.hb1)⟩))
      (fun r c hr hc => by rw [getS_of_mem_eq hm38_23]; exact hB23 r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm38_23]; exact hD23 j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm38_23]; exact hMU23 i j hi hij)
  have hmem_23_39 : MemExcept s23 s39 (SlideRunMod dlay (sp + 1)) :=
    ((MemExcept.of_mem_eq hm38_23 _).trans hmem39).mono fun _ => directStepMod_to_slideRunMod dlay
  have hhdr39 : FrameHdr dlay sp ret mode base stop b1 cut rep s39 :=
    FrameHdr.of_memExcept_slide (by omega) hsp hhdr23 hmem_23_39
  have hdt_23_39 : DirtyTrack dlay dropIn 1000 (sp + 1) frs' R3 R4 s23 s39 :=
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm38_23 _) hdt4
  have hdt_23_39_p : DirtyTrack dlay dropIn 1000 sp frs R3 R4 s23 s39 :=
    fun sl hsl => by have h := hdt_23_39 sl (by omega); rwa [hfrs_lt sl hsl] at h
  have hbD4_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
      bD (gramMat R4) m ≤ bD (gramMat R3) m := fun m hm hc =>
    hbD4 m hm (by
      rcases hmode with rfl|rfl <;> rcases hc with h|h|h|h <;>
        simp only [p3a, p3stop, cut, p3len, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega)))
  have hsod_23_39 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R3 R4 m hm := fun m hm ho =>
    hsod4 m hm (by
      dsimp [p3a, p3stop, cut, p3len]
      rcases hmode with rfl|rfl <;> rcases ho with h|h <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
  have hrun_23_39 : GuardedRunsLe regions s23 s39
      (50 + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3)
      (50 + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) := by
    have h1 := (((((((((r24.thenDo (GuardedRunsLe.of_exact r25)).thenDo
      (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
      (GuardedRunsLe.of_exact r32)).thenDo r_p3len).thenDo r_p3a
    have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3) hp3q_le_maxS
    exact (((h1.thenDo (GuardedRunsLe.of_exact r37a)).thenDo (GuardedRunsLe.of_exact r38)).thenDo r39).mono (by omega) (by omega)
  cases passed3
  · -- P3 CLEAN (`passed3 = false`): `R4 = R3`, `dirty` stays `0`, falls through to `3219`!
    obtain ⟨rfl, hcl3_0, hcl3_1⟩ := hcl4 rfl
    obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_bne_ex (regions := regions) (idx := 3215) (target := 3216) (by omega) hpc39 dec_3215
      (Or.inr ⟨by rw [hx10_39, getReg_x0]; decide, rfl⟩)
    obtain ⟨s41, r41, hpc41, hm41, hregs41, _, hx6_41, _⟩ := call_load_fp dlay (idx := 3216) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc40 dec_3216
      (pc_jal_bwd (idx := 3216) (off := 2091968) (target := 1920) (by decide) (by decide) (by omega) (by omega))
      (FPRegs.of_sregs (fun r _ => hr40 r) hregs39) ((rdW_of_mem_eq hm40 _).trans hstk39.hsp_w)
    have hx6_41v : s41.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_41
    obtain ⟨s42, r42, hpc42, hm42, hx7_42, hr42⟩ := step_ld_ex (idx := 3217) (addr := dlay.frameDirty sp) (by omega) hpc41 dec_3217
      (by rw [hx6_41v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hdir39 : rdW s39 (dlay.frameDirty sp) = BitVec.ofNat 64 0 := by
      have htr := (hdt_23_39 ⟨sp, hsp⟩ (Nat.lt_succ_self sp)).2 hdir23
      rcases htr with ⟨hz, _⟩ | ⟨_, r, hr, _, hdrop⟩
      · exact hz
      · exfalso
        have hpos := bD_gram_pos R4 hinv3.hdet hr
        have hle : (dropIn : Int) * bD (gramMat R4) r ≤ (1000 : Int) * bD (gramMat R4) r :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdropIn_lt.le) hpos.le
        exact not_lt_of_ge hle (by simpa using hdrop)
    obtain ⟨s43, r43, hpc43, hm43, hr43⟩ := step_bne_ex (regions := regions) (idx := 3218) (target := 3219) (by omega) hpc42 dec_3218
      (Or.inr ⟨by rw [hx7_42, rdW_of_mem_eq (hm41.trans hm40), hdir39, getReg_x0], rfl⟩)
    have hm43_39 : s43.mem = s39.mem := hm43.trans (hm42.trans (hm41.trans hm40))
    have hregs43 : FPRegs dlay.toFPLayout s43 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr43 r).trans (hr42 r hne)) hregs41
    refine ⟨s43, R4, MU4, D4,
      ((((hrun_23_39.thenDo (GuardedRunsLe.of_exact r40)).thenDo r41).thenDo (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).mono (by omega) (by omega),
      hregs43, sdStatic_of_mem_eq hst39 hm43_39, hasSDStack_of_mem_eq hstk39 hm43_39, hhdr39.of_mem_eq hm43_39,
      hmem_23_39.trans (MemExcept.of_mem_eq hm43_39 _), hlat4, hinv4,
      DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_23_39_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm43_39 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm43_39 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R4 r hr⟩⟩⟩),
      hsod_23_39, hbD4_all, Or.inl ⟨hpc43, (hr43 .x6).trans ((hr42 .x6 (by decide)).trans hx6_41v), ?_, ?_⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm43_39]; exact hB39 r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm43_39]; exact hD39 j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm43_39]; exact hMU39 i j hi hij⟩
    · intro hm0; exact ⟨(hcl0_23 hm0).1, by rw [hp3_clean]; simpa only [p3a, p3stop, p3len, hm0, ↓reduceIte] using hcl3_0 hm0, (hcl0_23 hm0).2⟩
    · intro hm1; exact ⟨(hcl1_23 hm1).1, by rw [hp3_clean]; simpa only [p3a, p3stop, p3len, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl3_1 hm1, (hcl1_23 hm1).2⟩
  · -- P3 PROGRESS (`passed3 = true`): 3215 taken -> restart at `lbl_sd_frame_start (3125)` with strict `bD[cut]` drop!
    obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_bne_ex (regions := regions) (idx := 3215) (target := lbl_sd_frame_start) (by omega) hpc39 dec_3215
      (Or.inl ⟨by rw [hx10_39, getReg_x0]; decide,
        pc_branch_bwd (idx := 3215) (off := 7832) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
    have hdrop_cut : (1000 : Int) * bD (gramMat R4) cut < (dropIn : Int) * bD (gramMat R3) cut := by
      have h1 := (hpass4 rfl).1
      have htgt_eq : (if mode = 0 then p3a + 1 else p3stop - 1) = cut := by
        dsimp [p3a, p3stop, cut]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
      rw [htgt_eq] at h1
      have hcut_le : cut ≤ k := by
        dsimp [cut]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
      have hpos := bD_gram_pos R3 hinv3.hdet hcut_le
      have hleI : ((p3Kap : Int) + 1) ≤ (dropIn : Int) := by exact_mod_cast hp3_drop
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hleI hpos.le)
    exact ⟨s40, R4, MU4, D4,
      (hrun_23_39.thenDo (GuardedRunsLe.of_exact r40)).mono (by omega) (by omega),
      FPRegs.of_sregs (fun r _ => hr40 r) hregs39, sdStatic_of_mem_eq hst39 hm40,
      hasSDStack_of_mem_eq hstk39 hm40, hhdr39.of_mem_eq hm40,
      hmem_23_39.trans (MemExcept.of_mem_eq hm40 _), hlat4, hinv4,
      DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_23_39_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm40 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm40 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R4 r hr⟩⟩⟩),
      hsod_23_39, hbD4_all, Or.inr ⟨hpc40, hdrop_cut⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm40]; exact hB39 r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm40]; exact hD39 j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm40]; exact hMU39 i j hi hij⟩

/-- Verified Inner Pass Loop (`2477..2570`): runs `P0 → P1 → P2 → P3` up to `rem3 + 1` passes until clean! -/
theorem run_sd_inner_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    {sp ret mode base stop b1 maxS rep q1 q2 cySmall cyMid cyLarge nodeCapP3 dropIn childCleanNum childSLK p3Kap p3CleanNum : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hsp0_m0 : sp = 0 → mode = 0)
    (hb1_2 : 2 ≤ b1) (hq1_lo : 2 ≤ q1) (hq12 : q1 ≤ q2) (hq2_lt : q2 < b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_104 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hdropIn_pos : 0 < dropIn) (hdropIn_ge : 954 ≤ dropIn)
    (hp3_kap : (sp < 2 → p3Kap = 953) ∧ (sp = 2 → p3Kap = 953))
    (hp3_drop : p3Kap + 1 ≤ dropIn) (hp3_clean : p3CleanNum = 10 * p3Kap - 1)
    (hcPos : 9529 ≤ childCleanNum)
    (hlogC : Real.log ((10000 : ℝ) / (childCleanNum : ℝ)) ≤ (childSLK : ℝ) / 16777216)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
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
    ∀ (rem3 : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (dropIn : Int) ^ rem3 * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) < (1000 : Int) ^ rem3 →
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
        GuardedRunsLe regions s sf
          ((rem3 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3)
          ((rem3 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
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
        (mode = 0 → PrimalCleanFP childCleanNum 10000 Rf base cut ∧
          PrimalCleanFP p3CleanNum 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
          ∀ r, 2 ≤ r → r < stop - base → DualCleanFP childCleanNum 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
        (mode = 1 → DualCleanFP childCleanNum 10000 Rf cut stop ∧
          DualCleanFP p3CleanNum 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
          ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP childCleanNum 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_32r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 4 < 62 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 62 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_64w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 8 < 62 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha56] at hf_56w; rw [ha64] at hf_64w hf_64r
  intro rem3
  induction rem3 with
  | zero =>
    intro R MU D s hpow _ hinv
    exfalso
    have h1 := bD_gram_pos R hinv.hdet (by omega : base ≤ k)
    have h2 := bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega : cut ≤ k)
    have h3 := bD_gram_pos R hinv.hdet hstop
    simp only [pow_zero, one_mul] at hpow
    have h12 : 0 < bD (gramMat R) base * bD (gramMat R) cut := mul_pos h1 h2
    have h123 : 0 < bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop := mul_pos h12 h3
    omega
  | succ rem3' ih =>
    intro R MU D s hpow hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    -- 2477..2486: Clear dirty (`fp[64] := 0`), setup P0 `(mode, p0a, p0stop, 1)`, call `lbl_fp_slide_run`!
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3125) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3125
      (pc_jal_bwd (idx := 3125) (off := 2092332) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 3126) (addr := dlay.frameDirty sp) (by omega) hpc1 dec_3126
      (by rw [hx6_1v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64w.1 hf_64w.2.1 hf_64w.2.2
    have hmem_s_2 : MemExcept s s2 (fun a => a = dlay.frameDirty sp) := fun a ha hne => by rw [hsd2_ne a ha hne, rdW_of_mem_eq hm1]
    have hdir2 : rdW s2 (dlay.frameDirty sp) = BitVec.ofNat 64 0 := by rw [hsd2_eq, getReg_x0]
    have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6).trans hx6_1v
    have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
    have hkeep_2 : ∀ off < 64, rdW s2 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
      hmem_s_2 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty; omega)
    have hhdr2 : FrameHdr dlay sp ret mode base stop b1 cut rep s2 :=
      ⟨(hkeep_2 0 (by decide)).trans hhdr.hret, (hkeep_2 8 (by decide)).trans hhdr.hmode,
       (hkeep_2 16 (by decide)).trans hhdr.hbase, (hkeep_2 24 (by decide)).trans hhdr.hstop,
       (hkeep_2 32 (by decide)).trans hhdr.hb1, (hkeep_2 40 (by decide)).trans hhdr.hcut,
       (hkeep_2 48 (by decide)).trans hhdr.hrep⟩
    have hst2 : SDStatic dlay s2 := sdStatic_of_loopMod hst (hmem_s_2.mono fun _ h => by
      rw [h]; exact dirtyMod_to_sdLoopMod dlay (by unfold DirtyMod; rcases (show sp = 0 ∨ sp = 1 ∨ sp = 2 by omega) with rfl | rfl | rfl <;> simp))
    have hstk2 : HasSDStack dlay (sp + 1) frs' s2 := by
      have hk : ∀ a, a ≠ dlay.frameDirty sp → a < 2 ^ 64 → rdW s2 a = rdW s a := fun a hne ha => hmem_s_2 a ha hne
      exact ⟨hstk.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk.hsp_w,
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hbase sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hstop sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hcut sl hsl)⟩
    -- 2479..2486: Load mode/base/cut -> if mode≠0 set x11:=cut, x12:=stop -> x13:=1 -> JAL lbl_fp_slide_run
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_ld_ex (idx := 3127) (addr := dlay.frameAddr sp + 8) (by omega) hpc2 dec_3127
      (by rw [hx6_2, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_ld_ex (idx := 3128) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_3128
      (by rw [hr3 .x6 (by decide), hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_ld_ex (idx := 3129) (addr := dlay.frameAddr sp + 40) (by omega) hpc4 dec_3129
      (by rw [hr4 .x6 (by decide), hr3 .x6 (by decide), hx6_2, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm5_2 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
    have hx10_5 : s5.getReg .x10 = BitVec.ofNat 64 mode := by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hx10_3, hhdr2.hmode]
    have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 base := by rw [hr5 .x11 (by decide), hx11_4, rdW_of_mem_eq hm3, hhdr2.hbase]
    have hx12_5v : s5.getReg .x12 = BitVec.ofNat 64 cut := by rw [hx12_5, rdW_of_mem_eq (hm4.trans hm3), hhdr2.hcut]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2))
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.2.2).trans ((hr4 r hne.2.1).trans (hr3 r hne.1))) hregs2
    let p0a : Nat := if mode = 0 then base else cut
    let p0stop : Nat := if mode = 0 then cut else stop
    have hp0_setup : ∃ s8 : State, GuardedRunsLe regions s5 s8 4 4 ∧
        s8.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p0_call) ∧ s8.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s8 ∧
        s8.getReg .x10 = BitVec.ofNat 64 mode ∧
        s8.getReg .x11 = BitVec.ofNat 64 p0a ∧
        s8.getReg .x12 = BitVec.ofNat 64 p0stop := by
      rcases hmode with rfl | rfl
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_ex (regions := regions) (idx := 3130) (target := lbl_sd_p0_call) (by omega) hpc5 dec_3130
          (Or.inl ⟨by rw [hx10_5, getReg_x0], pc_branch_fwd (idx := 3130) (off := 12) (target := 3133) (by decide) (by omega)⟩)
        exact ⟨t6, (GuardedRunsLe.of_exact rt6).mono (by omega) (by omega), hpct6, hmt6,
          FPRegs.of_sregs (fun r _ => hrt6 r) hregs5, (hrt6 .x10).trans hx10_5, (hrt6 .x11).trans hx11_5, (hrt6 .x12).trans hx12_5v⟩
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_ex (regions := regions) (idx := 3130) (target := 3131) (by omega) hpc5 dec_3130
          (Or.inr ⟨by rw [hx10_5, getReg_x0]; decide, rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx11_7, hrt7⟩ := step_mv_bv_ex (idx := 3131) (by omega) hpct6 dec_3131 ((hrt6 .x12).trans hx12_5v) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx12_8, hrt8⟩ := step_ld_ex (idx := 3132) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3132
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        have hregs8 : FPRegs dlay.toFPLayout t8 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt8 r hne.2).trans ((hrt7 r hne.1).trans (hrt6 r))) hregs5
        exact ⟨t8, (((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).mono (by omega) (by omega),
          hpct8, hmt8.trans (hmt7.trans hmt6), hregs8,
          (hrt8 .x10 (by decide)).trans ((hrt7 .x10 (by decide)).trans ((hrt6 .x10).trans hx10_5)),
          (hrt8 .x11 (by decide)).trans hx11_7, by dsimp [p0stop]; rw [hx12_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_2)), hhdr2.hstop]⟩
    obtain ⟨s8, r_p0s, hpc8, hm8_5, hregs8, hx10_8, hx11_8, hx12_8⟩ := hp0_setup
    obtain ⟨s9, r9, hpc9, hm9, hx13_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 3133) (rd := .x13) (rd_nat := 1) (by omega) hpc8 dec_3133 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (idx := 3134) (target := lbl_fp_slide_run) (by omega) hpc9 dec_3134
      (pc_jal_bwd (idx := 3134) (off := 2097016) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm10_2 : s10.mem = s2.mem := hm10.trans (hm9.trans (hm8_5.trans hm5_2))
    have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 r hne.1).trans (hr9 r hne.2)) hregs8
    have hdisj_p0 : StackDisjoint mode p0a p0stop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [p0a, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0a, p0stop]; right; right; rcases hmode with rfl | rfl <;> rfl)
        (by dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
    have hp0_sz : p0stop - p0a = b1 := by
      dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
    obtain ⟨s11, R1, MU1, D1, r11, hpc11, hregs11, hst11, hstk11, hmem11, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB11, hD11, hMU11⟩ :=
      hchild R MU D (cmode := mode) (ca := p0a) (cstop := p0stop) (cret := 3135) (frs := frs')
        hmode (fun _ => hp0_sz)
        (by rw [hp0_sz]; omega) (by rw [hp0_sz])
        (by dsimp [p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by omega) hdisj_p0 hlat hinv hpc10 hx1_10
        ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))
        ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8))
        ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans hx12_8))
        ((hr10 .x13 (by decide)).trans hx13_9) hregs10
        (sdStatic_of_mem_eq hst2 hm10_2) (hasSDStack_of_mem_eq hstk2 hm10_2)
        (fun hsp0 => by
          subst hsp0
          exact (rdW_of_mem_eq hm10_2 _).trans ((hmem_s_2 _ (by omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans
            (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1)))
        (fun hsp1 => by
          subst hsp1
          exact (rdW_of_mem_eq hm10_2 _).trans ((hmem_s_2 _ (by omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans
            (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1)))
        (fun hsp2 => by
          subst hsp2
          exact (rdW_of_mem_eq hm10_2 _).trans ((hmem_s_2 _ (by omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans
            (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1)))
        (fun r c hr hc => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega)
            (not_eq_frameDirty_bAddr dlay hr hc hl)).trans (hB r c hr hc))
        (fun j hj => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
            (not_eq_frameDirty_dAddr dlay hj hl)).trans (hD j hj))
        (fun i j hi hij => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega)
            (not_eq_frameDirty_muAddr dlay hi hij hl)).trans (hMU i j hi hij))
    have hmem_s_11 : MemExcept s s11 (SlideRunMod dlay sp) :=
      (hmem_s_2.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange FPSlideDualLayout.frameDirty; omega⟩)).trans
        (((MemExcept.of_mem_eq hm10_2 _).trans hmem11).mono fun _ => slideRunMod_mono_sp dlay (by omega))
    have hhdr11 : FrameHdr dlay sp ret mode base stop b1 cut rep s11 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr2 ((MemExcept.of_mem_eq hm10_2 _).trans hmem11)
    have hdt_2_11 : DirtyTrack dlay dropIn 1000 (sp + 1) frs' R R1 s2 s11 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm10_2 _) hdt1
    have hdt_s_11_p : DirtyTrack dlay dropIn 1000 sp frs R R1 s s11 := fun sl hsl => by
      have hne : dlay.frameDirty sl.val ≠ dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
      have heq : rdW s2 (dlay.frameDirty sl.val) = rdW s (dlay.frameDirty sl.val) :=
        hmem_s_2 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
      have h := hdt_2_11 sl (by omega); rw [hfrs_lt sl hsl] at h
      exact ⟨fun h1 => h.1 (heq.trans h1), fun h0 => h.2 (heq.trans h0)⟩
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hc =>
      hbD1 m hm (by
        dsimp [p0a, p0stop, cut]
        rcases hmode with rfl | rfl <;> rcases hc with h | h | h | h <;>
          simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega)))
    have hdir_p0 := dirty_branch_of_track hdropIn_pos hinv.hdet hinv1.hdet hsp (by omega)
      (by rcases hmode with rfl|rfl <;> simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) hstop
      hfrs_sp hdir2 hdt_2_11
      (hbD1_all base (by omega) (Or.inl le_rfl))
      (hbD1_all cut (by rcases hmode with rfl|rfl <;> simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    -- 2487..2489: check dirty after P0
    obtain ⟨s12, r12, hpc12, hm12, hregs12, _, hx6_12, _⟩ := call_load_fp dlay (idx := 3135) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc11 dec_3135
      (pc_jal_bwd (idx := 3135) (off := 2092292) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs11 hstk11.hsp_w
    have hx6_12v : s12.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_12
    obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_ld_ex (idx := 3136) (addr := dlay.frameDirty sp) (by omega) hpc12 dec_3136
      (by rw [hx6_12v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm13_11 : s13.mem = s11.mem := hm13.trans hm12
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr =>
      hr13 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs12
    have hrun_p0 : GuardedRunsLe regions s s13 (75 + cyLarge) (75 + cyLarge) := by
      rw [hp0_sz, ite_eq_right (show ¬(b1 ≤ q1) by omega), ite_eq_right (show ¬(b1 ≤ q2) by omega)] at r11
      have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_p0s).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
      exact (((ha.thenDo r11).thenDo r12).thenDo (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
    -- Helper to close any restart at `lbl_sd_frame_start (2477)` via `ih`!
    have hrestart : ∀ (sr : State) (Rr : Fin k → Fin k → Int) (MUr : Nat → Nat → Int) (Dr : Nat → Int),
        GuardedRunsLe regions s sr (cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3)
          (cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3) →
        sr.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
        FPRegs dlay.toFPLayout sr → SDStatic dlay sr → HasSDStack dlay (sp + 1) frs' sr →
        FrameHdr dlay sp ret mode base stop b1 cut rep sr →
        MemExcept s sr (SlideRunMod dlay sp) → SameRowLat Rr B0 → FPCholeskyInv Rr MUr Dr k FP_P p.alpha →
        DirtyTrack dlay dropIn 1000 sp frs R Rr s sr →
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rr m hm) →
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rr) m ≤ bD (gramMat R) m) →
        (1000 : Int) * (bD (gramMat Rr) base * bD (gramMat Rr) cut * bD (gramMat Rr) stop) <
          (dropIn : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) →
        (∀ r c (hr : r < k) (hc : c < k), getS sr (dlay.bAddr r c) FP_L_B = Rr ⟨r, hr⟩ ⟨c, hc⟩) →
        (∀ j < k, getS sr (dlay.dAddr j) FP_L_W = Dr j) →
        (∀ i j, i < k → j < i → getS sr (dlay.muAddr i j) FP_L_MU = MUr i j) →
        ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
          GuardedRunsLe regions s sf
            ((rem3' + 1 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3)
            ((rem3' + 1 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3) ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧ sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
          FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay (sp + 1) frs' sf ∧
          FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧ MemExcept s sf (SlideRunMod dlay sp) ∧
          SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
          DirtyTrack dlay dropIn 1000 sp frs R Rf s sf ∧
          (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
          (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
          (mode = 0 → PrimalCleanFP childCleanNum 10000 Rf base cut ∧
            PrimalCleanFP p3CleanNum 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
            ∀ r, 2 ≤ r → r < stop - base → DualCleanFP childCleanNum 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
          (mode = 1 → DualCleanFP childCleanNum 10000 Rf cut stop ∧
            DualCleanFP p3CleanNum 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
            ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP childCleanNum 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
          (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
          (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
      intro sr Rr MUr Dr hrun_r hpcr hregsr hstr hstkr hhdrr hmemr hlatr hinvr hdtr hsodr hbDr hdropr hBr hDr hMUr
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0f, hcl1f, hBf, hDf, hMUf⟩ :=
        ih Rr MUr Dr sr (powDrop_step hdropIn_pos hpow hdropr) hlatr hinvr hpcr hregsr hstr hstkr hhdrr hBr hDr hMUr
      have hcy : cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 +
          (rem3' + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 ≤
          (rem3' + 1 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 := by ring_nf; omega
      exact ⟨sf, Rf, MUf, Df, (hrun_r.thenDo rf).mono hcy hcy, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemr.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdtr hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsodr m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbDr m hm hc), hcl0f, hcl1f, hBf, hDf, hMUf⟩
    by_cases hdz0 : rdW s11 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- P0 clean (`dirty = 0`): 2489 not taken -> 2490..2494 (`fp[56] := s - 1`) -> run P1!
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bne_ex (regions := regions) (idx := 3137) (target := 3138) (by omega) hpc13 dec_3137
        (Or.inr ⟨by rw [hx7_13, rdW_of_mem_eq hm12, hdz0, getReg_x0], rfl⟩)
      have hx6_14 : s14.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr14 .x6).trans ((hr13 .x6 (by decide)).trans hx6_12v)
      obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_ld_ex (idx := 3138) (addr := dlay.frameAddr sp + 24) (by omega) hpc14 dec_3138
        (by rw [hx6_14, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
      obtain ⟨s16, r16, hpc16, hm16, hx29_16, hr16⟩ := step_ld_ex (idx := 3139) (addr := dlay.frameAddr sp + 16) (by omega) hpc15 dec_3139
        (by rw [hr15 .x6 (by decide), hx6_14, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
      obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := step_sub_nat_ex (regions := regions) (idx := 3140) (by omega) hpc16 dec_3140
        (by rw [hr16 .x28 (by decide), hx28_15, rdW_of_mem_eq (hm14.trans hm13_11), hhdr11.hstop])
        (by rw [hx29_16, rdW_of_mem_eq (hm15.trans (hm14.trans hm13_11)), hhdr11.hbase]) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3141) (a := stop - base) (off := 1)
        (by omega) hpc17 dec_3141 hx28_17 (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s19, r19, hpc19, hsd19_eq, hsd19_ne, hr19⟩ := step_sd_ex (idx := 3142) (addr := dlay.frameAddr sp + 56) (by omega) hpc18 dec_3142
        (by rw [hr18 .x6 (by decide), hr17 .x6 (by decide), hr16 .x6 (by decide), hr15 .x6 (by decide), hx6_14,
                show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
      have hm18_11 : s18.mem = s11.mem := hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_11))))
      have hmem_11_19 : MemExcept s11 s19 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [hsd19_ne a ha hne, rdW_of_mem_eq hm18_11]
      have hregs19 : FPRegs dlay.toFPLayout s19 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r hne.1).trans ((hr17 r hne.1).trans ((hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r)))))) hregs13
      have hst19 : SDStatic dlay s19 := sdStatic_of_loopMod hst11 (hmem_11_19.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk19 : HasSDStack dlay (sp + 1) frs' s19 := by
        have hk : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s19 a = rdW s11 a := fun a hne ha => hmem_11_19 a ha hne
        exact ⟨hstk11.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk11.hsp_w,
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hbase sl hsl),
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hstop sl hsl),
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hcut sl hsl)⟩
      have hhdr19 : FrameHdr dlay sp ret mode base stop b1 cut rep s19 := by
        have hk : ∀ off < 56, rdW s19 (dlay.frameAddr sp + off) = rdW s11 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_11_19 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hk 0 (by decide)).trans hhdr11.hret, (hk 8 (by decide)).trans hhdr11.hmode,
               (hk 16 (by decide)).trans hhdr11.hbase, (hk 24 (by decide)).trans hhdr11.hstop,
               (hk 32 (by decide)).trans hhdr11.hb1, (hk 40 (by decide)).trans hhdr11.hcut,
               (hk 48 (by decide)).trans hhdr11.hrep⟩
      have hdir19 : rdW s19 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_11_19 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz0
      -- Run Phase 1 (`run_sd_p1_lp`, `rem = stop - base - 1 - b1`)!
      obtain ⟨s20, R2, MU2, D2, r20, hregs20, hst20, hstk20, hhdr20, hmem20, hlat2, hinv2, hdt2, hsod2, hbD2, hout20, hB20, hD20, hMU20⟩ :=
        run_sd_p1_lp dlay p B0 hsp hmode hb1_2 hq1_lo hq12 hq2_lt hs_lo (by omega) hstop hstop_mCap rfl hdropIn_pos hcPos hfrs_lt hfrs_sp hdisj_p hchild
          (stop - base - 1 - b1) R1 MU1 D1 s19 (by omega) hlat1 hinv1 hpc19 hregs19 hst19 hstk19 hhdr19
          (by rw [hsd19_eq, hx28_18, show b1 + (stop - base - 1 - b1) = stop - base - 1 by omega]) hdir19
          (fun hm0 => ⟨by simpa only [p0a, p0stop, cut, hm0, ↓reduceIte] using hcl0_1 hm0, fun _ h1 h2 => by omega⟩)
          (fun hm1 => ⟨by simpa only [p0a, p0stop, cut, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl1_1 hm1, fun _ h1 h2 => by omega⟩)
          (fun r c hr hc => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB11 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD11 j hj))
          (fun i j hi hij => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hi hij hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU11 i j hi hij))
      have hmem_s_20 : MemExcept s s20 (SlideRunMod dlay sp) :=
        (hmem_s_11.trans (hmem_11_19.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))).trans hmem20
      have hdt_s_19_p : DirtyTrack dlay dropIn 1000 sp frs R R1 s s19 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_11_p (fun sl _ => by
          have heq := hmem_11_19 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hdt_s_20_p : DirtyTrack dlay dropIn 1000 sp frs R R2 s s20 :=
        dirtyTrack_compose_frame hdisj_p hdt_s_19_p hdt2 (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
      have hsod_s_20 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R2 m hm := fun m hm ho =>
        spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [p0a, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega; right; dsimp [p0stop, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega))
          (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
      have hbD_s_20 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc => (hbD2 m hm hc).trans (hbD1_all m hm hc)
      have hrun_s_20 : GuardedRunsLe regions s s20 (40 + (75 + cyLarge) + cyLoopSplit3 (stop - base - 1 - b1) q1 q2 cySmall cyMid cyLarge)
          (40 + (75 + cyLarge) + cyLoopSplit3 (stop - base - 1 - b1) q1 q2 cySmall cyMid cyLarge) := by
        have h1 := (((((hrun_p0.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
          (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
          (GuardedRunsLe.of_exact r19)
        exact (h1.thenDo r20).mono (by omega) (by omega)
      rcases hout20 with ⟨hpc20_r, hdrop20⟩ | ⟨hpc20_p2, hx6_20, hdir20, hcl0_20, hcl1_20⟩
      · -- P1 restarted!
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul (hbD1_all base (by omega) (Or.inl le_rfl))
            (hbD1_all cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
            (bD_gram_pos R1 hinv1.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega)).le (bD_gram_pos R hinv.hdet (by omega)).le)
            (hbD1_all stop hstop (Or.inr (Or.inl le_rfl))) (bD_gram_pos R1 hinv1.hdet hstop).le
            (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega))).le
        have hcy_le : 40 + (75 + cyLarge) + cyLoopSplit3 (stop - base - 1 - b1) q1 q2 cySmall cyMid cyLarge ≤
            cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 := by
          unfold cySDPass
          have h1 := cyLoopSplit3_mono_rem (cySmall := cySmall) (cyMid := cyMid) (cyLarge := cyLarge) hq1_lo hq12 (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
          omega
        exact hrestart s20 R2 MU2 D2 (hrun_s_20.mono hcy_le hcy_le) hpc20_r hregs20 hst20 hstk20 hhdr20
          hmem_s_20 hlat2 hinv2 hdt_s_20_p hsod_s_20 hbD_s_20
          (lt_of_lt_of_le hdrop20 (mul_le_mul_of_nonneg_left hprod1 (Int.natCast_nonneg _))) hB20 hD20 hMU20
      · -- P1 finished cleanly at `lbl_sd_p2_init (2521)`!
        -- 2521: LD x28, 32(x6); 2522: SD x6, x28, 56
        obtain ⟨s21, r21, hpc21, hm21, hx28_21, hr21⟩ := step_ld_ex (idx := 3169) (addr := dlay.frameAddr sp + 32) (by omega) hpc20_p2 dec_3169
          (by rw [hx6_20, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
        obtain ⟨s22, r22, hpc22, hsd22_eq, hsd22_ne, hr22⟩ := step_sd_ex (idx := 3170) (addr := dlay.frameAddr sp + 56) (by omega) hpc21 dec_3170
          (by rw [hr21 .x6 (by decide), hx6_20, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hmem_20_22 : MemExcept s20 s22 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
          rw [hsd22_ne a ha hne, rdW_of_mem_eq hm21]
        have hregs22 : FPRegs dlay.toFPLayout s22 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr22 r).trans (hr21 r hne)) hregs20
        have hst22 : SDStatic dlay s22 := sdStatic_of_loopMod hst20 (hmem_20_22.mono fun _ h => by
          rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
        have hstk22 : HasSDStack dlay (sp + 1) frs' s22 := by
          have hk : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s22 a = rdW s20 a := fun a hne ha => hmem_20_22 a ha hne
          exact ⟨hstk20.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk20.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hcut sl hsl)⟩
        have hhdr22 : FrameHdr dlay sp ret mode base stop b1 cut rep s22 := by
          have hk : ∀ off < 56, rdW s22 (dlay.frameAddr sp + off) = rdW s20 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_20_22 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr20.hret, (hk 8 (by decide)).trans hhdr20.hmode,
                 (hk 16 (by decide)).trans hhdr20.hbase, (hk 24 (by decide)).trans hhdr20.hstop,
                 (hk 32 (by decide)).trans hhdr20.hb1, (hk 40 (by decide)).trans hhdr20.hcut,
                 (hk 48 (by decide)).trans hhdr20.hrep⟩
        have hdir22 : rdW s22 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
          (hmem_20_22 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
            (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdir20
        -- Run Phase 2 (`run_sd_p2_lp`, `rem = b1 - 1`)!
        obtain ⟨s23, R3, MU3, D3, r23, hregs23, hst23, hstk23, hhdr23, hmem23, hlat3, hinv3, hdt3, hsod3, hbD3, hout23, hB23, hD23, hMU23⟩ :=
          run_sd_p2_lp dlay p B0 hsp hmode hb1_2 hq1_lo hq12 hq2_lt hs_lo (by omega) hstop hstop_mCap rfl hdropIn_pos hcPos hfrs_lt hfrs_sp hdisj_p hchild
            (b1 - 1) R2 MU2 D2 s22 (by omega) hlat2 hinv2 hpc22 hregs22 hst22 hstk22 hhdr22
            (by rw [hsd22_eq, hx28_21, hhdr20.hb1, show b1 - 1 + 1 = b1 by omega]) hdir22
            (fun hm0 => ⟨(hcl0_20 hm0).1, (hcl0_20 hm0).2, fun _ h1 h2 => by omega⟩)
            (fun hm1 => ⟨(hcl1_20 hm1).1, (hcl1_20 hm1).2, fun _ h1 h2 => by omega⟩)
            (fun r c hr hc => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
              have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB20 r c hr hc))
            (fun j hj => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
              have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD20 j hj))
            (fun i j hi hij => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
              have h := not_trimMod_muAddr dlay (sp := sp) hi hij hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU20 i j hi hij))
        have hmem_s_23 : MemExcept s s23 (SlideRunMod dlay sp) :=
          (hmem_s_20.trans (hmem_20_22.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))).trans hmem23
        have hdt_s_22_p : DirtyTrack dlay dropIn 1000 sp frs R R2 s s22 :=
          DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_20_p (fun sl _ => by
            have heq := hmem_20_22 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
        have hdt_s_23_p : DirtyTrack dlay dropIn 1000 sp frs R R3 s s23 :=
          dirtyTrack_compose_frame hdisj_p hdt_s_22_p hdt3 (fun m hm hc => hbD3 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
        have hsod_s_23 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R3 m hm := fun m hm ho =>
          spanOrDropB_compose_le hm (hsod_s_20 m hm ho) (hsod3 m hm ho) (hbD3 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
        have hbD_s_23 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat R3) m ≤ bD (gramMat R) m := fun m hm hc => (hbD3 m hm hc).trans (hbD_s_20 m hm hc)
        have hrun_s_23 : GuardedRunsLe regions s s23
            (75 + (75 + cyLarge) + cyLoopSplit3 (stop - base - 1 - b1) q1 q2 cySmall cyMid cyLarge + cyLoopSplit3 (b1 - 1) q1 q2 cySmall cyMid cyLarge)
            (75 + (75 + cyLarge) + cyLoopSplit3 (stop - base - 1 - b1) q1 q2 cySmall cyMid cyLarge + cyLoopSplit3 (b1 - 1) q1 q2 cySmall cyMid cyLarge) := by
          exact (((hrun_s_20.thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23).mono (by omega) (by omega)
        rcases hout23 with ⟨hpc23_r, hdrop23⟩ | ⟨hpc23_p3, hdir23, hcl0_23, hcl1_23⟩
        · -- P2 restarted!
          have hprod2 : bD (gramMat R2) base * bD (gramMat R2) cut * bD (gramMat R2) stop ≤
              bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
            mul_le_mul (mul_le_mul (hbD_s_20 base (by omega) (Or.inl le_rfl))
              (hbD_s_20 cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
              (bD_gram_pos R2 hinv2.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega)).le (bD_gram_pos R hinv.hdet (by omega)).le)
              (hbD_s_20 stop hstop (Or.inr (Or.inl le_rfl))) (bD_gram_pos R2 hinv2.hdet hstop).le
              (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega))).le
          have hcy_le : 75 + (75 + cyLarge) + cyLoopSplit3 (stop - base - 1 - b1) q1 q2 cySmall cyMid cyLarge + cyLoopSplit3 (b1 - 1) q1 q2 cySmall cyMid cyLarge ≤
              cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 := by
            unfold cySDPass
            have h1 := cyLoopSplit3_mono_rem (cySmall := cySmall) (cyMid := cyMid) (cyLarge := cyLarge) hq1_lo hq12 (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
            omega
          exact hrestart s23 R3 MU3 D3 (hrun_s_23.mono hcy_le hcy_le) hpc23_r hregs23 hst23 hstk23 hhdr23
            hmem_s_23 hlat3 hinv3 hdt_s_23_p hsod_s_23 hbD_s_23
            (lt_of_lt_of_le hdrop23 (mul_le_mul_of_nonneg_left hprod2 (Int.natCast_nonneg _))) hB23 hD23 hMU23
        · -- P2 finished cleanly at `lbl_sd_p3 (3196)`! Execute Phase 3 via `run_sd_p3_step`!
          have hdropIn_lt : dropIn < 1000 := by
            by_contra hge
            have h1 : (1000 : Int) ≤ (dropIn : Int) := by omega
            have hpow_ge : (1000 : Int) ^ (rem3' + 1) ≤ (dropIn : Int) ^ (rem3' + 1) :=
              pow_le_pow_left₀ (by norm_num) h1 _
            have hpos1 := bD_gram_pos R hinv.hdet (by omega : base ≤ k)
            have hpos2 := bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega : cut ≤ k)
            have hpos3 := bD_gram_pos R hinv.hdet hstop
            have hprod1 : (1 : Int) ≤ bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by omega) (by omega)) (by omega)
            have hmul : (dropIn : Int) ^ (rem3' + 1) ≤
                (dropIn : Int) ^ (rem3' + 1) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) :=
              le_mul_of_one_le_right (pow_nonneg (Int.natCast_nonneg _) _) hprod1
            linarith
          obtain ⟨sEnd, R4, MU4, D4, rP3, hregsEnd, hstEnd, hstkEnd, hhdrEnd, hmemEnd, hlat4, hinv4, hdtEnd, hsodEnd, hbDEnd, houtEnd, hBEnd, hDEnd, hMUEnd⟩ :=
            run_sd_p3_step dlay p B0 hA hsp hmode hsp0_m0 hb1_2 hs_lo hs_hi hmaxS_le hmaxS_104 hstop hstop_mCap
              hdropIn_pos hdropIn_ge hdropIn_lt hp3_kap hp3_drop hp3_clean hcPos hlogC hp3_prof hfrs_lt hfrs_sp hdisj_p
              R3 MU3 D3 s23 hlat3 hinv3 hpc23_p3 hregs23 hst23 hstk23 hhdr23 hdir23 hcl0_23 hcl1_23 hB23 hD23 hMU23
          have hmem_s_End : MemExcept s sEnd (SlideRunMod dlay sp) :=
            hmem_s_23.trans (hmemEnd.mono fun _ => slideRunMod_mono_sp dlay (by omega))
          have hdt_s_End : DirtyTrack dlay dropIn 1000 sp frs R R4 s sEnd :=
            dirtyTrack_compose_frame hdisj_p hdt_s_23_p hdtEnd
              (fun m hm hc => hbDEnd m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
          have hsod_s_End : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R4 m hm := fun m hm ho =>
            spanOrDropB_compose_le hm (hsod_s_23 m hm ho) (hsodEnd m hm ho) (hbDEnd m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          have hbD_s_End : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
              bD (gramMat R4) m ≤ bD (gramMat R) m := fun m hm hc => (hbDEnd m hm hc).trans (hbD_s_23 m hm hc)
          have hcy_pass_le : (75 + (75 + cyLarge) + cyLoopSplit3 (stop - base - 1 - b1) q1 q2 cySmall cyMid cyLarge +
                cyLoopSplit3 (b1 - 1) q1 q2 cySmall cyMid cyLarge) + (80 + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) ≤
              cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 := by
            unfold cySDPass
            have h1 := cyLoopSplit3_mono_rem (cySmall := cySmall) (cyMid := cyMid) (cyLarge := cyLarge) hq1_lo hq12 (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
            omega
          have hrun_s_End : GuardedRunsLe regions s sEnd
              (cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3)
              (cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3) :=
            (hrun_s_23.thenDo rP3).mono hcy_pass_le hcy_pass_le
          rcases houtEnd with ⟨hpcEnd, hx6End, hcl0End, hcl1End⟩ | ⟨hpcEnd, hdrop_cut⟩
          · have hcy_fin : cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 ≤
                (rem3' + 1 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 := by
              have h1 : 1 * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 ≤
                  (rem3' + 1 + 1) * cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 := Nat.mul_le_mul_right _ (by omega)
              omega
            exact ⟨sEnd, R4, MU4, D4, hrun_s_End.mono hcy_fin hcy_fin, hpcEnd, hx6End, hregsEnd, hstEnd, hstkEnd, hhdrEnd,
              hmem_s_End, hlat4, hinv4, hdt_s_End, hsod_s_End, hbD_s_End, hcl0End, hcl1End, hBEnd, hDEnd, hMUEnd⟩
          · have hdrop_all : (1000 : Int) * (bD (gramMat R4) base * bD (gramMat R4) cut * bD (gramMat R4) stop) <
                (dropIn : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) := by
              have hc_le : bD (gramMat R3) cut ≤ bD (gramMat R) cut :=
                hbD_s_23 cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl)))
              have hdrop_cut' : (1000 : Int) * bD (gramMat R4) cut < (dropIn : Int) * bD (gramMat R) cut :=
                lt_of_lt_of_le hdrop_cut (mul_le_mul_of_nonneg_left hc_le (Int.natCast_nonneg _))
              exact bD_triple_drop hdropIn_pos hinv.hdet hinv4.hdet (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop
                (hbD_s_End base (by omega) (Or.inl le_rfl))
                (hbD_s_End cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
                (hbD_s_End stop hstop (Or.inr (Or.inl le_rfl))) (Or.inr (Or.inl hdrop_cut'))
            exact hrestart sEnd R4 MU4 D4 hrun_s_End hpcEnd hregsEnd hstEnd hstkEnd hhdrEnd
              hmem_s_End hlat4 hinv4 hdt_s_End hsod_s_End hbD_s_End hdrop_all hBEnd hDEnd hMUEnd
    · -- P0 dirty (`dirty ≠ 0`): 2489 taken -> `lbl_sd_frame_start (2477)`!
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bne_ex (regions := regions) (idx := 3137) (target := lbl_sd_frame_start) (by omega) hpc13 dec_3137
        (Or.inl ⟨by rw [hx7_13, rdW_of_mem_eq hm12, getReg_x0]; exact hdz0,
          pc_branch_bwd (idx := 3137) (off := 8144) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm14_11 : s14.mem = s11.mem := hm14.trans hm13_11
      have hcy_le : (75 + cyLarge) + 1 ≤ cySDPass k maxS b1 q1 q2 maxSwaps BuP BuD cySmall cyMid cyLarge nodeCapP3 := by
        unfold cySDPass; omega
      exact hrestart s14 R1 MU1 D1 ((hrun_p0.thenDo (GuardedRunsLe.of_exact r14)).mono hcy_le hcy_le) hpc14
        (FPRegs.of_sregs (fun r _ => hr14 r) hregs13) (sdStatic_of_mem_eq hst11 hm14_11)
        (hasSDStack_of_mem_eq hstk11 hm14_11) (hhdr11.of_mem_eq hm14_11)
        (hmem_s_11.trans (MemExcept.of_mem_eq hm14_11 _)) hlat1 hinv1
        (DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_11_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm14_11 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm14_11 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩))
        (fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [p0a, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega; right; dsimp [p0stop, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega))
        hbD1_all (hdir_p0.2 hdz0)
        (fun r c hr hc => by rw [getS_of_mem_eq hm14_11]; exact hB11 r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm14_11]; exact hD11 j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm14_11]; exact hMU11 i j hi hij)


end HermiteSVP.Gen
