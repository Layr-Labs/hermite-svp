import Submission.GenFPSlideRunLoops

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualCutTree
open HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.Gen.FPSlideDualCut106 HermiteSVP.Gen.FPSlideDualCut144 HermiteSVP.Gen.FenchelADR

theorem hcert_L1 (certs : FenchelCerts144) :
    ∀ (s' : Nat) (gsRatio : Nat → ℝ), 21 < s' → s' ≤ 42 → (∀ u < s', 0 < gsRatio u) →
      SlideDualProfile160Base s' 21 41 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s' certs.nc1 gsRatio ∧ (∀ j < s', gsLoBound s' ≤ gsRatio j) := fun s' g h1 h2 hp hpr =>
  chernoffProvider144_of_profile144Base (β₁ := 21) (pbCap := 41) (maxS := 42)
    (bLeft := 50000000) (p1C := 25000000) (bRight := 58000000) (p2C := 28000000)
    (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 (by decide) (by decide) (by decide)
    (fun j hj2 hjle => by
      have h := List.all_eq_true.mp sd144_chk_L1 j (List.mem_range.mpr (by omega))
      simp only [hj2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h)
    (fun j hj2 hjle => by
      have h := List.all_eq_true.mp sd144_chk_L25_right j (List.mem_range.mpr (by omega))
      simp only [hj2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h)
    (fun m0 hm1 hm2 => by omega) (fun m0 hm1 hm2 => by omega) (by decide) (by decide)
    hp (hpr.to144 (by omega)) (fun g' hg' hpr' => certs.prov1.provide s' g' h1 h2 hg' hpr')

theorem hcert_L25 {β₁ pbCap maxS sCap nodeCap : Nat}
    (hβ_lo : 2 ≤ β₁) (hβ_hi : β₁ ≤ 124) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hpb_maxS : maxS - 1 ≤ pbCap)
    (hsCap_le : sCap ≤ maxS) (hmaxS_le : maxS ≤ 2 * β₁) (hmaxS_144 : maxS ≤ 144) (hR31 : maxS - β₁ + 1 ≤ 31)
    (havg1 : ∀ m0, β₁ < m0 → m0 ≤ maxS → β₁ * 48000000 + (m0 - β₁) * (97000000 + 28000000) + 28000000 ≤ m0 * 83886080)
    (havg2 : ∀ m0, β₁ < m0 → m0 ≤ maxS → β₁ * 48000000 + (m0 - 1 - β₁) * (97000000 + 28000000) + 28000000 + (97000000 + 58000000) ≤ m0 * 83886080)
    (hprov : ∀ (s' : Nat) (g' : Nat → ℝ), β₁ < s' → s' ≤ sCap → (∀ j < s', 0 < g' j) →
      SlideDualProfile144 s' β₁ pbCap 6059441 809523 (fun j => Real.log (g' j)) →
      (∃ ch : ChernoffProfile s' g', ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s', (1 : ℝ) / 122 ^ 2 ≤ g' j)) :
    ∀ (s' : Nat) (gsRatio : Nat → ℝ), β₁ < s' → s' ≤ sCap → (∀ u < s', 0 < gsRatio u) →
      SlideDualProfile160Base s' β₁ pbCap 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s' nodeCap gsRatio ∧ (∀ j < s', gsLoBound s' ≤ gsRatio j) := fun s' g h1 h2 hp hpr =>
  chernoffProvider144_of_profile144Base (β₁ := β₁) (pbCap := pbCap) (maxS := maxS)
    (bLeft := 97000000) (p1C := 48000000) (bRight := 58000000) (p2C := 28000000)
    hβ_lo hβ_hi hpb_lo hpb_hi hpb_maxS h1 (le_trans h2 hsCap_le) hmaxS_le hmaxS_144 (by decide)
    (fun j hj2 hjle => by
      have h := List.all_eq_true.mp sd144_chk_L25_left j (List.mem_range.mpr (by omega))
      simp only [hj2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h)
    (fun j hj2 hjle => by
      have h := List.all_eq_true.mp sd144_chk_L25_right j (List.mem_range.mpr (by omega))
      simp only [hj2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h)
    (fun m0 hm1 hm2 => havg1 m0 hm1 (by omega)) (fun m0 hm1 hm2 => havg2 m0 (by omega) (by omega))
    (by decide) (by decide) hp (hpr.to144 (by omega)) (fun g' hg' hpr' => hprov s' g' h1 h2 hg' hpr')

private theorem sd160_chk_L5_left :
    (List.range 125).all (fun j => if 2 ≤ j then
      decide (2 * j * (lnGbCENat160 j + 809523) ≤ (j - 1) * 97000000) &&
      decide (lnGbCENat160 j + 809523 ≤ 48000000) else true) = true := by decide +kernel

private theorem sd160_chk_L5_right :
    (List.range 32).all (fun j => if 2 ≤ j then
      decide (2 * j * (lnGbCENat160 j + 809523) ≤ (j - 1) * 58000000) &&
      decide (lnGbCENat160 j + 809523 ≤ 28000000) else true) = true := by decide +kernel

theorem hcert_L5_150 {nodeCap : Nat}
    (hprov : ∀ (s' : Nat) (g' : Nat → ℝ), 124 < s' → s' ≤ 148 → (∀ j < s', 0 < g' j) →
      PolyProfile s' 124 147 6059441 809523 83886080 FPSlideDualCut160.lnGb160Match FPSlideDualCut160.lnClamp160Match false (fun j => Real.log (g' j)) →
      (∃ ch : ChernoffProfile s' g', ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < s', (1 : ℝ) / 122 ^ 2 ≤ g' j)) :
    ∀ (s' : Nat) (gsRatio : Nat → ℝ), 124 < s' → s' ≤ 148 → (∀ u < s', 0 < gsRatio u) →
      SlideDualProfile160Base s' 124 147 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s' nodeCap gsRatio ∧ (∀ j < s', gsLoBound s' ≤ gsRatio j) := fun s' g h1 h2 hp hpr =>
  chernoffProvider160_of_profile160Base (β₁ := 124) (pbCap := 147) (maxS := 148)
    (bLeft := 97000000) (p1C := 48000000) (bRight := 58000000) (p2C := 28000000)
    (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 (by decide) (by decide) (by decide)
    (fun j hj2 hjle => by
      have h := List.all_eq_true.mp sd160_chk_L5_left j (List.mem_range.mpr (by omega))
      simp only [hj2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h)
    (fun j hj2 hjle => by
      have h := List.all_eq_true.mp sd160_chk_L5_right j (List.mem_range.mpr (by omega))
      simp only [hj2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h)
    (fun m0 hm1 hm2 => by omega) (fun m0 hm1 hm2 => by omega)
    (by decide) (by decide) hp hpr (fun g' hg' hpr' => hprov s' g' h1 h2 hg' hpr')

/-- Level-0 top-level (`sp = 0, rep = 0, 2 ≤ stop - base ≤ 21`). -/
theorem run_fp_slide_run_lvl0_top {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 5 → SDBoundaries} {s : State}
    (hq2 : 2 ≤ stop - base) (hq21 : stop - base ≤ 21) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0)
    (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0) (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop) (hx13 : s.getReg .x13 = BitVec.ofNat 64 0)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 0 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cySlideLvl0 k 21 maxSwaps BuP BuD 0 nodeCapLLL21 0)
        (cySlideLvl0 k 21 maxSwaps BuP BuD 0 nodeCapLLL21 0) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 0) ∧ SameRowLat Rf B0 ∧ (Matrix.of Rf).det ≠ 0 ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      PrimalBlockCE R Rf base stop ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) := by
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_sub_nat_ex (regions := regions) (idx := 3100) (by omega) hpc dec_3100 hx12 hx11 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3101) (rd := .x29) (rd_nat := 22) (by omega) hpc1 dec_3101 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (idx := 3102) (target := lbl_fp_direct_run) (by omega) hpc2 dec_3102
    (Or.inl ⟨by rw [hr2 .x28 (by decide), hx28_1, hx29_2]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mpr (by omega),
      pc_branch_bwd (idx := 3102) (off := 8124) (target := 3085) (by decide) (by decide) (by omega) (by omega)⟩)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hk3 : ∀ r, r ≠ .x28 → r ≠ .x29 → s3.getReg r = s.getReg r := fun r h28 h29 => (hr3 r).trans ((hr2 r h29).trans (hr1 r h28))
  have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hk3 r hne.1 hne.2) hregs
  have hdisj0 : StackDisjoint 0 base stop 0 frs := fun _ h => absurd h (Nat.not_lt_zero _)
  obtain ⟨sf, _, Rf, MUf, Df, rf, hpcf, _, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, _, _, _, hgsf, hrowsf,
      _, _, hbDf, _, _, _, hcef, hBf, _, _⟩ :=
    run_fp_direct_run dlay p B0 hA R R MU D (sp := 0) (sp_chk := 0) (lo := 0) (hi := k) (Cg := 1) (Sg := 1)
      (fuel := fuel1) (bD_min := 1) (kap := 999)
      (Or.inl rfl) (Or.inl rfl) ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩
      (Nat.zero_le _) hq2 (by omega) hstop le_rfl le_rfl p.hC_gap_ge le_rfl p.hS_gap_ge (by norm_num)
      hret le_rfl hdisj0 (F0Snap.global hinv.hdet) hlat hinv.toGap hgsR hrowsR
      (by rw [mul_one]; exact_mod_cast hA.hfuel1 R MU D hlat hinv (base + 1) (by omega))
      (fun Rf hdetf _ _ => by have := bD_gram_pos Rf hdetf (by omega : base + 1 ≤ k); exact_mod_cast (show (1 : Int) ≤ bD (gramMat Rf) (base + 1) by omega))
      hpc3 ((hk3 .x1 (by decide) (by decide)).trans hra) ((hk3 .x10 (by decide) (by decide)).trans hx10)
      ((hk3 .x11 (by decide) (by decide)).trans hx11) ((hk3 .x12 (by decide) (by decide)).trans hx12)
      ((hk3 .x13 (by decide) (by decide)).trans hx13) hregs3
      (sdStatic_of_mem_eq hst hm3_s) (hasSDStack_of_mem_eq hstk hm3_s)
      (Or.inl ⟨rfl, Or.inl rfl⟩)
      (fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi hij)
  have hcy_le : 1 + 1 + 1 + cyDirectRun k (stop - base) maxSwaps BuP BuD fuel1
      (if stop - base ≤ 21 then nodeCapLLL21 else if stop - base ≤ 22 then nodeCapLLL22 else nodeCapLLL23) 0 ≤
      cySlideLvl0 k 21 maxSwaps BuP BuD 0 nodeCapLLL21 0 := by
    simp only [hq21, ↓reduceIte, cySlideLvl0, cyDirectRun]
    have h1 := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapLLL21) hq21
    omega
  exact ⟨sf, Rf, MUf, Df, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf).mono hcy_le hcy_le,
    hpcf, hregsf, hstf, hstkf, ((MemExcept.of_mem_eq hm3_s _).trans hmemf).mono fun _ => directRunMod_to_slideRunMod dlay,
    hlatf, hinvf.hdet, hgsf, hrowsf, hbDf, hcef rfl rfl, hBf⟩

/-- Restrict `FPCholeskyInvGap` from prefix `i2` down to `i1 ≤ i2`. -/
theorem fpCholeskyInvGap_restrict {k lo i1 i2 P : Nat} {C_gap alpha : ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvGap B MU D lo C_gap i2 P alpha) (hle : i1 ≤ i2) :
    FPCholeskyInvGap B MU D lo C_gap i1 P alpha where
  hi := le_trans hle inv.hi
  hdet := inv.hdet
  halpha_ge := inv.halpha_ge
  halpha_le := inv.halpha_le
  hC_ge := inv.hC_ge
  hP_big := inv.hP_big
  hmu := fun a b ha hb => inv.hmu a b (lt_of_lt_of_le ha hle) hb
  hlov := fun a ha hne => inv.hlov a (lt_of_lt_of_le ha hle) hne
  hlov_mu := fun a ha hne => inv.hlov_mu a (lt_of_lt_of_le ha hle) hne
  hgap := fun hlo0 hloi => inv.hgap hlo0 (lt_of_lt_of_le hloi hle)
  hD_err := fun a ha => inv.hD_err a (lt_of_lt_of_le ha hle)
  hMU_err := fun a b ha hb => inv.hMU_err a b (lt_of_lt_of_le ha hle) hb

/-- Construct initial frame-0 `F0Snap` from global `FPCholeskyInv`. -/
theorem f0Snap_top_frame0 {k base stop : Nat} {p : FPParams}
    {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hinv : FPCholeskyInv R MU D k FP_P p.alpha) (hbase_stop : base ≤ stop) (hstop : stop ≤ k) (hw : stop - base ≤ 144)
    (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap) :
    F0Snap R R 1 base stop p.C_gap p.alpha where
  hlo := hbase_stop
  hhi := hstop
  hdet0 := hinv.hdet
  hpref_lo := PrefixSpanEqB.refl R base (by omega)
  hpref_hi := PrefixSpanEqB.refl R stop hstop
  hrows_lt := fun _ _ => rfl
  hrows_ge := fun _ _ _ => rfl
  hlll_snap := fun _ j hj => hinv.hlov j hj
  hCg_pow := fun _ => (pow_le_pow_right₀ p.halpha_ge (by omega : stop - (base + 1) ≤ 143)).trans hCg_pow143
  hwidth := fun _ => by omega

theorem f0Snap_top_frame0_150 {k base stop : Nat} {p : FPParams}
    {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hinv : FPCholeskyInv R MU D k FP_P p.alpha) (hbase_stop : base ≤ stop) (hstop : stop ≤ k) (hw : stop - base ≤ 148)
    (hCg_pow149 : p.alpha ^ 147 ≤ p.C_gap) :
    F0Snap R R 1 base stop p.C_gap p.alpha where
  hlo := hbase_stop
  hhi := hstop
  hdet0 := hinv.hdet
  hpref_lo := PrefixSpanEqB.refl R base (by omega)
  hpref_hi := PrefixSpanEqB.refl R stop hstop
  hrows_lt := fun _ _ => rfl
  hrows_ge := fun _ _ _ => rfl
  hlll_snap := fun _ j hj => hinv.hlov j hj
  hCg_pow := fun _ => (pow_le_pow_right₀ p.halpha_ge (by omega : stop - (base + 1) ≤ 147)).trans hCg_pow149
  hwidth := fun _ => by omega

/-- Level-0 child call (`1 ≤ sp ≤ 5, rep = 1, 2 ≤ stop - base ≤ 21`, uses `fuel1Mid`, `deltaB = 0`). -/
theorem run_fp_slide_run_lvl0_clean {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {sp lo hi mode base stop ret : Nat} {Cg Sg : ℚ} {frs : Fin 5 → SDBoundaries} {s : State}
    (hsp1 : 1 ≤ sp) (hmode : mode = 0 ∨ mode = 1)
    (hlo_def : lo = (frs 0).base) (hhi_def : hi = (frs 0).stop)
    (hlo_base : lo ≤ base) (hq2 : 2 ≤ stop - base) (hq21 : stop - base ≤ 21) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hsnap : F0Snap R_snap R sp lo hi Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hsp_b1 : sp = 1 → ∃ b1_0, stop - base ≤ b1_0 ∧ b1_0 < 2 ^ 63 ∧ rdW s (dlay.frameAddr 0 + 32) = BitVec.ofNat 64 b1_0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode) (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop) (hx13 : s.getReg .x13 = BitVec.ofNat 64 1)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) (cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧
      SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf sp lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧ PrefixSpanEqB R Rf hi hhi_k ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧
      (mode = 1 → DualCleanFP 9529 10000 Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_sub_nat_ex (regions := regions) (idx := 3100) (by omega) hpc dec_3100 hx12 hx11 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3101) (rd := .x29) (rd_nat := 22) (by omega) hpc1 dec_3101 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (idx := 3102) (target := lbl_fp_direct_run) (by omega) hpc2 dec_3102
    (Or.inl ⟨by rw [hr2 .x28 (by decide), hx28_1, hx29_2]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mpr (by omega),
      pc_branch_bwd (idx := 3102) (off := 8124) (target := 3085) (by decide) (by decide) (by omega) (by omega)⟩)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hk3 : ∀ r, r ≠ .x28 → r ≠ .x29 → s3.getReg r = s.getReg r := fun r h28 h29 => (hr3 r).trans ((hr2 r h29).trans (hr1 r h28))
  have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hk3 r hne.1 hne.2) hregs
  have hm_lo_mid : lo ≤ if mode = 0 then base + 1 else stop - 1 := by clear hsp_b1; rcases hmode with rfl|rfl <;> simp <;> omega
  have hm_hi_mid : (if mode = 0 then base + 1 else stop - 1) ≤ hi := by clear hsp_b1; rcases hmode with rfl|rfl <;> simp <;> omega
  have hkap3 : SDThresh dlay sp (stop - base) 953 s3 := by
    by_cases hsp2 : 2 ≤ sp
    · exact Or.inr ⟨rfl, Or.inl hsp2⟩
    · have hsp_eq1 : sp = 1 := by omega
      obtain ⟨b1_0, hq_le, hb1_63, hb1_w⟩ := hsp_b1 hsp_eq1
      have h288 : dlay.frameAddr 0 + 32 = dlay.db + 288 := by unfold FPSlideDualLayout.frameAddr; omega
      exact Or.inr ⟨rfl, Or.inr ⟨hsp_eq1, b1_0, hq_le, hb1_63, by rw [rdW_of_mem_eq hm3_s, ← h288]; exact hb1_w⟩⟩
  obtain ⟨bD_min, hpow, hlb⟩ := f0Snap_bD_mid_bound (m := if mode = 0 then base + 1 else stop - 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one hsp1)
    hm_lo_mid hm_hi_mid hhi_k hsnap hinv
  obtain ⟨sf, _, Rf, MUf, Df, rf, hpcf, _, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf,
      hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, _, _, hclf, _, hBf, hDf, hMUf⟩ :=
    run_fp_direct_run dlay p B0 hA R_snap R MU D (sp := sp) (sp_chk := sp) (lo := lo) (hi := hi) (Cg := Cg) (Sg := Sg)
      (fuel := fuel1Mid) (bD_min := bD_min) (kap := 953)
      hmode (Or.inr rfl) ⟨fun h => by omega, fun _ => rfl⟩ ⟨fun h => by omega, fun _ => hlo_def⟩ ⟨fun h => by omega, fun _ => hhi_def⟩
      hlo_base hq2 (by omega) hstop_hi hhi_k hCg_ge hCg_le hSg1 hSg_le hCS hret le_rfl hdisj
      hsnap hlat hinv hgsR hrowsR hpow hlb
      hpc3 ((hk3 .x1 (by decide) (by decide)).trans hra) ((hk3 .x10 (by decide) (by decide)).trans hx10)
      ((hk3 .x11 (by decide) (by decide)).trans hx11) ((hk3 .x12 (by decide) (by decide)).trans hx12)
      ((hk3 .x13 (by decide) (by decide)).trans hx13) hregs3
      (sdStatic_of_mem_eq hst hm3_s) (hasSDStack_of_mem_eq hstk hm3_s) hkap3
      (fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj)
      (fun i j hi_lt hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi_lt hij)
  have hcy_le : 1 + 1 + 1 + cyDirectRun k (stop - base) maxSwaps BuP BuD fuel1Mid
      (if stop - base ≤ 21 then nodeCapLLL21 else if stop - base ≤ 22 then nodeCapLLL22 else nodeCapLLL23) 1 ≤
      cyL0Clean k maxSwaps BuP BuD nodeCapLLL21 := by
    simp only [hq21, ↓reduceIte, cyL0Clean, cySlideLvl0]
    have h1 := cyDirectRun_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (fuel1 := fuel1Mid) (nc := nodeCapLLL21) (rep := 1) hq21
    omega
  exact ⟨sf, Rf, MUf, Df, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf).mono hcy_le hcy_le,
    hpcf, hregsf, hstf, hstkf, ((MemExcept.of_mem_eq hm3_s _).trans hmemf).mono fun _ => directRunMod_to_slideRunMod dlay,
    hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm3_s _) hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩

/-- Level-1 clean/dirty child call (`1 ≤ sp < 5, rep = 1, 22 ≤ stop - base ≤ 42`). -/
theorem run_fp_slide_run_clean_L1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {sp lo hi pLo pHi ret mode base stop d1 d3 : Nat} {Cg Sg : ℚ} {isFrozen : Bool}
    {frs : Fin 5 → SDBoundaries} {s : State}
    (hsp1 : 1 ≤ sp) (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1)
    (hlo_def : lo = (frs 0).base) (hhi_def : hi = (frs 0).stop)
    (hlo_pLo : lo ≤ pLo) (hpLo_base : pLo ≤ base) (hs_lo : 22 ≤ stop - base) (hs_hi : stop - base ≤ 42)
    (hstop_pHi : stop ≤ pHi) (hpHi_hi : pHi ≤ hi) (hhi_k : hi ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hbd_pLo : IsParentBd (frs ⟨sp - 1, by omega⟩) pLo) (hbd_pHi : IsParentBd (frs ⟨sp - 1, by omega⟩) pHi)
    (hd1_frz : isFrozen = true → d1 = 0 ∧ IsParentBd (frs ⟨sp - 1, by omega⟩) (if mode = 0 then base + 1 else stop - 1))
    (hd1_nfrz : isFrozen = false → 1 ≤ d1 ∧ ((if mode = 0 then base + 1 else stop - 1) - pLo) * (pHi - (if mode = 0 then base + 1 else stop - 1)) ≤ d1)
    (hd3_pos : 1 ≤ d3)
    (hd3_le : (base - pLo) * (pHi - base) + ((if mode = 0 then base + 21 else stop - 21) - pLo) * (pHi - (if mode = 0 then base + 21 else stop - 21)) + (stop - pLo) * (pHi - stop) ≤ d3)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hsnap : F0Snap R_snap R sp lo hi Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hdir0 : rdW s (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode) (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop) (hx13 : s.getReg .x13 = BitVec.ofNat 64 1)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cy := cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 d1 d3 +
        if rdW s (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else 0
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      let cyf := cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 d1 d3 +
          if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else deltaBL1 k maxSwaps BuP BuD nodeCapLLL21
      GuardedRunsLe regions s sf cyf cyf ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧
      SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf sp lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧ PrefixSpanEqB R Rf hi hhi_k ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 →
        (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧
        (mode = 1 → DualCleanFP 9529 10000 Rf base stop)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro _
  obtain ⟨s9, r_disp, hpc9, hm9, hregs9, hx30_9, hx31_9, hk9⟩ :=
    run_sd_dispatch_ge22 dlay hmode (by omega) (by omega) (by omega) hpc hx10 hx11 hx12 hregs
  simp only [hs_hi, ↓reduceIte] at hx30_9 hx31_9
  obtain ⟨s15, r_push, hpc15, hregs15, hst15, hstk15, hhdr15, hmem_p_t, hmem_p_sr, hB15, hD15, hMU15⟩ :=
    run_sd_push_hdr dlay (b1 := 21) (rep := 1) hsp hmode (by decide) (by omega) (by omega) hhi_k hpc9
      ((hk9 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk9 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk9 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      hx30_9 hx31_9 hregs9 (sdStatic_of_mem_eq hst hm9) (hasSDStack_of_mem_eq hstk hm9)
  let cut := if mode = 0 then base + 21 else stop - 21
  have hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63 := by
    have := dlay.hkN; unfold FP_N at this; dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega
  let frs' : Fin 5 → SDBoundaries := fun sl => if sl.val = sp then ⟨base, cut, stop, hb_lt⟩ else frs sl
  have hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl := fun sl hsl => by simp [frs', show sl.val ≠ sp by omega]
  have hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩ := by simp [frs']
  have hlo' : lo = (frs' 0).base := by rw [hfrs_lt 0 (by omega)]; exact hlo_def
  have hhi' : hi = (frs' 0).stop := by rw [hfrs_lt 0 (by omega)]; exact hhi_def
  have hchildL0 : ∀ (P : Nat → Nat → Nat → Prop), (∀ cm ca cs, P cm ca cs → cs - ca ≤ 21) →
      ChildRunnerWin dlay p B0 R_snap sp lo hi 21 Cg Sg frs' P (fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) 0 := by
    intro P hP21 Rc MUc Dc cmode ca cstop cret sc hP hcm hloc hq2c hcstop hhik hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc _ hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc _ hBc hDc hMUc
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0_clean dlay p B0 R_snap hA Rc MUc Dc (by omega) hcm hlo' hhi' hloc hq2c (hP21 cmode ca cstop hP) hcstop hhik
        hCg_ge hCg_le hSg1 hSg_le hCS hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc (fun h => by omega)
        hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
    exact ⟨sf, Rf, MUf, Df, rf.mono cy_self_add_ite_le cy_self_add_ite_le,
      hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf,
      fun _ => ⟨hcl0, hcl1⟩, hBf, hDf, hMUf⟩
  have hdir15 : rdW s15 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 :=
    (hmem_p_t _ (by have := dlay.db_lt_pow64; unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
      (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans ((rdW_of_mem_eq hm9 _).trans hdir0)
  have hsnap15 : F0Snap R_snap R (sp + 1) lo hi Cg p.alpha :=
    ⟨hsnap.hlo, hsnap.hhi, hsnap.hdet0, hsnap.hpref_lo, hsnap.hpref_hi, hsnap.hrows_lt, hsnap.hrows_ge,
     fun _ => hsnap.hlll_snap (by omega), fun _ => hsnap.hCg_pow (by omega), fun _ => hsnap.hwidth (by omega)⟩
  have hbd1 : ∃ bD1_min : ℚ,
      (isFrozen = false → (954 : ℚ) ^ (fuelOfD d1) * (bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ (fuelOfD d1) * bD1_min) ∧
      (isFrozen = false → ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
        F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha → PrefixSpanEqB R Rf pLo (by omega) → PrefixSpanEqB R Rf pHi (by omega) →
        bD1_min ≤ (bD (gramMat Rf) (if mode = 0 then base + 1 else stop - 1) : ℚ)) := by
    cases hfr : isFrozen
    · obtain ⟨hd1p, hd1l⟩ := hd1_nfrz hfr
      obtain ⟨bm, hp1, hlb1⟩ := pWin_bD_local_bound hlo_pLo (by rcases hmode with rfl|rfl <;> simp <;> omega)
        (by rcases hmode with rfl|rfl <;> simp <;> omega) hpHi_hi hhi_k hd1p hd1l
        (PrefixSpanEqB.refl R pLo (by omega)) (PrefixSpanEqB.refl R pHi (by omega)) hinv
      exact ⟨bm, fun _ => hp1, fun _ Rf hdetf _ hplo hphi => hlb1 Rf hdetf hplo hphi⟩
    · exact ⟨0, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  obtain ⟨bD1_min, hpow1_init, hbD1_lb⟩ := hbd1
  have hrem1_eq : (if isFrozen = true then 0 else fuelOfD d1) = fuelOfD d1 := by
    cases hfr : isFrozen
    · rfl
    · rw [(hd1_frz hfr).1]; rfl
  obtain ⟨sf, Rf, MUf, Df, rem1_out, hrem_le, _, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf,
      hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
    run_sd_outer_lp_clean dlay p B0 R_snap R hA hsp1 hsp hmode hlo' hhi' (b1 := 21) (pbCap := 41) (maxS := 42) (sCap := 42)
      (cyP0Base := cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) (nodeCapP3 := nodeCapP3_22) (nodeCapFinal := certs.nc1)
      (deltaB := 0) (d3 := d3) (bD1_min := bD1_min) (isFrozen := isFrozen)
      (cyP1At := fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21)
      (cyP2At := fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21)
      (by decide) (by decide) (by decide) (by decide) hlo_pLo hpLo_base (by omega) hs_hi hs_hi (by decide) (by decide)
      (by decide) (by decide) hstop_pHi hpHi_hi hhi_k hret hCg_ge hCg_le hSg1 hSg_le hCS
      hbd_pLo hbd_pHi hd3_pos hd3_le (fun h => (hd1_frz h).2) hbD1_lb (hcert_L1 certs)
      (fun q g hq2 hqm hpos hg0 hge hdu => p3_dualHKZ_prof_22 hq2 (by omega) hpos hg0 hge hdu)
      hfrs_lt hfrs_sp hdisj
      (hchildL0 _ fun cm ca cs ⟨_, h1, h2⟩ => by rcases hmode with rfl|rfl <;> simp at h1 h2 <;> omega)
      (hchildL0 _ fun cm ca cs ⟨h0, h1⟩ => by
        rcases hmode with rfl|rfl
        · obtain ⟨_, _, _, _⟩ := h0 rfl; simp only [↓reduceIte] at *; omega
        · obtain ⟨_, _, _, _⟩ := h1 rfl; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at *; omega)
      (hchildL0 _ fun cm ca cs ⟨h0, h1⟩ => by
        rcases hmode with rfl|rfl
        · obtain ⟨_, _, _, _⟩ := h0 rfl; simp only [↓reduceIte] at *; omega
        · obtain ⟨_, _, _, _⟩ := h1 rfl; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at *; omega)
      (fuelOfD d1) R MU D s15 hpow1_init (PrefixSpanEqB.refl R pLo (by omega)) (PrefixSpanEqB.refl R pHi (by omega))
      hdir15 hsnap15 hlat hinv hgsR hrowsR hpc15 hregs15 hst15 hstk15 hhdr15
      (fun r c hr hc => (hB15 r c hr hc).trans (by rw [getS_of_mem_eq hm9]; exact hB r c hr hc))
      (fun j hj => (hD15 j hj).trans (by rw [getS_of_mem_eq hm9]; exact hD j hj))
      (fun i j hi_lt hij => (hMU15 i j hi_lt hij).trans (by rw [getS_of_mem_eq hm9]; exact hMU i j hi_lt hij))
  have hdt_all : DirtyTrack dlay 954 1000 sp frs R Rf s sf :=
    dirtyTrack_of_mem_left (fun sl hsl => (hmem_p_t _ (by have := dlay.db_lt_pow64; unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans (rdW_of_mem_eq hm9 _)) hdtf
  have hsnap_out : F0Snap R_snap Rf sp lo hi Cg p.alpha := hsnap.of_step hplof hphif hltf hgef
  rw [cyPassL1_defeq, ← cyTailL1_eq, ← deltaBL1_eq] at rf
  have hcy_le : 25 + 35 + (30 + (1 + (fuelOfD d1 - rem1_out)) *
        cyOneClean (cyPassL1 k maxSwaps BuP BuD nodeCapLLL21) (cyTailL1 k maxSwaps BuP BuD certs.nc1) d3 +
        if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else deltaBL1 k maxSwaps BuP BuD nodeCapLLL21) ≤
      cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 d1 d3 +
      if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 := by
    rw [cyCleanL1_eq, cyCleanFrame_eq]; exact cy_clean_outer_le
  exact ⟨sf, Rf, MUf, Df, ((r_disp.thenDo r_push).thenDo rf).mono hcy_le hcy_le,
    hpcf, hregsf, hstf, hstkf, ((MemExcept.of_mem_eq hm9 _).trans hmem_p_sr).trans hmemf,
    hlatf, hinvf, hsnap_out, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdt_all, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩

/-- Helper: lift `L1` child runner for `P0 / P1 / P2` of any parent `L2..L5`. -/
theorem childRunner_L1_P1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144)
    {sp lo hi mode base stop b1 maxS deltaB : Nat} {Cg Sg : ℚ} {frs' : Fin 5 → SDBoundaries}
    (hsp : sp + 1 < 5) (hmode : mode = 0 ∨ mode = 1)
    (hlo_def : lo = (frs' 0).base) (hhi_def : hi = (frs' 0).stop)
    (hlo_base : lo ≤ base) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hb1_2 : 2 ≤ b1) (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hw42 : maxS - b1 ≤ 42)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_sp : frs' ⟨sp, by omega⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hb1_ge21 : 21 ≤ b1) (hdb_ge : deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 ≤ deltaB) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let wP1 := maxS - b1
    ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = cut ∧ cut + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ cut ∧ cstop = cut))
      (fun q => if q ≤ 21 then cyL0Clean k maxSwaps BuP BuD nodeCapLLL21
        else cyCleanL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 (dWin wP1 (q - 1)) (d3P1 wP1 21 q))
      deltaB := by
  intro cut wP1 Rc MUc Dc cmode ca cstop cret sc ⟨hP0, hP1⟩ hcm hloc hq2c hcstop hhik hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir0 hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hb1_0 hBc hDc hMUc
  by_cases hq21 : cstop - ca ≤ 21
  · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0_clean dlay p B0 R_snap hA Rc MUc Dc (by omega) hcm hlo_def hhi_def hloc hq2c hq21 hcstop hhik
        hCg_ge hCg_le hSg1 hSg_le hCS hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc
        (fun hsp1 => ⟨b1, by omega, by have := dlay.hkN; unfold FP_N at this; omega, hb1_0 (by omega)⟩)
        hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
    exact ⟨sf, Rf, MUf, Df, rf.mono (by simp only [hq21, ↓reduceIte]; exact cy_self_add_ite_le) (by simp only [hq21, ↓reduceIte]; exact cy_self_add_ite_le),
      hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf,
      fun _ => ⟨hcl0, hcl1⟩, hBf, hDf, hMUf⟩
  · let pLo := if mode = 0 then cut else base
    let pHi := if mode = 0 then stop else cut
    have hq_le_w : cstop - ca ≤ pHi - pLo := by
      rcases hmode with rfl|rfl
      · obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [pLo, pHi, cut]; omega
      · obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [pLo, pHi, cut]; omega
    have hw_le : pHi - pLo ≤ wP1 := by dsimp [pLo, pHi, cut, wP1]; rcases hmode with rfl|rfl <;> simp <;> omega
    have hbd_lo : IsParentBd (frs' ⟨sp + 1 - 1, by omega⟩) pLo := by
      rw [show (⟨sp + 1 - 1, by omega⟩ : Fin 5) = ⟨sp, by omega⟩ from Fin.ext (by simp), hfrs_sp]
      dsimp [IsParentBd, IsFrameBd, pLo, cut]; rcases hmode with rfl|rfl <;> simp
    have hbd_hi : IsParentBd (frs' ⟨sp + 1 - 1, by omega⟩) pHi := by
      rw [show (⟨sp + 1 - 1, by omega⟩ : Fin 5) = ⟨sp, by omega⟩ from Fin.ext (by simp), hfrs_sp]
      dsimp [IsParentBd, IsFrameBd, pHi, cut]; rcases hmode with rfl|rfl <;> simp
    have hd1_pos : 1 ≤ dWin wP1 (cstop - ca - 1) := by
      unfold dWin; exact Nat.mul_pos (by omega) (by omega)
    have hd1_le : ((if cmode = 0 then ca + 1 else cstop - 1) - pLo) * (pHi - (if cmode = 0 then ca + 1 else cstop - 1)) ≤ dWin wP1 (cstop - ca - 1) := by
      unfold dWin
      rcases hmode with rfl|rfl
      · obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl; simp only [pLo, pHi, cut, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at *
        have h1 : cstop - 1 - (base + b1) = cstop - (base + b1) - 1 := by omega
        rw [h1]; exact Nat.mul_le_mul_left _ (by omega)
      · obtain ⟨rfl, _, _, rfl⟩ := hP1 rfl; simp only [pLo, pHi, cut, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at *
        have h1 : ca + 1 - base ≤ wP1 - (stop - b1 - ca - 1) := by omega
        have h2 : stop - b1 - (ca + 1) = stop - b1 - ca - 1 := by omega
        rw [h2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
    have hd3_pos : 1 ≤ d3P1 wP1 21 (cstop - ca) := by
      unfold d3P1 dWin; have : 1 ≤ (cstop - ca - 21) * (wP1 - (cstop - ca - 21)) := Nat.mul_pos (by omega) (by omega); omega
    have hd3_le : (ca - pLo) * (pHi - ca) + ((if cmode = 0 then ca + 21 else cstop - 21) - pLo) * (pHi - (if cmode = 0 then ca + 21 else cstop - 21)) +
        (cstop - pLo) * (pHi - cstop) ≤ d3P1 wP1 21 (cstop - ca) := by
      unfold d3P1 dWin
      rcases hmode with rfl|rfl
      · obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl; dsimp [pLo, pHi, cut] at *; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, zero_mul, zero_add]
        have h1 := Nat.mul_le_mul_left (cstop - (base + b1) - 21) (show stop - (cstop - 21) ≤ wP1 - (cstop - (base + b1) - 21) by omega)
        have h2 := Nat.mul_le_mul_left (cstop - (base + b1)) (show stop - cstop ≤ wP1 - (cstop - (base + b1)) by omega)
        rw [show cstop - 21 - (base + b1) = cstop - (base + b1) - 21 by omega]; omega
      · obtain ⟨rfl, _, _, rfl⟩ := hP1 rfl; dsimp [pLo, pHi, cut] at *; simp only [↓reduceIte, Nat.sub_self, mul_zero, add_zero]
        have h1 := Nat.mul_le_mul_left (stop - b1 - ca - 21) (show ca + 21 - base ≤ wP1 - (stop - b1 - ca - 21) by omega)
        have h2 := Nat.mul_le_mul_left (stop - b1 - ca) (show ca - base ≤ wP1 - (stop - b1 - ca) by omega)
        rw [show stop - b1 - (ca + 21) = stop - b1 - ca - 21 by omega, Nat.mul_comm (ca - base), Nat.mul_comm (ca + 21 - base)]; omega
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_clean_L1 dlay p B0 R_snap hA certs Rc MUc Dc (sp := sp + 1) (pLo := pLo) (pHi := pHi)
        (d1 := dWin wP1 (cstop - ca - 1)) (d3 := d3P1 wP1 21 (cstop - ca)) (isFrozen := false)
        (by omega) hsp hcm hlo_def hhi_def
        (by dsimp [pLo, cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
        (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [pLo]; exact le_rfl); exact (by obtain ⟨_, h1, _, _⟩ := hP1 rfl; dsimp [pLo]; exact h1))
        (by omega) (by omega)
        (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, _, _, h1⟩ := hP0 rfl; dsimp [pHi]; exact h1); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [pHi]; exact le_rfl))
        (by dsimp [pHi, cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
        hhik hcret hCg_ge hCg_le hSg1 hSg_le hCS hbd_lo hbd_hi (fun h => Bool.noConfusion h) (fun _ => ⟨hd1_pos, hd1_le⟩)
        hd3_pos hd3_le hdisjc hsnapc hlatc hinvc hgsc hrowsc (by simpa using hdir0)
        hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
    exact ⟨sf, Rf, MUf, Df, rf.mono (by simp only [hq21, ↓reduceIte, Nat.add_sub_cancel]; exact cy_ite_le le_rfl hdb_ge) (by simp only [hq21, ↓reduceIte, Nat.add_sub_cancel]; exact cy_ite_le le_rfl hdb_ge),
      hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf,
      by simpa using hclf, hBf, hDf, hMUf⟩


end HermiteSVP.Gen
