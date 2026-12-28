import Submission.GenFPSlideRunL01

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

-- =====================================================================
-- Top-Level L1 (`22 ≤ stop - base ≤ 42, b1 = 21`)
-- =====================================================================

private theorem cy_p0_zero_le {P : Prop} [Decidable P] {a x c d : Nat} (hd : c ≤ d) :
    a + (if P then 0 else c) ≤ a + x + (if P then 0 else d) := by
  split_ifs <;> omega

private theorem top_L1_childL0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {base stop : Nat} {frs' : Fin 5 → SDBoundaries}
    {hb_lt : base < 2 ^ 63 ∧ base + 21 < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs0 : frs' 0 = ⟨base, base + 21, stop, hb_lt⟩)
    (P : Nat → Nat → Nat → Prop) (hP21 : ∀ cm ca cs, P cm ca cs → cs - ca ≤ 21) :
    ChildRunnerWin dlay p B0 R 0 base stop 21 p.C_gap p.S_gap frs' P (fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) 0 := by
  intro Rc MUc Dc cm ca cs cret sc hP hcm hloc hq2c hcstop hhik hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc _ hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hb1_0 hBc hDc hMUc
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
    run_fp_slide_run_lvl0_clean dlay p B0 R hA Rc MUc Dc (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) hloc hq2c (hP21 cm ca cs hP) hcstop hhik
      p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc
      (fun _ => ⟨21, hP21 cm ca cs hP, by decide, hb1_0 rfl⟩)
      hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
  exact ⟨sf, Rf, MUf, Df, rf.mono cy_self_add_ite_le cy_self_add_ite_le,
    hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, fun _ => ⟨hcl0, hcl1⟩, hBf, hDf, hMUf⟩

private theorem top_L1_childP0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {base stop : Nat} {frs' : Fin 5 → SDBoundaries}
    {hb_lt : base < 2 ^ 63 ∧ base + 21 < 2 ^ 63 ∧ stop < 2 ^ 63}
    (h21 : ¬(stop - base ≤ 21)) (hstop : stop ≤ k) (hfrs0 : frs' 0 = ⟨base, base + 21, stop, hb_lt⟩)
    (rem1_cur : Nat) (Rc : Fin k → Fin k → Int) (MUc : Nat → Nat → Int) (Dc : Nat → Int) {sc : State}
    (_ : 0 < 0 → (954 : ℚ) ^ rem1_cur * (bD (gramMat Rc) (base + 1) : ℚ) < (1000 : ℚ) ^ rem1_cur * 0)
    (hsnapc : F0Snap R Rc 1 base stop p.C_gap p.alpha) (hlatc : SameRowLat Rc B0)
    (hinvc : FPCholeskyInvGap Rc MUc Dc base p.C_gap stop FP_P p.alpha)
    (hgsc : ∀ r (hr : r < k), gsSqQ Rc r hr ≤ p.M_sq_0) (hrowsc : ∀ r (hr : r < k), rowSqQ Rc r hr ≤ p.S1 ^ 2)
    (_ : rdW sc (dlay.frameDirty 0) = BitVec.ofNat 64 0)
    (hpcc : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run)) (hrac : sc.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3135))
    (hx10c : sc.getReg .x10 = BitVec.ofNat 64 0) (hx11c : sc.getReg .x11 = BitVec.ofNat 64 base)
    (hx12c : sc.getReg .x12 = BitVec.ofNat 64 (base + 21)) (hx13c : sc.getReg .x13 = BitVec.ofNat 64 1)
    (hregsc : FPRegs dlay.toFPLayout sc) (hstc : SDStatic dlay sc) (hstkc : HasSDStack dlay 1 frs' sc)
    (hb1w : rdW sc (dlay.frameAddr 0 + 32) = BitVec.ofNat 64 21)
    (hBc : ∀ r c (hr : r < k) (hc : c < k), getS sc (dlay.bAddr r c) FP_L_B = Rc ⟨r, hr⟩ ⟨c, hc⟩)
    (hDc : ∀ j < stop, getS sc (dlay.dAddr j) FP_L_W = Dc j)
    (hMUc : ∀ i j, i < stop → j < i → getS sc (dlay.muAddr i j) FP_L_MU = MUc i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (rem1_next : Nat),
      rem1_next ≤ rem1_cur ∧
      (0 < 0 → (954 : ℚ) ^ rem1_next * (bD (gramMat Rf) (base + 1) : ℚ) < (1000 : ℚ) ^ rem1_next * 0) ∧
      let cy := cyL0Clean k maxSwaps BuP BuD nodeCapLLL21 + (rem1_cur - rem1_next) * 0 + if rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 then 0 else 0
      GuardedRunsLe regions sc sf cy cy ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * 3135) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs' sf ∧ MemExcept sc sf (SlideRunMod dlay 1) ∧
      SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df base p.C_gap stop FP_P p.alpha ∧ F0Snap R Rf 1 base stop p.C_gap p.alpha ∧
      PrefixSpanEqB Rc Rf base (by omega) ∧ PrefixSpanEqB Rc Rf stop hstop ∧
      (∀ r (hr : r < base), Rf ⟨r, by omega⟩ = Rc ⟨r, by omega⟩) ∧
      (∀ r (_hr : stop ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = Rc ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 1 frs' Rc Rf sc sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ base + 21 ≤ m) → SpanOrDropB 9501 10000 Rc Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ base + 21 ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat Rc) m) ∧
      (rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 →
        (0 = 0 → PrimalCleanFP 9529 10000 Rf base (base + 21)) ∧ (0 = 1 → DualCleanFP 9529 10000 Rf base (base + 21))) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < stop, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < stop → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdisj0 : StackDisjoint 0 base (base + 21) 1 frs' := by
    intro sl hsl; have hsl0 : sl = 0 := Fin.ext (by omega); subst hsl0; rw [hfrs0]; dsimp only [DisjointFrame]; exact ⟨Or.inl le_rfl, Or.inr (Or.inl le_rfl), Or.inr (Or.inl (by omega))⟩
  have hret0 : 4096 + 4 * 3135 < 2 ^ 64 := by omega
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
    run_fp_slide_run_lvl0_clean dlay p B0 R hA Rc MUc Dc (sp := 1) (base := base) (stop := base + 21) (ret := 3135) le_rfl (Or.inl rfl) (by rw [hfrs0]) (by rw [hfrs0])
      le_rfl (by omega) (by omega) (by omega) hstop p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hret0 hdisj0
      hsnapc hlatc hinvc hgsc hrowsc (fun _ => ⟨21, by omega, by decide, hb1w⟩)
      hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
  exact ⟨sf, Rf, MUf, Df, rem1_cur, le_rfl, fun h => by omega,
    rf.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
    hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, fun _ => ⟨hcl0, hcl1⟩, hBf, hDf, hMUf⟩

theorem run_fp_slide_run_top_L1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 5 → SDBoundaries} {s : State}
    (h21 : ¬(stop - base ≤ 21)) (h42 : stop - base ≤ 42) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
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
    let cy := cySlideTopL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1
    ∃ (sf : State) (Rf : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf cy cy ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 0) ∧
      SameRowLat Rf B0 ∧ (Matrix.of Rf).det ≠ 0 ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      PrimalBlockCE R Rf base stop ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) := by
  intro cy
  have hinvG : FPCholeskyInvGap R MU D base p.C_gap stop FP_P p.alpha :=
    fpCholeskyInvGap_restrict (hinv.toGap_with p.hC_gap_ge (p.hP_big_k_gap dlay.hkN le_rfl)) hstop
  have hsnap0 : F0Snap R R 1 base stop p.C_gap p.alpha := f0Snap_top_frame0 hinv (by omega) hstop (by omega) hCg_pow143
  obtain ⟨s9, r_disp, hpc9, hm9, hregs9, hx30_9, hx31_9, hk9⟩ :=
    run_sd_dispatch_ge22 dlay (Or.inl rfl) (by omega) (by omega) hstop hpc hx10 hx11 hx12 hregs
  simp only [h42, ↓reduceIte] at hx30_9 hx31_9
  obtain ⟨s15, r_push, hpc15, hregs15, hst15, hstk15, hhdr15, _, hmem_p_sr, hB15, hD15, hMU15⟩ :=
    run_sd_push_hdr dlay (sp := 0) (b1 := 21) (rep := 0) (by decide) (Or.inl rfl) (by decide) (by omega) le_rfl hstop hpc9
      ((hk9 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk9 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk9 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      hx30_9 hx31_9 hregs9 (sdStatic_of_mem_eq hst hm9) (hasSDStack_of_mem_eq hstk hm9)
  have hb_lt : base < 2 ^ 63 ∧ base + 21 < 2 ^ 63 ∧ stop < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  let frs' : Fin 5 → SDBoundaries := fun sl => if sl.val = 0 then ⟨base, base + 21, stop, hb_lt⟩ else frs sl
  have hfrs0 : frs' 0 = ⟨base, base + 21, stop, hb_lt⟩ := by simp [frs']
  have htrim1 : checkTrimCE 21 (stop - base) = true := by
    have h := List.all_eq_true.mp trim_ce_ok.1 (stop - base - 22) (List.mem_range.mpr (by omega))
    simpa [show 22 + (stop - base - 22) = stop - base by omega] using h
  obtain ⟨sf, Rf, _, _, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hgsf, hrowsf, hbDf, hcef, hBf, _, _⟩ :=
    run_sd_outer_lp_top dlay p B0 R hA (b1 := 21) (pbCap := 41) (maxS := 42) (sCap := 42)
      (cyP0Base := cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) (cyP0Unit := 0) (nodeCapP3 := nodeCapP3_22)
      (nodeCapFinal := certs.nc1) (deltaB := 0) (d3 := 21 * 21) (bD_edge_min := 0)
      (cyP1At := fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21) (cyP2At := fun _ => cyL0Clean k maxSwaps BuP BuD nodeCapLLL21)
      (Or.inl rfl) htrim1 (by decide) (by decide) (by decide) (by decide) (by omega) h42 h42 (by decide) (by decide)
      (by decide) (by decide) hstop hret p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq
      (by decide) (by simp only [↓reduceIte, Nat.add_sub_cancel_left]; exact Nat.mul_le_mul_left 21 (by omega))
      (hcert_L1 certs) (fun q g hq2 hqm hpos hg0 hge hdu => p3_dualHKZ_prof_22 hq2 (by omega) hpos hg0 hge hdu)
      hfrs0
      (top_L1_childP0 dlay p B0 R hA h21 hstop hfrs0)
      (top_L1_childL0 dlay p B0 R hA hfrs0 _ fun cm ca cs ⟨h0, _⟩ => by obtain ⟨_, _, _, _⟩ := h0 rfl; simp only [↓reduceIte] at *; omega)
      (top_L1_childL0 dlay p B0 R hA hfrs0 _ fun cm ca cs ⟨h0, _⟩ => by obtain ⟨_, _, _, _⟩ := h0 rfl; simp only [↓reduceIte] at *; omega)
      0 R MU D s15 (fun h => by omega) hsnap0 hlat hinvG hgsR hrowsR hpc15 hregs15 hst15 hstk15 hhdr15
      (fun r c hr hc => (hB15 r c hr hc).trans (by rw [getS_of_mem_eq hm9]; exact hB r c hr hc))
      (fun j hj => (hD15 j hj).trans (by rw [getS_of_mem_eq hm9]; exact hD j (by omega)))
      (fun i j hi_lt hij => (hMU15 i j hi_lt hij).trans (by rw [getS_of_mem_eq hm9]; exact hMU i j (by omega) hij))
  rw [cyPassL1_defeq, ← cyTailL1_eq] at rf
  have hcy_le : 25 + 35 + (80 + (fuelOfD (21 * 21) + 1) * cyPassL1 k maxSwaps BuP BuD nodeCapLLL21 + 0 * 0 + cyTailL1 k maxSwaps BuP BuD certs.nc1) ≤ cy :=
    Nat.le_trans cy_top_outer_zero_le (Nat.le_of_eq (cySlideTopL1_eq k maxSwaps BuP BuD nodeCapLLL21 certs.nc1).symm)
  exact ⟨sf, Rf, ((r_disp.thenDo r_push).thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    ((MemExcept.of_mem_eq hm9 _).trans hmem_p_sr).trans hmemf, hlatf, hinvf.hdet, hgsf, hrowsf, by simpa using hbDf, hcef rfl, hBf⟩

-- =====================================================================
-- Top-Level L2 (`43 ≤ stop - base ≤ 68, b1 = 42`)
-- =====================================================================


end HermiteSVP.Gen
