import Submission.GenFPSlideRunL3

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

private theorem cy_p0_zero_le {P : Prop} [Decidable P] {a x c d : Nat} (hd : c ≤ d) :
    a + (if P then 0 else c) ≤ a + x + (if P then 0 else d) := by
  split_ifs <;> omega

private theorem top_L4_childP2 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) {base stop deltaB : Nat} {frs' : Fin 5 → SDBoundaries}
    {hb_lt : base < 2 ^ 63 ∧ base + 98 < 2 ^ 63 ∧ stop < 2 ^ 63}
    (h98 : ¬(stop - base ≤ 98)) (h124 : stop - base ≤ 124) (hfrs0 : frs' 0 = ⟨base, base + 98, stop, hb_lt⟩)
    (hdb1 : deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 ≤ deltaB)
    (hdb2 : deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 ≤ deltaB)
    (hdb3 : deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 ≤ deltaB) :
    ChildRunnerWin dlay p B0 R 0 base stop 98 p.C_gap p.S_gap frs'
      (fun cm ca cs => (0 = 0 → cm = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cs ∧ cs ≤ base + 98 + 1) ∧
        (0 = 1 → cm = 0 ∧ base + 98 - 1 ≤ ca ∧ ca + 2 ≤ stop - 1 ∧ cs = stop - 1))
      (cyP2AtL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3) deltaB := by
  intro Rc MUc Dc cm ca cs cret sc ⟨hP0, _⟩ hcm hloc hq2c hcstop hhik hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hb1_0 hBc hDc hMUc
  obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl
  by_cases hq21 : cs - (base + 1) ≤ 21
  · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0_clean dlay p B0 R hA Rc MUc Dc (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) hloc hq2c hq21 hcstop hhik
        p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc
        (fun _ => ⟨98, by omega, by decide, hb1_0 rfl⟩) hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
    exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; rw [if_pos hq21]; exact cy_self_add_ite_le) (by unfold cyP2AtL4; rw [if_pos hq21]; exact cy_self_add_ite_le),
      hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, fun _ => ⟨hcl0, hcl1⟩, hBf, hDf, hMUf⟩
  · have hbd0 : IsParentBd (frs' ⟨1 - 1, by decide⟩) base := by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inl rfl
    have hbdC : IsParentBd (frs' ⟨1 - 1, by decide⟩) (base + 98) := by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inr (Or.inl rfl)
    have hd1_s : cs - (base + 1) < 98 → 1 ≤ dWin 98 (cs - (base + 1)) ∧
        (cs - 1 - base) * (base + 98 - (cs - 1)) ≤ dWin 98 (cs - (base + 1)) := fun hlt =>
      ⟨by unfold dWin; exact Nat.mul_pos (by omega) (by omega), by unfold dWin; rw [show cs - 1 - base = cs - (base + 1) by omega, show base + 98 - (cs - 1) = 98 - (cs - (base + 1)) by omega]⟩
    have hd3_s : ∀ b1c, b1c < cs - (base + 1) → cs - (base + 1) < 98 →
        (base + 1 - base) * (base + 98 - (base + 1)) + (cs - b1c - base) * (base + 98 - (cs - b1c)) + (cs - base) * (base + 98 - cs) ≤ d3InCut 98 b1c (cs - (base + 1)) := fun b1c h1 h2 => by
      unfold d3InCut dWin
      rw [show base + 1 - base = 1 by omega, show base + 98 - (base + 1) = 98 - 1 by omega,
          show cs - b1c - base = cs - (base + 1) + 1 - b1c by omega, show base + 98 - (cs - b1c) = 98 - (cs - (base + 1) + 1 - b1c) by omega,
          show cs - base = cs - (base + 1) + 1 by omega, show base + 98 - cs = 98 - (cs - (base + 1) + 1) by omega]
    by_cases hq42 : cs - (base + 1) ≤ 42
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_clean_L1 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base) (pHi := base + 98)
          (d1 := dWin 98 (cs - (base + 1))) (d3 := d3InCut 98 21 (cs - (base + 1))) (isFrozen := false)
          (by decide) (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) hq42 (by omega) (by omega) hhik hcret
          p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0 hbdC (fun h => Bool.noConfusion h)
          (fun _ => by simpa using hd1_s (by omega)) (by unfold d3InCut dWin; omega) (by simpa using hd3_s 21 (by omega) (by omega))
          hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; rw [if_neg hq21, if_pos hq42]; exact cy_ite_le le_rfl hdb1) (by unfold cyP2AtL4; rw [if_neg hq21, if_pos hq42]; exact cy_ite_le le_rfl hdb1),
        hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
    · by_cases hq68 : cs - (base + 1) ≤ 68
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_clean_L2 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base) (pHi := base + 98)
            (d1 := dWin 98 (cs - (base + 1))) (d3 := d3InCut 98 42 (cs - (base + 1))) (isFrozen := false)
            (by decide) (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) hq68 (by omega) (by omega) hhik hcret
            p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0 hbdC (fun h => Bool.noConfusion h)
            (fun _ => by simpa using hd1_s (by omega)) (by unfold d3InCut dWin; omega) (by simpa using hd3_s 42 (by omega) (by omega))
            hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; rw [if_neg hq21, if_neg hq42, if_pos hq68]; exact cy_ite_le le_rfl hdb2) (by unfold cyP2AtL4; rw [if_neg hq21, if_neg hq42, if_pos hq68]; exact cy_ite_le le_rfl hdb2),
          hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
      · by_cases hq98 : cs - (base + 1) < 98
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_clean_L3 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base) (pHi := base + 98)
              (d1 := dWin 98 (cs - (base + 1))) (d3 := d3InCut 98 68 (cs - (base + 1))) (isFrozen := false)
              (by decide) (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) hhik hcret
              p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0 hbdC (fun h => Bool.noConfusion h)
              (fun _ => by simpa using hd1_s hq98) (by unfold d3InCut dWin; omega) (by simpa using hd3_s 68 (by omega) hq98)
              hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_pos hq98]; exact cy_ite_le le_rfl hdb3) (by unfold cyP2AtL4; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_pos hq98]; exact cy_ite_le le_rfl hdb3),
            hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
        · have hq_eq : cs - (base + 1) = 98 := by omega
          obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_clean_L3 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base) (pHi := stop)
              (d1 := 0) (d3 := d3InCut 124 68 98) (isFrozen := true)
              (by decide) (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) (by omega) (by omega) le_rfl hhik hcret
              p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0
              (by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inr (Or.inr (Or.inl rfl)))
              (fun _ => ⟨rfl, by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; right; left; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega⟩)
              (fun h => Bool.noConfusion h) (by decide)
              (by
                unfold d3InCut dWin; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
                have h1 := Nat.mul_le_mul_left 1 (show stop - (base + 1) ≤ 124 - 1 by omega)
                have h2 := Nat.mul_le_mul_left 31 (show stop - (cs - 68) ≤ 124 - 31 by omega)
                have h3 := Nat.mul_le_mul_left 99 (show stop - cs ≤ 124 - 99 by omega)
                rw [show base + 1 - base = 1 by omega, show cs - 68 - base = 31 by omega, show cs - base = 99 by omega]; omega)
              hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_neg hq98]; exact cy_ite_le le_rfl hdb3) (by unfold cyP2AtL4; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_neg hq98]; exact cy_ite_le le_rfl hdb3),
            hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩

private theorem top_L4_childP0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) {base stop deltaB : Nat} {frs' : Fin 5 → SDBoundaries}
    {hb_lt : base < 2 ^ 63 ∧ base + 98 < 2 ^ 63 ∧ stop < 2 ^ 63}
    (h98 : ¬(stop - base ≤ 98)) (hstop : stop ≤ k) (hfrs0 : frs' 0 = ⟨base, base + 98, stop, hb_lt⟩)
    (hdb3 : deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 ≤ deltaB)
    (rem1_cur : Nat) (Rc : Fin k → Fin k → Int) (MUc : Nat → Nat → Int) (Dc : Nat → Int) {sc : State}
    (_ : 0 < 0 → (954 : ℚ) ^ rem1_cur * (bD (gramMat Rc) (base + 1) : ℚ) < (1000 : ℚ) ^ rem1_cur * 0)
    (hsnapc : F0Snap R Rc 1 base stop p.C_gap p.alpha) (hlatc : SameRowLat Rc B0)
    (hinvc : FPCholeskyInvGap Rc MUc Dc base p.C_gap stop FP_P p.alpha)
    (hgsc : ∀ r (hr : r < k), gsSqQ Rc r hr ≤ p.M_sq_0) (hrowsc : ∀ r (hr : r < k), rowSqQ Rc r hr ≤ p.S1 ^ 2)
    (hdir0 : rdW sc (dlay.frameDirty 0) = BitVec.ofNat 64 0)
    (hpcc : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run)) (hrac : sc.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3135))
    (hx10c : sc.getReg .x10 = BitVec.ofNat 64 0) (hx11c : sc.getReg .x11 = BitVec.ofNat 64 base)
    (hx12c : sc.getReg .x12 = BitVec.ofNat 64 (base + 98)) (hx13c : sc.getReg .x13 = BitVec.ofNat 64 1)
    (hregsc : FPRegs dlay.toFPLayout sc) (hstc : SDStatic dlay sc) (hstkc : HasSDStack dlay 1 frs' sc)
    (_ : rdW sc (dlay.frameAddr 0 + 32) = BitVec.ofNat 64 98)
    (hBc : ∀ r c (hr : r < k) (hc : c < k), getS sc (dlay.bAddr r c) FP_L_B = Rc ⟨r, hr⟩ ⟨c, hc⟩)
    (hDc : ∀ j < stop, getS sc (dlay.dAddr j) FP_L_W = Dc j)
    (hMUc : ∀ i j, i < stop → j < i → getS sc (dlay.muAddr i j) FP_L_MU = MUc i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (rem1_next : Nat),
      rem1_next ≤ rem1_cur ∧
      (0 < 0 → (954 : ℚ) ^ rem1_next * (bD (gramMat Rf) (base + 1) : ℚ) < (1000 : ℚ) ^ rem1_next * 0) ∧
      let cy := cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 (dWin 98 1) (dWin 98 68) + (rem1_cur - rem1_next) * 0 +
        if rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 then 0 else deltaB
      GuardedRunsLe regions sc sf cy cy ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * 3135) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs' sf ∧ MemExcept sc sf (SlideRunMod dlay 1) ∧
      SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df base p.C_gap stop FP_P p.alpha ∧ F0Snap R Rf 1 base stop p.C_gap p.alpha ∧
      PrefixSpanEqB Rc Rf base (by omega) ∧ PrefixSpanEqB Rc Rf stop hstop ∧
      (∀ r (hr : r < base), Rf ⟨r, by omega⟩ = Rc ⟨r, by omega⟩) ∧
      (∀ r (_hr : stop ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = Rc ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 1 frs' Rc Rf sc sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ base + 98 ≤ m) → SpanOrDropB 9501 10000 Rc Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ base + 98 ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat Rc) m) ∧
      (rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 →
        (0 = 0 → PrimalCleanFP 9529 10000 Rf base (base + 98)) ∧ (0 = 1 → DualCleanFP 9529 10000 Rf base (base + 98))) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < stop, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < stop → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
    run_fp_slide_run_clean_L3 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base) (pHi := base + 98)
      (d1 := dWin 98 1) (d3 := dWin 98 68) (isFrozen := false)
      (by decide) (by decide) (Or.inl rfl) (by rw [hfrs0]) (by rw [hfrs0]) le_rfl le_rfl (by omega) (by omega) le_rfl (by omega) hstop (by decide)
      p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq
      (by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inl rfl)
      (by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inr (Or.inl rfl))
      (fun h => Bool.noConfusion h)
      (fun _ => ⟨by decide, by simp only [dWin, ↓reduceIte]; rw [show base + 1 - base = 1 by omega, show base + 98 - (base + 1) = 97 by omega]⟩)
      (by decide)
      (by simp only [dWin, ↓reduceIte, Nat.sub_self, zero_mul, mul_zero, zero_add, add_zero]; rw [show base + 68 - base = 68 by omega, show base + 98 - (base + 68) = 30 by omega])
      (by intro sl hsl; have hsl0 : sl = 0 := Fin.ext (by omega); subst hsl0; rw [hfrs0]; dsimp only [DisjointFrame]; exact ⟨⟨Or.inl le_rfl, Or.inr (Or.inl le_rfl), Or.inr (Or.inl (by omega))⟩, by have := dlay.hkN; unfold FP_N at this; omega⟩)
      hsnapc hlatc hinvc hgsc hrowsc hdir0 hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
  exact ⟨sf, Rf, MUf, Df, rem1_cur, le_rfl, fun h => by omega,
    rf.mono (cy_p0_zero_le hdb3) (cy_p0_zero_le hdb3),
    hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩

theorem run_fp_slide_run_top_L4 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 5 → SDBoundaries} {s : State}
    (h21 : ¬(stop - base ≤ 21)) (h42 : ¬(stop - base ≤ 42)) (h68 : ¬(stop - base ≤ 68)) (h98 : ¬(stop - base ≤ 98)) (h124 : stop - base ≤ 124) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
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
    let cy := cySlideTopL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of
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
  simp only [h42, h68, h98, h124, ↓reduceIte] at hx30_9 hx31_9
  obtain ⟨s15, r_push, hpc15, hregs15, hst15, hstk15, hhdr15, _, hmem_p_sr, hB15, hD15, hMU15⟩ :=
    run_sd_push_hdr dlay (sp := 0) (b1 := 98) (rep := 0) (by decide) (Or.inl rfl) (by decide) (by omega) le_rfl hstop hpc9
      ((hk9 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk9 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk9 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      hx30_9 hx31_9 hregs9 (sdStatic_of_mem_eq hst hm9) (hasSDStack_of_mem_eq hstk hm9)
  have hb_lt : base < 2 ^ 63 ∧ base + 98 < 2 ^ 63 ∧ stop < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  let frs' : Fin 5 → SDBoundaries := fun sl => if sl.val = 0 then ⟨base, base + 98, stop, hb_lt⟩ else frs sl
  have hfrs0 : frs' 0 = ⟨base, base + 98, stop, hb_lt⟩ := by simp [frs']
  let deltaC := max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
    (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1) (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2))
  have htrim4 : checkTrimCE 98 (stop - base) = true := by
    have h := List.all_eq_true.mp trim_ce_ok.2.2.2.1 (stop - base - 99) (List.mem_range.mpr (by omega))
    simpa [show 99 + (stop - base - 99) = stop - base by omega] using h
  obtain ⟨sf, Rf, _, _, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hgsf, hrowsf, hbDf, hcef, hBf, _, _⟩ :=
    run_sd_outer_lp_top dlay p B0 R hA (b1 := 98) (pbCap := 123) (maxS := 124) (sCap := 124)
      (cyP0Base := cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 (dWin 98 1) (dWin 98 68)) (cyP0Unit := 0)
      (nodeCapP3 := nodeCapP3_27) (nodeCapFinal := certs.nc4_of 124) (deltaB := deltaC) (d3 := 98 * 26) (bD_edge_min := 0)
      (cyP1At := cyP1AtL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1)
      (cyP2At := cyP2AtL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3)
      (Or.inl rfl) htrim4 (by decide) (by decide) (by decide) (by decide) (by omega) h124 h124 (by decide) (by decide)
      (by decide) (by decide) hstop hret p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq
      (by decide) (by simp only [↓reduceIte, Nat.add_sub_cancel_left]; exact Nat.mul_le_mul_left 98 (by omega))
      (hcert_L25 (β₁ := 98) (pbCap := 123) (maxS := 124) (sCap := 124) (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)
        (fun m0 _ _ => by omega) (fun m0 _ _ => by omega) fun s' g' h1 h2 hp hpr => by
          obtain ⟨⟨ch, hch_ub, h1c, h50c, hf0⟩, h122⟩ := certs.prov4 s' g' h1 h2 hp hpr
          exact ⟨⟨ch, hch_ub.trans (certs.nc4_mono h2), h1c, h50c, hf0⟩, h122⟩)
      (fun q g hq2 hqm hpos hg0 hge hdu => p3_dualHKZ_prof_27 hq2 (by omega) hpos hg0 hge hdu)
      hfrs0
      (top_L4_childP0 dlay p B0 R hA certs h98 hstop hfrs0 ((le_max_right _ _).trans (le_max_right _ _)))
      (childRunner_L1_P1 dlay p B0 R hA certs (sp := 0) (mode := 0) (b1 := 98) (maxS := 124)
        (deltaB := deltaC) (by decide) (Or.inl rfl) (by rw [hfrs0]) (by rw [hfrs0])
        le_rfl le_rfl hstop (by decide) (by omega) h124 (by decide) p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hfrs0 (by decide) (le_max_left _ _))
      (top_L4_childP2 dlay p B0 R hA certs h98 h124 hfrs0 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
      0 R MU D s15 (fun h => by omega) hsnap0 hlat hinvG hgsR hrowsR hpc15 hregs15 hst15 hstk15 hhdr15
      (fun r c hr hc => (hB15 r c hr hc).trans (by rw [getS_of_mem_eq hm9]; exact hB r c hr hc))
      (fun j hj => (hD15 j hj).trans (by rw [getS_of_mem_eq hm9]; exact hD j (by omega)))
      (fun i j hi_lt hij => (hMU15 i j hi_lt hij).trans (by rw [getS_of_mem_eq hm9]; exact hMU i j (by omega) hij))
  dsimp only [deltaC] at rf
  rw [cyPassL4_defeq, ← cyTailL4_eq] at rf
  have hcy_le : 25 + 35 + (80 + (fuelOfD (98 * 26) + 1) * cyPassL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 + 0 * 0 + cyTailL4 k maxSwaps BuP BuD certs.nc4_of 124) ≤ cy :=
    Nat.le_trans cy_top_outer_zero_le (Nat.le_of_eq (cySlideTopL4_eq k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of).symm)
  exact ⟨sf, Rf, ((r_disp.thenDo r_push).thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    ((MemExcept.of_mem_eq hm9 _).trans hmem_p_sr).trans hmemf, hlatf, hinvf.hdet, hgsf, hrowsf, by simpa using hbDf, hcef rfl, hBf⟩

end HermiteSVP.Gen
