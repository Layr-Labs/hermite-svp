import Submission.GenFPSlideRunL4
import Submission.GenFPSlideRunTop13
import Submission.GenFPSlideRunTop4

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

private theorem top_L5_childP1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) {base stop deltaB : Nat} {frs' : Fin 5 → SDBoundaries}
    {hb_lt : base < 2 ^ 63 ∧ base + 124 < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hq150 : stop - base ≤ 150) (hfrs0 : frs' 0 = ⟨base, base + 124, stop, hb_lt⟩)
    (hdb1 : deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 ≤ deltaB) :
    ChildRunnerWin dlay p B0 R 0 base stop 124 p.C_gap p.S_gap frs'
      (fun cm ca cs => (0 = 0 → cm = 1 ∧ ca = base + 124 ∧ base + 124 + 2 ≤ cs ∧ cs ≤ stop) ∧
        (0 = 1 → cm = 0 ∧ base ≤ ca ∧ ca + 2 ≤ base + 124 ∧ cs = base + 124))
      (cyP1AtL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1) deltaB := by
  intro Rc MUc Dc cm ca cs cret sc ⟨hP0, _⟩ hcm hloc hq2c hcstop hhik hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hb1_0 hBc hDc hMUc
  obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl
  by_cases hq21 : cs - (base + 124) ≤ 21
  · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0_clean dlay p B0 R hA Rc MUc Dc (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) hloc hq2c hq21 hcstop hhik
        p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc
        (fun _ => ⟨124, by omega, by decide, hb1_0 rfl⟩) hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
    exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP1AtL5; rw [if_pos hq21]; exact cy_self_add_ite_le) (by unfold cyP1AtL5; rw [if_pos hq21]; exact cy_self_add_ite_le),
      hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, fun _ => ⟨hcl0, hcl1⟩, hBf, hDf, hMUf⟩
  · have hbdC : IsParentBd (frs' ⟨1 - 1, by decide⟩) (base + 124) := by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inr (Or.inl rfl)
    have hbdS : IsParentBd (frs' ⟨1 - 1, by decide⟩) stop := by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inr (Or.inr (Or.inl rfl))
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_clean_L1 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base + 124) (pHi := stop)
        (d1 := dWin 27 (cs - (base + 124))) (d3 := d3InCut 27 21 (cs - (base + 124))) (isFrozen := false)
        (by decide) (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) hhik hcret
        p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbdC hbdS (fun h => Bool.noConfusion h)
        (fun _ => ⟨by unfold dWin; exact Nat.mul_pos (by omega) (by omega), by
          simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          unfold dWin; exact Nat.mul_le_mul (by omega) (by omega)⟩)
        (by unfold d3InCut dWin; omega)
        (by
          simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          unfold d3InCut dWin
          have h1 : (base + 124 - (base + 124)) * (stop - (base + 124)) = 0 := by simp
          have h2 : (cs - 21 - (base + 124)) * (stop - (cs - 21)) ≤ (cs - (base + 124) + 1 - 21) * (27 - (cs - (base + 124) + 1 - 21)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h3 : (cs - (base + 124)) * (stop - cs) ≤ (cs - (base + 124) + 1) * (27 - (cs - (base + 124) + 1)) := by
            by_cases hcs_eq : cs = stop
            · subst hcs_eq; simp
            · exact Nat.mul_le_mul (by omega) (by omega)
          omega)
        hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
    exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP1AtL5; rw [if_neg hq21]; exact cy_ite_le le_rfl hdb1) (by unfold cyP1AtL5; rw [if_neg hq21]; exact cy_ite_le le_rfl hdb1),
      hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩

private theorem top_L5_childP2 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) {base stop deltaB : Nat} {frs' : Fin 5 → SDBoundaries}
    {hb_lt : base < 2 ^ 63 ∧ base + 124 < 2 ^ 63 ∧ stop < 2 ^ 63}
    (h124 : ¬(stop - base ≤ 124)) (hq144 : stop - base ≤ 150) (hfrs0 : frs' 0 = ⟨base, base + 124, stop, hb_lt⟩)
    (hdb1 : deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 ≤ deltaB)
    (hdb2 : deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 ≤ deltaB)
    (hdb3 : deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 ≤ deltaB)
    (hdb4 : deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 ≤ deltaB) :
    ChildRunnerWin dlay p B0 R 0 base stop 124 p.C_gap p.S_gap frs'
      (fun cm ca cs => (0 = 0 → cm = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cs ∧ cs ≤ base + 124 + 1) ∧
        (0 = 1 → cm = 0 ∧ base + 124 - 1 ≤ ca ∧ ca + 2 ≤ stop - 1 ∧ cs = stop - 1))
      (cyP2AtL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of) deltaB := by
  intro Rc MUc Dc cm ca cs cret sc ⟨hP0, _⟩ hcm hloc hq2c hcstop hhik hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hb1_0 hBc hDc hMUc
  obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl
  by_cases hq21 : cs - (base + 1) ≤ 21
  · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0_clean dlay p B0 R hA Rc MUc Dc (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) hloc hq2c hq21 hcstop hhik
        p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc
        (fun _ => ⟨124, by omega, by decide, hb1_0 rfl⟩) hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
    exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL5; rw [if_pos hq21]; exact cy_self_add_ite_le) (by unfold cyP2AtL5; rw [if_pos hq21]; exact cy_self_add_ite_le),
      hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, fun _ => ⟨hcl0, hcl1⟩, hBf, hDf, hMUf⟩
  · have hbd0 : IsParentBd (frs' ⟨1 - 1, by decide⟩) base := by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inl rfl
    have hbdC : IsParentBd (frs' ⟨1 - 1, by decide⟩) (base + 124) := by rw [show (⟨1 - 1, by decide⟩ : Fin 5) = 0 from rfl, hfrs0]; exact Or.inr (Or.inl rfl)
    have hd1_s : cs - (base + 1) < 124 → 1 ≤ dWin 124 (cs - (base + 1)) ∧
        (cs - 1 - base) * (base + 124 - (cs - 1)) ≤ dWin 124 (cs - (base + 1)) := fun hlt =>
      ⟨by unfold dWin; exact Nat.mul_pos (by omega) (by omega), by unfold dWin; rw [show cs - 1 - base = cs - (base + 1) by omega, show base + 124 - (cs - 1) = 124 - (cs - (base + 1)) by omega]⟩
    have hd3_s : ∀ b1c, b1c < cs - (base + 1) → cs - (base + 1) < 124 →
        (base + 1 - base) * (base + 124 - (base + 1)) + (cs - b1c - base) * (base + 124 - (cs - b1c)) + (cs - base) * (base + 124 - cs) ≤ d3InCut 124 b1c (cs - (base + 1)) := fun b1c h1 h2 => by
      unfold d3InCut dWin
      rw [show base + 1 - base = 1 by omega, show base + 124 - (base + 1) = 124 - 1 by omega,
          show cs - b1c - base = cs - (base + 1) + 1 - b1c by omega, show base + 124 - (cs - b1c) = 124 - (cs - (base + 1) + 1 - b1c) by omega,
          show cs - base = cs - (base + 1) + 1 by omega, show base + 124 - cs = 124 - (cs - (base + 1) + 1) by omega]
    by_cases hq42 : cs - (base + 1) ≤ 42
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_clean_L1 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base) (pHi := base + 124)
          (d1 := dWin 124 (cs - (base + 1))) (d3 := d3InCut 124 21 (cs - (base + 1))) (isFrozen := false)
          (by decide) (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) hq42 (by omega) (by omega) hhik hcret
          p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0 hbdC (fun h => Bool.noConfusion h)
          (fun _ => by simpa using hd1_s (by omega)) (by unfold d3InCut dWin; omega) (by simpa using hd3_s 21 (by omega) (by omega))
          hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL5; rw [if_neg hq21, if_pos hq42]; exact cy_ite_le le_rfl hdb1) (by unfold cyP2AtL5; rw [if_neg hq21, if_pos hq42]; exact cy_ite_le le_rfl hdb1),
        hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
    · by_cases hq68 : cs - (base + 1) ≤ 68
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_clean_L2 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base) (pHi := base + 124)
            (d1 := dWin 124 (cs - (base + 1))) (d3 := d3InCut 124 42 (cs - (base + 1))) (isFrozen := false)
            (by decide) (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) hq68 (by omega) (by omega) hhik hcret
            p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0 hbdC (fun h => Bool.noConfusion h)
            (fun _ => by simpa using hd1_s (by omega)) (by unfold d3InCut dWin; omega) (by simpa using hd3_s 42 (by omega) (by omega))
            hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL5; rw [if_neg hq21, if_neg hq42, if_pos hq68]; exact cy_ite_le le_rfl hdb2) (by unfold cyP2AtL5; rw [if_neg hq21, if_neg hq42, if_pos hq68]; exact cy_ite_le le_rfl hdb2),
          hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
      · by_cases hq98 : cs - (base + 1) ≤ 98
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_clean_L3 dlay p B0 R hA certs Rc MUc Dc (sp := 1) (pLo := base) (pHi := base + 124)
              (d1 := dWin 124 (cs - (base + 1))) (d3 := d3InCut 124 68 (cs - (base + 1))) (isFrozen := false)
              (by decide) (by decide) hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) hq98 (by omega) (by omega) hhik hcret
              p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0 hbdC (fun h => Bool.noConfusion h)
              (fun _ => by simpa using hd1_s (by omega)) (by unfold d3InCut dWin; omega) (by simpa using hd3_s 68 (by omega) (by omega))
              hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL5; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_pos hq98]; exact cy_ite_le le_rfl hdb3) (by unfold cyP2AtL5; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_pos hq98]; exact cy_ite_le le_rfl hdb3),
            hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
        · by_cases hq124 : cs - (base + 1) < 124
          · obtain ⟨bm, hpow1_c, hlb1_c⟩ := pWin_bD_local_bound (lo := base) (hi := stop) (pLo := base) (pHi := base + 124) (m := cs - 1)
              (d := dWin 124 (cs - (base + 1))) le_rfl (by omega) (by omega) (by omega) hhik (hd1_s hq124).1 (hd1_s hq124).2
              (PrefixSpanEqB.refl Rc base (by omega)) (PrefixSpanEqB.refl Rc (base + 124) (by omega)) hinvc
            obtain ⟨sf, Rf, MUf, Df, rem_out, hrem_le, _, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
              run_fp_slide_run_clean_L4_gen dlay p B0 R hA certs Rc MUc Dc (pLo := base) (pHi := base + 124)
                (d3 := d3InCut 124 98 (cs - (base + 1))) (rem1 := fuelOfD (dWin 124 (cs - (base + 1))))
                (bD1_min := bm) (isFrozen := false) hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) hhik hcret
                p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0 hbdC (fun h => Bool.noConfusion h)
                (fun _ => by simpa using hpow1_c) (fun _ Rf hdetf _ hp1 hp2 => by simpa using hlb1_c Rf hdetf hp1 hp2)
                (by unfold d3InCut dWin; omega) (by simpa using hd3_s 98 (by omega) hq124)
                hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
            exact ⟨sf, Rf, MUf, Df, rf.mono
                (by unfold cyP2AtL5; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_neg hq98, if_pos hq124, cyCleanL4_eq, cyCleanFrame_eq, ← cyOneCleanL4_eq]; exact cy_l4_clean_le hdb4)
                (by unfold cyP2AtL5; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_neg hq98, if_pos hq124, cyCleanL4_eq, cyCleanFrame_eq, ← cyOneCleanL4_eq]; exact cy_l4_clean_le hdb4),
              hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
          · have hq_eq : cs - (base + 1) = 124 := by omega
            obtain ⟨sf, Rf, MUf, Df, rem_out, hrem_le, _, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
              run_fp_slide_run_clean_L4_gen dlay p B0 R hA certs Rc MUc Dc (pLo := base) (pHi := stop)
                (d3 := d3InCut 150 98 124) (rem1 := 0) (bD1_min := 0) (isFrozen := true)
                hcm (by rw [hfrs0]) (by rw [hfrs0]) le_rfl (by omega) (by omega) (by omega) (by omega) le_rfl hhik hcret
                p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq hbd0
                (by rw [hfrs0]; exact Or.inr (Or.inr (Or.inl rfl)))
                (fun _ => ⟨rfl, by rw [hfrs0]; right; left; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega⟩)
                (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (by decide)
                (by
                  unfold d3InCut dWin; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
                  have h1 := Nat.mul_le_mul_left 1 (show stop - (base + 1) ≤ 150 - 1 by omega)
                  have h2 := Nat.mul_le_mul_left 27 (show stop - (cs - 98) ≤ 150 - 27 by omega)
                  have h3 := Nat.mul_le_mul_left 125 (show stop - cs ≤ 150 - 125 by omega)
                  rw [show base + 1 - base = 1 by omega, show cs - 98 - base = 27 by omega, show cs - base = 125 by omega]; omega)
                hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
            exact ⟨sf, Rf, MUf, Df, rf.mono
                (by unfold cyP2AtL5; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_neg hq98, if_neg hq124, hq_eq, cyCleanL4_eq, cyCleanFrame_eq, ← cyOneCleanL4_eq, show fuelOfD 0 = 0 by decide]; exact cy_l4_frozen_le hdb4)
                (by unfold cyP2AtL5; rw [if_neg hq21, if_neg hq42, if_neg hq68, if_neg hq98, if_neg hq124, hq_eq, cyCleanL4_eq, cyCleanFrame_eq, ← cyOneCleanL4_eq, show fuelOfD 0 = 0 by decide]; exact cy_l4_frozen_le hdb4),
              hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩

private theorem top_L5_childP0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) {base stop deltaB : Nat} {bD_edge_min : ℚ} {frs' : Fin 5 → SDBoundaries}
    {hb_lt : base < 2 ^ 63 ∧ base + 124 < 2 ^ 63 ∧ stop < 2 ^ 63}
    (h124 : ¬(stop - base ≤ 124)) (hstop : stop ≤ k) (hfrs0 : frs' 0 = ⟨base, base + 124, stop, hb_lt⟩)
    (hdb4 : deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 ≤ deltaB)
    (hlb_edge : ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
      PrefixSpanEqB R Rf base (by omega) → PrefixSpanEqB R Rf stop hstop →
      bD_edge_min ≤ (bD (gramMat Rf) (base + 1) : ℚ))
    (rem1_cur : Nat) (Rc : Fin k → Fin k → Int) (MUc : Nat → Nat → Int) (Dc : Nat → Int) {sc : State}
    (hpow_cur : 0 < cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of →
      (954 : ℚ) ^ rem1_cur * (bD (gramMat Rc) (base + 1) : ℚ) < (1000 : ℚ) ^ rem1_cur * bD_edge_min)
    (hsnapc : F0Snap R Rc 1 base stop p.C_gap p.alpha) (hlatc : SameRowLat Rc B0)
    (hinvc : FPCholeskyInvGap Rc MUc Dc base p.C_gap stop FP_P p.alpha)
    (hgsc : ∀ r (hr : r < k), gsSqQ Rc r hr ≤ p.M_sq_0) (hrowsc : ∀ r (hr : r < k), rowSqQ Rc r hr ≤ p.S1 ^ 2)
    (hdir0 : rdW sc (dlay.frameDirty 0) = BitVec.ofNat 64 0)
    (hpcc : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run)) (hrac : sc.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3135))
    (hx10c : sc.getReg .x10 = BitVec.ofNat 64 0) (hx11c : sc.getReg .x11 = BitVec.ofNat 64 base)
    (hx12c : sc.getReg .x12 = BitVec.ofNat 64 (base + 124)) (hx13c : sc.getReg .x13 = BitVec.ofNat 64 1)
    (hregsc : FPRegs dlay.toFPLayout sc) (hstc : SDStatic dlay sc) (hstkc : HasSDStack dlay 1 frs' sc)
    (_ : rdW sc (dlay.frameAddr 0 + 32) = BitVec.ofNat 64 124)
    (hBc : ∀ r c (hr : r < k) (hc : c < k), getS sc (dlay.bAddr r c) FP_L_B = Rc ⟨r, hr⟩ ⟨c, hc⟩)
    (hDc : ∀ j < stop, getS sc (dlay.dAddr j) FP_L_W = Dc j)
    (hMUc : ∀ i j, i < stop → j < i → getS sc (dlay.muAddr i j) FP_L_MU = MUc i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (rem1_next : Nat),
      rem1_next ≤ rem1_cur ∧
      (0 < cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of →
        (954 : ℚ) ^ rem1_next * (bD (gramMat Rf) (base + 1) : ℚ) < (1000 : ℚ) ^ rem1_next * bD_edge_min) ∧
      let cy := (140 + cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of) +
        (rem1_cur - rem1_next) * cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of +
        if rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 then 0 else deltaB
      GuardedRunsLe regions sc sf cy cy ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * 3135) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs' sf ∧ MemExcept sc sf (SlideRunMod dlay 1) ∧
      SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df base p.C_gap stop FP_P p.alpha ∧ F0Snap R Rf 1 base stop p.C_gap p.alpha ∧
      PrefixSpanEqB Rc Rf base (by omega) ∧ PrefixSpanEqB Rc Rf stop hstop ∧
      (∀ r (hr : r < base), Rf ⟨r, by omega⟩ = Rc ⟨r, by omega⟩) ∧
      (∀ r (_hr : stop ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = Rc ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 1 frs' Rc Rf sc sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ base + 124 ≤ m) → SpanOrDropB 9501 10000 Rc Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ base + 124 ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat Rc) m) ∧
      (rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 →
        (0 = 0 → PrimalCleanFP 9529 10000 Rf base (base + 124)) ∧ (0 = 1 → DualCleanFP 9529 10000 Rf base (base + 124))) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < stop, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < stop → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hP0_pos : 0 < cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of := by
    rw [cyP0UnitL5_eq, cyOneCleanL4_eq, cyOneClean_eq]; omega
  obtain ⟨sf, Rf, MUf, Df, rem_next, hrem_le, hpow_next, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
    run_fp_slide_run_clean_L4_gen dlay p B0 R hA certs Rc MUc Dc (pLo := base) (pHi := base + 124)
      (d3 := dWin 124 98) (rem1 := rem1_cur) (bD1_min := bD_edge_min) (isFrozen := false)
      (Or.inl rfl) (by rw [hfrs0]) (by rw [hfrs0]) le_rfl le_rfl (by omega) (by omega) le_rfl (by omega) hstop (by decide)
      p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq
      (by rw [hfrs0]; exact Or.inl rfl) (by rw [hfrs0]; exact Or.inr (Or.inl rfl))
      (fun h => Bool.noConfusion h) (fun _ => by simpa using hpow_cur hP0_pos)
      (fun _ Rf hdetf hsnap_rf _ _ => by simpa using hlb_edge Rf hdetf hsnap_rf.hpref_lo hsnap_rf.hpref_hi)
      (by decide)
      (by simp only [dWin, ↓reduceIte, Nat.sub_self, zero_mul, mul_zero, zero_add, add_zero]; rw [show base + 98 - base = 98 by omega, show base + 124 - (base + 98) = 26 by omega])
      (by intro sl hsl; have hsl0 : sl = 0 := Fin.ext (by omega); subst hsl0; rw [hfrs0]; dsimp only [DisjointFrame]; exact ⟨⟨Or.inl le_rfl, Or.inr (Or.inl le_rfl), Or.inr (Or.inl (by omega))⟩, by have := dlay.hkN; unfold FP_N at this; omega⟩)
      hsnapc hlatc hinvc hgsc hrowsc hdir0 hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
  have hsub124 : base + 124 - base = 124 := by omega
  exact ⟨sf, Rf, MUf, Df, rem_next, hrem_le, fun _ => hpow_next rfl,
    rf.mono (by rw [hsub124, ← cyP0UnitL5_eq]; exact cy_p0_amort_le hdb4)
      (by rw [hsub124, ← cyP0UnitL5_eq]; exact cy_p0_amort_le hdb4),
    hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩

theorem run_fp_slide_run_top_L5 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144) (hCg_pow149 : p.alpha ^ 149 ≤ p.C_gap)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 5 → SDBoundaries} {s : State}
    (h21 : ¬(stop - base ≤ 21)) (h42 : ¬(stop - base ≤ 42)) (h68 : ¬(stop - base ≤ 68)) (h98 : ¬(stop - base ≤ 98)) (h124 : ¬(stop - base ≤ 124)) (hq144 : stop - base ≤ 150) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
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
    let cy := cySlideTopL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of certs.nc5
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
  have hsnap0 : F0Snap R R 1 base stop p.C_gap p.alpha := f0Snap_top_frame0_150 hinv (by omega) hstop (by omega) hCg_pow149
  obtain ⟨s9, r_disp, hpc9, hm9, hregs9, hx30_9, hx31_9, hk9⟩ :=
    run_sd_dispatch_ge22 dlay (Or.inl rfl) (by omega) (by omega) hstop hpc hx10 hx11 hx12 hregs
  simp only [h42, h68, h98, h124, ↓reduceIte] at hx30_9 hx31_9
  obtain ⟨s15, r_push, hpc15, hregs15, hst15, hstk15, hhdr15, _, hmem_p_sr, hB15, hD15, hMU15⟩ :=
    run_sd_push_hdr dlay (sp := 0) (b1 := 124) (rep := 0) (by decide) (Or.inl rfl) (by decide) (by omega) le_rfl hstop hpc9
      ((hk9 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk9 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk9 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      hx30_9 hx31_9 hregs9 (sdStatic_of_mem_eq hst hm9) (hasSDStack_of_mem_eq hstk hm9)
  have hb_lt : base < 2 ^ 63 ∧ base + 124 < 2 ^ 63 ∧ stop < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  let frs' : Fin 5 → SDBoundaries := fun sl => if sl.val = 0 then ⟨base, base + 124, stop, hb_lt⟩ else frs sl
  have hfrs0 : frs' 0 = ⟨base, base + 124, stop, hb_lt⟩ := by simp [frs']
  let deltaC := max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
    (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1)
      (max (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2) (deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3)))
  obtain ⟨bD_edge_min, hpow_edge, hlb_edge⟩ := f0Snap_bD_edge_bound (by decide : 0 < 1)
    (by omega : base ≤ base + 1) (by omega : base + 1 ≤ stop) hstop (Or.inl rfl) hsnap0 hinvG
  have htrim5 : checkTrimCE 124 (stop - base) = true := by
    have h := List.all_eq_true.mp trim_ce_ok.2.2.2.2 (stop - base - 125) (List.mem_range.mpr (by omega))
    simpa [show 125 + (stop - base - 125) = stop - base by omega] using h
  obtain ⟨sf, Rf, _, _, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hgsf, hrowsf, hbDf, hcef, hBf, _, _⟩ :=
    run_sd_outer_lp_top dlay p B0 R hA (b1 := 124) (pbCap := 149) (maxS := 150) (sCap := 150)
      (cyP0Base := 140 + cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of)
      (cyP0Unit := cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of)
      (nodeCapP3 := nodeCapP3_27) (nodeCapFinal := certs.nc5) (deltaB := deltaC) (d3 := 124 * 26)
      (bD_edge_min := bD_edge_min)
      (cyP1At := cyP1AtL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1)
      (cyP2At := cyP2AtL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of)
      (Or.inl rfl) htrim5 (by decide) (by decide) (by decide) (by decide) (by omega) hq144 hq144 (by decide) (by decide)
      (by decide) (by decide) hstop hret p.hC_gap_ge le_rfl p.hS_gap_ge le_rfl p.hC_le_S_sq
      (by decide) (by simp only [↓reduceIte, Nat.add_sub_cancel_left]; exact Nat.mul_le_mul_left 124 (by omega))
      (hcert_L5_150 certs.prov5)
      (fun q g hq2 hqm hpos hg0 hge hdu => p3_dualHKZ_prof_27 hq2 (by omega) hpos hg0 hge hdu)
      hfrs0
      (top_L5_childP0 dlay p B0 R hA certs h124 hstop hfrs0 (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hlb_edge)
      (top_L5_childP1 dlay p B0 R hA certs hq144 hfrs0 (le_max_left _ _))
      (top_L5_childP2 dlay p B0 R hA certs h124 hq144 hfrs0 (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
      fuel1Edge R MU D s15 (fun _ => hpow_edge) hsnap0 hlat hinvG hgsR hrowsR hpc15 hregs15 hst15 hstk15 hhdr15
      (fun r c hr hc => (hB15 r c hr hc).trans (by rw [getS_of_mem_eq hm9]; exact hB r c hr hc))
      (fun j hj => (hD15 j hj).trans (by rw [getS_of_mem_eq hm9]; exact hD j (by omega)))
      (fun i j hi_lt hij => (hMU15 i j hi_lt hij).trans (by rw [getS_of_mem_eq hm9]; exact hMU i j (by omega) hij))
  dsimp only [deltaC] at rf
  rw [cyPassL5_defeq] at rf
  have hcy_le : 25 + 35 + (80 + (fuelOfD (124 * 26) + 1) * cyPassL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of +
      fuel1Edge * cyP0UnitL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of + cySDTail k 150 maxSwaps BuP BuD certs.nc5) ≤ cy :=
    Nat.le_trans cy_top_outer_le (Nat.le_of_eq (cySlideTopL5_eq k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of certs.nc5).symm)
  exact ⟨sf, Rf, ((r_disp.thenDo r_push).thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    ((MemExcept.of_mem_eq hm9 _).trans hmem_p_sr).trans hmemf, hlatf, hinvf.hdet, hgsf, hrowsf, by simpa using hbDf, hcef rfl, hBf⟩

/-- **Unified Top-Level 5-Level `fp_slide_run` (`sp = 0, mode = 0, rep = 0, 2 ≤ stop - base ≤ 144`)**:
Dispatches all 6 regimes (`L0: 2..21`, `L1: 22..42`, `L2: 43..68`, `L3: 69..98`, `L4: 99..124`,
`L5: 125..144`) with parent-window clean/dirty amortization and `L5 P0` cross-pass amortization! -/
theorem run_fp_slide_run {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144)
    (hCg_pow149 : p.alpha ^ 149 ≤ p.C_gap)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 5 → SDBoundaries} {s : State}
    (hq2 : 2 ≤ stop - base) (hq144 : stop - base ≤ 150) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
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
    let cy :=
      if stop - base ≤ 21 then cySlideLvl0 k 21 maxSwaps BuP BuD 0 nodeCapLLL21 0
      else if stop - base ≤ 42 then cySlideTopL1 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1
      else if stop - base ≤ 68 then cySlideTopL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2
      else if stop - base ≤ 98 then cySlideTopL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3
      else if stop - base ≤ 124 then cySlideTopL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of
      else cySlideTopL5 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of certs.nc5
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
  have hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap :=
    (pow_le_pow_right₀ (le_trans (by norm_num) p.halpha_ge) (by decide : 143 ≤ 149)).trans hCg_pow149
  by_cases h21 : stop - base ≤ 21
  · obtain ⟨sf, Rf, _, _, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hdetf, hgsf, hrowsf, hbDf, hcef, hBf⟩ :=
      run_fp_slide_run_lvl0_top dlay p B0 hA R MU D hq2 h21 hstop hret hlat hinv hgsR hrowsR hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
    exact ⟨sf, Rf, by dsimp only [cy]; rw [if_pos h21]; exact rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hdetf, hgsf, hrowsf, hbDf, hcef, hBf⟩
  · by_cases h42 : stop - base ≤ 42
    · obtain ⟨sf, Rf, rf, rest⟩ := run_fp_slide_run_top_L1 dlay p B0 hA certs hCg_pow143 R MU D h21 h42 hstop hret hlat hinv hgsR hrowsR hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
      exact ⟨sf, Rf, by dsimp only [cy]; rw [if_neg h21, if_pos h42]; exact rf, rest⟩
    · by_cases h68 : stop - base ≤ 68
      · obtain ⟨sf, Rf, rf, rest⟩ := run_fp_slide_run_top_L2 dlay p B0 hA certs hCg_pow143 R MU D h21 h42 h68 hstop hret hlat hinv hgsR hrowsR hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
        exact ⟨sf, Rf, by dsimp only [cy]; rw [if_neg h21, if_neg h42, if_pos h68]; exact rf, rest⟩
      · by_cases h98 : stop - base ≤ 98
        · obtain ⟨sf, Rf, rf, rest⟩ := run_fp_slide_run_top_L3 dlay p B0 hA certs hCg_pow143 R MU D h21 h42 h68 h98 hstop hret hlat hinv hgsR hrowsR hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
          exact ⟨sf, Rf, by dsimp only [cy]; rw [if_neg h21, if_neg h42, if_neg h68, if_pos h98]; exact rf, rest⟩
        · by_cases h124 : stop - base ≤ 124
          · obtain ⟨sf, Rf, rf, rest⟩ := run_fp_slide_run_top_L4 dlay p B0 hA certs hCg_pow143 R MU D h21 h42 h68 h98 h124 hstop hret hlat hinv hgsR hrowsR hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
            exact ⟨sf, Rf, by dsimp only [cy]; rw [if_neg h21, if_neg h42, if_neg h68, if_neg h98, if_pos h124]; exact rf, rest⟩
          · obtain ⟨sf, Rf, rf, rest⟩ := run_fp_slide_run_top_L5 dlay p B0 hA certs hCg_pow149 R MU D h21 h42 h68 h98 h124 hq144 hstop hret hlat hinv hgsR hrowsR hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
            exact ⟨sf, Rf, by dsimp only [cy]; rw [if_neg h21, if_neg h42, if_neg h68, if_neg h98, if_neg h124]; exact rf, rest⟩

end HermiteSVP.Gen
