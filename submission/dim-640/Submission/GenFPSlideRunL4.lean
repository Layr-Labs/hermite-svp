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

/-- Level-4 clean/dirty child call (`sp = 1, rep = 1, 99 ≤ stop - base ≤ 124`), parameterized by
caller `rem1, bD1_min, isFrozen` and per-`s` `certs.nc4_of (stop - base)` so it serves BOTH
`L5 P0` cross-pass amortization (`rem1 = rem1_cur`, `F[0]` edge bound) AND `L5 P2` (`rem1 = fuelOfD d1` or `0`)! -/
theorem run_fp_slide_run_clean_L4_gen {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {lo hi pLo pHi ret mode base stop d3 rem1 : Nat} {Cg Sg bD1_min : ℚ} {isFrozen : Bool}
    {frs : Fin 5 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1)
    (hlo_def : lo = (frs 0).base) (hhi_def : hi = (frs 0).stop)
    (hlo_pLo : lo ≤ pLo) (hpLo_base : pLo ≤ base) (hs_lo : 99 ≤ stop - base) (hs_hi : stop - base ≤ 124)
    (hstop_pHi : stop ≤ pHi) (hpHi_hi : pHi ≤ hi) (hhi_k : hi ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hbd_pLo : IsParentBd (frs 0) pLo) (hbd_pHi : IsParentBd (frs 0) pHi)
    (hfrz : isFrozen = true → rem1 = 0 ∧ IsParentBd (frs 0) (if mode = 0 then base + 1 else stop - 1))
    (hpow1 : isFrozen = false → (954 : ℚ) ^ rem1 * (bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1 * bD1_min)
    (hbD1_lb : isFrozen = false → ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
      F0Snap R_snap Rf 2 lo hi Cg p.alpha → PrefixSpanEqB R Rf pLo (by omega) → PrefixSpanEqB R Rf pHi (by omega) →
      bD1_min ≤ (bD (gramMat Rf) (if mode = 0 then base + 1 else stop - 1) : ℚ))
    (hd3_pos : 1 ≤ d3)
    (hd3_le : (base - pLo) * (pHi - base) + ((if mode = 0 then base + 98 else stop - 98) - pLo) * (pHi - (if mode = 0 then base + 98 else stop - 98)) + (stop - pLo) * (pHi - stop) ≤ d3)
    (hdisj : StackDisjoint mode base stop 1 frs)
    (hsnap : F0Snap R_snap R 1 lo hi Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hdir0 : rdW s (dlay.frameDirty 0) = BitVec.ofNat 64 0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode) (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop) (hx13 : s.getReg .x13 = BitVec.ofNat 64 1)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 1 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cyOne := cyOneCleanL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of (stop - base) d3
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (rem1_out : Nat),
      rem1_out ≤ rem1 ∧
      (isFrozen = false → (954 : ℚ) ^ rem1_out * (bD (gramMat Rf) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_out * bD1_min) ∧
      let cyf := 140 + (1 + (rem1 - rem1_out)) * cyOne +
          if rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 then 0 else deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3
      GuardedRunsLe regions s sf cyf cyf ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 1) ∧
      SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf 1 lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧ PrefixSpanEqB R Rf hi hhi_k ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 1 frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 →
        (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧
        (mode = 1 → DualCleanFP 9529 10000 Rf base stop)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cyOne
  obtain ⟨s9, r_disp, hpc9, hm9, hregs9, hx30_9, hx31_9, hk9⟩ :=
    run_sd_dispatch_ge22 dlay hmode (by omega) (by omega) (by omega) hpc hx10 hx11 hx12 hregs
  have hnot42 : ¬(stop - base ≤ 42) := by omega
  have hnot68 : ¬(stop - base ≤ 68) := by omega
  have hnot98 : ¬(stop - base ≤ 98) := by omega
  simp only [hnot42, hnot68, hnot98, hs_hi, ↓reduceIte] at hx30_9 hx31_9
  obtain ⟨s15, r_push, hpc15, hregs15, hst15, hstk15, hhdr15, hmem_p_t, hmem_p_sr, hB15, hD15, hMU15⟩ :=
    run_sd_push_hdr dlay (sp := 1) (b1 := 98) (rep := 1) (by decide) hmode (by decide) (by omega) (by omega) hhi_k hpc9
      ((hk9 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk9 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk9 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk9 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk9 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      hx30_9 hx31_9 hregs9 (sdStatic_of_mem_eq hst hm9) (hasSDStack_of_mem_eq hstk hm9)
  let cut := if mode = 0 then base + 98 else stop - 98
  have hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63 := by
    have := dlay.hkN; unfold FP_N at this; dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega
  let frs' : Fin 5 → SDBoundaries := fun sl => if sl.val = 1 then ⟨base, cut, stop, hb_lt⟩ else frs sl
  have hfrs_lt : ∀ sl : Fin 5, sl.val < 1 → frs' sl = frs sl := fun sl hsl => by simp [frs', show sl.val ≠ 1 by omega]
  have hfrs_sp : frs' ⟨1, by decide⟩ = ⟨base, cut, stop, hb_lt⟩ := by simp [frs']
  have hlo' : lo = (frs' 0).base := by rw [hfrs_lt 0 (by decide)]; exact hlo_def
  have hhi' : hi = (frs' 0).stop := by rw [hfrs_lt 0 (by decide)]; exact hhi_def
  let deltaC := max (deltaBL1 k maxSwaps BuP BuD nodeCapLLL21)
    (max (deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1) (deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2))
  have hchildP0 : ChildRunnerWin dlay p B0 R_snap 1 lo hi 98 Cg Sg frs'
      (fun cm ca cs => cm = mode ∧ ca = (if mode = 0 then base else cut) ∧ cs = (if mode = 0 then cut else stop))
      (fun _ => cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 (dWin 98 1) (dWin 98 68)) deltaC := by
    rintro Rc MUc Dc cm ca cs cret sc ⟨hcm_eq, hca_eq, hcs_eq⟩ hcm hloc _ hcstop hhik hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc _ hBc hDc hMUc
    subst cm ca cs
    have hbd_lo : IsParentBd (frs' ⟨2 - 1, by decide⟩) (if mode = 0 then base else cut) := by
      rw [show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hfrs_sp]
      dsimp [IsParentBd, IsFrameBd]; rcases hmode with rfl|rfl <;> simp
    have hbd_hi : IsParentBd (frs' ⟨2 - 1, by decide⟩) (if mode = 0 then cut else stop) := by
      rw [show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hfrs_sp]
      dsimp [IsParentBd, IsFrameBd]; rcases hmode with rfl|rfl <;> simp
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_clean_L3 dlay p B0 R_snap hA certs Rc MUc Dc (sp := 2)
        (pLo := if mode = 0 then base else cut) (pHi := if mode = 0 then cut else stop)
        (d1 := dWin 98 1) (d3 := dWin 98 68) (isFrozen := false)
        (by decide) (by decide) hcm hlo' hhi' hloc le_rfl (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
        (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) le_rfl hcstop hhik hcret hCg_ge hCg_le hSg1 hSg_le hCS
        hbd_lo hbd_hi (fun h => Bool.noConfusion h)
        (fun _ => ⟨by decide, by
          dsimp [cut, dWin]; rcases hmode with rfl|rfl
          · simp only [↓reduceIte]; rw [show base + 1 - base = 1 by omega, show base + 98 - (base + 1) = 97 by omega]
          · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [show stop - 1 - (stop - 98) = 97 by omega, show stop - (stop - 1) = 1 by omega]⟩)
        (by decide)
        (by
          dsimp [cut, dWin]; rcases hmode with rfl|rfl
          · simp only [↓reduceIte, Nat.sub_self, zero_mul, mul_zero, zero_add, add_zero]; rw [show base + 68 - base = 68 by omega, show base + 98 - (base + 68) = 30 by omega]
          · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, zero_mul, mul_zero, zero_add, add_zero]; rw [show stop - 68 - (stop - 98) = 30 by omega, show stop - (stop - 68) = 68 by omega])
        hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
    have hdb : deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 ≤ deltaC := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨sf, Rf, MUf, Df, rf.mono (cy_ite_le le_rfl hdb) (cy_ite_le le_rfl hdb),
      hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
  have hchildP1 := childRunner_L1_P1 dlay p B0 R_snap hA certs (sp := 1) (b1 := 98) (maxS := 124) (deltaB := deltaC)
    (by decide) hmode hlo' hhi' (by omega) (by omega) hhi_k (by decide) (by omega) hs_hi (by decide)
    hCg_ge hCg_le hSg1 hSg_le hCS hfrs_sp (by decide) (le_max_left _ _)
  have hchildP2 : ChildRunnerWin dlay p B0 R_snap 1 lo hi 98 Cg Sg frs'
      (fun cm ca cs => (mode = 0 → cm = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cs ∧ cs ≤ cut + 1) ∧
        (mode = 1 → cm = 0 ∧ cut - 1 ≤ ca ∧ ca + 2 ≤ stop - 1 ∧ cs = stop - 1))
      (cyP2AtL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3) deltaC := by
    intro Rc MUc Dc cm ca cs cret sc ⟨hP0, hP1⟩ hcm hloc hq2c hcstop hhik hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc _ hBc hDc hMUc
    by_cases hq21 : cs - ca ≤ 21
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl0_clean dlay p B0 R_snap hA Rc MUc Dc (by decide) hcm hlo' hhi' hloc hq2c hq21 hcstop hhik
          hCg_ge hCg_le hSg1 hSg_le hCS hcret hdisjc hsnapc hlatc hinvc hgsc hrowsc (fun h => by omega)
          hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; simp only [hq21, ↓reduceIte]; exact cy_self_add_ite_le) (by unfold cyP2AtL4; simp only [hq21, ↓reduceIte]; exact cy_self_add_ite_le),
        hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, fun _ => ⟨hcl0, hcl1⟩, hBf, hDf, hMUf⟩
    · let cLo := if mode = 0 then base else cut
      let cHi := if mode = 0 then cut else stop
      have hbd_cLo : IsParentBd (frs' ⟨2 - 1, by decide⟩) cLo := by
        rw [show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hfrs_sp]; dsimp [IsParentBd, IsFrameBd, cLo]; rcases hmode with rfl|rfl <;> simp
      have hbd_cHi : IsParentBd (frs' ⟨2 - 1, by decide⟩) cHi := by
        rw [show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hfrs_sp]; dsimp [IsParentBd, IsFrameBd, cHi]; rcases hmode with rfl|rfl <;> simp
      have hd1_sub : cs - ca < 98 → 1 ≤ dWin 98 (cs - ca) ∧
          ((if cm = 0 then ca + 1 else cs - 1) - cLo) * (cHi - (if cm = 0 then ca + 1 else cs - 1)) ≤ dWin 98 (cs - ca) := fun hlt =>
        ⟨by unfold dWin; exact Nat.mul_pos (by omega) (by omega), by
          unfold dWin; rcases hmode with rfl|rfl
          · obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl; simp only [cLo, cHi, cut, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
            rw [show cs - 1 - base = cs - (base + 1) by omega, show base + 98 - (cs - 1) = 98 - (cs - (base + 1)) by omega]
          · obtain ⟨rfl, _, _, rfl⟩ := hP1 rfl; simp only [cLo, cHi, cut, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
            rw [show ca + 1 - (stop - 98) = 98 - (stop - 1 - ca) by omega, show stop - (ca + 1) = stop - 1 - ca by omega, Nat.mul_comm]⟩
      have hd3_sub : ∀ b1c, b1c < cs - ca → cs - ca < 98 →
          (ca - cLo) * (cHi - ca) + ((if cm = 0 then ca + b1c else cs - b1c) - cLo) * (cHi - (if cm = 0 then ca + b1c else cs - b1c)) +
            (cs - cLo) * (cHi - cs) ≤ d3InCut 98 b1c (cs - ca) := fun b1c h1 h2 => by
        unfold d3InCut dWin; rcases hmode with rfl|rfl
        · obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl; simp only [cLo, cHi, cut, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          rw [show base + 1 - base = 1 by omega, show base + 98 - (base + 1) = 98 - 1 by omega,
              show cs - b1c - base = cs - (base + 1) + 1 - b1c by omega, show base + 98 - (cs - b1c) = 98 - (cs - (base + 1) + 1 - b1c) by omega,
              show cs - base = cs - (base + 1) + 1 by omega, show base + 98 - cs = 98 - (cs - (base + 1) + 1) by omega]
        · obtain ⟨rfl, _, _, rfl⟩ := hP1 rfl; simp only [cLo, cHi, cut, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          rw [show ca - (stop - 98) = 98 - (stop - 1 - ca + 1) by omega, show stop - ca = stop - 1 - ca + 1 by omega,
              show ca + b1c - (stop - 98) = 98 - (stop - 1 - ca + 1 - b1c) by omega, show stop - (ca + b1c) = stop - 1 - ca + 1 - b1c by omega,
              show stop - 1 - (stop - 98) = 98 - 1 by omega, show stop - (stop - 1) = 1 by omega]; ring_nf; exact le_rfl
      by_cases hq42 : cs - ca ≤ 42
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_clean_L1 dlay p B0 R_snap hA certs Rc MUc Dc (sp := 2) (pLo := cLo) (pHi := cHi)
            (d1 := dWin 98 (cs - ca)) (d3 := d3InCut 98 21 (cs - ca)) (isFrozen := false)
            (by decide) (by decide) hcm hlo' hhi' (by dsimp [cLo, cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
            (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [cLo]; omega); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [cLo, cut]; omega))
            (by omega) hq42
            (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [cHi, cut]; omega); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [cHi]; omega))
            (by dsimp [cHi, cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
            hhik hcret hCg_ge hCg_le hSg1 hSg_le hCS hbd_cLo hbd_cHi (fun h => Bool.noConfusion h)
            (fun _ => hd1_sub (by omega)) (by unfold d3InCut dWin; omega) (hd3_sub 21 (by omega) (by omega))
            hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
        have hdb : deltaBL1 k maxSwaps BuP BuD nodeCapLLL21 ≤ deltaC := le_max_left _ _
        exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; simp only [hq21, hq42, ↓reduceIte]; exact cy_ite_le le_rfl hdb)
            (by unfold cyP2AtL4; simp only [hq21, hq42, ↓reduceIte]; exact cy_ite_le le_rfl hdb),
          hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
      · by_cases hq68 : cs - ca ≤ 68
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_clean_L2 dlay p B0 R_snap hA certs Rc MUc Dc (sp := 2) (pLo := cLo) (pHi := cHi)
              (d1 := dWin 98 (cs - ca)) (d3 := d3InCut 98 42 (cs - ca)) (isFrozen := false)
              (by decide) (by decide) hcm hlo' hhi' (by dsimp [cLo, cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
              (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [cLo]; omega); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [cLo, cut]; omega))
              (by omega) hq68
              (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [cHi, cut]; omega); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [cHi]; omega))
              (by dsimp [cHi, cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
              hhik hcret hCg_ge hCg_le hSg1 hSg_le hCS hbd_cLo hbd_cHi (fun h => Bool.noConfusion h)
              (fun _ => hd1_sub (by omega)) (by unfold d3InCut dWin; omega) (hd3_sub 42 (by omega) (by omega))
              hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
          have hdb : deltaBL2 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 ≤ deltaC := (le_max_left _ _).trans (le_max_right _ _)
          exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; simp only [hq21, hq42, hq68, ↓reduceIte]; exact cy_ite_le le_rfl hdb)
              (by unfold cyP2AtL4; simp only [hq21, hq42, hq68, ↓reduceIte]; exact cy_ite_le le_rfl hdb),
            hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
        · by_cases hq98 : cs - ca < 98
          · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
              run_fp_slide_run_clean_L3 dlay p B0 R_snap hA certs Rc MUc Dc (sp := 2) (pLo := cLo) (pHi := cHi)
                (d1 := dWin 98 (cs - ca)) (d3 := d3InCut 98 68 (cs - ca)) (isFrozen := false)
                (by decide) (by decide) hcm hlo' hhi' (by dsimp [cLo, cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
                (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [cLo]; omega); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [cLo, cut]; omega))
                (by omega) (by omega)
                (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [cHi, cut]; omega); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [cHi]; omega))
                (by dsimp [cHi, cut]; rcases hmode with rfl|rfl <;> simp <;> omega)
                hhik hcret hCg_ge hCg_le hSg1 hSg_le hCS hbd_cLo hbd_cHi (fun h => Bool.noConfusion h)
                (fun _ => hd1_sub hq98) (by unfold d3InCut dWin; omega) (hd3_sub 68 (by omega) hq98)
                hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
            have hdb : deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 ≤ deltaC := (le_max_right _ _).trans (le_max_right _ _)
            exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; simp only [hq21, hq42, hq68, hq98, ↓reduceIte]; exact cy_ite_le le_rfl hdb)
                (by unfold cyP2AtL4; simp only [hq21, hq42, hq68, hq98, ↓reduceIte]; exact cy_ite_le le_rfl hdb),
              hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
          · have hq_eq : cs - ca = 98 := by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; dsimp [cut] at *; omega); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; dsimp [cut] at *; omega)
            have hbd_lo : IsParentBd (frs' ⟨2 - 1, by decide⟩) base := by
              rw [show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hfrs_sp]; exact Or.inl rfl
            have hbd_hi : IsParentBd (frs' ⟨2 - 1, by decide⟩) stop := by
              rw [show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hfrs_sp]; exact Or.inr (Or.inr (Or.inl rfl))
            have hfrz : IsParentBd (frs' ⟨2 - 1, by decide⟩) (if cm = 0 then ca + 1 else cs - 1) := by
              rw [show (⟨2 - 1, by decide⟩ : Fin 5) = ⟨1, by decide⟩ from rfl, hfrs_sp]
              right; left; dsimp [cut]
              rcases hmode with rfl|rfl
              · obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
              · obtain ⟨rfl, _, _, rfl⟩ := hP1 rfl; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
            obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
              run_fp_slide_run_clean_L3 dlay p B0 R_snap hA certs Rc MUc Dc (sp := 2) (pLo := base) (pHi := stop)
                (d1 := 0) (d3 := d3InCut 124 68 98) (isFrozen := true)
                (by decide) (by decide) hcm hlo' hhi' (by omega)
                (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, _⟩ := hP0 rfl; omega); exact (by obtain ⟨_, hca_lo, _, rfl⟩ := hP1 rfl; dsimp only [cut] at hca_lo; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hca_lo; omega))
                (by omega) (by omega)
                (by rcases hmode with rfl|rfl; exact (by obtain ⟨_, rfl, _, hcs_hi⟩ := hP0 rfl; dsimp only [cut] at hcs_hi; simp only [↓reduceIte] at hcs_hi; omega); exact (by obtain ⟨_, _, _, rfl⟩ := hP1 rfl; omega))
                (by omega) hhik hcret hCg_ge hCg_le hSg1 hSg_le hCS hbd_lo hbd_hi
                (fun _ => ⟨rfl, hfrz⟩) (fun h => Bool.noConfusion h) (by decide)
                (by
                  unfold d3InCut dWin; rcases hmode with rfl|rfl
                  · obtain ⟨rfl, rfl, _, _⟩ := hP0 rfl; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
                    have h1 := Nat.mul_le_mul_left 1 (show stop - (base + 1) ≤ 124 - 1 by omega)
                    have h2 := Nat.mul_le_mul_left 31 (show stop - (cs - 68) ≤ 124 - 31 by omega)
                    have h3 := Nat.mul_le_mul_left 99 (show stop - cs ≤ 124 - 99 by omega)
                    rw [show base + 1 - base = 1 by omega, show cs - 68 - base = 31 by omega, show cs - base = 99 by omega]; omega
                  · obtain ⟨rfl, _, _, rfl⟩ := hP1 rfl; simp only [↓reduceIte]
                    have h1 := Nat.mul_le_mul_left 99 (show ca - base ≤ 124 - 99 by omega)
                    have h2 := Nat.mul_le_mul_left 31 (show ca + 68 - base ≤ 124 - 31 by omega)
                    have h3 := Nat.mul_le_mul_left 1 (show stop - 1 - base ≤ 124 - 1 by omega)
                    rw [show stop - ca = 99 by omega, show stop - (ca + 68) = 31 by omega, show stop - (stop - 1) = 1 by omega,
                        Nat.mul_comm (ca - base), Nat.mul_comm (ca + 68 - base), Nat.mul_comm (stop - 1 - base)]; omega)
                hdisjc hsnapc hlatc hinvc hgsc hrowsc hdir_c hpcc hrac hx10c hx11c hx12c hx13c hregsc hstc hstkc hBc hDc hMUc
            have hdb : deltaBL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 ≤ deltaC := (le_max_right _ _).trans (le_max_right _ _)
            exact ⟨sf, Rf, MUf, Df, rf.mono (by unfold cyP2AtL4; simp only [hq21, hq42, hq68, hq98, ↓reduceIte]; exact cy_ite_le le_rfl hdb)
                (by unfold cyP2AtL4; simp only [hq21, hq42, hq68, hq98, ↓reduceIte]; exact cy_ite_le le_rfl hdb),
              hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩
  have hdir15 : rdW s15 (dlay.frameDirty 0) = BitVec.ofNat 64 0 :=
    (hmem_p_t _ (by have := dlay.db_lt_pow64; unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
      (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans ((rdW_of_mem_eq hm9 _).trans hdir0)
  have hsnap15 : F0Snap R_snap R 2 lo hi Cg p.alpha :=
    ⟨hsnap.hlo, hsnap.hhi, hsnap.hdet0, hsnap.hpref_lo, hsnap.hpref_hi, hsnap.hrows_lt, hsnap.hrows_ge,
     fun _ => hsnap.hlll_snap (by decide), fun _ => hsnap.hCg_pow (by decide), fun _ => hsnap.hwidth (by decide)⟩
  obtain ⟨sf, Rf, MUf, Df, rem1_out, hrem_le, hpow1_out, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf,
      hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
    run_sd_outer_lp_clean dlay p B0 R_snap R hA (sp := 1) (by decide) (by decide) hmode hlo' hhi' (b1 := 98) (pbCap := 123)
      (maxS := 124) (sCap := stop - base)
      (cyP0Base := cyCleanL3 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 (dWin 98 1) (dWin 98 68))
      (nodeCapP3 := nodeCapP3_27) (nodeCapFinal := certs.nc4_of (stop - base))
      (deltaB := deltaC) (d3 := d3) (bD1_min := bD1_min) (isFrozen := isFrozen)
      (cyP1At := cyP1AtL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1)
      (cyP2At := cyP2AtL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3)
      (by decide) (by decide) (by decide) (by decide) hlo_pLo hpLo_base (by omega) hs_hi le_rfl (by decide) (by omega)
      (by decide) (by omega) hstop_pHi hpHi_hi hhi_k hret hCg_ge hCg_le hSg1 hSg_le hCS
      hbd_pLo hbd_pHi hd3_pos hd3_le (fun h => (hfrz h).2) hbD1_lb
      (hcert_L25 (β₁ := 98) (pbCap := 123) (maxS := 124) (sCap := stop - base) (by decide) (by decide) (by decide) (by decide) (by decide) hs_hi (by decide) (by decide) (by decide)
        (fun m0 _ _ => by omega) (fun m0 _ _ => by omega) fun s' g' h1 h2 hp hpr => by
          obtain ⟨⟨ch, hch_ub, h1c, h50c, hf0⟩, h122⟩ := certs.prov4 s' g' h1 (le_trans h2 hs_hi) hp hpr
          exact ⟨⟨ch, hch_ub.trans (certs.nc4_mono h2), h1c, h50c, hf0⟩, h122⟩)
      (fun q g hq2 hqm hpos hg0 hge hdu => p3_dualHKZ_prof_27 hq2 (by omega) hpos hg0 hge hdu)
      hfrs_lt hfrs_sp hdisj hchildP0 hchildP1 hchildP2
      rem1 R MU D s15 hpow1 (PrefixSpanEqB.refl R pLo (by omega)) (PrefixSpanEqB.refl R pHi (by omega))
      hdir15 hsnap15 hlat hinv hgsR hrowsR hpc15 hregs15 hst15 hstk15 hhdr15
      (fun r c hr hc => (hB15 r c hr hc).trans (by rw [getS_of_mem_eq hm9]; exact hB r c hr hc))
      (fun j hj => (hD15 j hj).trans (by rw [getS_of_mem_eq hm9]; exact hD j hj))
      (fun i j hi_lt hij => (hMU15 i j hi_lt hij).trans (by rw [getS_of_mem_eq hm9]; exact hMU i j hi_lt hij))
  have hdt_all : DirtyTrack dlay 954 1000 1 frs R Rf s sf :=
    dirtyTrack_of_mem_left (fun sl hsl => (hmem_p_t _ (by have := dlay.db_lt_pow64; unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans (rdW_of_mem_eq hm9 _)) hdtf
  dsimp only [deltaC] at rf
  rw [cyPassL4_defeq, ← cyTailL4_eq, ← cyOneCleanL4_eq, ← deltaBL4_eq] at rf
  have hcy_le : 25 + 35 + (30 + (1 + (rem1 - rem1_out)) * cyOne +
        if rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 then 0 else deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3) ≤
      140 + (1 + (rem1 - rem1_out)) * cyOne +
        if rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 then 0 else deltaBL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 :=
    cy_clean_gen_le
  exact ⟨sf, Rf, MUf, Df, rem1_out, hrem_le, hpow1_out, ((r_disp.thenDo r_push).thenDo rf).mono hcy_le hcy_le,
    hpcf, hregsf, hstf, hstkf, ((MemExcept.of_mem_eq hm9 _).trans hmem_p_sr).trans hmemf,
    hlatf, hinvf, hsnap.of_step hplof hphif hltf hgef, hplof, hphif, hltf, hgef, hgsf, hrowsf, hdt_all, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩


end HermiteSVP.Gen
