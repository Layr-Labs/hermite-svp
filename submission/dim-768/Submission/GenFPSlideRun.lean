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

theorem run_fp_slide_run {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    (certs : FenchelCerts144)
    (hCg_pow143 : p.alpha ^ 143 ≤ p.C_gap)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 5 → SDBoundaries} {s : State}
    (hq2 : 2 ≤ stop - base) (hqMax : stop - base ≤ 124) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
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
      else cySlideTopL4 k maxSwaps BuP BuD nodeCapLLL21 certs.nc1 certs.nc2 certs.nc3 certs.nc4_of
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
        · obtain ⟨sf, Rf, rf, rest⟩ := run_fp_slide_run_top_L4 dlay p B0 hA certs hCg_pow143 R MU D h21 h42 h68 h98 hqMax hstop hret hlat hinv hgsR hrowsR hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
          exact ⟨sf, Rf, by dsimp only [cy]; rw [if_neg h21, if_neg h42, if_neg h68, if_neg h98]; exact rf, rest⟩

end HermiteSVP.Gen
