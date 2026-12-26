import Submission.GenFPSlideRunCore
import Submission.FPSlideDualCertsAll137

/-!
# Verified 3-Level Recursive `FP-SlideDual-137` Coroutine (`GenFPSlideRun`)

Instantiates the generic frame engine (`GenFPSlideRunCore`) at all 3 recursion levels
(`21 → 42 → 84 → 137`) with 3-way child cycle splitting (`cyLoopSplit3`), sharp Reverse
Minkowski pure-LLL `nodeCapLLL19/20/21` bounds, and `mCap`-scoped fuel (`stop ≤ mCap`).
-/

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
open HermiteSVP.Gen.FPSlideDualCerts21 HermiteSVP.Gen.FPSlideDualCerts42A HermiteSVP.Gen.FPSlideDualCertsAll137

-- =====================================================================
-- 1. 3-Level Cycle Bounds (`cySlideLvl1_sp2` .. `cySlideLvl3`)
-- =====================================================================

/-- Level-1 at `sp = 2` (`22 ≤ s ≤ maxS ≤ 42`, `b1 = 21`, `q1 = 19`, `q2 = 20`, `rep = 1`, `kap = 953`). -/
def cySlideLvl1_sp2 (k maxS maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k maxS 21 19 20 maxSwaps BuP BuD fuel1 fuel3
    (cySlideLvl0 k 19 maxSwaps BuP BuD fuel1 nodeCapLLL19 1)
    (cySlideLvl0 k 20 maxSwaps BuP BuD fuel1 nodeCapLLL20 1)
    (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
    nodeCapP3_L1 nodeCap21 1

/-- Level-1 at `sp = 1` (`22 ≤ s ≤ 42`, `b1 = 21`, `q1 = 19`, `q2 = 20`, `rep = 1`, `finalKap = 992`). -/
def cySlideLvl1_sp1 (k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k 42 21 19 20 maxSwaps BuP BuD fuel1_992 fuel3
    (cySlideLvl0 k 19 maxSwaps BuP BuD fuel1 nodeCapLLL19 1)
    (cySlideLvl0 k 20 maxSwaps BuP BuD fuel1 nodeCapLLL20 1)
    (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
    nodeCapP3_L1 nodeCap21 1

/-- Level-1 at `sp = 0` (`22 ≤ s ≤ 42`, `b1 = 21`, `q1 = 19`, `q2 = 20`, `rep = 0`). -/
def cySlideLvl1_sp0 (k maxSwaps BuP BuD fuel1_992 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k 42 21 19 20 maxSwaps BuP BuD fuel1_992 fuel3_992
    (cySlideLvl0 k 19 maxSwaps BuP BuD fuel1_992 nodeCapLLL19 1)
    (cySlideLvl0 k 20 maxSwaps BuP BuD fuel1_992 nodeCapLLL20 1)
    (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1_992 nodeCapLLL21 1)
    nodeCapP3_L1 nodeCap21 0

/-- Level-2 at `sp = 1` (`43 ≤ s ≤ maxS ≤ 84`, `b1 = 42`, `q1 = 21`, `q2 = 41`, `rep = 1`, `finalKap = 992`). -/
def cySlideLvl2_sp1 (k maxS maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k maxS 42 21 41 maxSwaps BuP BuD fuel1_992 fuel3
    (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1)
    (cySlideLvl1_sp2 k 41 maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
    (cySlideLvl1_sp2 k 42 maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
    nodeCapP3_L2 nodeCap42_137 1

/-- Level-2 at `sp = 0` (`43 ≤ s ≤ 84`, `b1 = 42`, `q1 = 21`, `q2 = 41`, `rep = 0`). -/
def cySlideLvl2_sp0 (k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k 84 42 21 41 maxSwaps BuP BuD fuel1_992 fuel3_992
    (cySlideLvl0 k 21 maxSwaps BuP BuD fuel1_992 nodeCapLLL21 1)
    (cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
    (cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
    nodeCapP3_L2 nodeCap42_137 0

/-- Level-3 at `sp = 0` (`85 ≤ s ≤ 137`, `b1 = 84`, `q1 = 42`, `q2 = 63`, `rep = 0`). -/
def cySlideLvl3 (k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 : Nat) : Nat :=
  cySDFrame k 137 84 42 63 maxSwaps BuP BuD fuel1_992 fuel3_992
    (cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
    (cySlideLvl2_sp1 k 63 maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
    (cySlideLvl2_sp1 k 84 maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
    nodeCapP3_L3 nodeCap84_137 0

theorem cySlideLvl0_le_lvl1_sp1 (k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 : Nat) :
    cySlideLvl0 k 21 maxSwaps BuP BuD fuel1_992 nodeCapLLL21 1 ≤
      cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 := by
  unfold cySlideLvl1_sp1 cySDFrame cySDPass cySlideLvl0 cyDirectRun
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hstep : 1 * (40 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21) ≤
      (fuel1 + 1) * (40 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21) :=
    Nat.mul_le_mul_right _ (by omega)
  let c19 := 10 + (60 + (fuel1 + 1) * (40 + cyDirectStep k 19 maxSwaps BuP BuD nodeCapLLL19))
  let c20 := 10 + (60 + (fuel1 + 1) * (40 + cyDirectStep k 20 maxSwaps BuP BuD nodeCapLLL20))
  let c21 := 10 + (60 + (fuel1 + 1) * (40 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21))
  let pass := 220 + (75 + c21) + cyLoopSplit3 (42 - 1 - 21) 19 20 c19 c20 c21 +
    cyLoopSplit3 (21 - 1) 19 20 c19 c20 c21 + cyDirectStep k 42 maxSwaps BuP BuD nodeCapP3_L1
  have hinner : 40 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21 ≤ (fuel3 + 1) * pass := by
    have h1 : 1 * (40 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21) ≤ (fuel3 + 1) * pass :=
      Nat.mul_le_mul (by omega) (by dsimp [pass, c21]; omega)
    omega
  have houter := Nat.mul_le_mul_left (fuel1_992 + 1)
    (show 40 + cyDirectStep k 21 maxSwaps BuP BuD nodeCapLLL21 ≤
      40 + (fuel3 + 1) * pass + cySDTail k 42 maxSwaps BuP BuD nodeCap21 by omega)
  dsimp [pass, c19, c20, c21] at houter
  simp only [show 42 - 1 - 21 = 20 by decide, show 21 - 1 = 20 by decide] at houter ⊢
  omega

private theorem cyDirectRun_mono_fuel {k q maxSwaps BuP BuD f₁ f₂ nc rep : Nat} (hf : f₁ ≤ f₂) :
    cyDirectRun k q maxSwaps BuP BuD f₁ nc rep ≤ cyDirectRun k q maxSwaps BuP BuD f₂ nc rep := by
  unfold cyDirectRun
  split_ifs
  · exact le_rfl
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right hf 1)) 60

-- =====================================================================
-- 2. Level-0 .. Level-3 Verified `run_fp_slide_run`
-- =====================================================================

/-- **Level-0 `run_fp_slide_run_lvl0`** (`2 ≤ stop - base ≤ qMax ≤ 21`, `sp ≤ 3`, `rep ∈ {0, 1}`). -/
theorem run_fp_slide_run_lvl0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop rep ret sp qMax kap dropNum fuel nc : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hrep_kap : rep = 0 → kap = 992)
    (hq2 : 2 ≤ stop - base) (hqMax : stop - base ≤ qMax) (hqMax21 : qMax ≤ 21) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hdrop_ge : 954 ≤ dropNum) (hkap_drop : kap + 1 ≤ dropNum)
    (hfuel_le : (if kap = 512 then fuel1_512 else if kap = 953 then fuel1 else fuel1_992) ≤ fuel)
    (hnc_le : (if stop - base ≤ 19 then nodeCapLLL19 else if stop - base ≤ 20 then nodeCapLLL20 else nodeCapLLL21) ≤ nc)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s)
    (hkap : SDThresh dlay sp mode (stop - base) kap s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cy := cySlideLvl0 k qMax maxSwaps BuP BuD fuel nc rep
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf cy cy ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay dropNum 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP (10 * kap - 1) 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP (10 * kap - 1) 10000 Rf base stop)) ∧
      (rep = 0 → mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cy
  have hq21 : stop - base ≤ 21 := by omega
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
  obtain ⟨sf, _passed, Rf, MUf, Df, rf, hpcf, _hx10f, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, _hclp, _hpassp, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_fp_direct_run dlay p B0 hA R MU D hmode hrep hrep_kap hq2 (by omega) hstop hstop_mCap hret le_rfl hdisj hdrop_ge (Or.inl hkap_drop) hlat hinv hpc3
      ((hk3 .x1 (by decide) (by decide)).trans hra) ((hk3 .x10 (by decide) (by decide)).trans hx10)
      ((hk3 .x11 (by decide) (by decide)).trans hx11) ((hk3 .x12 (by decide) (by decide)).trans hx12)
      ((hk3 .x13 (by decide) (by decide)).trans hx13) hregs3
      (sdStatic_of_mem_eq hst hm3_s) (hasSDStack_of_mem_eq hstk hm3_s)
      (hkap.of_rdW_eq (rdW_of_mem_eq hm3_s _) (rdW_of_mem_eq hm3_s _) (rdW_of_mem_eq hm3_s _))
      (fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi hij)
  have hrun := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf
  have hcy_le : 1 + 1 + 1 + cyDirectRun k (stop - base) maxSwaps BuP BuD
      (if kap = 512 then fuel1_512 else if kap = 953 then fuel1 else fuel1_992)
      (if stop - base ≤ 19 then nodeCapLLL19 else if stop - base ≤ 20 then nodeCapLLL20 else if stop - base ≤ 21 then nodeCapLLL21 else nodeCapLLL22) rep ≤ cy := by
    simp only [cy, hq21, ↓reduceIte, cySlideLvl0]
    have h1 := cyDirectRun_mono_fuel (k := k) (q := stop - base) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD)
      (nc := if stop - base ≤ 19 then nodeCapLLL19 else if stop - base ≤ 20 then nodeCapLLL20 else nodeCapLLL21) (rep := rep) hfuel_le
    have h2 := cyDirectRun_mono_q_nc (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (fuel1 := fuel) (rep := rep) hqMax hnc_le
    omega
  exact ⟨sf, Rf, MUf, Df, hrun.mono hcy_le hcy_le,
    hpcf, hregsf, hstf, hstkf, ((MemExcept.of_mem_eq hm3_s _).trans hmemf).mono fun _ => directRunMod_to_slideRunMod dlay,
    hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm3_s _) hdtf,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

/-- **Level-1 at `sp = 2`** (`22 ≤ stop - base ≤ maxS ≤ 42`, `rep = 1`, `childKap = 953`, `finalKap = 953`). -/
theorem run_fp_slide_run_lvl1_sp2 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop maxS ret : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1)
    (hs22 : 22 ≤ stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS42 : maxS ≤ 42)
    (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop 2 frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 1)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 2 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cySlideLvl1_sp2 k maxS maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
        (cySlideLvl1_sp2 k maxS maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 2 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 2) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 954 1000 2 frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧
      (mode = 1 → DualCleanFP 9529 10000 Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hs42 : stop - base ≤ 42 := by omega
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
    run_sd_dispatch_ge22 dlay hmode hs22 (by omega) hstop hpc hx10 hx11 hx12 hregs
  let cyS := cySlideLvl0 k 19 maxSwaps BuP BuD fuel1 nodeCapLLL19 1
  let cyM := cySlideLvl0 k 20 maxSwaps BuP BuD fuel1 nodeCapLLL20 1
  let cyL := cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1
  have hchild0 : ChildRunner dlay p B0 mCap mode 21 2 19 20 cyS cyM cyL 954 9529 := by
    intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm _ hq2 hq21 hst_c hst_mC hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s _ _ hb1_2 hBc hDc hMUc
    have hkap_c : SDThresh dlay 3 cmode (cstop - ca) 953 s_c :=
      Or.inr (Or.inr ⟨rfl, le_rfl, 21, hq21, by decide, hb1_2 rfl⟩)
    by_cases hq19 : cstop - ca ≤ 19
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 19) (kap := 953) (dropNum := 954) (fuel := fuel1) (nc := nodeCapLLL19)
          hm (Or.inr rfl) (fun h => by omega) hq2 hq19 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
          (by simp) (by simp [hq19]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
        hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
    · by_cases hq20 : cstop - ca ≤ 20
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 20) (kap := 953) (dropNum := 954) (fuel := fuel1) (nc := nodeCapLLL20)
            hm (Or.inr rfl) (fun h => by omega) hq2 hq20 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
            (by simp) (by simp [hq19, hq20]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, hq20, ↓reduceIte, cyM] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
          hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 21) (kap := 953) (dropNum := 954) (fuel := fuel1) (nc := nodeCapLLL21)
            hm (Or.inr rfl) (fun h => by omega) hq2 hq21 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
            (by simp) (by simp [hq19, hq20]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, hq20, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
          hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
  have hcert21 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 21 < s → s ≤ maxS → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfileU s 21 41 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCap21 gsRatio ∧ (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr =>
    let ⟨⟨ch, hub, _, hc, hf0⟩, h67⟩ := fpCertProvider21_137.provide s g h1 (by omega) hp (hpr.to106 (by decide))
    ⟨chernoffProfileProvider_of_unclamped ⟨ch, hub, hc, hf0⟩, fun j hj => (gsLoBound_le_67 s).trans (h67 j hj)⟩
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
    run_sd_push_and_frame dlay p B0 hA R MU D (sp := 2) (b1 := 21) (pbCap := 41) (maxS := maxS) (q1 := 19) (q2 := 20)
      (nodeCapP3 := nodeCapP3_L1) (nodeCapFinal := nodeCap21)
      (dropIn := 954) (dropOut := 954) (fuelOut := fuel1) (fuelIn := fuel3)
      (childCleanNum := 9529) (childSLK := 809523) (p3Kap := 953) (p3CleanNum := 9529)
      (finalKap := 953) (finalCleanNum := 9529)
      (by decide) hmode (fun h => by omega) (Or.inr rfl) (fun h => by omega) (fun _ => by decide) (fun h => by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hs_hi (by omega) (by unfold FP_MAX_Q; omega) hstop hstop_mCap hret
      (by decide) (by decide) (by decide) rfl
      ⟨fun h => by omega, fun _ => rfl⟩ ⟨fun h => by omega, fun _ => rfl⟩
      (by decide) rfl rfl (by decide) (by decide)
      (fun _ m hmC hm => hA.hfuel1 R MU D hlat hinv m hmC hm)
      (fun R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3 => hA.hfuel3 R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3)
      (by decide) (by decide) log_10000_div_9529_le
      (by rw [show pbSlackOf 809523 = 809523 by decide]; exact log_10000_div_9529_le)
      hcert21
      (fun q g hq2p hqle hpos hg0 hge hdu =>
        let ⟨⟨ch, hub, hc, hf0⟩, hlo⟩ := p3_dualHKZ_prof_L1 hq2p (by simp at hqle; omega) hpos hg0 hge hdu
        ⟨⟨ChernoffProfile.toRM ch, hub, hc, hf0⟩, hlo⟩)
      hdisj hchild0 hlat hinv hpc1
      ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (by simpa [hs42] using hx30_1) (by simpa [hs42] using hx31_1)
      hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
  have hcy_le : 18 + (cySDFrame k maxS 21 19 20 maxSwaps BuP BuD fuel1 fuel3 cyS cyM cyL nodeCapP3_L1 nodeCap21 1 - 25) ≤
      cySlideLvl1_sp2 k maxS maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 := by
    unfold cySlideLvl1_sp2 cySDFrame; dsimp only [cyS, cyM, cyL]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm1 _) hdtf,
    hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩

/-- **Level-1 at `sp = 1`** (`22 ≤ stop - base ≤ 42`, `rep = 1`, `childKap = 953`, `finalKap = 992`). -/
theorem run_fp_slide_run_lvl1_sp1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop ret : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1)
    (hs22 : 22 ≤ stop - base) (hs42 : stop - base ≤ 42) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop 1 frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 1)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 1 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
        (cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 1) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 993 1000 1 frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (mode = 0 → PrimalCleanFP 9919 10000 Rf base stop) ∧
      (mode = 1 → DualCleanFP 9919 10000 Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
    run_sd_dispatch_ge22 dlay hmode hs22 (by omega) hstop hpc hx10 hx11 hx12 hregs
  let cyS := cySlideLvl0 k 19 maxSwaps BuP BuD fuel1 nodeCapLLL19 1
  let cyM := cySlideLvl0 k 20 maxSwaps BuP BuD fuel1 nodeCapLLL20 1
  let cyL := cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1
  have hchild0 : ChildRunner dlay p B0 mCap mode 21 1 19 20 cyS cyM cyL 954 9529 := by
    intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm _ hq2 hq21 hst_c hst_mC hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s _ hb1_1 _ hBc hDc hMUc
    have hkap_c : SDThresh dlay 2 cmode (cstop - ca) 953 s_c :=
      Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, 21, hq21, by decide, hb1_1 rfl⟩)⟩)
    by_cases hq19 : cstop - ca ≤ 19
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 19) (kap := 953) (dropNum := 954) (fuel := fuel1) (nc := nodeCapLLL19)
          hm (Or.inr rfl) (fun h => by omega) hq2 hq19 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
          (by simp) (by simp [hq19]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
        hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
    · by_cases hq20 : cstop - ca ≤ 20
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 20) (kap := 953) (dropNum := 954) (fuel := fuel1) (nc := nodeCapLLL20)
            hm (Or.inr rfl) (fun h => by omega) hq2 hq20 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
            (by simp) (by simp [hq19, hq20]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, hq20, ↓reduceIte, cyM] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
          hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 21) (kap := 953) (dropNum := 954) (fuel := fuel1) (nc := nodeCapLLL21)
            hm (Or.inr rfl) (fun h => by omega) hq2 hq21 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
            (by simp) (by simp [hq19, hq20]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, hq20, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
          hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
  have hcert21 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 21 < s → s ≤ 42 → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfileU s 21 41 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCap21 gsRatio ∧ (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr =>
    let ⟨⟨ch, hub, _, hc, hf0⟩, h67⟩ := fpCertProvider21_137.provide s g h1 h2 hp (hpr.to106 (by decide))
    ⟨chernoffProfileProvider_of_unclamped ⟨ch, hub, hc, hf0⟩, fun j hj => (gsLoBound_le_67 s).trans (h67 j hj)⟩
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
    run_sd_push_and_frame dlay p B0 hA R MU D (sp := 1) (b1 := 21) (pbCap := 41) (maxS := 42) (q1 := 19) (q2 := 20)
      (nodeCapP3 := nodeCapP3_L1) (nodeCapFinal := nodeCap21)
      (dropIn := 954) (dropOut := 993) (fuelOut := fuel1_992) (fuelIn := fuel3)
      (childCleanNum := 9529) (childSLK := 809523) (p3Kap := 953) (p3CleanNum := 9529)
      (finalKap := 992) (finalCleanNum := 9919)
      (by decide) hmode (fun h => by omega) (Or.inr rfl) (fun h => by omega) (fun _ => by decide) (fun h => by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hs42 (by decide) (by decide) hstop hstop_mCap hret
      (by decide) (by decide) (by decide) rfl
      ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩
      (by decide) rfl rfl (by decide) (by decide)
      (fun _ m hmC hm => hA.hfuel1_992 R MU D hlat hinv m hmC hm)
      (fun R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3 => hA.hfuel3 R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3)
      (by decide) (by decide) log_10000_div_9529_le
      (by rw [show pbSlackOf 809523 = 809523 by decide]; exact log_10000_div_9529_le)
      hcert21
      (fun q g hq2p hqle hpos hg0 hge hdu =>
        let ⟨⟨ch, hub, hc, hf0⟩, hlo⟩ := p3_dualHKZ_prof_L1 hq2p (by simp at hqle; omega) hpos hg0 hge hdu
        ⟨⟨ChernoffProfile.toRM ch, hub, hc, hf0⟩, hlo⟩)
      hdisj hchild0 hlat hinv hpc1
      ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (by simpa [hs42] using hx30_1) (by simpa [hs42] using hx31_1)
      hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
  have hcy_le : 18 + (cySDFrame k 42 21 19 20 maxSwaps BuP BuD fuel1_992 fuel3 cyS cyM cyL nodeCapP3_L1 nodeCap21 1 - 25) ≤
      cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 := by
    unfold cySlideLvl1_sp1 cySDFrame; dsimp only [cyS, cyM, cyL]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm1 _) hdtf,
    hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩

/-- **Level-1 at `sp = 0`** (`22 ≤ stop - base ≤ 42`, `mode = 0`, `rep = 0`). -/
theorem run_fp_slide_run_lvl1_sp0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (hfuel1_le : fuel1 ≤ fuel1_992)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hs22 : 22 ≤ stop - base) (hs42 : stop - base ≤ 42) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint 0 base stop 0 frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 0)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 0 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cySlideLvl1_sp0 k maxSwaps BuP BuD fuel1_992 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
        (cySlideLvl1_sp0 k maxSwaps BuP BuD fuel1_992 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 0) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      PrimalBlockCE R Rf base stop ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
    run_sd_dispatch_ge22 dlay (Or.inl rfl) hs22 (by omega) hstop hpc hx10 hx11 hx12 hregs
  let cyS := cySlideLvl0 k 19 maxSwaps BuP BuD fuel1_992 nodeCapLLL19 1
  let cyM := cySlideLvl0 k 20 maxSwaps BuP BuD fuel1_992 nodeCapLLL20 1
  let cyL := cySlideLvl0 k 21 maxSwaps BuP BuD fuel1_992 nodeCapLLL21 1
  have hchild0 : ChildRunner dlay p B0 mCap 0 21 0 19 20 cyS cyM cyL 993 9529 := by
    intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm _ hq2 hq21 hst_c hst_mC hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hb1_0 _ _ hBc hDc hMUc
    rcases hm with rfl | rfl
    · have hkap_c : SDThresh dlay 1 0 (cstop - ca) 953 s_c :=
        Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, 21, hq21, by decide, hb1_0 rfl⟩⟩)
      by_cases hq19 : cstop - ca ≤ 19
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 19) (kap := 953) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL19)
            (Or.inl rfl) (Or.inr rfl) (fun h => by omega) hq2 hq19 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
            (by simpa using hfuel1_le) (by simp [hq19]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
          hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
      · by_cases hq20 : cstop - ca ≤ 20
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 20) (kap := 953) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL20)
              (Or.inl rfl) (Or.inr rfl) (fun h => by omega) hq2 hq20 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
              (by simpa using hfuel1_le) (by simp [hq19, hq20]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, hq20, ↓reduceIte, cyM] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
            hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 21) (kap := 953) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL21)
              (Or.inl rfl) (Or.inr rfl) (fun h => by omega) hq2 hq21 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
              (by simpa using hfuel1_le) (by simp [hq19, hq20]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, hq20, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
            hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
    · have hkap_c : SDThresh dlay 1 1 (cstop - ca) 992 s_c :=
        Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inl (by decide)⟩)⟩
      by_cases hq19 : cstop - ca ≤ 19
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 19) (kap := 992) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL19)
            (Or.inr rfl) (Or.inr rfl) (fun h => by omega) hq2 hq19 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
            (by simp) (by simp [hq19]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
          hlatf, hinvf, hdtf, hsodf, hbDf, fun h => by omega, fun _ => dualCleanFP_mono_num (by decide) ((hclf rfl).2 rfl), hBf, hDf, hMUf⟩
      · by_cases hq20 : cstop - ca ≤ 20
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 20) (kap := 992) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL20)
              (Or.inr rfl) (Or.inr rfl) (fun h => by omega) hq2 hq20 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
              (by simp) (by simp [hq19, hq20]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, hq20, ↓reduceIte, cyM] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
            hlatf, hinvf, hdtf, hsodf, hbDf, fun h => by omega, fun _ => dualCleanFP_mono_num (by decide) ((hclf rfl).2 rfl), hBf, hDf, hMUf⟩
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 21) (kap := 992) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL21)
              (Or.inr rfl) (Or.inr rfl) (fun h => by omega) hq2 hq21 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
              (by simp) (by simp [hq19, hq20]) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, by simpa only [hq19, hq20, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
            hlatf, hinvf, hdtf, hsodf, hbDf, fun h => by omega, fun _ => dualCleanFP_mono_num (by decide) ((hclf rfl).2 rfl), hBf, hDf, hMUf⟩
  have hcert21 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 21 < s → s ≤ 42 → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfileU s 21 41 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCap21 gsRatio ∧ (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr =>
    let ⟨⟨ch, hub, _, hc, hf0⟩, h67⟩ := fpCertProvider21_137.provide s g h1 h2 hp (hpr.to106 (by decide))
    ⟨chernoffProfileProvider_of_unclamped ⟨ch, hub, hc, hf0⟩, fun j hj => (gsLoBound_le_67 s).trans (h67 j hj)⟩
  have htrim_ce1 : (0 : Nat) = 0 → checkTrimCE 9529 21 (stop - base) = true := fun _ => by
    have h := List.all_eq_true.mp trim_ce_ok.1 (stop - base - 22) (List.mem_range.mpr (by omega))
    simpa [show 22 + (stop - base - 22) = stop - base by omega] using h
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
    run_sd_push_and_frame dlay p B0 hA R MU D (sp := 0) (b1 := 21) (pbCap := 41) (maxS := 42) (q1 := 19) (q2 := 20)
      (nodeCapP3 := nodeCapP3_L1) (nodeCapFinal := nodeCap21)
      (dropIn := 993) (dropOut := 993) (fuelOut := fuel1_992) (fuelIn := fuel3_992)
      (childCleanNum := 9529) (childSLK := 809523) (p3Kap := 953) (p3CleanNum := 9529)
      (finalKap := 992) (finalCleanNum := 9919)
      (by decide) (Or.inl rfl) (fun _ => rfl) (Or.inl rfl) (fun _ => rfl) (fun h => by omega) htrim_ce1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hs42 (by decide) (by decide) hstop hstop_mCap hret
      (by decide) (by decide) (by decide) rfl
      ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩
      (by decide) rfl rfl (by decide) (by decide)
      (fun h => by omega)
      (fun R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3 => hA.hfuel3_992 R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3)
      (by decide) (by decide) log_10000_div_9529_le
      (by rw [show pbSlackOf 809523 = 809523 by decide]; exact log_10000_div_9529_le)
      hcert21
      (fun q g hq2p hqle hpos hg0 hge hdu =>
        let ⟨⟨ch, hub, hc, hf0⟩, hlo⟩ := p3_dualHKZ_prof_L1 hq2p (by simp at hqle; omega) hpos hg0 hge hdu
        ⟨⟨ChernoffProfile.toRM ch, hub, hc, hf0⟩, hlo⟩)
      hdisj hchild0 hlat hinv hpc1
      ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (by simpa [hs42] using hx30_1) (by simpa [hs42] using hx31_1)
      hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
  have hcy_le : 18 + (cySDFrame k 42 21 19 20 maxSwaps BuP BuD fuel1_992 fuel3_992 cyS cyM cyL nodeCapP3_L1 nodeCap21 0 - 25) ≤
      cySlideLvl1_sp0 k maxSwaps BuP BuD fuel1_992 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 := by
    unfold cySlideLvl1_sp0 cySDFrame; dsimp only [cyS, cyM, cyL]; simp only [↓reduceIte]; omega
  exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hlatf, hinvf, hbDf, hcef rfl rfl, hBf, hDf, hMUf⟩

/-- **Level-2 at `sp = 1`** (`43 ≤ stop - base ≤ maxS ≤ 84`, `rep = 1`, `childKap = 953`, `finalKap = 992`). -/
theorem run_fp_slide_run_lvl2_sp1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (hnc19_le : nodeCapLLL19 ≤ nodeCapLLL20) (hnc20_le : nodeCapLLL20 ≤ nodeCapLLL21)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop maxS ret : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1)
    (hs43 : 43 ≤ stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS84 : maxS ≤ 84)
    (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop 1 frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 1)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 1 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cySlideLvl2_sp1 k maxS maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
        (cySlideLvl2_sp1 k maxS maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 1) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 993 1000 1 frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (mode = 0 → PrimalCleanFP 9919 10000 Rf base stop) ∧
      (mode = 1 → DualCleanFP 9919 10000 Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hs84 : stop - base ≤ 84 := by omega
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
    run_sd_dispatch_ge22 dlay hmode (by omega) (by omega) hstop hpc hx10 hx11 hx12 hregs
  let cyS := cySlideLvl0 k 21 maxSwaps BuP BuD fuel1 nodeCapLLL21 1
  let cyM := cySlideLvl1_sp2 k 41 maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
  let cyL := cySlideLvl1_sp2 k 42 maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
  have hchild1 : ChildRunner dlay p B0 mCap mode 42 1 21 41 cyS cyM cyL 954 9529 := by
    intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm _ hq2c hq42c hst_c hst_mC hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s _ hb1_1 _ hBc hDc hMUc
    by_cases hc21 : cstop - ca ≤ 21
    · have hkap_c : SDThresh dlay 2 cmode (cstop - ca) 953 s_c :=
        Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, 42, by omega, by decide, hb1_1 rfl⟩)⟩)
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 21) (kap := 953) (dropNum := 954) (fuel := fuel1) (nc := nodeCapLLL21)
          hm (Or.inr rfl) (fun h => by omega) hq2c hc21 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
          (by simp) (by split_ifs <;> omega) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, by simpa only [hc21, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
        hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
    · by_cases hc41 : cstop - ca ≤ 41
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl1_sp2 dlay p B0 hA Rc MUc Dc (maxS := 41) hm (by omega) hc41 (by decide) hst_c hst_mC hret_c hdisj_c hlat_c hinv_c
            hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, by simpa only [hc21, hc41, ↓reduceIte, cyM] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
          hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl1_sp2 dlay p B0 hA Rc MUc Dc (maxS := 42) hm (by omega) hq42c (by decide) hst_c hst_mC hret_c hdisj_c hlat_c hinv_c
            hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
        exact ⟨sf, Rf, MUf, Df, by simpa only [hc21, hc41, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
          hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩
  have hcert42 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 42 < s → s ≤ maxS → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfileU s 42 83 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCap42_137 gsRatio ∧ (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr => by
    by_cases hs76 : s ≤ 76
    · have hpr106 := hpr.to106 (by decide)
      have hpr75 : SlideDualProfile106 s 42 75 6059441 809523 (fun j => Real.log (g j)) :=
        ⟨hpr106.hβ, hpr106.hβ106, by decide, by decide, hpr106.hs_lo, hpr106.hs_hi, hpr106.hd0, hpr106.hlll, hpr106.htrim,
          hpr106.hp0, fun m hm1 hm2 => hpr106.hpb m hm1 (by omega), hpr106.hdual⟩
      obtain ⟨⟨ch, hub, _, hc, hf0⟩, h67⟩ := fpCertProvider42_lo_137.provide s g h1 hs76 hp hpr75
      exact ⟨chernoffProfileProvider_of_unclamped ⟨ch, hub, hc, hf0⟩,
        fun j hj => (gsLoBound_le_67 s).trans (h67 j hj)⟩
    · exact chernoffProvider137_of_profileU (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)) h1 (by omega) hp hpr
        (fun g' hg' hpr' =>
          let ⟨hch, h122⟩ := fpCertProvider42_hi_137 s g' (by omega) (by omega) hg' hpr'
          ⟨hch, fun j hj => by unfold gsLoBound; rw [if_neg hs76]; exact h122 j hj⟩)
  have hnot42 : ¬ stop - base ≤ 42 := by omega
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
    run_sd_push_and_frame dlay p B0 hA R MU D (sp := 1) (b1 := 42) (pbCap := 83) (maxS := maxS) (q1 := 21) (q2 := 41)
      (nodeCapP3 := nodeCapP3_L2) (nodeCapFinal := nodeCap42_137)
      (dropIn := 954) (dropOut := 993) (fuelOut := fuel1_992) (fuelIn := fuel3)
      (childCleanNum := 9529) (childSLK := 809523) (p3Kap := 953) (p3CleanNum := 9529)
      (finalKap := 992) (finalCleanNum := 9919)
      (by decide) hmode (fun h => by omega) (Or.inr rfl) (fun h => by omega) (fun _ => by decide) (fun h => by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hs_hi (by omega) (by unfold FP_MAX_Q; omega) hstop hstop_mCap hret
      (by decide) (by decide) (by decide) rfl
      ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩
      (by decide) rfl rfl (by decide) (by decide)
      (fun _ m hmC hm => hA.hfuel1_992 R MU D hlat hinv m hmC hm)
      (fun R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3 => hA.hfuel3 R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3)
      (by decide) (by decide) log_10000_div_9529_le
      (by rw [show pbSlackOf 809523 = 809523 by decide]; exact log_10000_div_9529_le)
      hcert42
      (fun q g hq2p hqle hpos hg0 hge hdu =>
        let ⟨⟨ch, hub, hc, hf0⟩, hlo⟩ := p3_dualHKZ_prof_L2 hq2p (by simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide] at hqle; omega) hpos hg0 hge hdu
        ⟨⟨ChernoffProfile.toRM ch, hub, hc, hf0⟩, hlo⟩)
      hdisj hchild1 hlat hinv hpc1
      ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (by simpa [hnot42, hs84] using hx30_1) (by simpa [hnot42, hs84] using hx31_1)
      hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
  have hcy_le : 18 + (cySDFrame k maxS 42 21 41 maxSwaps BuP BuD fuel1_992 fuel3 cyS cyM cyL nodeCapP3_L2 nodeCap42_137 1 - 25) ≤
      cySlideLvl2_sp1 k maxS maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 := by
    unfold cySlideLvl2_sp1 cySDFrame; dsimp only [cyS, cyM, cyL]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm1 _) hdtf,
    hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩

/-- **Level-2 at `sp = 0`** (`43 ≤ stop - base ≤ 84`, `mode = 0`, `rep = 0`). -/
theorem run_fp_slide_run_lvl2_sp0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (hnc19_le : nodeCapLLL19 ≤ nodeCapLLL20) (hnc20_le : nodeCapLLL20 ≤ nodeCapLLL21)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hs43 : 43 ≤ stop - base) (hs84 : stop - base ≤ 84) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint 0 base stop 0 frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 0)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 0 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cySlideLvl2_sp0 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21)
        (cySlideLvl2_sp0 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 0) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      PrimalBlockCE R Rf base stop ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
    run_sd_dispatch_ge22 dlay (Or.inl rfl) (by omega) (by omega) hstop hpc hx10 hx11 hx12 hregs
  let cyS := cySlideLvl0 k 21 maxSwaps BuP BuD fuel1_992 nodeCapLLL21 1
  let cyL := cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
  have hchild1 : ChildRunner dlay p B0 mCap 0 42 0 21 41 cyS cyL cyL 993 9529 := by
    intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm hcm_sz hq2c hq42c hst_c hst_mC hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s _ _ _ hBc hDc hMUc
    by_cases hc21 : cstop - ca ≤ 21
    · have hcm1 : cmode = 1 := by rcases hm with rfl | rfl; exfalso; have := hcm_sz rfl; omega; rfl
      subst hcm1
      have hkap_c : SDThresh dlay 1 1 (cstop - ca) 992 s_c :=
        Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inl (by decide)⟩)⟩
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 21) (kap := 992) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL21)
          (Or.inr rfl) (Or.inr rfl) (fun h => by omega) hq2c hc21 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
          (by simp) (by split_ifs <;> omega) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, by simpa only [hc21, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
        hlatf, hinvf, hdtf, hsodf, hbDf, fun h => by omega, fun _ => dualCleanFP_mono_num (by decide) ((hclf rfl).2 rfl), hBf, hDf, hMUf⟩
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl1_sp1 dlay p B0 hA Rc MUc Dc hm (by omega) hq42c hst_c hst_mC hret_c hdisj_c hlat_c hinv_c
          hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
      exact ⟨sf, Rf, MUf, Df, by simpa only [hc21, ite_self, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
        hlatf, hinvf, hdtf, hsodf, hbDf,
        fun h => primalCleanFP_mono_num hinvf.hdet (by decide) (hcl0 h),
        fun h => dualCleanFP_mono_num (by decide) (hcl1 h), hBf, hDf, hMUf⟩
  have hcert42 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 42 < s → s ≤ 84 → (∀ u < s, 0 < gsRatio u) →
      SlideDualProfileU s 42 83 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s nodeCap42_137 gsRatio ∧ (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr => by
    by_cases hs76 : s ≤ 76
    · have hpr106 := hpr.to106 (by decide)
      have hpr75 : SlideDualProfile106 s 42 75 6059441 809523 (fun j => Real.log (g j)) :=
        ⟨hpr106.hβ, hpr106.hβ106, by decide, by decide, hpr106.hs_lo, hpr106.hs_hi, hpr106.hd0, hpr106.hlll, hpr106.htrim,
          hpr106.hp0, fun m hm1 hm2 => hpr106.hpb m hm1 (by omega), hpr106.hdual⟩
      obtain ⟨⟨ch, hub, _, hc, hf0⟩, h67⟩ := fpCertProvider42_lo_137.provide s g h1 hs76 hp hpr75
      exact ⟨chernoffProfileProvider_of_unclamped ⟨ch, hub, hc, hf0⟩,
        fun j hj => (gsLoBound_le_67 s).trans (h67 j hj)⟩
    · exact chernoffProvider137_of_profileU (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, h2⟩)) h1 (by omega) hp hpr
        (fun g' hg' hpr' =>
          let ⟨hch, h122⟩ := fpCertProvider42_hi_137 s g' (by omega) h2 hg' hpr'
          ⟨hch, fun j hj => by unfold gsLoBound; rw [if_neg hs76]; exact h122 j hj⟩)
  have hnot42 : ¬ stop - base ≤ 42 := by omega
  have htrim_ce2 : (0 : Nat) = 0 → checkTrimCE 9529 42 (stop - base) = true := fun _ => by
    have h := List.all_eq_true.mp trim_ce_ok.2.1 (stop - base - 43) (List.mem_range.mpr (by omega))
    simpa [show 43 + (stop - base - 43) = stop - base by omega] using h
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
    run_sd_push_and_frame dlay p B0 hA R MU D (sp := 0) (b1 := 42) (pbCap := 83) (maxS := 84) (q1 := 21) (q2 := 41)
      (nodeCapP3 := nodeCapP3_L2) (nodeCapFinal := nodeCap42_137)
      (dropIn := 993) (dropOut := 993) (fuelOut := fuel1_992) (fuelIn := fuel3_992)
      (childCleanNum := 9529) (childSLK := 809523) (p3Kap := 953) (p3CleanNum := 9529)
      (finalKap := 992) (finalCleanNum := 9919)
      (by decide) (Or.inl rfl) (fun _ => rfl) (Or.inl rfl) (fun _ => rfl) (fun h => by omega) htrim_ce2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hs84 (by decide) (by decide) hstop hstop_mCap hret
      (by decide) (by decide) (by decide) rfl
      ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩
      (by decide) rfl rfl (by decide) (by decide)
      (fun h => by omega)
      (fun R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3 => hA.hfuel3_992 R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3)
      (by decide) (by decide) log_10000_div_9529_le
      (by rw [show pbSlackOf 809523 = 809523 by decide]; exact log_10000_div_9529_le)
      hcert42
      (fun q g hq2p hqle hpos hg0 hge hdu =>
        let ⟨⟨ch, hub, hc, hf0⟩, hlo⟩ := p3_dualHKZ_prof_L2 hq2p (by simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide] at hqle; omega) hpos hg0 hge hdu
        ⟨⟨ChernoffProfile.toRM ch, hub, hc, hf0⟩, hlo⟩)
      hdisj hchild1 hlat hinv hpc1
      ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (by simpa [hnot42, hs84] using hx30_1) (by simpa [hnot42, hs84] using hx31_1)
      hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
  have hcy_le : 18 + (cySDFrame k 84 42 21 41 maxSwaps BuP BuD fuel1_992 fuel3_992 cyS cyL cyL nodeCapP3_L2 nodeCap42_137 0 - 25) ≤
      cySlideLvl2_sp0 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 := by
    unfold cySlideLvl2_sp0 cySDFrame; dsimp only [cyS, cyL]; simp only [↓reduceIte]; omega
  exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hlatf, hinvf, hbDf, hcef rfl rfl, hBf, hDf, hMUf⟩

/-- **Unified 3-Level `run_fp_slide_run` (`3100..3322`)** at top level (`sp = 0`, `rep = 0`, `2 ≤ stop - base ≤ 137`)!
- `stop - base ≤ 21`: `cySlideLvl0 k 21 ... fuel1_992 nodeCapLLL21 0`
- `22 ≤ stop - base ≤ 42`: `cySlideLvl1_sp0`
- `43 ≤ stop - base ≤ 84`: `cySlideLvl2_sp0`
- `85 ≤ stop - base ≤ 137`: `cySlideLvl3` (executing Level-3 `Final` with `nodeCap84_137` AT MOST ONCE!). -/
theorem run_fp_slide_run {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD mCap fuel1 fuel1_992 fuel1_512 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 nodeCapLLL22)
    (hnc19_le : nodeCapLLL19 ≤ nodeCapLLL20) (hnc20_le : nodeCapLLL20 ≤ nodeCapLLL21) (hfuel1_le : fuel1 ≤ fuel1_992)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 3 → SDBoundaries} {s : State}
    (hq2 : 2 ≤ stop - base) (hq137 : stop - base ≤ 137) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 0)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 0 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cy :=
      if stop - base ≤ 21 then cySlideLvl0 k 21 maxSwaps BuP BuD fuel1_992 nodeCapLLL21 0
      else if stop - base ≤ 42 then cySlideLvl1_sp0 k maxSwaps BuP BuD fuel1_992 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
      else if stop - base ≤ 84 then cySlideLvl2_sp0 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
      else cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf cy cy ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 0) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      PrimalBlockCE R Rf base stop ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cy
  have hdisj0 : StackDisjoint 0 base stop 0 frs := fun _ h => absurd h (Nat.not_lt_zero _)
  by_cases h21 : stop - base ≤ 21
  · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0 dlay p B0 hA R MU D (qMax := 21) (kap := 992) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL21)
        (Or.inl rfl) (Or.inl rfl) (fun _ => rfl) hq2 h21 (by decide) hstop hstop_mCap hret hdisj0 (by decide) (by decide)
        (by simp) (by split_ifs <;> omega) hlat hinv hpc hra hx10 hx11 hx12 hx13 hregs hst hstk
        (show SDThresh dlay 0 0 (stop - base) 992 s from Or.inl ⟨rfl, Or.inl rfl⟩) hB hD hMU
    exact ⟨sf, Rf, MUf, Df, by simpa [cy, h21] using rf, hpcf, hregsf, hstf, hstkf,
      hmemf, hlatf, hinvf, hbDf, hcef rfl rfl, hBf, hDf, hMUf⟩
  · by_cases h42 : stop - base ≤ 42
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hbDf, hcef, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl1_sp0 dlay p B0 hA hfuel1_le R MU D
          (by omega) h42 hstop hstop_mCap hret hdisj0 hlat hinv hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
      exact ⟨sf, Rf, MUf, Df, by simpa [cy, h21, h42] using rf, hpcf, hregsf, hstf, hstkf,
        hmemf, hlatf, hinvf, hbDf, hcef, hBf, hDf, hMUf⟩
    · by_cases h84 : stop - base ≤ 84
      · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hbDf, hcef, hBf, hDf, hMUf⟩ :=
          run_fp_slide_run_lvl2_sp0 dlay p B0 hA hnc19_le hnc20_le R MU D
            (by omega) h84 hstop hstop_mCap hret hdisj0 hlat hinv hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
        exact ⟨sf, Rf, MUf, Df, by simpa [cy, h21, h42, h84] using rf, hpcf, hregsf, hstf, hstkf,
          hmemf, hlatf, hinvf, hbDf, hcef, hBf, hDf, hMUf⟩
      · -- Level-3 (`85 ≤ stop - base ≤ 137`, `sp = 0`, `rep = 0`, `b1 = 84`, `pbCap = 136`, `q1 = 42`, `q2 = 63`, `fpCertProvider84_137`)!
        obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
          run_sd_dispatch_ge22 dlay (Or.inl rfl) (by omega) hq137 hstop hpc hx10 hx11 hx12 hregs
        let cyS := cySlideLvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
        let cyM := cySlideLvl2_sp1 k 63 maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
        let cyL := cySlideLvl2_sp1 k 84 maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
        have hchild2 : ChildRunner dlay p B0 mCap 0 84 0 42 63 cyS cyM cyL 993 9919 := by
          intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm hcm_sz hq2c hq84c hst_c hst_mC hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s _ _ _ hBc hDc hMUc
          by_cases hc21 : cstop - ca ≤ 21
          · have hcm1 : cmode = 1 := by rcases hm with rfl | rfl; exfalso; have := hcm_sz rfl; omega; rfl
            subst hcm1
            have hkap_c : SDThresh dlay 1 1 (cstop - ca) 992 s_c :=
              Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inl (by decide)⟩)⟩
            obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
              run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc (qMax := 21) (kap := 992) (dropNum := 993) (fuel := fuel1_992) (nc := nodeCapLLL21)
                (Or.inr rfl) (Or.inr rfl) (fun h => by omega) hq2c hc21 (by decide) hst_c hst_mC hret_c hdisj_c (by decide) (by decide)
                (by simp) (by split_ifs <;> omega) hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hkap_c hBc hDc hMUc
            have hle := cySlideLvl0_le_lvl1_sp1 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21
            have hc42 : cstop - ca ≤ 42 := by omega
            exact ⟨sf, Rf, MUf, Df, by simpa only [hc42, ↓reduceIte, cyS] using (rf.mono hle hle), hpcf, hregsf, hstf, hstkf, hmemf,
              hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
          · by_cases hc42 : cstop - ca ≤ 42
            · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
                run_fp_slide_run_lvl1_sp1 dlay p B0 hA Rc MUc Dc hm (by omega) hc42 hst_c hst_mC hret_c hdisj_c hlat_c hinv_c
                  hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
              exact ⟨sf, Rf, MUf, Df, by simpa only [hc42, ↓reduceIte, cyS] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
                hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩
            · by_cases hc63 : cstop - ca ≤ 63
              · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
                  run_fp_slide_run_lvl2_sp1 dlay p B0 hA hnc19_le hnc20_le Rc MUc Dc (maxS := 63) hm (by omega) hc63 (by decide) hst_c hst_mC hret_c hdisj_c hlat_c hinv_c
                    hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
                exact ⟨sf, Rf, MUf, Df, by simpa only [hc42, hc63, ↓reduceIte, cyM] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
                  hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩
              · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩ :=
                  run_fp_slide_run_lvl2_sp1 dlay p B0 hA hnc19_le hnc20_le Rc MUc Dc (maxS := 84) hm (by omega) hq84c (by decide) hst_c hst_mC hret_c hdisj_c hlat_c hinv_c
                    hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
                exact ⟨sf, Rf, MUf, Df, by simpa only [hc42, hc63, ↓reduceIte, cyL] using rf, hpcf, hregsf, hstf, hstkf, hmemf,
                  hlatf, hinvf, hdtf, hsodf, hbDf, hcl0, hcl1, hBf, hDf, hMUf⟩
        have hcert84 : ∀ (s : Nat) (gsRatio : Nat → ℝ), 84 < s → s ≤ 137 → (∀ u < s, 0 < gsRatio u) →
            SlideDualProfileU s 84 136 6059441 136449 (fun j => Real.log (gsRatio j)) →
            ChernoffProfileProvider s nodeCap84_137 gsRatio ∧ (∀ j < s, gsLoBound s ≤ gsRatio j) := fun s g h1 h2 hp hpr =>
          chernoffProvider137_of_profileU (Or.inr (Or.inr ⟨rfl, rfl, rfl, h2⟩)) h1 (by omega) hp hpr
            (fun g' hg' hpr' =>
              let ⟨hch, h122⟩ := fpCertProvider84_137.provide s g' h1 h2 hg' hpr'
              ⟨hch, fun j hj => by unfold gsLoBound; rw [if_neg (by omega : ¬ s ≤ 76)]; exact h122 j hj⟩)
        have htrim_ce3 : (0 : Nat) = 0 → checkTrimCE 9919 84 (stop - base) = true := fun _ => by
          have h := List.all_eq_true.mp trim_ce_ok.2.2 (stop - base - 85) (List.mem_range.mpr (by omega))
          simpa [show 85 + (stop - base - 85) = stop - base by omega] using h
        obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
          run_sd_push_and_frame dlay p B0 hA R MU D (sp := 0) (b1 := 84) (pbCap := 136) (maxS := 137) (q1 := 42) (q2 := 63)
            (nodeCapP3 := nodeCapP3_L3) (nodeCapFinal := nodeCap84_137)
            (dropIn := 993) (dropOut := 993) (fuelOut := fuel1_992) (fuelIn := fuel3_992)
            (childCleanNum := 9919) (childSLK := 136449) (p3Kap := 953) (p3CleanNum := 9529)
            (finalKap := 992) (finalCleanNum := 9919)
            (by decide) (Or.inl rfl) (fun _ => rfl) (Or.inl rfl) (fun _ => rfl) (fun h => by omega) htrim_ce3
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) hq137 (by decide) (by decide) hstop hstop_mCap hret
            (by decide) (by decide) (by decide) rfl
            ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩
            (by decide) rfl rfl (by decide) (by decide)
            (fun h => by omega)
            (fun R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3 => hA.hfuel3_992 R' MU' D' hlat' hinv' b1 b2 b3 hm1 hm2 hm3 hb1 hb2 hb3)
            (by decide) (by decide) log_10000_div_9919_le
            (by rw [show pbSlackOf 136449 = 809523 by decide]; exact log_10000_div_9529_le)
            hcert84
            (fun q g hq2p hqle hpos hg0 hge hdu =>
              let ⟨⟨ch, hub, hc, hf0⟩, hlo⟩ := p3_dualHKZ_prof_L3 hq2p (by simp at hqle; omega) hpos hg0 hge
                (fun j hj2 hjlt => (hdu j hj2 hjlt).trans (div_le_div_of_nonneg_right
                  (by exact_mod_cast Nat.mul_le_mul_left j (by omega : lnGbCENat114 j + 136449 ≤ lnGbCENat114 j + 809523)) (by norm_num)))
              ⟨⟨ChernoffProfile.toRM ch, hub, hc, hf0⟩, hlo⟩)
            hdisj0 hchild2 hlat hinv hpc1
            ((hk1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)
            ((hk1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
            ((hk1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
            ((hk1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
            ((hk1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
            (by simpa [h42, h84] using hx30_1) (by simpa [h42, h84] using hx31_1)
            hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
            (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
            (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
            (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
        have hcy_eq : cy = cySlideLvl3 k maxSwaps BuP BuD fuel1 fuel1_992 fuel3 fuel3_992 nodeCapLLL19 nodeCapLLL20 nodeCapLLL21 := by
          simp [cy, h21, h42, h84]
        have hcy_le : 18 + (cySDFrame k 137 84 42 63 maxSwaps BuP BuD fuel1_992 fuel3_992 cyS cyM cyL nodeCapP3_L3 nodeCap84_137 0 - 25) ≤ cy := by
          rw [hcy_eq]; unfold cySlideLvl3 cySDFrame; dsimp only [cyS, cyM, cyL]; simp only [↓reduceIte]; omega
        exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
          (MemExcept.of_mem_eq hm1 _).trans hmemf,
          hlatf, hinvf, hbDf, hcef rfl rfl, hBf, hDf, hMUf⟩

end HermiteSVP.Gen
