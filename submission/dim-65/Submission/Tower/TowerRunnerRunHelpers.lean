import Submission.Tower.TowerRunnerSampleFinal

/-!
# Parameterized Multi-Cycle DGS Tower — `towerRunCode` Prologue, Epilogue & Level-1 Post-Sample Helpers

Provides the deterministic building blocks for `towerRun_randCps_spec` (`towerRunCode`, 117 instrs):
1. **`step3IsShort` & `step3Verified_iff_step3IsShort`:** Pure static-state boolean equivalence to `Step3Verified`,
2. **`towerRun_prologue` (`[0..26]`, `27` steps):** Saves `ra, s0..s10, k, outPtr` and initializes `TowerRegs`,
3. **`towerRun_epilogue` (`[103..116]`, `14` steps):** Restores `ra, s0..s10` and returns to `ret`, preserving `a0`,
4. **`towerRun_lvl1Post` (`[60..93]`):** Deterministic Level-1 hash + 1-slot check + store/combine + `step3Check_spec`!
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand
open OracleComp

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem isBabaiSaved_ne_run {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
    r ≠ .x13 ∧ r ≠ .x14 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

private theorem occTag16_bitops_run {ep : Nat} (hep : ep < 2 ^ 15) :
    (BitVec.ofNat 64 ep <<< (1 : BitVec 6).toNat) ||| signExtend12 (BitVec.ofNat 12 1) = occTag16 ep := by
  rw [sext12_ofNat (by decide), show (1 : BitVec 6).toNat = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  unfold occTag16
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide),
      bv64_toNat_eq (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      show ep * 2 ^ 1 = 2 * ep by omega]
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_or]
    simp only [Nat.testBit_zero, show (2 * ep) % 2 = 0 by omega,
      show (1 : Nat) % 2 = 1 by decide, show (2 * ep + 1) % 2 = 1 by omega]; decide
  | succ k =>
    rw [Nat.testBit_or]
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide,
      Nat.zero_testBit, Bool.or_false, show 2 * ep / 2 = ep by omega, show (2 * ep + 1) / 2 = ep by omega]

-- =====================================================================
-- Section 1: Static `step3IsShort` Predicate & `Step3Verified` Bridge
-- =====================================================================

/-- Pure static-state short-vector verification predicate for vector `w : Fin m → Int` and output `v : Fin k → BitVec 64`. -/
def Step3VerifiedVec (s0 : State) (sb k m : Nat) (w : Fin m → Int) (v : Fin k → BitVec 64) : Prop :=
  (∃ j : Fin m, w j ≠ 0) ∧
  ((getU s0 (sb + OFF_P_LIMBS) 4 : Int) ∣ ∑ j : Fin m, getS s0 (sb + OFF_PSI_ARR + 32 * j.val) 4 * w j) ∧
  (∀ i : Fin k, (getU s0 (sb + OFF_P_LIMBS) 4 : Int) * (v i).toInt =
    ∑ j : Fin m, getS s0 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 * w j) ∧
  (∃ i : Fin k, v i ≠ 0#64) ∧
  (∑ i : Fin k, (v i).toInt.natAbs ^ 2) ≤
    (rdW s0 (sb + OFF_T_SQ)).toNat + (rdW s0 (sb + OFF_T_SQ + 8)).toNat * 2 ^ 64

/-- Pure static-state boolean short-vector predicate for `towerRunModel`! -/
noncomputable def step3IsShort (s0 : State) (sb k m : Nat) (w : Fin m → Int) : Bool :=
  open Classical in
  decide (∃ v : Fin k → BitVec 64, Step3VerifiedVec s0 sb k m w v)

private theorem stridedDotS4_eq_sum (s : State) (xBase stride wPtr m : Nat) :
    stridedDotS4 s xBase stride wPtr m =
      ∑ j : Fin m, getS s (xBase + j.val * stride) 4 * (rdW s (wPtr + 8 * j.val)).toInt := by
  induction m with
  | zero => simp only [stridedDotS4, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    unfold stridedDotS4
    rw [ih, Fin.sum_univ_castSucc]
    rfl

theorem step3Verified_iff_static {cfg : TowerConfig} {sb outPtr wPtr : Nat} {s0 s : State}
    {w : Fin cfg.m → Int} {v : Fin cfg.k → BitVec 64}
    (hCfg : cfg.Valid sb)
    (hOutDisj : outPtr + 8 * cfg.k ≤ sb ∨ sb + REGION_C_OFF + arenaTotalBytes cfg.m ≤ outPtr)
    (hME : MemExcept s0 s (TowerWritten cfg sb outPtr))
    (hReadW : readIntVec s wPtr cfg.m = w) :
    Step3Verified s sb wPtr cfg.k cfg.m v ↔ Step3VerifiedVec s0 sb cfg.k cfg.m w v := by
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hk65 := hCfg.hk65
  have hEnd := hCfg.hArenaEnd
  have hStaticEq : ∀ a,
      (sb + OFF_PB0 ≤ a ∧ a < sb + OFF_PB0 + 32 * 65 * 65 ∨
       sb + OFF_P_LIMBS ≤ a ∧ a < sb + OFF_T_SQ + 16) →
      rdW s a = rdW s0 a := fun a ha =>
    hME a (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [OFF_PB0, OFF_P_LIMBS, OFF_T_SQ, REGION_C_OFF] at * <;> omega) (by
      unfold TowerWritten ArenaWritten InRange
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩) <;>
        (rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
          dsimp only [OFF_PB0, OFF_P_LIMBS, OFF_T_SQ, KLEIN_OFF_SAVE, OFF_QCNT256, OFF_TOWER_STACK,
            OFF_VEC_SCRATCH, OFF_VEC_SCRATCH_END, REGION_C_OFF] at * <;> omega))
  have hPeq : getU s (sb + OFF_P_LIMBS) 4 = getU s0 (sb + OFF_P_LIMBS) 4 :=
    getU_congr fun t ht => hStaticEq _ (Or.inr ⟨by omega, by unfold OFF_P_LIMBS OFF_T_SQ; omega⟩)
  have hTsq0 : rdW s (sb + OFF_T_SQ) = rdW s0 (sb + OFF_T_SQ) :=
    hStaticEq _ (Or.inr ⟨by unfold OFF_P_LIMBS OFF_T_SQ; omega, by omega⟩)
  have hTsq8 : rdW s (sb + OFF_T_SQ + 8) = rdW s0 (sb + OFF_T_SQ + 8) :=
    hStaticEq _ (Or.inr ⟨by unfold OFF_P_LIMBS OFF_T_SQ; omega, by omega⟩)
  have hPsiEq : stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr cfg.m =
      ∑ j : Fin cfg.m, getS s0 (sb + OFF_PSI_ARR + 32 * j.val) 4 * w j := by
    rw [stridedDotS4_eq_sum]
    apply Finset.sum_congr rfl; intro j _
    have hgj : getS s (sb + OFF_PSI_ARR + j.val * 32) 4 = getS s0 (sb + OFF_PSI_ARR + 32 * j.val) 4 := by
      rw [show j.val * 32 = 32 * j.val by omega]
      exact getS_congr fun t ht => hStaticEq _ (Or.inr ⟨by unfold OFF_P_LIMBS OFF_PSI_ARR; omega,
        by unfold OFF_PSI_ARR OFF_T_SQ; have := j.isLt; omega⟩)
    have hwj : (rdW s (wPtr + 8 * j.val)).toInt = w j := congrFun hReadW j
    rw [hgj, hwj]
  have hPB0Eq : ∀ i : Fin cfg.k,
      stridedDotS4 s (sb + OFF_PB0 + 32 * i.val) (32 * cfg.k) wPtr cfg.m =
        ∑ j : Fin cfg.m, getS s0 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * cfg.k)) 4 * w j := fun i => by
    rw [stridedDotS4_eq_sum]
    apply Finset.sum_congr rfl; intro j _
    have hgj : getS s (sb + OFF_PB0 + 32 * i.val + j.val * (32 * cfg.k)) 4 =
        getS s0 (sb + OFF_PB0 + 32 * i.val + j.val * (32 * cfg.k)) 4 :=
      getS_congr fun t ht => hStaticEq _ (Or.inl ⟨by omega, by
        have hi := i.isLt; have hj := j.isLt
        have h1 : j.val * cfg.k + i.val + 1 ≤ 65 * 65 := by
          have : (j.val + 1) * cfg.k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h2 : 32 * i.val + j.val * (32 * cfg.k) = 32 * (j.val * cfg.k + i.val) := by ring
        omega⟩)
    have hwj : (rdW s (wPtr + 8 * j.val)).toInt = w j := congrFun hReadW j
    rw [hgj, hwj]
  have hNzIff : (∃ j, j < cfg.m ∧ rdW s (wPtr + 8 * j) ≠ 0#64) ↔ (∃ j : Fin cfg.m, w j ≠ 0) := by
    constructor
    · rintro ⟨j, hj, hne⟩
      refine ⟨⟨j, hj⟩, fun h0 => hne ?_⟩
      have hwj : (rdW s (wPtr + 8 * j)).toInt = 0 := (congrFun hReadW ⟨j, hj⟩).trans h0
      exact BitVec.eq_of_toInt_eq hwj
    · rintro ⟨j, hne⟩
      refine ⟨j.val, j.isLt, fun h0 => hne ?_⟩
      have hwj : (rdW s (wPtr + 8 * j.val)).toInt = w j := congrFun hReadW j
      rw [← hwj, h0]; rfl
  unfold Step3Verified Step3VerifiedVec step3CoordValid
  rw [hPeq, hTsq0, hTsq8, hPsiEq]
  constructor
  · rintro ⟨hnz, hpsi, hco, hvnz, hnsq⟩
    exact ⟨hNzIff.mp hnz, hpsi, fun i => (hco i).trans (hPB0Eq i), hvnz, hnsq⟩
  · rintro ⟨hnz, hpsi, hco, hvnz, hnsq⟩
    exact ⟨hNzIff.mpr hnz, hpsi, fun i => (hco i).trans (hPB0Eq i).symm, hvnz, hnsq⟩

theorem step3Verified_exists_iff_isShort {cfg : TowerConfig} {sb outPtr wPtr : Nat} {s0 s : State}
    {w : Fin cfg.m → Int}
    (hCfg : cfg.Valid sb)
    (hOutDisj : outPtr + 8 * cfg.k ≤ sb ∨ sb + REGION_C_OFF + arenaTotalBytes cfg.m ≤ outPtr)
    (hME : MemExcept s0 s (TowerWritten cfg sb outPtr))
    (hReadW : readIntVec s wPtr cfg.m = w) :
    (∃ v : Fin cfg.k → BitVec 64, Step3Verified s sb wPtr cfg.k cfg.m v) ↔
      step3IsShort s0 sb cfg.k cfg.m w = true := by
  classical
  unfold step3IsShort
  rw [decide_eq_true_iff]
  exact exists_congr fun v => step3Verified_iff_static hCfg hOutDisj hME hReadW

-- =====================================================================
-- Section 2: `towerRunCode` Prologue (`[0..26]`) & Epilogue (`[103..116]`)
-- =====================================================================

/-- Saved caller frame at `[sb + OFF_TOWER_STACK, sb + OFF_TOWER_STACK + 112)` (`14` words). -/
def RunSavedFrame (s s0 : State) (sb k outPtr : Nat) : Prop :=
  rdW s (sb + OFF_TOWER_STACK + 0) = s0.getReg .x1 ∧
  rdW s (sb + OFF_TOWER_STACK + 8) = s0.getReg .x8 ∧
  rdW s (sb + OFF_TOWER_STACK + 16) = s0.getReg .x9 ∧
  rdW s (sb + OFF_TOWER_STACK + 24) = s0.getReg .x18 ∧
  rdW s (sb + OFF_TOWER_STACK + 32) = s0.getReg .x19 ∧
  rdW s (sb + OFF_TOWER_STACK + 40) = s0.getReg .x20 ∧
  rdW s (sb + OFF_TOWER_STACK + 48) = s0.getReg .x21 ∧
  rdW s (sb + OFF_TOWER_STACK + 56) = s0.getReg .x22 ∧
  rdW s (sb + OFF_TOWER_STACK + 64) = s0.getReg .x23 ∧
  rdW s (sb + OFF_TOWER_STACK + 72) = s0.getReg .x24 ∧
  rdW s (sb + OFF_TOWER_STACK + 80) = s0.getReg .x25 ∧
  rdW s (sb + OFF_TOWER_STACK + 88) = s0.getReg .x26 ∧
  rdW s (sb + OFF_TOWER_STACK + 96) = BitVec.ofNat 64 k ∧
  rdW s (sb + OFF_TOWER_STACK + 104) = BitVec.ofNat 64 outPtr

theorem runSavedFrame_of_mem_eq {s s' s0 : State} {sb k outPtr : Nat}
    (hF : RunSavedFrame s s0 sb k outPtr)
    (heq : ∀ off, off < 112 → rdW s' (sb + OFF_TOWER_STACK + off) = rdW s (sb + OFF_TOWER_STACK + off)) :
    RunSavedFrame s' s0 sb k outPtr :=
  ⟨(heq 0 (by decide)).trans hF.1, (heq 8 (by decide)).trans hF.2.1,
   (heq 16 (by decide)).trans hF.2.2.1, (heq 24 (by decide)).trans hF.2.2.2.1,
   (heq 32 (by decide)).trans hF.2.2.2.2.1, (heq 40 (by decide)).trans hF.2.2.2.2.2.1,
   (heq 48 (by decide)).trans hF.2.2.2.2.2.2.1, (heq 56 (by decide)).trans hF.2.2.2.2.2.2.2.1,
   (heq 64 (by decide)).trans hF.2.2.2.2.2.2.2.2.1, (heq 72 (by decide)).trans hF.2.2.2.2.2.2.2.2.2.1,
   (heq 80 (by decide)).trans hF.2.2.2.2.2.2.2.2.2.2.1, (heq 88 (by decide)).trans hF.2.2.2.2.2.2.2.2.2.2.2.1,
   (heq 96 (by decide)).trans hF.2.2.2.2.2.2.2.2.2.2.2.2.1,
   (heq 104 (by decide)).trans hF.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Deterministic prologue `[0..26]` of `towerRunCode` (`27` steps):
saves `ra, s0..s10, k, outPtr` into `[sb + OFF_TOWER_STACK, sb + OFF_TOWER_STACK + 112)`,
sets `x20 = sb + OFF_TOWER_STACK + 128`, initializes `TowerRegs`, preserves `x2, x3, x4, x27`! -/
theorem towerRun_prologue {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {myBase sb outPtr curEpoch : Nat} {B : TowerBases} {s : State}
    (hS : TowerRunnerSlices image myBase B)
    (hSt : TowerStaticValid regions image cfg sb outPtr s)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_RUN))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 cfg.m)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 cfg.k)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 curEpoch)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 sb) :
    ∃ s1 : State, GuardedRuns regions image s s1 27 27 ∧
      s1.pc = pcAt (myBase + TOWER_OFF_RUN + 27) ∧
      MemOnlyIn s s1 (sb + OFF_TOWER_STACK) (sb + OFF_TOWER_STACK + 112) ∧
      RunSavedFrame s1 s sb cfg.k outPtr ∧
      TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch s1 ∧
      s1.getReg .x2 = s.getReg .x2 ∧ s1.getReg .x3 = s.getReg .x3 ∧ s1.getReg .x4 = s.getReg .x4 := by
  have hCfg := hSt.hCfg
  have hEnd := hCfg.hArenaEnd
  have hStack := hSt.hStackBuf
  have hStackLt := hStack.lt_pow64
  have hpc0 : s.pc = pcAt (myBase + TOWER_OFF_RUN + 0) := hpc
  -- Part A [0..15]: compute frameBase & save 14 words (`16` steps)
  obtain ⟨u1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hS.run (k := 0) (by rw [towerRunCode_length]; decide) hpc0) hpc0 (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.run (k := 1) (by rw [towerRunCode_length]; decide) hpc1) hpc1 (by decide)
  have hx5_2eq : u2.getReg .x5 = BitVec.ofNat 64 (sb + OFF_TOWER_STACK) := by
    have h1 : u1.getReg .x5 = BitVec.ofNat 64 OFF_TOWER_STACK := by rw [hx5_1]; decide
    rw [hx5_2, hr1 .x27 (by decide), hx27, h1, bv64_add]
  have hm2s : u2.mem = s.mem := hm2.trans hm1
  have hoth2 : ∀ r, r ≠ .x5 → u2.getReg r = s.getReg r := fun r hr => (hr2 r hr).trans (hr1 r hr)
  obtain ⟨a0, ra0, hpca0, hrda0, hotha0, hra0⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 2) (by rw [towerRunCode_length]; decide) hpc2) hpc2 hStack
      (i := 0) (by decide) (by rw [hx5_2eq, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨a1, ra1, hpca1, hrda1, hotha1, hra1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 3) (by rw [towerRunCode_length]; decide) hpca0) hpca0 hStack
      (i := 1) (by decide) (by rw [hra0 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a2, ra2, hpca2, hrda2, hotha2, hra2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 4) (by rw [towerRunCode_length]; decide) hpca1) hpca1 hStack
      (i := 2) (by decide) (by rw [hra1 .x5, hra0 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a3, ra3, hpca3, hrda3, hotha3, hra3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 5) (by rw [towerRunCode_length]; decide) hpca2) hpca2 hStack
      (i := 3) (by decide) (by rw [hra2 .x5, hra1 .x5, hra0 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a4, ra4, hpca4, hrda4, hotha4, hra4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 6) (by rw [towerRunCode_length]; decide) hpca3) hpca3 hStack
      (i := 4) (by decide) (by rw [hra3 .x5, hra2 .x5, hra1 .x5, hra0 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a5, ra5, hpca5, hrda5, hotha5, hra5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 7) (by rw [towerRunCode_length]; decide) hpca4) hpca4 hStack
      (i := 5) (by decide) (by rw [hra4 .x5, hra3 .x5, hra2 .x5, hra1 .x5, hra0 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a6, ra6, hpca6, hrda6, hotha6, hra6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 8) (by rw [towerRunCode_length]; decide) hpca5) hpca5 hStack
      (i := 6) (by decide) (by rw [hra5 .x5, hra4 .x5, hra3 .x5, hra2 .x5, hra1 .x5, hra0 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  have ra06 := (((((((r1.thenDo r2).thenDo ra0).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6
  have hra6_u2 : ∀ r, a6.getReg r = u2.getReg r := fun r =>
    (hra6 r).trans ((hra5 r).trans ((hra4 r).trans ((hra3 r).trans ((hra2 r).trans ((hra1 r).trans (hra0 r))))))
  obtain ⟨a7, ra7, hpca7, hrda7, hotha7, hra7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 9) (by rw [towerRunCode_length]; decide) hpca6) hpca6 hStack
      (i := 7) (by decide) (by rw [hra6_u2 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a8, ra8, hpca8, hrda8, hotha8, hra8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 10) (by rw [towerRunCode_length]; decide) hpca7) hpca7 hStack
      (i := 8) (by decide) (by rw [hra7 .x5, hra6_u2 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a9, ra9, hpca9, hrda9, hotha9, hra9⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 11) (by rw [towerRunCode_length]; decide) hpca8) hpca8 hStack
      (i := 9) (by decide) (by rw [hra8 .x5, hra7 .x5, hra6_u2 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a10, ra10, hpca10, hrda10, hotha10, hra10⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 12) (by rw [towerRunCode_length]; decide) hpca9) hpca9 hStack
      (i := 10) (by decide) (by rw [hra9 .x5, hra8 .x5, hra7 .x5, hra6_u2 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a11, ra11, hpca11, hrda11, hotha11, hra11⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 13) (by rw [towerRunCode_length]; decide) hpca10) hpca10 hStack
      (i := 11) (by decide) (by rw [hra10 .x5, hra9 .x5, hra8 .x5, hra7 .x5, hra6_u2 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a12, ra12, hpca12, hrda12, hotha12, hra12⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 14) (by rw [towerRunCode_length]; decide) hpca11) hpca11 hStack
      (i := 12) (by decide) (by rw [hra11 .x5, hra10 .x5, hra9 .x5, hra8 .x5, hra7 .x5, hra6_u2 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨a13, ra13, hpca13, hrda13, hotha13, hra13⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 15) (by rw [towerRunCode_length]; decide) hpca12) hpca12 hStack
      (i := 13) (by decide) (by rw [hra12 .x5, hra11 .x5, hra10 .x5, hra9 .x5, hra8 .x5, hra7 .x5, hra6_u2 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)])
  have ra013 := ((((((ra06.thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13
  have hra13_u2 : ∀ r, a13.getReg r = u2.getReg r := fun r =>
    (hra13 r).trans ((hra12 r).trans ((hra11 r).trans ((hra10 r).trans ((hra9 r).trans ((hra8 r).trans ((hra7 r).trans (hra6_u2 r)))))))
  have hmo13 : MemOnlyIn s a13 (sb + OFF_TOWER_STACK) (sb + OFF_TOWER_STACK + 112) := fun a ha hd => by
    rw [hotha13 a ha (by omega), hotha12 a ha (by omega), hotha11 a ha (by omega), hotha10 a ha (by omega),
        hotha9 a ha (by omega), hotha8 a ha (by omega), hotha7 a ha (by omega), hotha6 a ha (by omega),
        hotha5 a ha (by omega), hotha4 a ha (by omega), hotha3 a ha (by omega), hotha2 a ha (by omega),
        hotha1 a ha (by omega), hotha0 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm2s]
  have hF13 : RunSavedFrame a13 s sb cfg.k outPtr := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega), hotha8 _ (by omega) (by omega),
          hotha7 _ (by omega) (by omega), hotha6 _ (by omega) (by omega), hotha5 _ (by omega) (by omega),
          hotha4 _ (by omega) (by omega), hotha3 _ (by omega) (by omega), hotha2 _ (by omega) (by omega),
          hotha1 _ (by omega) (by omega), show sb + OFF_TOWER_STACK + 0 = sb + OFF_TOWER_STACK + 8 * 0 by omega,
          hrda0, hoth2 .x1 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega), hotha8 _ (by omega) (by omega),
          hotha7 _ (by omega) (by omega), hotha6 _ (by omega) (by omega), hotha5 _ (by omega) (by omega),
          hotha4 _ (by omega) (by omega), hotha3 _ (by omega) (by omega), hotha2 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 8 = sb + OFF_TOWER_STACK + 8 * 1 by omega, hrda1, hra0 .x8, hoth2 .x8 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega), hotha8 _ (by omega) (by omega),
          hotha7 _ (by omega) (by omega), hotha6 _ (by omega) (by omega), hotha5 _ (by omega) (by omega),
          hotha4 _ (by omega) (by omega), hotha3 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 16 = sb + OFF_TOWER_STACK + 8 * 2 by omega, hrda2, hra1 .x9, hra0 .x9, hoth2 .x9 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega), hotha8 _ (by omega) (by omega),
          hotha7 _ (by omega) (by omega), hotha6 _ (by omega) (by omega), hotha5 _ (by omega) (by omega),
          hotha4 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 24 = sb + OFF_TOWER_STACK + 8 * 3 by omega, hrda3, hra2 .x18, hra1 .x18, hra0 .x18, hoth2 .x18 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega), hotha8 _ (by omega) (by omega),
          hotha7 _ (by omega) (by omega), hotha6 _ (by omega) (by omega), hotha5 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 32 = sb + OFF_TOWER_STACK + 8 * 4 by omega, hrda4, hra3 .x19, hra2 .x19, hra1 .x19, hra0 .x19, hoth2 .x19 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega), hotha8 _ (by omega) (by omega),
          hotha7 _ (by omega) (by omega), hotha6 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 40 = sb + OFF_TOWER_STACK + 8 * 5 by omega, hrda5, hra4 .x20, hra3 .x20, hra2 .x20, hra1 .x20, hra0 .x20, hoth2 .x20 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega), hotha8 _ (by omega) (by omega),
          hotha7 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 48 = sb + OFF_TOWER_STACK + 8 * 6 by omega, hrda6, hra5 .x21, hra4 .x21, hra3 .x21, hra2 .x21, hra1 .x21, hra0 .x21, hoth2 .x21 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega), hotha8 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 56 = sb + OFF_TOWER_STACK + 8 * 7 by omega, hrda7, hra6_u2 .x22, hoth2 .x22 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega), hotha9 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 64 = sb + OFF_TOWER_STACK + 8 * 8 by omega, hrda8, hra7 .x23, hra6_u2 .x23, hoth2 .x23 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          hotha10 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 72 = sb + OFF_TOWER_STACK + 8 * 9 by omega, hrda9, hra8 .x24, hra7 .x24, hra6_u2 .x24, hoth2 .x24 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega), hotha11 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 80 = sb + OFF_TOWER_STACK + 8 * 10 by omega, hrda10, hra9 .x25, hra8 .x25, hra7 .x25, hra6_u2 .x25, hoth2 .x25 (by decide)]
    · rw [hotha13 _ (by omega) (by omega), hotha12 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 88 = sb + OFF_TOWER_STACK + 8 * 11 by omega, hrda11, hra10 .x26, hra9 .x26, hra8 .x26, hra7 .x26, hra6_u2 .x26, hoth2 .x26 (by decide)]
    · rw [hotha13 _ (by omega) (by omega),
          show sb + OFF_TOWER_STACK + 96 = sb + OFF_TOWER_STACK + 8 * 12 by omega, hrda12, hra11 .x11, hra10 .x11, hra9 .x11, hra8 .x11, hra7 .x11, hra6_u2 .x11, hoth2 .x11 (by decide), hx11]
    · rw [show sb + OFF_TOWER_STACK + 104 = sb + OFF_TOWER_STACK + 8 * 13 by omega, hrda13, hra12 .x12, hra11 .x12, hra10 .x12, hra9 .x12, hra8 .x12, hra7 .x12, hra6_u2 .x12, hoth2 .x12 (by decide), hx12]
  -- Part B [16..26]: load TowerRegs (`11` steps)
  have hDesc0 : BufOk regions image (sb + OFF_LEVEL_DESC) 8 false := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hSt.hDescBuf 0 (Nat.zero_le _)
  obtain ⟨b0, rb0, hpcb0, hmb0, hx20_0, hrb0⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 16) (by rw [towerRunCode_length]; decide) hpca13) hpca13 (by decide)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx25_1, hrb1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 17) (by rw [towerRunCode_length]; decide) hpcb0) hpcb0 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx24_2, hrb2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 18) (by rw [towerRunCode_length]; decide) hpcb1) hpcb1 (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx5_3, hrb3⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hS.run (k := 19) (by rw [towerRunCode_length]; decide) hpcb2) hpcb2 (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx26_4, hrb4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.run (k := 20) (by rw [towerRunCode_length]; decide) hpcb3) hpcb3 (by decide)
  have hx26_4eq : b4.getReg .x26 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) := by
    have h1 : b3.getReg .x5 = BitVec.ofNat 64 OFF_LEVEL_DESC := by rw [hx5_3]; decide
    rw [hx26_4, hrb3 .x27 (by decide), hrb2 .x27 (by decide), hrb1 .x27 (by decide), hrb0 .x27 (by decide),
        hra13_u2 .x27, hoth2 .x27 (by decide), hx27, h1, bv64_add]
  obtain ⟨b5, rb5, hpcb5, hmb5, hx23_5, hrb5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 21) (by rw [towerRunCode_length]; decide) hpcb4) hpcb4 hDesc0
      (i := 0) (by decide) (by rw [hx26_4eq, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨b6, rb6, hpcb6, hmb6, hx22_6, hrb6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 22) (by rw [towerRunCode_length]; decide) hpcb5) hpcb5 hDesc0
      (i := 1) (by decide) (by rw [hrb5 .x26 (by decide), hx26_4eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨b7, rb7, hpcb7, hmb7, hx21_7, hrb7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 23) (by rw [towerRunCode_length]; decide) hpcb6) hpcb6 hDesc0
      (i := 2) (by decide) (by rw [hrb6 .x26 (by decide), hrb5 .x26 (by decide), hx26_4eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨b8, rb8, hpcb8, hmb8, hx5_8, hrb8⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hS.run (k := 24) (by rw [towerRunCode_length]; decide) hpcb7) hpcb7 (by decide)
  obtain ⟨b9, rb9, hpcb9, hmb9, hx5_9, hrb9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.run (k := 25) (by rw [towerRunCode_length]; decide) hpcb8) hpcb8 (by decide)
  obtain ⟨b10, rb10, hpcb10, hmb10, hx19_10, hrb10⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 26) (by rw [towerRunCode_length]; decide) hpcb9) hpcb9 (by decide)
  have rbAll := (((((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10
  have hmb_a13 : b10.mem = a13.mem :=
    hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0)))))))))
  have hDescEq : ∀ off, off < 64 → rdW a13 (sb + OFF_LEVEL_DESC + off) = rdW s (sb + OFF_LEVEL_DESC + off) := fun off ho =>
    hmo13 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega) (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK; omega)
  have hothB : ∀ r, r ≠ .x5 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 →
      b10.getReg r = s.getReg r := fun r hr =>
    (hrb10 r hr.2.1).trans ((hrb9 r hr.1).trans ((hrb8 r hr.1).trans ((hrb7 r hr.2.2.2.1).trans
      ((hrb6 r hr.2.2.2.2.1).trans ((hrb5 r hr.2.2.2.2.2.1).trans ((hrb4 r hr.2.2.2.2.2.2.2.2).trans
        ((hrb3 r hr.1).trans ((hrb2 r hr.2.2.2.2.2.2.1).trans ((hrb1 r hr.2.2.2.2.2.2.2.1).trans
          ((hrb0 r hr.2.2.1).trans ((hra13_u2 r).trans (hoth2 r hr.1))))))))))))
  refine ⟨b10, ra013.thenDo rbAll, hpcb10, hmo13.trans (MemOnlyIn.of_mem_eq hmb_a13 _ _),
    runSavedFrame_of_mem_eq hF13 (fun _ _ => by unfold rdW MachineState.getMem; rw [hmb_a13]),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (hothB .x27 (by decide)).trans hx27⟩,
    hothB .x2 (by decide), hothB .x3 (by decide), hothB .x4 (by decide)⟩
  · have h1 : b8.getReg .x5 = BitVec.ofNat 64 0x46A000 := by rw [hx5_8]; decide
    have h2 : b9.getReg .x5 = BitVec.ofNat 64 (sb + 0x46A000) := by
      rw [hx5_9, hrb8 .x27 (by decide), hrb7 .x27 (by decide), hrb6 .x27 (by decide), hrb5 .x27 (by decide),
          hrb4 .x27 (by decide), hrb3 .x27 (by decide), hrb2 .x27 (by decide), hrb1 .x27 (by decide),
          hrb0 .x27 (by decide), hra13_u2 .x27, hoth2 .x27 (by decide), hx27, h1, bv64_add]
    rw [hx19_10, h2, Common.bv64_add_sext12_nat (by decide)]; congr 1
  · rw [hrb10 .x20 (by decide), hrb9 .x20 (by decide), hrb8 .x20 (by decide), hrb7 .x20 (by decide),
        hrb6 .x20 (by decide), hrb5 .x20 (by decide), hrb4 .x20 (by decide), hrb3 .x20 (by decide),
        hrb2 .x20 (by decide), hrb1 .x20 (by decide), hx20_0, hra13_u2 .x5, hx5_2eq, Common.bv64_add_sext12_nat (by decide)]
  · rw [hrb10 .x21 (by decide), hrb9 .x21 (by decide), hrb8 .x21 (by decide), hx21_7]
    have : rdW b6 (sb + OFF_LEVEL_DESC + 8 * 2) = rdW s (sb + OFF_LEVEL_DESC + 16) := by
      have h' : rdW b6 (sb + OFF_LEVEL_DESC + 8 * 2) = rdW a13 (sb + OFF_LEVEL_DESC + 16) := by
        unfold rdW MachineState.getMem; rw [hmb6, hmb5, hmb4, hmb3, hmb2, hmb1, hmb0]
      exact h'.trans (hDescEq 16 (by decide))
    rw [this]; exact hSt.hHeader.2.2.1
  · rw [hrb10 .x22 (by decide), hrb9 .x22 (by decide), hrb8 .x22 (by decide), hrb7 .x22 (by decide), hx22_6]
    have : rdW b5 (sb + OFF_LEVEL_DESC + 8 * 1) = rdW s (sb + OFF_LEVEL_DESC + 8) := by
      have h' : rdW b5 (sb + OFF_LEVEL_DESC + 8 * 1) = rdW a13 (sb + OFF_LEVEL_DESC + 8) := by
        unfold rdW MachineState.getMem; rw [hmb5, hmb4, hmb3, hmb2, hmb1, hmb0]
      exact h'.trans (hDescEq 8 (by decide))
    rw [this]; exact hSt.hHeader.2.1
  · rw [hrb10 .x23 (by decide), hrb9 .x23 (by decide), hrb8 .x23 (by decide), hrb7 .x23 (by decide),
        hrb6 .x23 (by decide), hx23_5]
    have : rdW b4 (sb + OFF_LEVEL_DESC + 8 * 0) = rdW s (sb + OFF_LEVEL_DESC) := by
      have h' : rdW b4 (sb + OFF_LEVEL_DESC + 8 * 0) = rdW a13 (sb + OFF_LEVEL_DESC + 0) := by
        unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1, hmb0]
      exact h'.trans (hDescEq 0 (by decide))
    rw [this]; exact hSt.hHeader.1
  · rw [hrb10 .x24 (by decide), hrb9 .x24 (by decide), hrb8 .x24 (by decide), hrb7 .x24 (by decide),
        hrb6 .x24 (by decide), hrb5 .x24 (by decide), hrb4 .x24 (by decide), hrb3 .x24 (by decide),
        hx24_2, hrb1 .x13 (by decide), hrb0 .x13 (by decide), hra13_u2 .x13, hoth2 .x13 (by decide), hx13]
  · rw [hrb10 .x25 (by decide), hrb9 .x25 (by decide), hrb8 .x25 (by decide), hrb7 .x25 (by decide),
        hrb6 .x25 (by decide), hrb5 .x25 (by decide), hrb4 .x25 (by decide), hrb3 .x25 (by decide),
        hrb2 .x25 (by decide), hx25_1, hrb0 .x10 (by decide), hra13_u2 .x10, hoth2 .x10 (by decide), hx10]
  · rw [hrb10 .x26 (by decide), hrb9 .x26 (by decide), hrb8 .x26 (by decide), hrb7 .x26 (by decide),
        hrb6 .x26 (by decide), hrb5 .x26 (by decide), hx26_4eq]

/-- Deterministic epilogue `[103..116]` of `towerRunCode` (`14` steps):
restores `ra, s0..s10` from `sb + OFF_TOWER_STACK`, preserves `a0`, returns to `ret`! -/
theorem towerRun_epilogue {regions : MemoryRegions} {image : Image}
    {myBase sb k outPtr ret : Nat} {B : TowerBases} {s s0 : State}
    (hS : TowerRunnerSlices image myBase B)
    (hStack : BufOk regions image (sb + OFF_TOWER_STACK) 512 true)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_RUN + 103))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 128))
    (hF : RunSavedFrame s s0 sb k outPtr)
    (hra0 : s0.getReg .x1 = pcAt ret)
    (hOth : s.getReg .x2 = s0.getReg .x2 ∧ s.getReg .x3 = s0.getReg .x3 ∧
      s.getReg .x4 = s0.getReg .x4 ∧ s.getReg .x27 = s0.getReg .x27) :
    ∃ sf : State, GuardedRuns regions image s sf 14 14 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧ sf.getReg .x10 = s.getReg .x10 ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s0.getReg r) := by
  have hStackLt := hStack.lt_pow64
  obtain ⟨u0, r0, hpc0, hm0, hx5_0, hr0⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 103) (by rw [towerRunCode_length]; decide) hpc) hpc (by decide)
  have hx5_0eq : u0.getReg .x5 = BitVec.ofNat 64 (sb + OFF_TOWER_STACK) := by
    rw [hx5_0, hx20]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (signExtend12 (BitVec.ofInt 12 (-128))).toNat = 2 ^ 64 - 128 by decide]; omega
  obtain ⟨u1, r1, hpc1, hm1, hx1_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 104) (by rw [towerRunCode_length]; decide) hpc0) hpc0 hStack.toRead
      (i := 0) (by decide) (by rw [hx5_0eq, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx8_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 105) (by rw [towerRunCode_length]; decide) hpc1) hpc1 hStack.toRead
      (i := 1) (by decide) (by rw [hr1 .x5 (by decide), hx5_0eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx9_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 106) (by rw [towerRunCode_length]; decide) hpc2) hpc2 hStack.toRead
      (i := 2) (by decide) (by rw [hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx18_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 107) (by rw [towerRunCode_length]; decide) hpc3) hpc3 hStack.toRead
      (i := 3) (by decide) (by rw [hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u5, r5, hpc5, hm5, hx19_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 108) (by rw [towerRunCode_length]; decide) hpc4) hpc4 hStack.toRead
      (i := 4) (by decide) (by rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx20_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 109) (by rw [towerRunCode_length]; decide) hpc5) hpc5 hStack.toRead
      (i := 5) (by decide) (by rw [hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5 (by decide), hx5_0eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  have r06 := (((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  have hx5_6 : u6.getReg .x5 = BitVec.ofNat 64 (sb + OFF_TOWER_STACK) :=
    (hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
      ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans hx5_0eq)))))
  obtain ⟨u7, r7, hpc7, hm7, hx21_7, hr7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 110) (by rw [towerRunCode_length]; decide) hpc6) hpc6 hStack.toRead
      (i := 6) (by decide) (by rw [hx5_6, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u8, r8, hpc8, hm8, hx22_8, hr8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 111) (by rw [towerRunCode_length]; decide) hpc7) hpc7 hStack.toRead
      (i := 7) (by decide) (by rw [hr7 .x5 (by decide), hx5_6, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u9, r9, hpc9, hm9, hx23_9, hr9⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 112) (by rw [towerRunCode_length]; decide) hpc8) hpc8 hStack.toRead
      (i := 8) (by decide) (by rw [hr8 .x5 (by decide), hr7 .x5 (by decide), hx5_6, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u10, r10, hpc10, hm10, hx24_10, hr10⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 113) (by rw [towerRunCode_length]; decide) hpc9) hpc9 hStack.toRead
      (i := 9) (by decide) (by rw [hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5 (by decide), hx5_6, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u11, r11, hpc11, hm11, hx25_11, hr11⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 114) (by rw [towerRunCode_length]; decide) hpc10) hpc10 hStack.toRead
      (i := 10) (by decide) (by rw [hr10 .x5 (by decide), hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5 (by decide), hx5_6, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u12, r12, hpc12, hm12, hx26_12, hr12⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 115) (by rw [towerRunCode_length]; decide) hpc11) hpc11 hStack.toRead
      (i := 11) (by decide) (by rw [hr11 .x5 (by decide), hr10 .x5 (by decide), hr9 .x5 (by decide), hr8 .x5 (by decide), hr7 .x5 (by decide), hx5_6, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  have hmu12 : u12.mem = s.mem :=
    hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))))))))
  have hx1_12 : u12.getReg .x1 = pcAt ret := by
    rw [hr12 .x1 (by decide), hr11 .x1 (by decide), hr10 .x1 (by decide), hr9 .x1 (by decide),
        hr8 .x1 (by decide), hr7 .x1 (by decide), hr6 .x1 (by decide), hr5 .x1 (by decide),
        hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1_1]
    unfold rdW MachineState.getMem; rw [hm0]; exact hF.1.trans hra0
  obtain ⟨sf, r13, hpcf, hm13, hr13⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hS.run (k := 116) (by rw [towerRunCode_length]; decide) hpc12) hpc12 hx1_12 hret
  have rAll := ((((((r06.thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13
  have hmAll : sf.mem = s.mem := hm13.trans hmu12
  refine ⟨sf, rAll, hpcf, hmAll,
    (hr13 .x10).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans
      ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans
        ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans
          ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans
            (hr0 .x10 (by decide)))))))))))))),
    fun r hr => ?_⟩
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · rw [getReg_x0, getReg_x0]
  · exact (hr13 .x1).trans (hx1_12.trans hra0.symm)
  · exact (hr13 .x2).trans ((hr12 .x2 (by decide)).trans ((hr11 .x2 (by decide)).trans ((hr10 .x2 (by decide)).trans
      ((hr9 .x2 (by decide)).trans ((hr8 .x2 (by decide)).trans ((hr7 .x2 (by decide)).trans
        ((hr6 .x2 (by decide)).trans ((hr5 .x2 (by decide)).trans ((hr4 .x2 (by decide)).trans
          ((hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide)).trans ((hr1 .x2 (by decide)).trans
            ((hr0 .x2 (by decide)).trans hOth.1)))))))))))))
  · exact (hr13 .x3).trans ((hr12 .x3 (by decide)).trans ((hr11 .x3 (by decide)).trans ((hr10 .x3 (by decide)).trans
      ((hr9 .x3 (by decide)).trans ((hr8 .x3 (by decide)).trans ((hr7 .x3 (by decide)).trans
        ((hr6 .x3 (by decide)).trans ((hr5 .x3 (by decide)).trans ((hr4 .x3 (by decide)).trans
          ((hr3 .x3 (by decide)).trans ((hr2 .x3 (by decide)).trans ((hr1 .x3 (by decide)).trans
            ((hr0 .x3 (by decide)).trans hOth.2.1)))))))))))))
  · exact (hr13 .x4).trans ((hr12 .x4 (by decide)).trans ((hr11 .x4 (by decide)).trans ((hr10 .x4 (by decide)).trans
      ((hr9 .x4 (by decide)).trans ((hr8 .x4 (by decide)).trans ((hr7 .x4 (by decide)).trans
        ((hr6 .x4 (by decide)).trans ((hr5 .x4 (by decide)).trans ((hr4 .x4 (by decide)).trans
          ((hr3 .x4 (by decide)).trans ((hr2 .x4 (by decide)).trans ((hr1 .x4 (by decide)).trans
            ((hr0 .x4 (by decide)).trans hOth.2.2.1)))))))))))))
  · rw [hr13 .x8, hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide),
        hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide),
        hr3 .x8 (by decide), hx8_2]; unfold rdW MachineState.getMem; rw [hm1, hm0]; exact hF.2.1
  · rw [hr13 .x9, hr12 .x9 (by decide), hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide),
        hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide),
        hx9_3]; unfold rdW MachineState.getMem; rw [hm2, hm1, hm0]; exact hF.2.2.1
  · rw [hr13 .x18, hr12 .x18 (by decide), hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide),
        hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide),
        hx18_4]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1, hm0]; exact hF.2.2.2.1
  · rw [hr13 .x19, hr12 .x19 (by decide), hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide),
        hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide),
        hx19_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1, hm0]; exact hF.2.2.2.2.1
  · rw [hr13 .x20, hr12 .x20 (by decide), hr11 .x20 (by decide), hr10 .x20 (by decide), hr9 .x20 (by decide),
        hr8 .x20 (by decide), hr7 .x20 (by decide),
        hx20_6]; unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1, hm0]; exact hF.2.2.2.2.2.1
  · rw [hr13 .x21, hr12 .x21 (by decide), hr11 .x21 (by decide), hr10 .x21 (by decide), hr9 .x21 (by decide),
        hr8 .x21 (by decide), hx21_7]; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hF.2.2.2.2.2.2.1
  · rw [hr13 .x22, hr12 .x22 (by decide), hr11 .x22 (by decide), hr10 .x22 (by decide), hr9 .x22 (by decide),
        hx22_8]; unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hF.2.2.2.2.2.2.2.1
  · rw [hr13 .x23, hr12 .x23 (by decide), hr11 .x23 (by decide), hr10 .x23 (by decide),
        hx23_9]; unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hF.2.2.2.2.2.2.2.2.1
  · rw [hr13 .x24, hr12 .x24 (by decide), hr11 .x24 (by decide),
        hx24_10]; unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hF.2.2.2.2.2.2.2.2.2.1
  · rw [hr13 .x25, hr12 .x25 (by decide),
        hx25_11]; unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hF.2.2.2.2.2.2.2.2.2.2.1
  · rw [hr13 .x26, hx26_12]; unfold rdW MachineState.getMem; rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hF.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (hr13 .x27).trans ((hr12 .x27 (by decide)).trans ((hr11 .x27 (by decide)).trans ((hr10 .x27 (by decide)).trans
      ((hr9 .x27 (by decide)).trans ((hr8 .x27 (by decide)).trans ((hr7 .x27 (by decide)).trans
        ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans
          ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans
            ((hr0 .x27 (by decide)).trans hOth.2.2.2)))))))))))))

-- =====================================================================
-- Section 3: Deterministic Level-1 Post-Sample Step (`[60..93]`)
-- =====================================================================

/-- Deterministic Level-1 consumer post-sample step `[60..93]` of `towerRunCode`:
- `optW = none` (`a0 = 0#64`): jumps `[60] → 102` (ret_abort),
- `optW = some w` + MISS + store ok: updates 1-slot `(1, c)` to `some w`, jumps to `94` (`inner_next`),
- `optW = some w` + MISS + store fail: jumps to `102` (ret_abort),
- `optW = some w` + HIT + `step3IsShort`: updates 1-slot `(1, c)` to `none`, writes verified short vector
  to `outPtr`, jumps to `103` (`epilogue`) with `a0 = 1#64` and `Step3VerifiedVec s0 sb k m wOut vOut`!,
- `optW = some w` + HIT + not short: updates 1-slot `(1, c)` to `none`, falls through to `94` (`inner_next`).
Preserves `[sb + OFF_TOWER_STACK, sb + OFF_TOWER_STACK + 128)` (saved frame + `outer`/`inner`) verbatim! -/
theorem towerRun_lvl1Post {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {myBase sb outPtr curEpoch : Nat}
    {B : TowerBases} {s0 s : State} {arena1 : TowerArenaState cfg.m} {q1 : Nat}
    {optW : Option (Fin cfg.m → Int)}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hSt0 : TowerStaticValid regions image cfg sb outPtr s)
    (hME0 : MemExcept s0 s (TowerWritten cfg sb outPtr))
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_RUN + 60))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64))
    (hR : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch s)
    (hF : RunSavedFrame s s0 sb cfg.k outPtr)
    (hRes : match optW with
      | none => s.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q1 s
      | some w =>
        s.getReg .x10 = 1#64 ∧
        TowerMemValid regions image cfg sb outPtr curEpoch s arena1 q1 ∧
        readIntVec s (sb + wCurOff 1) cfg.m = w ∧
        cfg.lvlMem 2 w ∧ VecRange59 w) :
    ∃ sf : State, GuardedRunsLe regions image s sf
        (towerLevelOverhead cfg 1 + 5500080) (towerLevelOverhead cfg 1 + 5500080) ∧
      MemExcept s sf (TowerWritten cfg sb outPtr) ∧
      (∀ off, off < 128 → rdW sf (sb + OFF_TOWER_STACK + off) = rdW s (sb + OFF_TOWER_STACK + off)) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      match optW with
      | none => sf.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch q1 sf
      | some w =>
        let c := towerCoset cfg 1 w
        match arena1.oneSlot 1 c with
        | none =>
          if towerStoreCheck cfg 1 w then
            sf.pc = pcAt (myBase + TOWER_OFF_RUN + 94) ∧
            TowerMemValid regions image cfg sb outPtr curEpoch sf (arena1.setOneSlot 1 c (some w)) q1
          else
            sf.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch q1 sf
        | some wOld =>
          let wOut : Fin cfg.m → Int := fun j => (w j + wOld j) / 2
          let ar2 := arena1.setOneSlot 1 c none
          if step3IsShort s0 sb cfg.k cfg.m wOut then
            sf.pc = pcAt (myBase + TOWER_OFF_RUN + 103) ∧
            sf.getReg .x10 = 1#64 ∧
            Step3VerifiedVec s0 sb cfg.k cfg.m wOut (fun i => rdW sf (outPtr + 8 * i.val))
          else
            sf.pc = pcAt (myBase + TOWER_OFF_RUN + 94) ∧
            TowerMemValid regions image cfg sb outPtr curEpoch sf ar2 q1 := by
  have hCfg := hSt0.hCfg
  have hm1 : 1 ≤ cfg.m := by have := hCfg.hm40; omega
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hk1 : 1 ≤ cfg.k := by have := hCfg.hmk; omega
  have hk65 := hCfg.hk65
  have hLf4 := hCfg.hLf4
  have hl1 : 1 ≤ (1 : Nat) := le_refl 1
  have hlL : 1 ≤ cfg.L_f := by omega
  have hEnd := hCfg.hArenaEnd
  have hStack := hSt0.hStackBuf
  have hSpTop : BufOk regions image (sb + OFF_TOWER_STACK + 128) 4 true := by
    have hsub := bufOk_sub hStack (offW := 16) (len := 4) (by decide)
    rwa [show sb + OFF_TOWER_STACK + 8 * 16 = sb + OFF_TOWER_STACK + 128 by omega] at hsub
  have hStackLt := hStack.lt_pow64
  have hWCur0Eq : sb + wCurOff 0 = sb + OFF_VEC_SCRATCH := by unfold wCurOff; omega
  have hWCur1Eq : sb + wCurOff 1 = sb + OFF_VEC_SCRATCH + 640 := by
    unfold wCurOff VEC_STRIDE; rw [Nat.one_mul, Nat.add_assoc]
  cases optW with
  | none =>
    dsimp only
    rcases hRes with ⟨hx10_0, hAS0⟩
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 60) (by rw [towerRunCode_length]; decide) hpc) hpc
        (by rw [hx10_0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
    refine ⟨sf, (GuardedRunsLe.of_exact rf).mono (by unfold towerLevelOverhead; omega)
        (by unfold towerLevelOverhead; omega),
      MemExcept.of_mem_eq hmf _, fun _ _ => by unfold rdW MachineState.getMem; rw [hmf],
      fun r _ _ => hrf r, hpcf, towerAbortSafe_of_mem_eq hAS0 hmf⟩
  | some w =>
    dsimp only
    rcases hRes with ⟨hx10_1, hMem1, hReadW, hLvlW, hRngW⟩
    have hSt1 := hMem1.hStatic
    have hdl := hCfg.hDescOk 1 hl1 hlL
    set c := towerCoset cfg 1 w
    have hcLt : c < 2 ^ (cfg.desc 1).a := flagPhiBits_toNat_lt hdl.2.2.2.2.2.2.2.2.1 (by have := hdl.2.1; omega)
    have hmb : levelMetaBytes 1 (cfg.desc 1).a = 2 * 2 ^ (cfg.desc 1).a := by unfold levelMetaBytes; rfl
    have hdb : levelDataBytes 1 (cfg.desc 1).a cfg.fifoCap cfg.slotWords = 8 * cfg.slotWords * 2 ^ (cfg.desc 1).a := by
      unfold levelDataBytes; simp only [show (1 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
    -- [60..62]: BEQ nt, a0 = x9 + 640 = wCur[1], JAL towerHashCur
    obtain ⟨u1, r1, hpc1, hm1s, hr1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 60) (by rw [towerRunCode_length]; decide) hpc) hpc
        (by rw [hx10_1, getReg_x0]; decide)
    obtain ⟨u2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 61) (by rw [towerRunCode_length]; decide) hpc1) hpc1 (by decide)
    have hpcH : pcAt (myBase + TOWER_OFF_RUN + 62) +
        signExtend21 (relJalOff (TOWER_OFF_RUN + 62) TOWER_OFF_HASH) = pcAt (myBase + TOWER_OFF_HASH) :=
      pcAt_jl myBase (by omega) (by decide) (by decide)
    obtain ⟨u3, r3, hpc3, hm3, hx1_3, hr3⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.run (k := 62) (by rw [towerRunCode_length]; decide) hpc2) hpc2 hpcH (by decide)
    have hm3s : u3.mem = s.mem := hm3.trans (hm2.trans hm1s)
    have hsav3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u3.getReg r = s.getReg r := fun r hr h1' =>
      (hr3 r h1').trans ((hr2 r (isBabaiSaved_ne_run hr).2.2.2.1).trans (hr1 r))
    obtain ⟨h1, rh1, hpch1, hmh1, hsavh1, hx10_h1⟩ :=
      towerHashCur_spec (regions := regions) hS hB hmy (hSt1.hDescBuf 1 hlL)
        (by simpa only [LevelDescMem, rdW, MachineState.getMem, hm3s] using hSt1.hDescMem 1 hl1 hlL)
        (hSt1.hFlagBuf 1 hl1 hlL) (hSt1.hWCurBuf 1 (by decide)).toRead
        (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
        hm1 hm65 hdl.2.2.2.1 hdl.2.2.2.2.1 hdl.2.2.2.2.2.1 hdl.2.2.2.2.2.2.1 hdl.2.2.2.2.2.2.2.1
        (by have := hdl.2.2.2.2.2.2.2.2.1; have := hdl.2.1; omega) hdl.2.2.2.2.2.2.2.2.2.2.2.1
        (fun i hi => by simpa only [rdW, MachineState.getMem, hm3s] using hSt1.hFlagMem 1 hl1 hlL i hi)
        (by unfold TOWER_OFF_RUN; omega) hpc3 hx1_3
        (by rw [hr3 .x10 (by decide), hx10_2, hr1 .x9, hx9, Common.bv64_add_sext12_nat (by decide), hWCur1Eq])
        ((hsav3 .x18 (by decide) (by decide)).trans hx18)
        ((hsav3 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1)
    have hmh1s : h1.mem = s.mem := hmh1.trans hm3s
    have hx10_h1eq : h1.getReg .x10 = BitVec.ofNat 64 c := by
      have hreadEq : readIntVec u3 (sb + wCurOff 1) cfg.m = w := by
        rw [← hReadW]; exact funext fun j => by unfold readIntVec rdW MachineState.getMem; rw [hm3s]
      rw [hx10_h1, hreadEq]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm)
    have hsavh1_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → h1.getReg r = s.getReg r := fun r hr h1' =>
      (hsavh1 r hr).trans (hsav3 r hr h1')
    -- [63..68]: SD c at spRun+0, call oneSlotMetaCheckSet
    obtain ⟨p1, rp1, hpcp1, hrdp1, hothp1, hrp1⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 63) (by rw [towerRunCode_length]; decide) hpch1) hpch1 hStack
        (i := 16) (by decide) (by rw [hsavh1_s .x20 (by decide) (by decide), hR.2.1, sext12_zero, BitVec.add_zero])
    obtain ⟨p2, rp2, hpcp2, hmp2, hx11_p2, hrp2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 64) (by rw [towerRunCode_length]; decide) hpcp1) hpcp1 (by decide)
    obtain ⟨p3, rp3, hpcp3, hmp3, hx10_p3, hrp3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 65) (by rw [towerRunCode_length]; decide) hpcp2) hpcp2
        (hSt1.hDescBuf 1 hlL) (i := 0) (by decide)
        (by rw [hrp2 .x18 (by decide), hrp1 .x18, hsavh1_s .x18 (by decide) (by decide), hx18,
                sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
    obtain ⟨p4, rp4, hpcp4, hmp4, hx12_p4, hrp4⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hS.run (k := 66) (by rw [towerRunCode_length]; decide) hpcp3) hpcp3 (by decide)
    obtain ⟨p5, rp5, hpcp5, hmp5, hx12_p5, hrp5⟩ :=
      step_ori_ex (regions := regions) (fetch_of_slice hS.run (k := 67) (by rw [towerRunCode_length]; decide) hpcp4) hpcp4 (by decide)
    have hpcOM : pcAt (myBase + TOWER_OFF_RUN + 68) +
        signExtend21 (relJalOff (myBase + TOWER_OFF_RUN + 68) B.oneSlotMeta) = pcAt B.oneSlotMeta :=
      pcAt_jl_abs (by unfold TOWER_OFF_RUN; omega) (by have := hB.hSmall; omega)
    obtain ⟨p6, rp6, hpcp6, hmp6, hx1_p6, hrp6⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.run (k := 68) (by rw [towerRunCode_length]; decide) hpcp5) hpcp5 hpcOM (by decide)
    have rp16 := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6)
    have hmp6_p1 : p6.mem = p1.mem := hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans hmp2)))
    have hmo_p6 : MemOnlyIn s p6 (sb + OFF_TOWER_STACK + 128) (sb + OFF_TOWER_STACK + 136) := fun a ha hd => by
      have : rdW p6 a = rdW p1 a := by unfold rdW MachineState.getMem; rw [hmp6_p1]
      rw [this, hothp1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmh1s]
    have hsav_p6 : ∀ r, IsBabaiSaved r → r ≠ .x1 → p6.getReg r = s.getReg r := fun r hr h1' => by
      have hne := isBabaiSaved_ne_run hr
      exact (hrp6 r h1').trans ((hrp5 r hne.2.2.2.2.2.1).trans ((hrp4 r hne.2.2.2.2.2.1).trans
        ((hrp3 r hne.2.2.2.1).trans ((hrp2 r hne.2.2.2.2.1).trans ((hrp1 r).trans (hsavh1_s r hr h1'))))))
    have h4mb : 4 * (levelMetaBytes 1 (cfg.desc 1).a / 8) = 2 ^ (cfg.desc 1).a := by
      have hpow4 : 4 ∣ 2 ^ (cfg.desc 1).a := by
        have : 2 ^ (cfg.desc 1).a = 4 * 2 ^ ((cfg.desc 1).a - 2) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, show 2 + ((cfg.desc 1).a - 2) = (cfg.desc 1).a by omega]
        exact ⟨2 ^ ((cfg.desc 1).a - 2), this⟩
      rw [hmb]; omega
    have hdivLt : c / 4 < levelMetaBytes 1 (cfg.desc 1).a / 8 := by omega
    have htagLt : (occTag16 curEpoch).toNat < 2 ^ 16 := by
      unfold occTag16; rw [bv64_toNat_eq (by have := hMem1.hEpochLt; omega)]; have := hMem1.hEpochLt; omega
    obtain ⟨om, rom, hpcom, hmo_om, hsav_om, hoth_om, hres_om⟩ :=
      oneSlotMetaCheckSet_spec (regions := regions) hB.hOneSlotMeta (hSt1.hMetaBuf 1 hl1 hlL)
        hdivLt (lt_of_lt_of_le hcLt (Nat.pow_le_pow_right (by decide) (by omega))) htagLt
        (by unfold TOWER_OFF_RUN; omega) hpcp6 hx1_p6
        (by rw [hrp6 .x10 (by decide), hrp5 .x10 (by decide), hrp4 .x10 (by decide), hx10_p3]
            have : rdW p2 (sb + OFF_LEVEL_DESC + 64 * 1 + 8 * 0) = rdW s (sb + OFF_LEVEL_DESC + 64 * 1) := by
              have h1' : rdW p2 (sb + OFF_LEVEL_DESC + 64 * 1 + 8 * 0) = rdW p1 (sb + OFF_LEVEL_DESC + 64 * 1) := by
                unfold rdW MachineState.getMem; rw [hmp2, Nat.mul_zero, Nat.add_zero]
              rw [h1', hothp1 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                  (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK; omega)]
              unfold rdW MachineState.getMem; rw [hmh1s]
            rw [this]; exact (hSt1.hDescMem 1 hl1 hlL).1)
        (by rw [hrp6 .x11 (by decide), hrp5 .x11 (by decide), hrp4 .x11 (by decide),
                hrp3 .x11 (by decide), hx11_p2, hrp1 .x10, hx10_h1eq])
        (by rw [hrp6 .x12 (by decide), hx12_p5, hx12_p4, hrp3 .x24 (by decide), hrp2 .x24 (by decide),
                hrp1 .x24, hsavh1_s .x24 (by decide) (by decide), hR.2.2.2.2.2.1]
            exact occTag16_bitops_run hMem1.hEpochLt)
    have hsav_om_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → om.getReg r = s.getReg r := fun r hr h1' =>
      (hsav_om r hr).trans (hsav_p6 r hr h1')
    have hmeta_p6_eq : ∀ c', c' < 2 ^ (cfg.desc 1).a → rdMeta16 p6 (cfg.desc 1).metaPtr c' = rdMeta16 s (cfg.desc 1).metaPtr c' := fun c' hc' => by
      unfold rdMeta16
      have hdiv : 8 * (c' / 4) < levelMetaBytes 1 (cfg.desc 1).a := by rw [hmb]; omega
      rw [hmo_p6 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
    -- [69..76]: SD hit at spRun+8, call fifoSlotPtr(dataPtr_1, c, 1, 0, slotWords), reload hit
    obtain ⟨q1s, rq1, hpcq1, hrdq1, hothq1, hrq1⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 69) (by rw [towerRunCode_length]; decide) hpcom) hpcom hStack
        (i := 17) (by decide) (by rw [hsav_om_s .x20 (by decide) (by decide), hR.2.1, Common.bv64_add_sext12_nat (by decide)])
    obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 70) (by rw [towerRunCode_length]; decide) hpcq1) hpcq1
        (hSt1.hDescBuf 1 hlL) (i := 1) (by decide)
        (by rw [hrq1 .x18, hsav_om_s .x18 (by decide) (by decide), hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
    obtain ⟨q3, rq3, hpcq3, hmq3, hx11_q3, hrq3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 71) (by rw [towerRunCode_length]; decide) hpcq2) hpcq2
        hStack.toRead (i := 16) (by decide)
        (by rw [hrq2 .x20 (by decide), hrq1 .x20, hsav_om_s .x20 (by decide) (by decide), hR.2.1, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨q4, rq4, hpcq4, hmq4, hx12_q4, hrq4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hS.run (k := 72) (by rw [towerRunCode_length]; decide) hpcq3) hpcq3 (by decide)
    obtain ⟨q5, rq5, hpcq5, hmq5, hx13_q5, hrq5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hS.run (k := 73) (by rw [towerRunCode_length]; decide) hpcq4) hpcq4 (by decide)
    obtain ⟨q6, rq6, hpcq6, hmq6, hx14_q6, hrq6⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 74) (by rw [towerRunCode_length]; decide) hpcq5) hpcq5 (by decide)
    have hpcSP : pcAt (myBase + TOWER_OFF_RUN + 75) +
        signExtend21 (relJalOff (myBase + TOWER_OFF_RUN + 75) B.fifoSlotPtr) = pcAt B.fifoSlotPtr :=
      pcAt_jl_abs (by unfold TOWER_OFF_RUN; omega) (by have := hB.hSmall; omega)
    obtain ⟨q7, rq7, hpcq7, hmq7, hx1_q7, hrq7⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.run (k := 75) (by rw [towerRunCode_length]; decide) hpcq6) hpcq6 hpcSP (by decide)
    have rq17 := ((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7)
    have hmq7_q1 : q7.mem = q1s.mem := hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans hmq2))))
    have hsav_q7 : ∀ r, IsBabaiSaved r → r ≠ .x1 → q7.getReg r = s.getReg r := fun r hr h1' => by
      have hne := isBabaiSaved_ne_run hr
      exact (hrq7 r h1').trans ((hrq6 r hne.2.2.2.2.2.2.2).trans ((hrq5 r hne.2.2.2.2.2.2.1).trans
        ((hrq4 r hne.2.2.2.2.2.1).trans ((hrq3 r hne.2.2.2.2.1).trans
          ((hrq2 r hne.2.2.2.1).trans ((hrq1 r).trans (hsav_om_s r hr h1')))))))
    have hSlotEq : fifoSlotAddr (cfg.desc 1).dataPtr 1 cfg.slotWords c 0 = oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c := by
      unfold fifoSlotAddr oneSlotDataAddr; simp only [Nat.mul_one, Nat.add_zero]
    have hSlotInD : (cfg.desc 1).dataPtr ≤ oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c ∧
        oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c + 8 * cfg.slotWords ≤
          (cfg.desc 1).dataPtr + levelDataBytes 1 (cfg.desc 1).a cfg.fifoCap cfg.slotWords := by
      have h1' : (c + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc 1).a * cfg.slotWords := Nat.mul_le_mul_right _ hcLt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc 1).a)] at h1'
      have hmul : 8 * cfg.slotWords * 2 ^ (cfg.desc 1).a = 8 * (cfg.slotWords * 2 ^ (cfg.desc 1).a) := by ring
      unfold oneSlotDataAddr; rw [hdb, hmul]; omega
    have hleW := hdl.2.2.2.2.2.2.2.2.2.1
    have hSlotBuf : BufOk regions image (oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c) (wordsPerVec (cfg.babai 1).B) true := by
      have hdbW : levelDataBytes 1 (cfg.desc 1).a cfg.fifoCap cfg.slotWords / 8 = cfg.slotWords * 2 ^ (cfg.desc 1).a := by
        rw [hdb, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      exact bufOk_sub (hSt1.hDataBuf 1 hl1 hlL) (offW := c * cfg.slotWords) (len := wordsPerVec (cfg.babai 1).B) (by
        rw [hdbW]
        have h1' : (c + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc 1).a * cfg.slotWords := Nat.mul_le_mul_right _ hcLt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc 1).a)] at h1'; omega)
    obtain ⟨sp1, rsp1, hpcsp1, hmsp1, hx10_sp1, hrsp1⟩ :=
      fifoSlotPtr_spec (regions := regions) (dataBase := (cfg.desc 1).dataPtr) (coset := c) (cap := 1) (slotIdx := 0) (slotWords := cfg.slotWords)
        hB.hFifoSlotPtr (by rw [hSlotEq]; omega)
        (by unfold TOWER_OFF_RUN; omega) hpcq7 hx1_q7
        (by rw [hrq7 .x10 (by decide), hrq6 .x10 (by decide), hrq5 .x10 (by decide), hrq4 .x10 (by decide),
                hrq3 .x10 (by decide), hx10_q2]
            have : rdW q1s (sb + OFF_LEVEL_DESC + 64 * 1 + 8 * 1) = rdW s (sb + OFF_LEVEL_DESC + 64 * 1 + 8) := by
              rw [hothq1 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega) (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK; omega),
                  hmo_om _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega) (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega),
                  hmo_p6 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega) (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK; omega)]
            rw [this]; exact (hSt1.hDescMem 1 hl1 hlL).2.1)
        (by rw [hrq7 .x11 (by decide), hrq6 .x11 (by decide), hrq5 .x11 (by decide), hrq4 .x11 (by decide), hx11_q3]
            have : rdW q2 (sb + OFF_TOWER_STACK + 8 * 16) = BitVec.ofNat 64 c := by
              have h1' : rdW q2 (sb + OFF_TOWER_STACK + 8 * 16) = rdW q1s (sb + OFF_TOWER_STACK + 8 * 16) := by
                unfold rdW MachineState.getMem; rw [hmq2]
              rw [h1', hothq1 _ (by omega) (by omega), hmo_om _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
              have h2' : rdW p6 (sb + OFF_TOWER_STACK + 8 * 16) = rdW p1 (sb + OFF_TOWER_STACK + 8 * 16) := by
                unfold rdW MachineState.getMem; rw [hmp6_p1]
              rw [h2', hrdp1, hx10_h1eq]
            exact this)
        (by rw [hrq7 .x12 (by decide), hrq6 .x12 (by decide), hrq5 .x12 (by decide), hx12_q4, sext12_ofNat (by decide)])
        (by rw [hrq7 .x13 (by decide), hrq6 .x13 (by decide), hx13_q5, sext12_zero])
        (by rw [hrq7 .x14 (by decide), hx14_q6, hrq5 .x21 (by decide), hrq4 .x21 (by decide),
                hrq3 .x21 (by decide), hrq2 .x21 (by decide), hrq1 .x21, hsav_om_s .x21 (by decide) (by decide), hR.2.2.1])
    obtain ⟨sp2, rsp2, hpcsp2, hmsp2, hx5_sp2, hrsp2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 76) (by rw [towerRunCode_length]; decide) hpcsp1) hpcsp1
        hStack.toRead (i := 17) (by decide)
        (by rw [hrsp1 .x20 (by decide), hsav_q7 .x20 (by decide) (by decide), hR.2.1, Common.bv64_add_sext12_nat (by decide)]) (by decide)
    have rTo77 : GuardedRunsLe regions image s sp2 (24 * cfg.m + 73) (24 * cfg.m + 75) :=
      ((((((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rh1).thenDo
        (GuardedRunsLe.of_exact rp16)).thenDo rom).thenDo
          (GuardedRunsLe.of_exact rq17)).thenDo (GuardedRunsLe.of_exact (rsp1.thenDo rsp2))).mono (by omega) (by omega)
    have hsp2_mem : sp2.mem = q1s.mem := hmsp2.trans (hmsp1.trans hmq7_q1)
    have hmo_sp2 : ∀ a, a < 2 ^ 64 →
        (a < sb + OFF_TOWER_STACK + 128 ∨ sb + OFF_TOWER_STACK + 144 ≤ a) →
        (a < (cfg.desc 1).metaPtr + 8 * (c / 4) ∨ (cfg.desc 1).metaPtr + 8 * (c / 4) + 8 ≤ a) →
        rdW sp2 a = rdW s a := fun a ha hsp hm => by
      have h1' : rdW sp2 a = rdW q1s a := by unfold rdW MachineState.getMem; rw [hsp2_mem]
      rw [h1', hothq1 a ha (by omega), hmo_om a ha hm, hmo_p6 a ha (by omega)]
    have hMemExc_sp2 : MemExcept s sp2 (TowerWritten cfg sb outPtr) := fun a ha hnotW =>
      hmo_sp2 a ha
        (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (by by_contra hIn; push Not at hIn; apply hnotW; exact towerWritten_of_meta hCfg hl1 hlL ⟨by omega, by omega⟩)
    have hsav_sp2 : ∀ r, IsBabaiSaved r → r ≠ .x1 → sp2.getReg r = s.getReg r := fun r hr h1' =>
      (hrsp2 r (isBabaiSaved_ne_run hr).1).trans ((hrsp1 r ⟨(isBabaiSaved_ne_run hr).1, (isBabaiSaved_ne_run hr).2.2.2.1⟩).trans (hsav_q7 r hr h1'))
    have hx10_sp2 : sp2.getReg .x10 = BitVec.ofNat 64 (oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c) := by
      rw [hrsp2 .x10 (by decide), hx10_sp1, hSlotEq]
    have hx5_sp2eq : sp2.getReg .x5 = om.getReg .x10 := by
      rw [hx5_sp2]; have : rdW sp1 (sb + OFF_TOWER_STACK + 8 * 17) = rdW q1s (sb + OFF_TOWER_STACK + 8 * 17) := by
        unfold rdW MachineState.getMem; rw [hmsp1, hmq7_q1]
      rw [this, hrdq1]
    have hSt_sp2 : TowerStaticValid regions image cfg sb outPtr sp2 :=
      towerStaticValid_of_memExcept hSt1 hMemExc_sp2
    have hOS1 := (hMem1.hOneSlot 1 hl1 hlL (by decide)).1.2 c hcLt
    have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    cases hos : arena1.oneSlot 1 c with
    | none =>
      -- MISS [77..82]: store w into slotPtr
      rw [hos] at hOS1
      have hmetaNe : rdMeta16 p6 (cfg.desc 1).metaPtr c ≠ occTag16 curEpoch := fun h => hOS1 ((hmeta_p6_eq c hcLt).symm.trans h)
      simp only [hmetaNe, ↓reduceIte] at hres_om
      obtain ⟨m1, rm1, hpcm1, hmm1, hrm1⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 77) (by rw [towerRunCode_length]; decide) hpcsp2) hpcsp2
          (by rw [hx5_sp2eq, hres_om.1, getReg_x0])
      obtain ⟨m2, rm2, hpcm2, hmm2, hx11_m2, hrm2⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 78) (by rw [towerRunCode_length]; decide) hpcm1) hpcm1 (by decide)
      obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 79) (by rw [towerRunCode_length]; decide) hpcm2) hpcm2 (by decide)
      have hpcSt : pcAt (myBase + TOWER_OFF_RUN + 80) +
          signExtend21 (relJalOff (TOWER_OFF_RUN + 80) TOWER_OFF_STORE) = pcAt (myBase + TOWER_OFF_STORE) :=
        pcAt_jl myBase (by omega) (by decide) (by decide)
      obtain ⟨m4, rm4, hpcm4, hmm4, hx1_m4, hrm4⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hS.run (k := 80) (by rw [towerRunCode_length]; decide) hpcm3) hpcm3 hpcSt (by decide)
      have rm14 := ((rm1.thenDo rm2).thenDo rm3).thenDo rm4
      have hmm4_sp2 : m4.mem = sp2.mem := hmm4.trans (hmm3.trans (hmm2.trans hmm1))
      have hsav_m4 : ∀ r, IsBabaiSaved r → r ≠ .x1 → m4.getReg r = s.getReg r := fun r hr h1' => by
        have hne := isBabaiSaved_ne_run hr
        exact (hrm4 r h1').trans ((hrm3 r hne.2.2.2.1).trans ((hrm2 r hne.2.2.2.2.1).trans ((hrm1 r).trans (hsav_sp2 r hr h1'))))
      have hWShEq : sb + OFF_W_TMP1 + 1280 = sb + OFF_W_SHIFT := by unfold OFF_W_TMP1 OFF_W_SHIFT; omega
      have hDvdW : ∀ j : Fin cfg.m, (2 ^ (cfg.desc 1).shift : Int) ∣ w j := hCfg.hLvlDiv 1 hl1 hlL w hLvlW
      have hReadW_m4 : readIntVec m4 (sb + wCurOff 1) cfg.m = w := by
        rw [← hReadW]; funext j; unfold readIntVec
        have : rdW m4 (sb + wCurOff 1 + 8 * j.val) = rdW sp2 (sb + wCurOff 1 + 8 * j.val) := by
          unfold rdW MachineState.getMem; rw [hmm4_sp2]
        rw [this, hmo_sp2 _ (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
            (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_TOWER_STACK; omega)
            (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
      have hVeq : (fun j : Fin cfg.m => (BitVec.sshiftRight (rdW m4 (sb + wCurOff 1 + 8 * j.val)) (cfg.desc 1).shift).toInt) =
          (fun j : Fin cfg.m => w j / (2 ^ (cfg.desc 1).shift : Int)) := funext fun j => by
        have hwj : (rdW m4 (sb + wCurOff 1 + 8 * j.val)).toInt = w j := congrFun hReadW_m4 j
        rw [(sshiftRight_of_dvd_pow2 hdl.2.2.1 (by rw [hwj]; exact hDvdW j)).1, hwj]
      obtain ⟨st1, rst1, hpcst1, hframe_st1, hsav_st1, hres_st1⟩ :=
        towerStoreVec_spec (regions := regions) hS hB hmy (hSt_sp2.hDescBuf 1 hlL)
          (by simpa only [LevelDescMem, rdW, MachineState.getMem, hmm4_sp2] using hSt_sp2.hDescMem 1 hl1 hlL)
          hSpTop (hSt_sp2.hWCurBuf 1 (by decide)).toRead
          (by rw [hWShEq]; exact hSt_sp2.hWShiftBuf)
          (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
          (hSt_sp2.hBabaiBuf 1 hl1 hlL) hSlotBuf
          (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK; omega)
          (by unfold wCurOff OFF_VEC_SCRATCH OFF_TOWER_STACK; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT OFF_TOWER_STACK; omega)
          (by unfold OFF_M_KLEIN OFF_TOWER_STACK at *; omega)
          (by unfold REGION_C_OFF OFF_TOWER_STACK at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT wCurOff OFF_VEC_SCRATCH VEC_STRIDE; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT OFF_M_KLEIN at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT OFF_LEVEL_DESC; omega)
          (by unfold REGION_C_OFF OFF_M_KLEIN at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
          (stateValid_of_mem_eq (hSt_sp2.hBabaiMem 1 hl1 hlL) fun _ _ => by unfold rdW MachineState.getMem; rw [hmm4_sp2])
          hdl.2.2.2.2.2.2.2.2.2.2.1 hm1 hm65 (by omega)
          (by unfold TOWER_OFF_RUN; omega) hpcm4 hx1_m4
          (by rw [hrm4 .x10 (by decide), hx10_m3, hrm2 .x9 (by decide), hrm1 .x9, hsav_sp2 .x9 (by decide) (by decide),
                  hx9, Common.bv64_add_sext12_nat (by decide), hWCur1Eq])
          (by rw [hrm4 .x11 (by decide), hrm3 .x11 (by decide), hx11_m2, hrm1 .x10, hx10_sp2])
          ((hsav_m4 .x18 (by decide) (by decide)).trans hx18)
          ((hsav_m4 .x19 (by decide) (by decide)).trans hR.1)
          ((hsav_m4 .x20 (by decide) (by decide)).trans hR.2.1)
          ((hsav_m4 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1)
      rw [hVeq] at hres_st1
      have hst1_sp2 : ∀ a, a < 2 ^ 64 →
          (a < sb + OFF_TOWER_STACK + 128 ∨ sb + OFF_TOWER_STACK + 160 ≤ a) →
          (a < sb + OFF_W_SHIFT ∨ sb + OFF_W_SHIFT + 8 * cfg.m ≤ a) →
          (a < oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c ∨
           oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c + 8 * wordsPerVec (cfg.babai 1).B ≤ a) →
          rdW st1 a = rdW sp2 a := fun a ha h1' h2' h3' => by
        rw [hframe_st1 a ha h1' (by rw [hWShEq]; exact h2') h3']; unfold rdW MachineState.getMem; rw [hmm4_sp2]
      have hMemExc_st1 : MemExcept s st1 (TowerWritten cfg sb outPtr) := fun a ha hnotW =>
        (hst1_sp2 a ha
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold OFF_VEC_SCRATCH OFF_W_SHIFT at *; omega, by unfold OFF_W_SHIFT OFF_VEC_SCRATCH_END at *; omega⟩))))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact towerWritten_of_data hCfg hl1 hlL ⟨by omega, by omega⟩)).trans
          (hMemExc_sp2 a ha hnotW)
      have hsav_st1_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → st1.getReg r = s.getReg r := fun r hr h1' =>
        (hsav_st1 r hr).trans (hsav_m4 r hr h1')
      have hst1_stack : ∀ off, off < 128 → rdW st1 (sb + OFF_TOWER_STACK + off) = rdW s (sb + OFF_TOWER_STACK + off) := fun off ho =>
        (hst1_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK OFF_W_SHIFT; omega)
          (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)).trans
          (hmo_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
      have hAS_st1 : TowerAbortSafe cfg sb curEpoch q1 st1 :=
        towerAbortSafe_of_oneSlotMeta hCfg (towerAbortSafe_of_memValid hMem1) hl1 hlL (by decide) hcLt
          (fun a ha _ _ hnotM hnotD => by
            have hleW := hdl.2.2.2.2.2.2.2.2.2.1
            rw [hst1_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega),
                hmo_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)])
          (fun c' hc' hne => by
            unfold rdMeta16
            have hdiv : 8 * (c' / 4) < levelMetaBytes 1 (cfg.desc 1).a := by rw [hmb]; omega
            have hleW := hdl.2.2.2.2.2.2.2.2.2.1
            rw [hst1_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega)]
            have h2' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c' / 4)) = rdW om ((cfg.desc 1).metaPtr + 8 * (c' / 4)) := by
              have h3' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c' / 4)) = rdW q1s ((cfg.desc 1).metaPtr + 8 * (c' / 4)) := by unfold rdW MachineState.getMem; rw [hsp2_mem]
              rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
            rw [h2']; exact (hoth_om c' (by rw [h4mb]; exact hc') hne).trans (hmeta_p6_eq c' hc'))
          (by have hmeta_st1 : rdMeta16 st1 (cfg.desc 1).metaPtr c = rdMeta16 om (cfg.desc 1).metaPtr c := by
                unfold rdMeta16
                have hdiv : 8 * (c / 4) < levelMetaBytes 1 (cfg.desc 1).a := by rw [hmb]; omega
                have hleW := hdl.2.2.2.2.2.2.2.2.2.1
                rw [hst1_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                    (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega)]
                have h2' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c / 4)) = rdW om ((cfg.desc 1).metaPtr + 8 * (c / 4)) := by
                  have h3' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c / 4)) = rdW q1s ((cfg.desc 1).metaPtr + 8 * (c / 4)) := by unfold rdW MachineState.getMem; rw [hsp2_mem]
                  rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
                rw [h2']
              rw [hmeta_st1, hres_om.2]; unfold occTag16; rw [bv64_toNat_eq (by have := hMem1.hEpochLt; omega)]; omega)
          (by have hq : ∀ off, off < 32 → rdW st1 (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
                (hst1_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                  (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
                  (by unfold OFF_QCNT256 OFF_W_SHIFT; omega)
                  (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)).trans
                  (hmo_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                    (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
                    (by unfold OFF_QCNT256 REGION_C_OFF at *; omega))
              rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem1.hQcnt)
      unfold towerStoreCheck
      by_cases hl1Ok : (∑ j : Fin cfg.m, (w j / (2 ^ (cfg.desc 1).shift : Int)).natAbs) ≤ 2 ^ 60
      · simp only [hl1Ok, decide_true, Bool.true_and, ↓reduceIte] at hres_st1 ⊢
        cases hEnc : (cfg.babai 1).encode (fun j : Fin cfg.m => w j / (2 ^ (cfg.desc 1).shift : Int)) with
        | none =>
          rw [hEnc] at hres_st1
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
            step_beq_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 81) (by rw [towerRunCode_length]; decide) hpcst1) hpcst1
              (by rw [hres_st1, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
          refine ⟨sf, (((rTo77.thenDo (GuardedRunsLe.of_exact rm14)).thenDo rst1).thenDo
              (GuardedRunsLe.of_exact rf)).mono
              (by unfold towerLevelOverhead towerStoreCyc; omega) (by unfold towerLevelOverhead towerStoreCyc; omega),
            hMemExc_st1.trans (MemExcept.of_mem_eq hmf _),
            fun off ho => by unfold rdW MachineState.getMem; rw [hmf]; exact hst1_stack off ho,
            fun r hr h1' => (hrf r).trans (hsav_st1_s r hr h1'), hpcf, towerAbortSafe_of_mem_eq hAS_st1 hmf⟩
        | some p =>
          rw [hEnc] at hres_st1
          simp only [Option.isSome_some, ↓reduceIte]
          obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ :=
            step_beq_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 81) (by rw [towerRunCode_length]; decide) hpcst1) hpcst1
              (by rw [hres_st1.1, getReg_x0]; decide)
          obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
            step_j_ex (regions := regions) (fetch_of_slice hS.run (k := 82) (by rw [towerRunCode_length]; decide) hpcb1) hpcb1
              (pcAt_jl (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
          have hsf_st1 : sf.mem = st1.mem := hmf.trans hmb1
          have hMemExc_f : MemExcept s sf (TowerWritten cfg sb outPtr) := hMemExc_st1.trans (MemExcept.of_mem_eq hsf_st1 _)
          have hMemF : TowerMemValid regions image cfg sb outPtr curEpoch sf (arena1.setOneSlot 1 c (some w)) q1 := by
            apply towerMemValid_oneSlot_update (vNew := some w) hMem1 hl1 hlL (by decide) hcLt hMemExc_f
              (fun a ha _ _ hnotM hnotSlot => by
                have : rdW sf a = rdW st1 a := by unfold rdW MachineState.getMem; rw [hsf_st1]
                rw [this, hst1_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                    (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega),
                    hmo_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)])
              (fun c' hc' hne => by
                unfold rdMeta16
                have hdiv : 8 * (c' / 4) < levelMetaBytes 1 (cfg.desc 1).a := by rw [hmb]; omega
                have h1' : rdW sf ((cfg.desc 1).metaPtr + 8 * (c' / 4)) = rdW st1 ((cfg.desc 1).metaPtr + 8 * (c' / 4)) := by
                  unfold rdW MachineState.getMem; rw [hsf_st1]
                rw [h1', hst1_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                    (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega)]
                have h2' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c' / 4)) = rdW om ((cfg.desc 1).metaPtr + 8 * (c' / 4)) := by
                  have h3' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c' / 4)) = rdW q1s ((cfg.desc 1).metaPtr + 8 * (c' / 4)) := by
                    unfold rdW MachineState.getMem; rw [hsp2_mem]
                  rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
                rw [h2']; exact (hoth_om c' (by rw [h4mb]; exact hc') hne).trans (hmeta_p6_eq c' hc'))
              ⟨by have hmeta_sf : rdMeta16 sf (cfg.desc 1).metaPtr c = rdMeta16 om (cfg.desc 1).metaPtr c := by
                    unfold rdMeta16
                    have hdiv : 8 * (c / 4) < levelMetaBytes 1 (cfg.desc 1).a := by rw [hmb]; omega
                    have h1' : rdW sf ((cfg.desc 1).metaPtr + 8 * (c / 4)) = rdW st1 ((cfg.desc 1).metaPtr + 8 * (c / 4)) := by
                      unfold rdW MachineState.getMem; rw [hsf_st1]
                    rw [h1', hst1_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                        (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega)]
                    have h2' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c / 4)) = rdW om ((cfg.desc 1).metaPtr + 8 * (c / 4)) := by
                      have h3' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c / 4)) = rdW q1s ((cfg.desc 1).metaPtr + 8 * (c / 4)) := by
                        unfold rdW MachineState.getMem; rw [hsp2_mem]
                      rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
                    rw [h2']
                  rw [hmeta_sf, hres_om.2],
               hLvlW, hRngW, rfl,
               tier1Safe_of_l1_bound (cfg.babai 1) (fun j : Fin cfg.m => w j / (2 ^ (cfg.desc 1).shift : Int)) hdl.2.2.2.2.2.2.2.2.2.2.1 hl1Ok,
               p, hEnc, packedMemEq_of_mem_eq hres_st1.2 fun i _ => by unfold rdW MachineState.getMem; rw [hsf_st1]⟩
              (by have hq : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho => by
                    have : rdW sf (sb + OFF_QCNT256 + off) = rdW st1 (sb + OFF_QCNT256 + off) := by
                      unfold rdW MachineState.getMem; rw [hsf_st1]
                    rw [this, hst1_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                        (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
                        (by unfold OFF_QCNT256 OFF_W_SHIFT; omega)
                        (by unfold OFF_QCNT256 REGION_C_OFF at *; omega),
                        hmo_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                        (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
                        (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)]
                  rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem1.hQcnt)
          refine ⟨sf, (((rTo77.thenDo (GuardedRunsLe.of_exact rm14)).thenDo rst1).thenDo
              (GuardedRunsLe.of_exact (rb1.thenDo rf))).mono
              (by unfold towerLevelOverhead towerStoreCyc; omega) (by unfold towerLevelOverhead towerStoreCyc; omega),
            hMemExc_f, fun off ho => by unfold rdW MachineState.getMem; rw [hsf_st1]; exact hst1_stack off ho,
            fun r hr h1' => (hrf r).trans ((hrb1 r).trans (hsav_st1_s r hr h1')), hpcf, hMemF⟩
      · simp only [hl1Ok, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hres_st1 ⊢
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 81) (by rw [towerRunCode_length]; decide) hpcst1) hpcst1
            (by rw [hres_st1, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
        refine ⟨sf, (((rTo77.thenDo (GuardedRunsLe.of_exact rm14)).thenDo rst1).thenDo
            (GuardedRunsLe.of_exact rf)).mono
            (by unfold towerLevelOverhead towerStoreCyc; omega) (by unfold towerLevelOverhead towerStoreCyc; omega),
          hMemExc_st1.trans (MemExcept.of_mem_eq hmf _),
          fun off ho => by unfold rdW MachineState.getMem; rw [hmf]; exact hst1_stack off ho,
          fun r hr h1' => (hrf r).trans (hsav_st1_s r hr h1'), hpcf, towerAbortSafe_of_mem_eq hAS_st1 hmf⟩
    | some wOld =>
      -- HIT [77] → [83..93]: combine → step3Check → (103 if 1 else 94)!
      rw [hos] at hOS1
      rcases hOS1 with ⟨hmetaEq, hDvdOld, hSafeOld, pOld, hEncOld, hPackOld⟩
      have hOldSem := (hMem1.hOneSlot 1 hl1 hlL (by decide)).2 c hcLt wOld hos
      have hmetaEq_p6 : rdMeta16 p6 (cfg.desc 1).metaPtr c = occTag16 curEpoch := (hmeta_p6_eq c hcLt).trans hmetaEq
      simp only [hmetaEq_p6, ↓reduceIte] at hres_om
      obtain ⟨h0, rh0, hpch0, hmh0, hrh0⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 77) (by rw [towerRunCode_length]; decide) hpcsp2) hpcsp2
          (by rw [hx5_sp2eq, hres_om.1, getReg_x0]; decide)
          (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
      obtain ⟨c1, rc1, hpcc1, hmc1, hx11_c1, hrc1⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 83) (by rw [towerRunCode_length]; decide) hpch0) hpch0 (by decide)
      obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 84) (by rw [towerRunCode_length]; decide) hpcc1) hpcc1 (by decide)
      obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 85) (by rw [towerRunCode_length]; decide) hpcc2) hpcc2 (by decide)
      have hpcComb : pcAt (myBase + TOWER_OFF_RUN + 86) +
          signExtend21 (relJalOff (TOWER_OFF_RUN + 86) TOWER_OFF_COMBINE) = pcAt (myBase + TOWER_OFF_COMBINE) :=
        pcAt_jl myBase (by omega) (by decide) (by decide)
      obtain ⟨c4, rc4, hpcc4, hmc4, hx1_c4, hrc4⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hS.run (k := 86) (by rw [towerRunCode_length]; decide) hpcc3) hpcc3 hpcComb (by decide)
      have rc04 := (((rh0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4
      have hmc4_sp2 : c4.mem = sp2.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmh0)))
      have hsav_c4 : ∀ r, IsBabaiSaved r → r ≠ .x1 → c4.getReg r = s.getReg r := fun r hr h1' => by
        have hne := isBabaiSaved_ne_run hr
        exact (hrc4 r h1').trans ((hrc3 r hne.2.2.2.2.2.1).trans ((hrc2 r hne.2.2.2.1).trans
          ((hrc1 r hne.2.2.2.2.1).trans ((hrh0 r).trans (hsav_sp2 r hr h1')))))
      have hWDecEq : sb + OFF_W_TMP1 + 1920 = sb + OFF_W_DEC := by unfold OFF_W_TMP1 OFF_W_DEC; omega
      have hPack_c4 : PackedMemEq c4 (oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c) (cfg.babai 1).B pOld :=
        packedMemEq_of_mem_eq hPackOld fun i hi => by
          have : rdW c4 (oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c + 8 * i) =
              rdW sp2 (oneSlotDataAddr (cfg.desc 1).dataPtr cfg.slotWords c + 8 * i) := by unfold rdW MachineState.getMem; rw [hmc4_sp2]
          rw [this, hmo_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)]
      obtain ⟨cb, rcb, hpccb, hx10_cb, hframe_cb, hsav_cb, hread_cb⟩ :=
        towerCombineVec_spec (regions := regions) hS hB hmy (hSt_sp2.hDescBuf 1 hlL)
          (by simpa only [LevelDescMem, rdW, MachineState.getMem, hmc4_sp2] using hSt_sp2.hDescMem 1 hl1 hlL)
          hSpTop (hSt_sp2.hWCurBuf 1 (by decide)).toRead hSlotBuf.toRead
          (by rw [hWDecEq]; exact hSt_sp2.hWDecBuf) (hSt_sp2.hWCurBuf 0 (by decide))
          (hSt_sp2.hBabaiBuf 1 hl1 hlL)
          (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
          (by rw [hWDecEq]; unfold OFF_W_DEC REGION_C_OFF at *; omega)
          (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK; omega)
          (by unfold wCurOff OFF_VEC_SCRATCH OFF_TOWER_STACK; omega)
          (by unfold REGION_C_OFF OFF_TOWER_STACK at *; omega)
          (by rw [hWDecEq]; unfold OFF_W_DEC OFF_TOWER_STACK; omega)
          (by unfold wCurOff OFF_VEC_SCRATCH OFF_TOWER_STACK; omega)
          (by unfold OFF_M_KLEIN OFF_TOWER_STACK at *; omega)
          (by rw [hWDecEq]; unfold OFF_W_DEC OFF_M_KLEIN at *; omega)
          (by rw [hWDecEq]; unfold OFF_W_DEC REGION_C_OFF at *; omega)
          (by rw [hWDecEq]; unfold OFF_W_DEC wCurOff OFF_VEC_SCRATCH VEC_STRIDE; omega)
          (by rw [hWDecEq]; unfold OFF_W_DEC OFF_LEVEL_DESC; omega)
          (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE; omega)
          (by rw [hWDecEq]; unfold OFF_W_DEC wCurOff OFF_VEC_SCRATCH VEC_STRIDE; omega)
          (stateValid_of_mem_eq (hSt_sp2.hBabaiMem 1 hl1 hlL) fun _ _ => by unfold rdW MachineState.getMem; rw [hmc4_sp2])
          hPack_c4 hEncOld hSafeOld hm1 hm65 (by have := hdl.2.2.1; omega) (by unfold TOWER_OFF_RUN; omega) hpcc4 hx1_c4
          (by rw [hrc4 .x10 (by decide), hrc3 .x10 (by decide), hx10_c2, hrc1 .x9 (by decide), hrh0 .x9,
                  hsav_sp2 .x9 (by decide) (by decide), hx9, Common.bv64_add_sext12_nat (by decide), hWCur1Eq])
          (by rw [hrc4 .x11 (by decide), hrc3 .x11 (by decide), hrc2 .x11 (by decide), hx11_c1, hrh0 .x10, hx10_sp2])
          (by rw [hrc4 .x12 (by decide), hx12_c3, hrc2 .x9 (by decide), hrc1 .x9 (by decide), hrh0 .x9,
                  hsav_sp2 .x9 (by decide) (by decide), hx9, hWCur0Eq])
          ((hsav_c4 .x18 (by decide) (by decide)).trans hx18)
          ((hsav_c4 .x19 (by decide) (by decide)).trans hR.1)
          ((hsav_c4 .x20 (by decide) (by decide)).trans hR.2.1)
          ((hsav_c4 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1)
      have hcb_sp2 : ∀ a, a < 2 ^ 64 →
          (a < sb + OFF_TOWER_STACK + 128 ∨ sb + OFF_TOWER_STACK + 160 ≤ a) →
          (a < sb + OFF_W_DEC ∨ sb + OFF_W_DEC + 8 * cfg.m ≤ a) →
          (a < sb + wCurOff 0 ∨ sb + wCurOff 0 + 8 * cfg.m ≤ a) →
          rdW cb a = rdW sp2 a := fun a ha h1' h2' h3' => by
        rw [hframe_cb a ha h1' (by rw [hWDecEq]; exact h2') h3']; unfold rdW MachineState.getMem; rw [hmc4_sp2]
      have hMemExc_cb : MemExcept s cb (TowerWritten cfg sb outPtr) := fun a ha hnotW =>
        (hcb_sp2 a ha
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold OFF_VEC_SCRATCH OFF_W_DEC at *; omega, by unfold OFF_W_DEC OFF_VEC_SCRATCH_END at *; omega⟩))))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold wCurOff OFF_VEC_SCRATCH at *; omega, by unfold wCurOff OFF_VEC_SCRATCH OFF_VEC_SCRATCH_END at *; omega⟩))))).trans
          (hMemExc_sp2 a ha hnotW)
      have hread_cb_eq : readIntVec cb (sb + wCurOff 0) cfg.m = fun j => (w j + wOld j) / 2 := by
        rw [hread_cb]; funext j
        have h1' : readIntVec c4 (sb + wCurOff 1) cfg.m j = w j := by
          rw [← hReadW]; unfold readIntVec
          have : rdW c4 (sb + wCurOff 1 + 8 * j.val) = rdW sp2 (sb + wCurOff 1 + 8 * j.val) := by
            unfold rdW MachineState.getMem; rw [hmc4_sp2]
          rw [this, hmo_sp2 _ (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
              (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_TOWER_STACK; omega)
              (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
        have h2' : ((BitVec.ofInt 64 (wOld j / (2 ^ (cfg.desc 1).shift : Int))) <<< (cfg.desc 1).shift).toInt = wOld j := by
          have hbv : (BitVec.ofInt 64 (wOld j)).toInt = wOld j := by
            rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by have := (hOldSem.2.1 j).1; omega) (by have := (hOldSem.2.1 j).2; omega)
          have hsh := (sshiftRight_of_dvd_pow2 (w := BitVec.ofInt 64 (wOld j)) hdl.2.2.1 (by rw [hbv]; exact hDvdOld j)).2
          rw [hbv] at hsh; rw [hsh, hbv]
        rw [h1', h2']
      have hcb_stack : ∀ off, off < 128 → rdW cb (sb + OFF_TOWER_STACK + off) = rdW s (sb + OFF_TOWER_STACK + off) := fun off ho =>
        (hcb_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK OFF_W_DEC; omega)
          (by unfold OFF_TOWER_STACK wCurOff OFF_VEC_SCRATCH; omega)).trans
          (hmo_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
      have hsav_cb_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → cb.getReg r = s.getReg r := fun r hr h1' =>
        (hsav_cb r hr).trans (hsav_c4 r hr h1')
      -- [87..92]: BEQ nt (x10=1), call step3Check(wCur[0], m, k, outPtr)
      have hneg32 : BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 128) + signExtend12 (BitVec.ofInt 12 (-32)) =
          BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 8 * 12) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
            show (signExtend12 (BitVec.ofInt 12 (-32))).toNat = 2 ^ 64 - 32 by decide]; omega
      have hneg24 : BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 128) + signExtend12 (BitVec.ofInt 12 (-24)) =
          BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 8 * 13) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
            show (signExtend12 (BitVec.ofInt 12 (-24))).toNat = 2 ^ 64 - 24 by decide]; omega
      obtain ⟨d0, rd0, hpcd0, hmd0, hrd0⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 87) (by rw [towerRunCode_length]; decide) hpccb) hpccb
          (by rw [hx10_cb, getReg_x0]; decide)
      obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 88) (by rw [towerRunCode_length]; decide) hpcd0) hpcd0 (by decide)
      obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.run (k := 89) (by rw [towerRunCode_length]; decide) hpcd1) hpcd1 (by decide)
      obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 90) (by rw [towerRunCode_length]; decide) hpcd2) hpcd2 hStack.toRead
          (i := 12) (by decide) (by rw [hrd2 .x20 (by decide), hrd1 .x20 (by decide), hrd0 .x20,
              hsav_cb_s .x20 (by decide) (by decide), hR.2.1, hneg32]) (by decide)
      obtain ⟨d4, rd4, hpcd4, hmd4, hx13_d4, hrd4⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 91) (by rw [towerRunCode_length]; decide) hpcd3) hpcd3 hStack.toRead
          (i := 13) (by decide) (by rw [hrd3 .x20 (by decide), hrd2 .x20 (by decide), hrd1 .x20 (by decide), hrd0 .x20,
              hsav_cb_s .x20 (by decide) (by decide), hR.2.1, hneg24]) (by decide)
      have hpcS3 : pcAt (myBase + TOWER_OFF_RUN + 92) +
          signExtend21 (relJalOff (myBase + TOWER_OFF_RUN + 92) B.step3Check) = pcAt B.step3Check :=
        pcAt_jl_abs (by unfold TOWER_OFF_RUN; omega) (by have := hB.hSmall; omega)
      obtain ⟨d5, rd5, hpcd5, hmd5, hx1_d5, hrd5⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hS.run (k := 92) (by rw [towerRunCode_length]; decide) hpcd4) hpcd4 hpcS3 (by decide)
      have rd05 := ((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5
      have hmd5_cb : d5.mem = cb.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0))))
      have hsav_d5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → d5.getReg r = s.getReg r := fun r hr h1' => by
        have hne := isBabaiSaved_ne_run hr
        exact (hrd5 r h1').trans ((hrd4 r hne.2.2.2.2.2.2.1).trans ((hrd3 r hne.2.2.2.2.2.1).trans
          ((hrd2 r hne.2.2.2.2.1).trans ((hrd1 r hne.2.2.2.1).trans ((hrd0 r).trans (hsav_cb_s r hr h1'))))))
      have hMemExc_d5 : MemExcept s d5 (TowerWritten cfg sb outPtr) := hMemExc_cb.trans (MemExcept.of_mem_eq hmd5_cb _)
      have hSt_d5 : TowerStaticValid regions image cfg sb outPtr d5 :=
        towerStaticValid_of_memExcept hSt1 hMemExc_d5
      obtain ⟨s3, rs3, hpcs3, hframe_s3, hsav_s3, hres_s3⟩ :=
        step3Check_spec (regions := regions) hB.hStep3Check hSt_d5.hS3Vout hSt_d5.hS3Acc hSt_d5.hS3Q
          hSt_d5.hS3Rem hSt_d5.hS3Save hSt_d5.hpBuf hSt_d5.hPsiBuf hSt_d5.hTsqBuf hSt_d5.hPB0Buf
          (hSt_d5.hWCurBuf 0 (by decide)).toRead hSt_d5.houtBuf
          (by unfold OFF_STEP3_SCRATCH wCurOff OFF_VEC_SCRATCH; omega)
          (by have := hSt_d5.hOutDisj; unfold OFF_STEP3_SCRATCH REGION_C_OFF at *; omega)
          (by unfold OFF_VEC_SCRATCH_END REGION_C_OFF at *; omega)
          (by unfold wCurOff OFF_VEC_SCRATCH REGION_C_OFF at *; omega)
          (by have := hB.hSmall; omega) (by unfold TOWER_OFF_RUN; omega)
          hSt_d5.hpPos hm1 hm65 hk1 hk65 hpcd5 hx1_d5
          (by rw [hrd5 .x10 (by decide), hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide),
                  hx10_d1, hrd0 .x9, hsav_cb_s .x9 (by decide) (by decide), hx9, hWCur0Eq])
          (by rw [hrd5 .x11 (by decide), hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2,
                  hrd1 .x25 (by decide), hrd0 .x25, hsav_cb_s .x25 (by decide) (by decide), hR.2.2.2.2.2.2.1])
          (by rw [hrd5 .x12 (by decide), hrd4 .x12 (by decide), hx12_d3]
              unfold rdW MachineState.getMem; rw [hmd2, hmd1, hmd0]
              rw [show sb + OFF_TOWER_STACK + 8 * 12 = sb + OFF_TOWER_STACK + 96 by omega]
              exact (hcb_stack 96 (by decide)).trans hF.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (by rw [hrd5 .x13 (by decide), hx13_d4]
              unfold rdW MachineState.getMem; rw [hmd3, hmd2, hmd1, hmd0]
              rw [show sb + OFF_TOWER_STACK + 8 * 13 = sb + OFF_TOWER_STACK + 104 by omega]
              exact (hcb_stack 104 (by decide)).trans hF.2.2.2.2.2.2.2.2.2.2.2.2.2)
          ((hsav_d5 .x27 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2)
      have hRead_d5 : readIntVec d5 (sb + wCurOff 0) cfg.m = fun j => (w j + wOld j) / 2 := by
        rw [← hread_cb_eq]; funext j; unfold readIntVec rdW MachineState.getMem; rw [hmd5_cb]
      have hIffShort := step3Verified_exists_iff_isShort hCfg hSt1.hOutDisj (hME0.trans hMemExc_d5) hRead_d5
      have hs3_cb : ∀ a, a < 2 ^ 64 →
          (a < sb + OFF_STEP3_SCRATCH ∨ sb + OFF_STEP3_SCRATCH + 0x500 ≤ a) →
          (a < outPtr ∨ outPtr + 8 * cfg.k ≤ a) → rdW s3 a = rdW cb a := fun a ha h1' h2' => by
        rw [hframe_s3 a ha h1' h2']; unfold rdW MachineState.getMem; rw [hmd5_cb]
      have hMemExc_s3 : MemExcept s s3 (TowerWritten cfg sb outPtr) := fun a ha hnotW =>
        (hs3_cb a ha
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold OFF_VEC_SCRATCH OFF_STEP3_SCRATCH at *; omega, by unfold OFF_STEP3_SCRATCH OFF_VEC_SCRATCH_END at *; omega⟩))))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hIn)))))).trans
          (hMemExc_cb a ha hnotW)
      have hs3_stack : ∀ off, off < 128 → rdW s3 (sb + OFF_TOWER_STACK + off) = rdW s (sb + OFF_TOWER_STACK + off) := fun off ho =>
        (hs3_cb _ (by omega) (by unfold OFF_TOWER_STACK OFF_STEP3_SCRATCH; omega)
          (by have := hSt1.hOutDisj; unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)).trans (hcb_stack off ho)
      have hsav_s3_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1' =>
        (hsav_s3 r hr).trans (hsav_d5 r hr h1')
      have rTo93 : GuardedRunsLe regions image s s3 (towerLevelOverhead cfg 1 + 5500070) (towerLevelOverhead cfg 1 + 5500070) :=
        ((((rTo77.thenDo (GuardedRunsLe.of_exact rc04)).thenDo rcb).thenDo
          (GuardedRunsLe.of_exact rd05)).thenDo rs3).mono
          (by unfold towerLevelOverhead towerCombineCyc; omega) (by unfold towerLevelOverhead towerCombineCyc; omega)
      by_cases hShort : step3IsShort s0 sb cfg.k cfg.m (fun j => (w j + wOld j) / 2) = true
      · simp only [hShort, ↓reduceIte]
        have hEx := hIffShort.mpr hShort
        simp only [hEx, ↓reduceIte] at hres_s3
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_bne_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 93) (by rw [towerRunCode_length]; decide) hpcs3) hpcs3
            (by rw [hres_s3.1, getReg_x0]; decide)
            (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
        refine ⟨sf, (rTo93.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
          hMemExc_s3.trans (MemExcept.of_mem_eq hmf _),
          fun off ho => by unfold rdW MachineState.getMem; rw [hmf]; exact hs3_stack off ho,
          fun r hr h1' => (hrf r).trans (hsav_s3_s r hr h1'), hpcf, (hrf .x10).trans hres_s3.1, ?_⟩
        have hOutEq : (fun i : Fin cfg.k => rdW sf (outPtr + 8 * i.val)) = fun i => rdW s3 (outPtr + 8 * i.val) :=
          funext fun i => by unfold rdW MachineState.getMem; rw [hmf]
        rw [hOutEq]
        exact (step3Verified_iff_static hCfg hSt1.hOutDisj (hME0.trans hMemExc_d5) hRead_d5).mp hres_s3.2
      · simp only [hShort, Bool.false_eq_true, ↓reduceIte]
        have hNotEx : ¬∃ v : Fin cfg.k → BitVec 64, Step3Verified d5 sb (sb + wCurOff 0) cfg.k cfg.m v :=
          fun h => hShort (hIffShort.mp h)
        simp only [hNotEx, ↓reduceIte] at hres_s3
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 93) (by rw [towerRunCode_length]; decide) hpcs3) hpcs3
            (by rw [hres_s3.1, getReg_x0])
        have hMemExc_f : MemExcept s sf (TowerWritten cfg sb outPtr) := hMemExc_s3.trans (MemExcept.of_mem_eq hmf _)
        have hMemF : TowerMemValid regions image cfg sb outPtr curEpoch sf (arena1.setOneSlot 1 c none) q1 := by
          apply towerMemValid_oneSlot_update (vNew := none) hMem1 hl1 hlL (by decide) hcLt hMemExc_f
            (fun a ha hreg1 hreg2 hnotM _ => by
              have : rdW sf a = rdW s3 a := by unfold rdW MachineState.getMem; rw [hmf]
              rw [this, hs3_cb a ha (by unfold OFF_STEP3_SCRATCH REGION_C_OFF at *; omega)
                  (by have := hSt1.hOutDisj; omega),
                  hcb_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                  (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
                  (by unfold wCurOff OFF_VEC_SCRATCH REGION_C_OFF at *; omega),
                  hmo_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)])
            (fun c' hc' hne => by
              unfold rdMeta16
              have hdiv : 8 * (c' / 4) < levelMetaBytes 1 (cfg.desc 1).a := by rw [hmb]; omega
              have h1' : rdW sf ((cfg.desc 1).metaPtr + 8 * (c' / 4)) = rdW s3 ((cfg.desc 1).metaPtr + 8 * (c' / 4)) := by
                unfold rdW MachineState.getMem; rw [hmf]
              rw [h1', hs3_cb _ (by omega) (by unfold OFF_STEP3_SCRATCH REGION_C_OFF at *; omega)
                  (by have := hSt1.hOutDisj; omega),
                  hcb_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                  (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
                  (by unfold wCurOff OFF_VEC_SCRATCH REGION_C_OFF at *; omega)]
              have h2' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c' / 4)) = rdW om ((cfg.desc 1).metaPtr + 8 * (c' / 4)) := by
                have h3' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c' / 4)) = rdW q1s ((cfg.desc 1).metaPtr + 8 * (c' / 4)) := by
                  unfold rdW MachineState.getMem; rw [hsp2_mem]
                rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
              rw [h2']; exact (hoth_om c' (by rw [h4mb]; exact hc') hne).trans (hmeta_p6_eq c' hc'))
            (by have h0 : rdMeta16 sf (cfg.desc 1).metaPtr c = 0#64 := by
                  have hmeta_sf : rdMeta16 sf (cfg.desc 1).metaPtr c = rdMeta16 om (cfg.desc 1).metaPtr c := by
                    unfold rdMeta16
                    have hdiv : 8 * (c / 4) < levelMetaBytes 1 (cfg.desc 1).a := by rw [hmb]; omega
                    have h1' : rdW sf ((cfg.desc 1).metaPtr + 8 * (c / 4)) = rdW s3 ((cfg.desc 1).metaPtr + 8 * (c / 4)) := by
                      unfold rdW MachineState.getMem; rw [hmf]
                    rw [h1', hs3_cb _ (by omega) (by unfold OFF_STEP3_SCRATCH REGION_C_OFF at *; omega)
                        (by have := hSt1.hOutDisj; omega),
                        hcb_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                        (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
                        (by unfold wCurOff OFF_VEC_SCRATCH REGION_C_OFF at *; omega)]
                    have h2' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c / 4)) = rdW om ((cfg.desc 1).metaPtr + 8 * (c / 4)) := by
                      have h3' : rdW sp2 ((cfg.desc 1).metaPtr + 8 * (c / 4)) = rdW q1s ((cfg.desc 1).metaPtr + 8 * (c / 4)) := by
                        unfold rdW MachineState.getMem; rw [hsp2_mem]
                      rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
                    rw [h2']
                  rw [hmeta_sf, hres_om.2]
                refine ⟨?_, by rw [h0]; exact Nat.zero_le _⟩
                rw [h0]; unfold occTag16
                intro heq; have htn := congrArg BitVec.toNat heq
                rw [show (0#64).toNat = 0 from rfl, bv64_toNat_eq (by have := hMem1.hEpochLt; omega)] at htn; omega)
            (by have hq : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho => by
                  have : rdW sf (sb + OFF_QCNT256 + off) = rdW s3 (sb + OFF_QCNT256 + off) := by
                    unfold rdW MachineState.getMem; rw [hmf]
                  rw [this, hs3_cb _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                      (by unfold OFF_QCNT256 OFF_STEP3_SCRATCH; omega)
                      (by have := hSt1.hOutDisj; unfold OFF_QCNT256 REGION_C_OFF at *; omega),
                      hcb_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                      (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
                      (by unfold OFF_QCNT256 OFF_W_DEC; omega)
                      (by unfold OFF_QCNT256 wCurOff OFF_VEC_SCRATCH; omega),
                      hmo_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                      (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
                      (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)]
                rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem1.hQcnt)
        refine ⟨sf, (rTo93.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
          hMemExc_f, fun off ho => by unfold rdW MachineState.getMem; rw [hmf]; exact hs3_stack off ho,
          fun r hr h1' => (hrf r).trans (hsav_s3_s r hr h1'), hpcf, hMemF⟩

end Submission.Tower
