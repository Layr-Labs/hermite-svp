import Submission.Tower.TowerRunnerSampleSpec

/-!
# Parameterized Multi-Cycle DGS Tower — Master `towerSample_randCps_spec` (`TowerRunnerSampleMain`)

Completes the recursive `RandCps` + `ProbEq` + telescoping-potential specification of `towerSampleCode`
(85 instrs) and `towerFifoSupplyOneCode` (35 instrs):
1. **`towerSample_kleinBase`:** Base `lvl > L_f` tail-call to verified `B.klein` (`kleinND_randCps_spec`),
2. **`towerSample_oneSlotHit`:** Shared `[45..49]` (`towerCombineVec_spec` → `epilogue`),
3. **`towerSample_oneSlotPost`:** Deterministic 1-slot loop post-sample step `[22..49]`,
4. **`towerSample_fifoDemandPost`:** Deterministic FIFO post-Demand step `[57..73]` + `[45..49]`,
5. **`towerSample_randCps_spec`:** Well-founded induction on `(L_f + 1 - lvl, q)` establishing
   `SampleSpecAt` for ALL `2 ≤ lvl ≤ L_f + 1` on **100% of random tapes**,
6. **`towerFifoSupplyOne_randCps_spec`:** Direct corollary for `towerRunCode` Phases 1 & 2!
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand
open OracleComp

private theorem isBabaiSaved_ne_sm {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
    r ≠ .x13 ∧ r ≠ .x14 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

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

private theorem occTag16_bitops {ep : Nat} (hep : ep < 2 ^ 15) :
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
-- Section 1: Base Case `lvl > L_f` (Tail-Call `B.klein` `[0] + [80..84]`)
-- =====================================================================

/-- Base case `lvl = L_f + 1`: `6` dispatch instructions + verbatim `kleinND_randCps_spec`! -/
theorem towerSample_kleinBase {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr curEpoch spTower lvl dstIdx ret q : Nat}
    {B : TowerBases} {s : State} {arena : TowerArenaState cfg.m}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hMem : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (htop : cfg.L_f < lvl) (hlvlLt : lvl ≤ cfg.L_f + 1) (hdst : dstIdx ≤ 13)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE))
    (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 lvl)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (sb + wCurOff dstIdx))
    (hR : TowerRegs cfg sb spTower curEpoch s) :
    SampleSpecAt regions image cfg hm1 sb outPtr curEpoch spTower lvl dstIdx ret s arena q := by
  have hSt := hMem.hStatic
  have hCfg := hSt.hCfg
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hLf13 := hCfg.hLf13
  -- [0] + [80..84]: 6 deterministic steps into B.klein
  have hpc0 : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 0) := hpc
  obtain ⟨u1, r1, hpc1, hm1s, hr1⟩ :=
    step_bltu_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 0) (by rw [towerSampleCode_length]; decide) hpc0) hpc0
      (by rw [hR.2.2.2.2.1, hx10, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact htop)
      (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
  obtain ⟨u2, r2, hpc2, hm2, hx12_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 80) (by rw [towerSampleCode_length]; decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx10_3, hr3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 81) (by rw [towerSampleCode_length]; decide) hpc2) hpc2 (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx11_4, hr4⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 82) (by rw [towerSampleCode_length]; decide) hpc3) hpc3 (by decide)
  have hDesc0 : BufOk regions image (sb + OFF_LEVEL_DESC) 8 false := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hSt.hDescBuf 0 (Nat.zero_le _)
  obtain ⟨u5, r5, hpc5, hm5, hx13_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 83) (by rw [towerSampleCode_length]; decide) hpc4) hpc4 hDesc0
      (i := 3) (by decide)
      (by rw [hr4 .x26 (by decide), hr3 .x26 (by decide), hr2 .x26 (by decide), hr1 .x26,
              hR.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  have hpcKl : pcAt (myBase + TOWER_OFF_SAMPLE + 84) +
      signExtend21 (relJalOff (myBase + TOWER_OFF_SAMPLE + 84) B.klein) = pcAt B.klein :=
    pcAt_jl_abs (by unfold TOWER_OFF_SAMPLE; omega) (by have := hB.hSmall; omega)
  obtain ⟨u6, r6, hpc6, hm6, hr6⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hS.sample (k := 84) (by rw [towerSampleCode_length]; decide) hpc5) hpc5 hpcKl
  have r06 := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  have hm6s : u6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1s))))
  have hsav6 : ∀ r, IsBabaiSaved r → u6.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_sm hr
    exact (hr6 r).trans ((hr5 r hne.2.2.2.2.2.2.1).trans ((hr4 r hne.2.2.2.2.1).trans
      ((hr3 r hne.2.2.2.1).trans ((hr2 r hne.2.2.2.2.2.1).trans (hr1 r)))))
  have hKlMem6 : KleinNDMemValid regions image u6 sb (sb + wCurOff dstIdx) cfg.m cfg.M_klein cfg.params_klein := by
    have h0 := hSt.hKleinMem dstIdx hdst
    exact KleinNDMemValid.of_memExcept h0 (MemExcept.of_mem_eq hm6s _)
  have hQ6 : qcnt256Val (rdW u6 (sb + KLEIN_OFF_QCNT + 0)) (rdW u6 (sb + KLEIN_OFF_QCNT + 8))
      (rdW u6 (sb + KLEIN_OFF_QCNT + 16)) (rdW u6 (sb + KLEIN_OFF_QCNT + 24)) = q := by
    unfold rdW MachineState.getMem; rw [hm6s]; exact hMem.hQcnt
  obtain ⟨comp, hrcKl, hsuppKl, hpeqKl⟩ :=
    kleinND_randCps_spec (regions := regions) hB.hKlein hKlMem6 hCfg.hTopSh hpc6
      ((hr6 .x10).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans
        (hx10_3.trans ((hr2 .x27 (by decide)).trans ((hr1 .x27).trans hR.2.2.2.2.2.2.2.2))))))
      ((hr6 .x11).trans ((hr5 .x11 (by decide)).trans
        (hx11_4.trans ((hr3 .x25 (by decide)).trans ((hr2 .x25 (by decide)).trans
          ((hr1 .x25).trans hR.2.2.2.2.2.2.1))))))
      ((hr6 .x12).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans
        ((hr3 .x12 (by decide)).trans (hx12_2.trans ((hr1 .x11).trans hx11))))))
      (by rw [hr6 .x13, hx13_5, show sb + OFF_LEVEL_DESC + 8 * 3 = sb + OFF_LEVEL_DESC + 24 by omega]
          unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1s]; exact hSt.hHeader.2.2.2.1)
      ((hsav6 .x1 (by decide)).trans hra) hret hQ6
  -- Build joint coupling by pairing `comp` with its extracted model outcome!
  let toMdl (r : State × Nat × Nat) : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat :=
    let ext := kleinNDExtract (sb + wCurOff dstIdx) cfg.m sb r.1
    match ext.1 with
    | none => (none, arena, ext.2)
    | some ws => (some (fun j => ws.getD j.val 0), arena, ext.2)
  let jointKl : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)) :=
    (fun r => (r, toMdl r)) <$> comp
  have hFstKl : Prod.fst <$> jointKl = comp := by rw [Functor.map_map]; exact id_map comp
  have hSndKl : ProbEq (Prod.snd <$> jointKl) (towerSampleModel cfg hm1 lvl arena q) := by
    have h1 : Prod.snd <$> jointKl =
        (fun ext : Option (List Int) × Nat =>
          match ext.1 with
          | none => (none, arena, ext.2)
          | some ws => (some (fun j => ws.getD j.val 0), arena, ext.2)) <$>
        ((fun r : State × Nat × Nat => kleinNDExtract (sb + wCurOff dstIdx) cfg.m sb r.1) <$> comp) := by
      rw [Functor.map_map, Functor.map_map]
    rw [h1]
    refine (hpeqKl.map _).trans ?_
    apply ProbEq.of_eq
    conv_rhs => unfold towerSampleModel
    simp only [htop, ↓reduceDIte, map_eq_bind_pure_comp, Function.comp_apply]
    congr 1; funext ext; dsimp only [Function.comp_def]; cases ext.1 <;> rfl
  have hPre := joint_det_pre_ex r06 (by rw [hFstKl]; exact hrcKl) hSndKl
  have hUnitEq : towerUnitCost cfg lvl = towerKleinFixedCyc cfg := by
    unfold towerUnitCost; simp only [htop, ↓reduceIte]
  have hPotEq : towerCyPot cfg arena lvl = 0 := by
    unfold towerCyPot
    have hempty : Finset.Icc (max 3 lvl) cfg.L_f = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
    rw [hempty, Finset.sum_empty]
  have hBoundLe : 6 + (28 * kleinTriWords cfg.m + 12 * cfg.m + 1200 + 28 * q) ≤
      sampleStepBound cfg lvl arena q := by
    unfold sampleStepBound; rw [hUnitEq, hPotEq]; unfold towerKleinFixedCyc; omega
  refine ⟨_, hPre.1.mono hBoundLe hBoundLe, hPre.2.1, fun res hres => ?_⟩
  obtain ⟨q0, hq0, hres2, hres1, hstEq, hcyEq⟩ := hPre.2.2 res hres
  simp only [jointKl, support_map, Set.mem_image] at hq0
  rcases hq0 with ⟨r, hr, rfl⟩
  obtain ⟨hpcr, hmer, _, hprr, hqr, hler, hcyr, h10r, hokr⟩ := hsuppKl r hr
  have hExtSup : kleinNDExtract (sb + wCurOff dstIdx) cfg.m sb r.1 ∈
      support (kleinNDModel cfg.m cfg.M_klein cfg.params_klein cfg.topShift q) := by
    rw [← hpeqKl.1, support_map]; exact ⟨r, hr, rfl⟩
  have hModSup := kleinNDModel_support hCfg.hTopSh cfg.M_klein cfg.params_klein hExtSup
  have hMemExc : MemExcept s r.1 (SampleWritten cfg sb spTower lvl dstIdx) := by
    intro a ha hnotSW
    have hnotKl : ¬KleinNDWritten sb (sb + wCurOff dstIdx) cfg.m a := by
      unfold KleinNDWritten; rintro (h1 | h2 | h3)
      · exact hnotSW (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact hnotSW (Or.inl h2)
      · exact hnotSW (Or.inr (Or.inl h3))
    rw [hmer.rdW_eq ha hnotKl]; unfold rdW MachineState.getMem; rw [hm6s]
  have hSaved : ∀ reg, IsBabaiSaved reg → r.1.getReg reg = s.getReg reg := fun reg hreg => by
    have hkp : KleinNDPreserved reg := by
      unfold IsBabaiSaved at hreg
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hprr reg hkp).trans (hsav6 reg hreg)
  rw [hres1, hres2, hstEq, hcyEq]
  dsimp only [toMdl]
  cases hExt1 : (kleinNDExtract (sb + wCurOff dstIdx) cfg.m sb r.1).1 with
  | none =>
    have hq2Eq : (kleinNDExtract (sb + wCurOff dstIdx) cfg.m sb r.1).2 =
        qcnt256Val (rdW r.1 (sb + KLEIN_OFF_QCNT + 0)) (rdW r.1 (sb + KLEIN_OFF_QCNT + 8))
                   (rdW r.1 (sb + KLEIN_OFF_QCNT + 16)) (rdW r.1 (sb + KLEIN_OFF_QCNT + 24)) := rfl
    have hx10_0 : r.1.getReg .x10 = 0#64 := by
      unfold kleinNDExtract at hExt1
      rcases h10r with h1 | h0
      · simp only [h1, ↓reduceIte] at hExt1; cases hExt1
      · exact h0
    refine ⟨hpcr, hMemExc, hSaved, hModSup.1, by omega, ?_, hx10_0, ?_⟩
    · rw [hUnitEq, hPotEq, hq2Eq]; unfold towerKleinFixedCyc; omega
    · exact towerAbortSafe_of_nonArenaWrite hCfg (towerAbortSafe_of_memValid hMem)
        (fun a ha hreg1 _ => hmer.rdW_eq ha (by
          unfold KleinNDWritten InRange
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega
          · unfold KLEIN_OFF_SAVE REGION_C_OFF at *; omega
          · unfold KLEIN_OFF_QCNT REGION_C_OFF at *; omega) |>.trans (by unfold rdW MachineState.getMem; rw [hm6s]))
        hq2Eq.symm
  | some ws =>
    have hq2Eq : (kleinNDExtract (sb + wCurOff dstIdx) cfg.m sb r.1).2 =
        qcnt256Val (rdW r.1 (sb + KLEIN_OFF_QCNT + 0)) (rdW r.1 (sb + KLEIN_OFF_QCNT + 8))
                   (rdW r.1 (sb + KLEIN_OFF_QCNT + 16)) (rdW r.1 (sb + KLEIN_OFF_QCNT + 24)) := rfl
    have hx10_1 : r.1.getReg .x10 = 1#64 := by
      unfold kleinNDExtract at hExt1
      rcases h10r with h1 | h0
      · exact h1
      · simp only [h0, show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hExt1; cases hExt1
    have hWsEq : ∀ j : Fin cfg.m, (rdW r.1 (sb + wCurOff dstIdx + 8 * j.val)).toInt = ws.getD j.val 0 := by
      intro j
      unfold kleinNDExtract at hExt1
      simp only [hx10_1, ↓reduceIte, Option.some.injEq] at hExt1
      rw [← hExt1, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact j.isLt),
          Option.getD_some, List.getElem_map, List.getElem_range]
    obtain ⟨hWsLen, hqDecr, hWsBd⟩ := hModSup.2 ws hExt1
    have hMemR : TowerMemValid regions image cfg sb outPtr curEpoch r.1 arena
        (kleinNDExtract (sb + wCurOff dstIdx) cfg.m sb r.1).2 :=
      towerMemValid_of_nonArenaWrite hMem
        (fun a ha hnotTW => hMemExc a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo hdst hm65 hSW))
        (fun a ha hreg1 _ => hmer.rdW_eq ha (by
          unfold KleinNDWritten InRange
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega
          · unfold KLEIN_OFF_SAVE REGION_C_OFF at *; omega
          · unfold KLEIN_OFF_QCNT REGION_C_OFF at *; omega) |>.trans (by unfold rdW MachineState.getMem; rw [hm6s]))
        hq2Eq.symm
    have hLvlOk : cfg.lvlMem lvl (fun j => ws.getD j.val 0) := by
      have hTopEq : lvl = cfg.L_f + 1 := by omega
      -- Extract `z` from `kleinNDModel` support: `ws[j] = z_j * 2^topShift` with `|z_j| < 2^56`
      unfold kleinNDModel at hExtSup
      simp only [support_bind, Set.mem_iUnion] at hExtSup
      rcases hExtSup with ⟨r1, hr1, hr1m⟩
      have hsup1 := kleinNDCoordLoop_support cfg.m cfg.M_klein cfg.params_klein cfg.m [] q r1 hr1
      cases hr1c : r1.1 with
      | none =>
        rw [hr1c] at hr1m; simp only [support_pure, Set.mem_singleton_iff] at hr1m
        rw [hr1m] at hExt1; cases hExt1
      | some zs =>
        rw [hr1c] at hr1m; simp only [support_pure, Set.mem_singleton_iff] at hr1m
        obtain ⟨hzLen, _, hzBd⟩ := hsup1.2 zs hr1c
        simp only [List.length_nil, Nat.add_zero] at hzLen
        have hWsMap : ws = zs.map (fun z => z * (2 ^ cfg.topShift : Int)) := by
          rw [hr1m] at hExt1; exact (Option.some.inj hExt1).symm
        have hFunEq : (fun j : Fin cfg.m => ws.getD j.val 0) =
            (fun j : Fin cfg.m => zs.getD j.val 0 * (2 ^ cfg.topShift : Int)) := funext fun j => by
          rw [hWsMap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_map, hzLen]; exact j.isLt),
              List.getElem?_eq_getElem (by rw [hzLen]; exact j.isLt), List.getElem_map]; rfl
        rw [hTopEq, hFunEq]
        exact hCfg.hLvlTop (fun j => zs.getD j.val 0) (fun j => hzBd j.val j.isLt)
    have hRngOk : VecRange59 (fun j : Fin cfg.m => ws.getD j.val 0) := fun j => by
      have h59 : (2 ^ (56 + cfg.topShift) : Int) ≤ 2 ^ 59 := by
        have : (2 ^ (56 + cfg.topShift) : Nat) ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by have := hCfg.hTopSh; omega)
        exact_mod_cast this
      have hb := hWsBd j.val j.isLt
      have hge : ws.getD j.val 0 = ws[j.val]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      dsimp only; rw [hge]; exact ⟨by omega, by omega⟩
    refine ⟨hpcr, hMemExc, hSaved, hModSup.1, by omega, ?_, hx10_1, hqDecr, hMemR,
      funext fun j => hWsEq j, hLvlOk, hRngOk⟩
    rw [hUnitEq, hPotEq, hq2Eq]; unfold towerKleinFixedCyc; omega

-- =====================================================================
-- Section 2: Shared `oneslot_hit` `[45..49]` & Post-Sample Loop Helpers
-- =====================================================================

/-- Shared combine-and-exit block `[45..49] → 74` (`towerCombineVec_spec` + `JAL 49 → 74`):
used by BOTH 1-slot HIT (`4 ≤ lvl ≤ L_f`) and FIFO Demand HIT (`lvl ∈ {2, 3}`)! -/
theorem towerSample_oneSlotHit {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {myBase sb outPtr spTower lvl dstIdx curEpoch : Nat}
    {B : TowerBases} {s : State} {w wOld : Fin cfg.m → Int} {p : (cfg.babai lvl).PackedVec}
    {slotPtr : Nat}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hSt : TowerStaticValid regions image cfg sb outPtr s)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 80 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hl1 : 1 ≤ lvl) (hlL : lvl ≤ cfg.L_f) (hdst : dstIdx < lvl) (hdst13 : dstIdx ≤ 13)
    (hSlotBuf : BufOk regions image slotPtr (wordsPerVec (cfg.babai lvl).B) false)
    (hSlotInC : sb + REGION_C_OFF ≤ slotPtr ∧
      slotPtr + 8 * wordsPerVec (cfg.babai lvl).B ≤ sb + REGION_C_OFF + arenaTotalBytes cfg.m)
    (hPack : PackedMemEq s slotPtr (cfg.babai lvl).B p)
    (hEnc : (cfg.babai lvl).encode (fun j => wOld j / (2 ^ (cfg.desc lvl).shift : Int)) = some p)
    (hSafe : Tier1Safe (cfg.babai lvl) (fun j => wOld j / (2 ^ (cfg.desc lvl).shift : Int)))
    (hDvdOld : ∀ j : Fin cfg.m, (2 ^ (cfg.desc lvl).shift : Int) ∣ wOld j)
    (hRngOld : VecRange59 wOld)
    (hReadW : readIntVec s (sb + wCurOff lvl) cfg.m = w)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 45))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 slotPtr)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl))
    (hR : TowerRegs cfg sb (spTower + 48) curEpoch s)
    (hwCurMem : rdW s (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl)) :
    ∃ sf : State, GuardedRunsLe regions image s sf
        (towerCombineCyc cfg lvl + 5) (towerCombineCyc cfg lvl + 5) ∧
      sf.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
      sf.getReg .x10 = 1#64 ∧
      (∀ a, a < 2 ^ 64 →
        (a < spTower + 48 ∨ spTower + 80 ≤ a) →
        (a < sb + OFF_W_DEC ∨ sb + OFF_W_DEC + 8 * cfg.m ≤ a) →
        (a < sb + wCurOff dstIdx ∨ sb + wCurOff dstIdx + 8 * cfg.m ≤ a) →
        rdW sf a = rdW s a) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      readIntVec sf (sb + wCurOff dstIdx) cfg.m = fun j => (w j + wOld j) / 2 := by
  have hCfg := hSt.hCfg
  have hm1 : 1 ≤ cfg.m := by have := hCfg.hm40; omega
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hLf13 := hCfg.hLf13
  have hdl := hCfg.hDescOk lvl hl1 hlL
  have hEnd := hCfg.hArenaEnd
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 10 ≤ 512 := by omega
  have hSp10 : BufOk regions image spTower 10 true := by
    have := hSt.hStackBuf.1; have hsub := bufOk_sub hSt.hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
  have hSpTop : BufOk regions image (spTower + 48) 4 true := by
    have hsub := bufOk_sub hSp10 (offW := 6) (len := 4) (by decide)
    rwa [show spTower + 8 * 6 = spTower + 48 by omega] at hsub
  have hSpLt := hSp10.lt_pow64
  have hneg16 : BitVec.ofNat 64 (spTower + 48) + signExtend12 (BitVec.ofInt 12 (-16)) =
      BitVec.ofNat 64 (spTower + 8 * 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (signExtend12 (BitVec.ofInt 12 (-16))).toNat = 2 ^ 64 - 16 by decide]
    omega
  obtain ⟨u1, r1, hpc1, hm1s, hx11_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 45) (by rw [towerSampleCode_length]; decide) hpc) hpc (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 46) (by rw [towerSampleCode_length]; decide) hpc1) hpc1
      hSp10.toRead (i := 4) (by decide) (by rw [hr1 .x20 (by decide), hR.2.1, hneg16]) (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 47) (by rw [towerSampleCode_length]; decide) hpc2) hpc2 (by decide)
  have hpcC : pcAt (myBase + TOWER_OFF_SAMPLE + 48) +
      signExtend21 (relJalOff (TOWER_OFF_SAMPLE + 48) TOWER_OFF_COMBINE) =
      pcAt (myBase + TOWER_OFF_COMBINE) :=
    pcAt_jl myBase (by omega) (by decide) (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx1_4, hr4⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 48) (by rw [towerSampleCode_length]; decide) hpc3) hpc3 hpcC (by decide)
  have r14 := ((r1.thenDo r2).thenDo r3).thenDo r4
  have hm4s : u4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1s))
  have hsav4 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u4.getReg r = s.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_sm hr
    exact (hr4 r h1).trans ((hr3 r hne.2.2.2.2.2.1).trans ((hr2 r hne.2.2.2.1).trans (hr1 r hne.2.2.2.2.1)))
  have hWDecEq : sb + OFF_W_TMP1 + 1920 = sb + OFF_W_DEC := by unfold OFF_W_TMP1 OFF_W_DEC; omega
  obtain ⟨c1, rc1, hpcc1, hx10_c1, hframe_c1, hsav_c1, hread_c1⟩ :=
    towerCombineVec_spec (regions := regions) hS hB hmy (hSt.hDescBuf lvl hlL)
      (by simpa only [LevelDescMem, rdW, MachineState.getMem, hm4s] using hSt.hDescMem lvl hl1 hlL)
      hSpTop (hSt.hWCurBuf lvl (by omega)).toRead hSlotBuf
      (by rw [hWDecEq]; exact hSt.hWDecBuf) (hSt.hWCurBuf dstIdx hdst13)
      (hSt.hBabaiBuf lvl hl1 hlL)
      (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
      (by rw [hWDecEq]; unfold OFF_W_DEC REGION_C_OFF at *; omega)
      (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega)
      (by unfold wCurOff OFF_VEC_SCRATCH OFF_TOWER_STACK at *; omega)
      (by unfold REGION_C_OFF OFF_TOWER_STACK at *; omega)
      (by rw [hWDecEq]; unfold OFF_W_DEC OFF_TOWER_STACK at *; omega)
      (by unfold wCurOff OFF_VEC_SCRATCH OFF_TOWER_STACK at *; omega)
      (by unfold OFF_M_KLEIN OFF_TOWER_STACK at *; omega)
      (by rw [hWDecEq]; unfold OFF_W_DEC OFF_M_KLEIN at *; omega)
      (by rw [hWDecEq]; unfold OFF_W_DEC REGION_C_OFF at *; omega)
      (by rw [hWDecEq]; unfold OFF_W_DEC wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega)
      (by rw [hWDecEq]; unfold OFF_W_DEC OFF_LEVEL_DESC at *; omega)
      (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega)
      (by rw [hWDecEq]; unfold OFF_W_DEC wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega)
      (stateValid_of_mem_eq (hSt.hBabaiMem lvl hl1 hlL) fun _ _ => by unfold rdW MachineState.getMem; rw [hm4s])
      (packedMemEq_of_mem_eq hPack fun _ _ => by unfold rdW MachineState.getMem; rw [hm4s])
      hEnc hSafe hm1 hm65 (by omega) (by unfold TOWER_OFF_SAMPLE; omega) hpc4 hx1_4
      (by rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hx10_2, show spTower + 8 * 4 = spTower + 32 by omega]
          unfold rdW MachineState.getMem; rw [hm1s]; exact hwCurMem)
      (by rw [hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hx11_1, hx10])
      (by rw [hr4 .x12 (by decide), hx12_3, hr2 .x9 (by decide), hr1 .x9 (by decide), hx9])
      ((hsav4 .x18 (by decide) (by decide)).trans hx18)
      ((hsav4 .x19 (by decide) (by decide)).trans hR.1)
      ((hsav4 .x20 (by decide) (by decide)).trans hR.2.1)
      ((hsav4 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1)
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hS.sample (k := 49) (by rw [towerSampleCode_length]; decide) hpcc1) hpcc1
      (pcAt_jl (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
  refine ⟨sf, (((GuardedRunsLe.of_exact r14).thenDo rc1).thenDo (GuardedRunsLe.of_exact rf)).mono
      (by unfold towerCombineCyc; omega) (by unfold towerCombineCyc; omega),
    hpcf, (hrf .x10).trans hx10_c1,
    fun a ha hsp hwd hdst' => by
      have h1 : rdW sf a = rdW c1 a := by unfold rdW MachineState.getMem; rw [hmf]
      rw [h1, hframe_c1 a ha hsp (by rw [hWDecEq]; exact hwd) hdst']
      unfold rdW MachineState.getMem; rw [hm4s],
    fun r hr h1 => (hrf r).trans ((hsav_c1 r hr).trans (hsav4 r hr h1)), ?_⟩
  have hsf_eq : readIntVec sf (sb + wCurOff dstIdx) cfg.m = readIntVec c1 (sb + wCurOff dstIdx) cfg.m :=
    funext fun j => by unfold readIntVec rdW MachineState.getMem; rw [hmf]
  rw [hsf_eq, hread_c1]
  funext j
  have h1 : readIntVec u4 (sb + wCurOff lvl) cfg.m j = w j := by
    have : readIntVec u4 (sb + wCurOff lvl) cfg.m = readIntVec s (sb + wCurOff lvl) cfg.m :=
      funext fun i => by unfold readIntVec rdW MachineState.getMem; rw [hm4s]
    rw [this, hReadW]
  have h2 : ((BitVec.ofInt 64 (wOld j / (2 ^ (cfg.desc lvl).shift : Int))) <<< (cfg.desc lvl).shift).toInt = wOld j := by
    have hbv : (BitVec.ofInt 64 (wOld j)).toInt = wOld j := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by have := (hRngOld j).1; omega) (by have := (hRngOld j).2; omega)
    have hsh := (sshiftRight_of_dvd_pow2 (w := BitVec.ofInt 64 (wOld j)) hdl.2.2.1 (by rw [hbv]; exact hDvdOld j)).2
    rw [hbv] at hsh
    rw [hsh, hbv]
  rw [h1, h2]

-- =====================================================================
-- Section 3: Deterministic 1-Slot Post-Sample Step (`[22..49]`, `4 ≤ lvl ≤ L_f`)
-- =====================================================================

/-- Deterministic post-sample step `[22..49]` of the 1-slot loop (`4 ≤ lvl ≤ cfg.L_f`):
dispatches on `optW` (`none → 74`, `some w` + HIT → `74` with `a0=1` & combined average,
`some w` + MISS + store ok → `19` to loop, `some w` + MISS + store fail → `74` with `a0=0`).
Executes in `≤ towerLevelOverhead cfg lvl - 3` cycles so `[19..21]` (`3` steps) fits inside `towerLevelOverhead`! -/
theorem towerSample_oneSlotPost {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {myBase sb outPtr curEpoch spTower lvl dstIdx : Nat}
    {B : TowerBases} {s s0 : State} {arena1 : TowerArenaState cfg.m} {q1 : Nat}
    {optW : Option (Fin cfg.m → Int)}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hSt0 : TowerStaticValid regions image cfg sb outPtr s)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 80 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hl3 : 3 ≤ lvl) (hlL : lvl ≤ cfg.L_f) (hdst : dstIdx < lvl) (hdst13 : dstIdx ≤ 13)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 22))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl))
    (hR : TowerRegs cfg sb (spTower + 48) curEpoch s)
    (hsavMem : rdW s spTower = s0.getReg .x1 ∧ rdW s (spTower + 8) = s0.getReg .x8 ∧
      rdW s (spTower + 16) = s0.getReg .x9 ∧ rdW s (spTower + 24) = s0.getReg .x18 ∧
      rdW s (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl))
    (hRes : match optW with
      | none => s.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q1 s
      | some w =>
        s.getReg .x10 = 1#64 ∧
        TowerMemValid regions image cfg sb outPtr curEpoch s arena1 q1 ∧
        readIntVec s (sb + wCurOff lvl) cfg.m = w ∧
        cfg.lvlMem (lvl + 1) w ∧ VecRange59 w) :
    ∃ sf : State, GuardedRunsLe regions image s sf
        (towerLevelOverhead cfg lvl - 3) (towerLevelOverhead cfg lvl - 3) ∧
      MemExcept s sf (SampleWritten cfg sb spTower lvl dstIdx) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      (rdW sf spTower = s0.getReg .x1 ∧ rdW sf (spTower + 8) = s0.getReg .x8 ∧
       rdW sf (spTower + 16) = s0.getReg .x9 ∧ rdW sf (spTower + 24) = s0.getReg .x18 ∧
       rdW sf (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl)) ∧
      match optW with
      | none => sf.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧ sf.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q1 sf
      | some w =>
        let c := towerCoset cfg lvl w
        match arena1.oneSlot lvl c with
        | some wOld =>
          sf.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧ sf.getReg .x10 = 1#64 ∧
          TowerMemValid regions image cfg sb outPtr curEpoch sf (arena1.setOneSlot lvl c none) q1 ∧
          readIntVec sf (sb + wCurOff dstIdx) cfg.m = (fun j => (w j + wOld j) / 2) ∧
          cfg.lvlMem lvl (fun j => (w j + wOld j) / 2) ∧
          VecRange59 (fun j => (w j + wOld j) / 2)
        | none =>
          if towerStoreCheck cfg lvl w then
            sf.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 19) ∧
            TowerMemValid regions image cfg sb outPtr curEpoch sf (arena1.setOneSlot lvl c (some w)) q1
          else
            sf.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧ sf.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q1 sf := by
  have hCfg := hSt0.hCfg
  have hm1 : 1 ≤ cfg.m := by have := hCfg.hm40; omega
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hLf13 := hCfg.hLf13
  have hEnd := hCfg.hArenaEnd
  have hl1 : 1 ≤ lvl := by omega
  have hne2 : lvl ≠ 2 := by omega
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 10 ≤ 512 := by omega
  have hSp10 : BufOk regions image spTower 10 true := by
    have := hSt0.hStackBuf.1; have hsub := bufOk_sub hSt0.hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
  have hSpTop : BufOk regions image (spTower + 48) 4 true := by
    have hsub := bufOk_sub hSp10 (offW := 6) (len := 4) (by decide)
    rwa [show spTower + 8 * 6 = spTower + 48 by omega] at hsub
  have hSpLt := hSp10.lt_pow64
  have hneg16 : BitVec.ofNat 64 (spTower + 48) + signExtend12 (BitVec.ofInt 12 (-16)) =
      BitVec.ofNat 64 (spTower + 8 * 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (signExtend12 (BitVec.ofInt 12 (-16))).toNat = 2 ^ 64 - 16 by decide]; omega
  have hneg8 : BitVec.ofNat 64 (spTower + 48) + signExtend12 (BitVec.ofInt 12 (-8)) =
      BitVec.ofNat 64 (spTower + 8 * 5) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (signExtend12 (BitVec.ofInt 12 (-8))).toNat = 2 ^ 64 - 8 by decide]; omega
  cases optW with
  | none =>
    dsimp only
    rcases hRes with ⟨hx10_0, hAS0⟩
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 22) (by rw [towerSampleCode_length]; decide) hpc) hpc
        (by rw [hx10_0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
    refine ⟨sf, (GuardedRunsLe.of_exact rf).mono (by unfold towerLevelOverhead; omega)
        (by unfold towerLevelOverhead; omega),
      MemExcept.of_mem_eq hmf _, fun r _ _ => hrf r,
      ⟨by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.1,
       by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.2.1,
       by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.2.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.2.2.2.2⟩,
      hpcf, (hrf .x10).trans hx10_0, towerAbortSafe_of_mem_eq hAS0 hmf⟩
  | some w =>
    dsimp only
    rcases hRes with ⟨hx10_1, hMem1, hReadW, hLvlW, hRngW⟩
    have hSt1 := hMem1.hStatic
    have hdl := hCfg.hDescOk lvl hl1 hlL
    set c := towerCoset cfg lvl w
    have hcLt : c < 2 ^ (cfg.desc lvl).a := flagPhiBits_toNat_lt hdl.2.2.2.2.2.2.2.2.1 (by omega)
    have hmb : levelMetaBytes lvl (cfg.desc lvl).a = 2 * 2 ^ (cfg.desc lvl).a := by
      unfold levelMetaBytes
      have hf : (lvl == 2) = false := beq_eq_false_iff_ne.mpr hne2
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdb : levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords = 8 * cfg.slotWords * 2 ^ (cfg.desc lvl).a := by
      unfold levelDataBytes
      have hf : (lvl == 2) = false := beq_eq_false_iff_ne.mpr hne2
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
    -- [22..24]: BEQ nt, LD wCur[lvl], JAL towerHashCur
    obtain ⟨u1, r1, hpc1, hm1s, hr1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 22) (by rw [towerSampleCode_length]; decide) hpc) hpc
        (by rw [hx10_1, getReg_x0]; decide)
    obtain ⟨u2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 23) (by rw [towerSampleCode_length]; decide) hpc1) hpc1
        hSp10.toRead (i := 4) (by decide) (by rw [hr1 .x20, hR.2.1, hneg16]) (by decide)
    have hpcH : pcAt (myBase + TOWER_OFF_SAMPLE + 24) +
        signExtend21 (relJalOff (TOWER_OFF_SAMPLE + 24) TOWER_OFF_HASH) = pcAt (myBase + TOWER_OFF_HASH) :=
      pcAt_jl myBase (by omega) (by decide) (by decide)
    obtain ⟨u3, r3, hpc3, hm3, hx1_3, hr3⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 24) (by rw [towerSampleCode_length]; decide) hpc2) hpc2 hpcH (by decide)
    have hm3s : u3.mem = s.mem := hm3.trans (hm2.trans hm1s)
    have hsav3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u3.getReg r = s.getReg r := fun r hr h1 =>
      (hr3 r h1).trans ((hr2 r (isBabaiSaved_ne_sm hr).2.2.2.1).trans (hr1 r))
    obtain ⟨h1, rh1, hpch1, hmh1, hsavh1, hx10_h1⟩ :=
      towerHashCur_spec (regions := regions) hS hB hmy (hSt1.hDescBuf lvl hlL)
        (by simpa only [LevelDescMem, rdW, MachineState.getMem, hm3s] using hSt1.hDescMem lvl hl1 hlL)
        (hSt1.hFlagBuf lvl hl1 hlL) (hSt1.hWCurBuf lvl (by omega)).toRead
        (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
        hm1 hm65 hdl.2.2.2.1 hdl.2.2.2.2.1 hdl.2.2.2.2.2.1 hdl.2.2.2.2.2.2.1 hdl.2.2.2.2.2.2.2.1
        (by have := hdl.2.1; have := hdl.2.2.2.2.2.2.2.2.1; omega) hdl.2.2.2.2.2.2.2.2.2.2.2.1
        (fun i hi => by simpa only [rdW, MachineState.getMem, hm3s] using hSt1.hFlagMem lvl hl1 hlL i hi)
        (by unfold TOWER_OFF_SAMPLE; omega) hpc3 hx1_3
        (by rw [hr3 .x10 (by decide), hx10_2, show spTower + 8 * 4 = spTower + 32 by omega]
            unfold rdW MachineState.getMem; rw [hm1s]; exact hsavMem.2.2.2.2)
        ((hsav3 .x18 (by decide) (by decide)).trans hx18)
        ((hsav3 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1)
    have hmh1s : h1.mem = s.mem := hmh1.trans hm3s
    have hx10_h1eq : h1.getReg .x10 = BitVec.ofNat 64 c := by
      have hreadEq : readIntVec u3 (sb + wCurOff lvl) cfg.m = w := by
        rw [← hReadW]; exact funext fun j => by unfold readIntVec rdW MachineState.getMem; rw [hm3s]
      rw [hx10_h1, hreadEq]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; dsimp only [c, towerCoset]
      exact (Nat.mod_eq_of_lt (flagPhiBits ..).isLt).symm
    have hsavh1_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → h1.getReg r = s.getReg r := fun r hr h1' =>
      (hsavh1 r hr).trans (hsav3 r hr h1')
    -- [25..30]: save c at spTower+40, call oneSlotMetaCheckSet
    obtain ⟨p1, rp1, hpcp1, hrdp1, hothp1, hrp1⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 25) (by rw [towerSampleCode_length]; decide) hpch1) hpch1 hSp10
        (i := 5) (by decide) (by rw [hsavh1_s .x20 (by decide) (by decide), hR.2.1, hneg8])
    obtain ⟨p2, rp2, hpcp2, hmp2, hx11_p2, hrp2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 26) (by rw [towerSampleCode_length]; decide) hpcp1) hpcp1 (by decide)
    obtain ⟨p3, rp3, hpcp3, hmp3, hx10_p3, hrp3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 27) (by rw [towerSampleCode_length]; decide) hpcp2) hpcp2
        (hSt1.hDescBuf lvl hlL) (i := 0) (by decide)
        (by rw [hrp2 .x18 (by decide), hrp1 .x18, hsavh1_s .x18 (by decide) (by decide), hx18,
                sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
    obtain ⟨p4, rp4, hpcp4, hmp4, hx12_p4, hrp4⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hS.sample (k := 28) (by rw [towerSampleCode_length]; decide) hpcp3) hpcp3 (by decide)
    obtain ⟨p5, rp5, hpcp5, hmp5, hx12_p5, hrp5⟩ :=
      step_ori_ex (regions := regions) (fetch_of_slice hS.sample (k := 29) (by rw [towerSampleCode_length]; decide) hpcp4) hpcp4 (by decide)
    have hpcOM : pcAt (myBase + TOWER_OFF_SAMPLE + 30) +
        signExtend21 (relJalOff (myBase + TOWER_OFF_SAMPLE + 30) B.oneSlotMeta) = pcAt B.oneSlotMeta :=
      pcAt_jl_abs (by unfold TOWER_OFF_SAMPLE; omega) (by have := hB.hSmall; omega)
    obtain ⟨p6, rp6, hpcp6, hmp6, hx1_p6, hrp6⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 30) (by rw [towerSampleCode_length]; decide) hpcp5) hpcp5 hpcOM (by decide)
    have rp16 := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6)
    have hmp6_p1 : p6.mem = p1.mem := hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans hmp2)))
    have hmo_p6 : MemOnlyIn s p6 (spTower + 40) (spTower + 48) := fun a ha hd => by
      have : rdW p6 a = rdW p1 a := by unfold rdW MachineState.getMem; rw [hmp6_p1]
      rw [this, hothp1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmh1s]
    have hsav_p6 : ∀ r, IsBabaiSaved r → r ≠ .x1 → p6.getReg r = s.getReg r := fun r hr h1' => by
      have hne := isBabaiSaved_ne_sm hr
      exact (hrp6 r h1').trans ((hrp5 r hne.2.2.2.2.2.1).trans ((hrp4 r hne.2.2.2.2.2.1).trans
        ((hrp3 r hne.2.2.2.1).trans ((hrp2 r hne.2.2.2.2.1).trans ((hrp1 r).trans (hsavh1_s r hr h1'))))))
    have h4mb : 4 * (levelMetaBytes lvl (cfg.desc lvl).a / 8) = 2 ^ (cfg.desc lvl).a := by
      have h2 : 2 ^ (cfg.desc lvl).a = 4 * 2 ^ ((cfg.desc lvl).a - 2) := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, show 2 + ((cfg.desc lvl).a - 2) = (cfg.desc lvl).a by omega]
      rw [hmb, h2]; omega
    have hdivLt : c / 4 < levelMetaBytes lvl (cfg.desc lvl).a / 8 := by omega
    have hx12_p6eq : p6.getReg .x12 = occTag16 curEpoch := by
      rw [hrp6 .x12 (by decide), hx12_p5, hx12_p4, hrp3 .x24 (by decide), hrp2 .x24 (by decide),
          hrp1 .x24, hsavh1_s .x24 (by decide) (by decide), hR.2.2.2.2.2.1]
      exact occTag16_bitops hMem1.hEpochLt
    have htagLt : (occTag16 curEpoch).toNat < 2 ^ 16 := by
      unfold occTag16; rw [bv64_toNat_eq (by have := hMem1.hEpochLt; omega)]; have := hMem1.hEpochLt; omega
    obtain ⟨om, rom, hpcom, hmo_om, hsav_om, hoth_om, hres_om⟩ :=
      oneSlotMetaCheckSet_spec (regions := regions) hB.hOneSlotMeta (hSt1.hMetaBuf lvl hl1 hlL)
        hdivLt (lt_of_lt_of_le hcLt (Nat.pow_le_pow_right (by decide) (by omega))) htagLt
        (by unfold TOWER_OFF_SAMPLE; omega) hpcp6 hx1_p6
        (by rw [hrp6 .x10 (by decide), hrp5 .x10 (by decide), hrp4 .x10 (by decide), hx10_p3]
            have : rdW p2 (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 0) = rdW s (sb + OFF_LEVEL_DESC + 64 * lvl) := by
              have h1' : rdW p2 (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 0) = rdW p1 (sb + OFF_LEVEL_DESC + 64 * lvl) := by
                unfold rdW MachineState.getMem; rw [hmp2, Nat.mul_zero, Nat.add_zero]
              rw [h1', hothp1 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                  (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega)]
              unfold rdW MachineState.getMem; rw [hmh1s]
            rw [this]; exact (hSt1.hDescMem lvl hl1 hlL).1)
        (by rw [hrp6 .x11 (by decide), hrp5 .x11 (by decide), hrp4 .x11 (by decide),
                hrp3 .x11 (by decide), hx11_p2, hrp1 .x10, hx10_h1eq])
        hx12_p6eq
    have hsav_om_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → om.getReg r = s.getReg r := fun r hr h1' =>
      (hsav_om r hr).trans (hsav_p6 r hr h1')
    have hmeta_p6_eq : ∀ c', c' < 2 ^ (cfg.desc lvl).a →
        rdMeta16 p6 (cfg.desc lvl).metaPtr c' = rdMeta16 s (cfg.desc lvl).metaPtr c' := fun c' hc' => by
      unfold rdMeta16
      have hdiv : 8 * (c' / 4) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
      rw [hmo_p6 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
    -- [31..39]: save hit flag at spTower+48, call fifoSlotPtr(dataPtr, c, 1, 0, slotWords), reload hit flag
    obtain ⟨q1s, rq1, hpcq1, hrdq1, hothq1, hrq1⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 31) (by rw [towerSampleCode_length]; decide) hpcom) hpcom hSp10
        (i := 6) (by decide) (by rw [hsav_om_s .x20 (by decide) (by decide), hR.2.1, sext12_zero, BitVec.add_zero])
    obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 32) (by rw [towerSampleCode_length]; decide) hpcq1) hpcq1
        (hSt1.hDescBuf lvl hlL) (i := 1) (by decide)
        (by rw [hrq1 .x18, hsav_om_s .x18 (by decide) (by decide), hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
    obtain ⟨q3, rq3, hpcq3, hmq3, hx11_q3, hrq3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 33) (by rw [towerSampleCode_length]; decide) hpcq2) hpcq2
        hSp10.toRead (i := 5) (by decide)
        (by rw [hrq2 .x20 (by decide), hrq1 .x20, hsav_om_s .x20 (by decide) (by decide), hR.2.1, hneg8]) (by decide)
    obtain ⟨q4, rq4, hpcq4, hmq4, hx12_q4, hrq4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hS.sample (k := 34) (by rw [towerSampleCode_length]; decide) hpcq3) hpcq3 (by decide)
    obtain ⟨q5, rq5, hpcq5, hmq5, hx13_q5, hrq5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hS.sample (k := 35) (by rw [towerSampleCode_length]; decide) hpcq4) hpcq4 (by decide)
    obtain ⟨q6, rq6, hpcq6, hmq6, hx14_q6, hrq6⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 36) (by rw [towerSampleCode_length]; decide) hpcq5) hpcq5 (by decide)
    have hpcSP : pcAt (myBase + TOWER_OFF_SAMPLE + 37) +
        signExtend21 (relJalOff (myBase + TOWER_OFF_SAMPLE + 37) B.fifoSlotPtr) = pcAt B.fifoSlotPtr :=
      pcAt_jl_abs (by unfold TOWER_OFF_SAMPLE; omega) (by have := hB.hSmall; omega)
    obtain ⟨q7, rq7, hpcq7, hmq7, hx1_q7, hrq7⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 37) (by rw [towerSampleCode_length]; decide) hpcq6) hpcq6 hpcSP (by decide)
    have rq17 := ((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7)
    have hmq7_q1 : q7.mem = q1s.mem := hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans hmq2))))
    have hsav_q7 : ∀ r, IsBabaiSaved r → r ≠ .x1 → q7.getReg r = s.getReg r := fun r hr h1' => by
      have hne := isBabaiSaved_ne_sm hr
      exact (hrq7 r h1').trans ((hrq6 r hne.2.2.2.2.2.2.2).trans ((hrq5 r hne.2.2.2.2.2.2.1).trans
        ((hrq4 r hne.2.2.2.2.2.1).trans ((hrq3 r hne.2.2.2.2.1).trans
          ((hrq2 r hne.2.2.2.1).trans ((hrq1 r).trans (hsav_om_s r hr h1')))))))
    have hSlotEq : fifoSlotAddr (cfg.desc lvl).dataPtr 1 cfg.slotWords c 0 =
        oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c := by
      unfold fifoSlotAddr oneSlotDataAddr; simp only [Nat.mul_one, Nat.add_zero]
    have hSlotInD : (cfg.desc lvl).dataPtr ≤ oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c ∧
        oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c + 8 * cfg.slotWords ≤
          (cfg.desc lvl).dataPtr + levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords := by
      have h1' : (c + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc lvl).a * cfg.slotWords := Nat.mul_le_mul_right _ hcLt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc lvl).a)] at h1'
      have h8 : 8 * (c * cfg.slotWords + cfg.slotWords) ≤ 8 * (cfg.slotWords * 2 ^ (cfg.desc lvl).a) :=
        Nat.mul_le_mul_left 8 h1'
      have hre : 8 * cfg.slotWords * 2 ^ (cfg.desc lvl).a = 8 * (cfg.slotWords * 2 ^ (cfg.desc lvl).a) := by ring
      unfold oneSlotDataAddr; rw [hdb, hre]; omega
    have hSlotInC : sb + REGION_C_OFF ≤ oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c ∧
        oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c + 8 * wordsPerVec (cfg.babai lvl).B ≤
          sb + REGION_C_OFF + arenaTotalBytes cfg.m := by
      have hleW := hdl.2.2.2.2.2.2.2.2.2.1
      omega
    have hSlotBuf : BufOk regions image (oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c)
        (wordsPerVec (cfg.babai lvl).B) true := by
      have hleW := hdl.2.2.2.2.2.2.2.2.2.1
      have hdbW : levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords / 8 =
          cfg.slotWords * 2 ^ (cfg.desc lvl).a := by
        rw [hdb, show 8 * cfg.slotWords * 2 ^ (cfg.desc lvl).a = 8 * (cfg.slotWords * 2 ^ (cfg.desc lvl).a) by ring]; omega
      have hsub := bufOk_sub (hSt1.hDataBuf lvl hl1 hlL) (offW := c * cfg.slotWords) (len := wordsPerVec (cfg.babai lvl).B) (by
        rw [hdbW]
        have h1' : (c + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc lvl).a * cfg.slotWords := Nat.mul_le_mul_right _ hcLt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc lvl).a)] at h1'; omega)
      exact hsub
    obtain ⟨sp1, rsp1, hpcsp1, hmsp1, hx10_sp1, hrsp1⟩ :=
      fifoSlotPtr_spec (regions := regions) hB.hFifoSlotPtr (by rw [hSlotEq]; omega)
        (by unfold TOWER_OFF_SAMPLE; omega) hpcq7 hx1_q7
        (by rw [hrq7 .x10 (by decide), hrq6 .x10 (by decide), hrq5 .x10 (by decide), hrq4 .x10 (by decide),
                hrq3 .x10 (by decide), hx10_q2]
            have : rdW q1s (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 1) = rdW s (sb + OFF_LEVEL_DESC + 64 * lvl + 8) := by
              rw [hothq1 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                  (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega),
                  hmo_om _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                  (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega),
                  hmo_p6 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                  (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega)]
            rw [this]; exact (hSt1.hDescMem lvl hl1 hlL).2.1)
        (by rw [hrq7 .x11 (by decide), hrq6 .x11 (by decide), hrq5 .x11 (by decide), hrq4 .x11 (by decide), hx11_q3]
            have : rdW q2 (spTower + 8 * 5) = BitVec.ofNat 64 c := by
              have h1' : rdW q2 (spTower + 8 * 5) = rdW q1s (spTower + 8 * 5) := by unfold rdW MachineState.getMem; rw [hmq2]
              rw [h1', hothq1 _ (by omega) (by omega),
                  hmo_om _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
              have h2' : rdW p6 (spTower + 8 * 5) = rdW p1 (spTower + 8 * 5) := by unfold rdW MachineState.getMem; rw [hmp6_p1]
              rw [h2', hrdp1, hx10_h1eq]
            exact this)
        (by rw [hrq7 .x12 (by decide), hrq6 .x12 (by decide), hrq5 .x12 (by decide), hx12_q4, sext12_ofNat (by decide)])
        (by rw [hrq7 .x13 (by decide), hrq6 .x13 (by decide), hx13_q5, sext12_zero])
        (by rw [hrq7 .x14 (by decide), hx14_q6, hrq5 .x21 (by decide), hrq4 .x21 (by decide),
                hrq3 .x21 (by decide), hrq2 .x21 (by decide), hrq1 .x21, hsav_om_s .x21 (by decide) (by decide), hR.2.2.1])
    obtain ⟨sp2, rsp2, hpcsp2, hmsp2, hx5_sp2, hrsp2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 38) (by rw [towerSampleCode_length]; decide) hpcsp1) hpcsp1
        hSp10.toRead (i := 6) (by decide)
        (by rw [hrsp1 .x20 (by decide), hsav_q7 .x20 (by decide) (by decide), hR.2.1, sext12_zero, BitVec.add_zero]) (by decide)
    have rTo39 : GuardedRunsLe regions image s sp2 (24 * cfg.m + 73) (24 * cfg.m + 75) :=
      ((((((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rh1).thenDo
        (GuardedRunsLe.of_exact rp16)).thenDo rom).thenDo
          (GuardedRunsLe.of_exact rq17)).thenDo (GuardedRunsLe.of_exact (rsp1.thenDo rsp2))).mono (by omega) (by omega)
    have hsp2_mem : sp2.mem = q1s.mem := hmsp2.trans (hmsp1.trans hmq7_q1)
    have hmo_sp2 : ∀ a, a < 2 ^ 64 →
        (a < spTower + 40 ∨ spTower + 56 ≤ a) →
        (a < (cfg.desc lvl).metaPtr + 8 * (c / 4) ∨ (cfg.desc lvl).metaPtr + 8 * (c / 4) + 8 ≤ a) →
        rdW sp2 a = rdW s a := fun a ha hsp hm => by
      have h1' : rdW sp2 a = rdW q1s a := by unfold rdW MachineState.getMem; rw [hsp2_mem]
      rw [h1', hothq1 a ha (by omega), hmo_om a ha hm, hmo_p6 a ha (by omega)]
    have hMemExc_sp2 : MemExcept s sp2 (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW =>
      hmo_sp2 a ha
        (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (by by_contra hIn; push Not at hIn; apply hnotW
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, lvl, hl1, hlL, Or.inl ⟨by omega, by omega⟩⟩))))))
    have hsav_sp2 : ∀ r, IsBabaiSaved r → r ≠ .x1 → sp2.getReg r = s.getReg r := fun r hr h1' =>
      (hrsp2 r (isBabaiSaved_ne_sm hr).1).trans ((hrsp1 r ⟨(isBabaiSaved_ne_sm hr).1, (isBabaiSaved_ne_sm hr).2.2.2.1⟩).trans (hsav_q7 r hr h1'))
    have hR_sp2 : TowerRegs cfg sb (spTower + 48) curEpoch sp2 :=
      ⟨(hsav_sp2 .x19 (by decide) (by decide)).trans hR.1,
       (hsav_sp2 .x20 (by decide) (by decide)).trans hR.2.1,
       (hsav_sp2 .x21 (by decide) (by decide)).trans hR.2.2.1,
       (hsav_sp2 .x22 (by decide) (by decide)).trans hR.2.2.2.1,
       (hsav_sp2 .x23 (by decide) (by decide)).trans hR.2.2.2.2.1,
       (hsav_sp2 .x24 (by decide) (by decide)).trans hR.2.2.2.2.2.1,
       (hsav_sp2 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1,
       (hsav_sp2 .x26 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1,
       (hsav_sp2 .x27 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2⟩
    have hx10_sp2 : sp2.getReg .x10 = BitVec.ofNat 64 (oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c) := by
      rw [hrsp2 .x10 (by decide), hx10_sp1, hSlotEq]
    have hx5_sp2eq : sp2.getReg .x5 = om.getReg .x10 := by
      rw [hx5_sp2]; have : rdW sp1 (spTower + 8 * 6) = rdW q1s (spTower + 8 * 6) := by
        unfold rdW MachineState.getMem; rw [hmsp1, hmq7_q1]
      rw [this, hrdq1]
    have hSt_sp2 : TowerStaticValid regions image cfg sb outPtr sp2 :=
      towerStaticValid_of_memExcept hSt1 (fun a ha hnotTW =>
        hMemExc_sp2 a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo hdst13 hm65 hSW))
    have hOS1 := (hMem1.hOneSlot lvl hl1 hlL hne2).1.2 c hcLt
    have hOS1_meta := (hMem1.hOneSlot lvl hl1 hlL hne2).2 c hcLt
    cases hos : arena1.oneSlot lvl c with
    | some wOld =>
      -- HIT: rdMeta16 s d.metaPtr c = occTag16 curEpoch → om.x10 = 1#64, meta cleared to 0!
      rw [hos] at hOS1
      rcases hOS1 with ⟨hmetaEq, hDvdOld, hSafeOld, pOld, hEncOld, hPackOld⟩
      have hOldSem := hOS1_meta wOld hos
      have hmetaEq_p6 : rdMeta16 p6 (cfg.desc lvl).metaPtr c = occTag16 curEpoch := (hmeta_p6_eq c hcLt).trans hmetaEq
      simp only [hmetaEq_p6, ↓reduceIte] at hres_om
      obtain ⟨uB, rB, hpcB, hmB, hrB⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 39) (by rw [towerSampleCode_length]; decide) hpcsp2) hpcsp2
          (by rw [hx5_sp2eq, hres_om.1, getReg_x0]; decide)
          (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
      have hSt_uB : TowerStaticValid regions image cfg sb outPtr uB :=
        towerStaticValid_of_memExcept hSt_sp2 (MemExcept.of_mem_eq hmB _)
      have hPack_uB : PackedMemEq uB (oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c) (cfg.babai lvl).B pOld :=
        packedMemEq_of_mem_eq hPackOld fun i hi => by
          have : rdW uB (oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c + 8 * i) =
              rdW sp2 (oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c + 8 * i) := by unfold rdW MachineState.getMem; rw [hmB]
          have hleW := hdl.2.2.2.2.2.2.2.2.2.1
          have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [this, hmo_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)]
      have hReadW_uB : readIntVec uB (sb + wCurOff lvl) cfg.m = w := by
        rw [← hReadW]; funext j; unfold readIntVec
        have : rdW uB (sb + wCurOff lvl + 8 * j.val) = rdW sp2 (sb + wCurOff lvl + 8 * j.val) := by
          unfold rdW MachineState.getMem; rw [hmB]
        rw [this, hmo_sp2 _ (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
            (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_TOWER_STACK at *; omega)
            (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
      obtain ⟨sf, rH, hpcf, hx10f, hframeH, hsavH, hreadF⟩ :=
        towerSample_oneSlotHit hS hB hmy hSt_uB hspLo hspHi hspAl hl1 hlL hdst hdst13
          hSlotBuf.toRead hSlotInC hPack_uB hEncOld hSafeOld hDvdOld hOldSem.2.1 hReadW_uB hpcB
          ((hrB .x10).trans hx10_sp2)
          ((hrB .x9).trans ((hsav_sp2 .x9 (by decide) (by decide)).trans hx9))
          ((hrB .x18).trans ((hsav_sp2 .x18 (by decide) (by decide)).trans hx18))
          (towerRegs_of_babaiSaved hR_sp2 fun r _ => hrB r)
          (by unfold rdW MachineState.getMem; rw [hmB]
              exact (hmo_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)).trans hsavMem.2.2.2.2)
      have hMemExc_f : MemExcept s sf (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW => by
        rw [hframeH a ha
            (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
            (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold OFF_W_SHIFT OFF_W_DEC at *; omega, hIn.2⟩))))))
            (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inl hIn))))]
        have : rdW uB a = rdW sp2 a := by unfold rdW MachineState.getMem; rw [hmB]
        rw [this]; exact hMemExc_sp2 a ha hnotW
      have hsf_sp2 : ∀ a, a < 2 ^ 64 →
          (a < spTower + 48 ∨ spTower + 80 ≤ a) →
          (a < sb + OFF_W_DEC ∨ sb + OFF_W_DEC + 8 * cfg.m ≤ a) →
          (a < sb + wCurOff dstIdx ∨ sb + wCurOff dstIdx + 8 * cfg.m ≤ a) →
          rdW sf a = rdW sp2 a := fun a ha h1' h2' h3' => by
        rw [hframeH a ha h1' h2' h3']; unfold rdW MachineState.getMem; rw [hmB]
      have hsf_sav : ∀ off, off < 40 → rdW sf (spTower + off) = rdW s (spTower + off) := fun off ho =>
        (hsf_sp2 _ (by omega) (by omega)
          (by unfold OFF_TOWER_STACK OFF_W_DEC at *; omega)
          (by unfold OFF_TOWER_STACK wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega)).trans
          (hmo_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
      have hMemF : TowerMemValid regions image cfg sb outPtr curEpoch sf (arena1.setOneSlot lvl c none) q1 := by
        apply towerMemValid_oneSlot_update hMem1 hl1 hlL hne2 hcLt
          (fun a ha hnotTW => hMemExc_f a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo hdst13 hm65 hSW))
          (fun a ha hreg1 hreg2 hnotM _ =>
            (hsf_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
              (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
              (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)).trans
              (hmo_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)))
          (fun c' hc' hne => by
            unfold rdMeta16
            have hdiv : 8 * (c' / 4) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
            rw [hsf_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
                (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
            have h1' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) = rdW om ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) := by
              have h2' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) = rdW q1s ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) := by
                unfold rdW MachineState.getMem; rw [hsp2_mem]
              rw [h2', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
            rw [h1']; exact (hoth_om c' (by omega) hne).trans (hmeta_p6_eq c' hc'))
          (by have h0 : rdMeta16 sf (cfg.desc lvl).metaPtr c = 0#64 := by
                unfold rdMeta16
                have hdiv : 8 * (c / 4) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
                rw [hsf_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                    (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
                    (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
                have h1' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c / 4)) = rdW om ((cfg.desc lvl).metaPtr + 8 * (c / 4)) := by
                  have h2' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c / 4)) = rdW q1s ((cfg.desc lvl).metaPtr + 8 * (c / 4)) := by
                    unfold rdW MachineState.getMem; rw [hsp2_mem]
                  rw [h2', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
                rw [h1']; exact hres_om.2
              refine ⟨?_, by rw [h0]; exact Nat.zero_le _⟩
              rw [h0]; unfold occTag16
              intro heq; have htn := congrArg BitVec.toNat heq
              rw [show (0#64).toNat = 0 from rfl, bv64_toNat_eq (by have := hMem1.hEpochLt; omega)] at htn; omega)
          (by have hq : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
                (hsf_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                  (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                  (by unfold OFF_QCNT256 OFF_W_DEC at *; omega)
                  (by unfold OFF_QCNT256 wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega)).trans
                  (hmo_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                    (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                    (by unfold OFF_QCNT256 REGION_C_OFF at *; omega))
              rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem1.hQcnt)
      have hCosEq : flagPhiBits cfg.m (cfg.flagTbl lvl) w (cfg.desc lvl).cShift (cfg.desc lvl).loBits (cfg.desc lvl).hiStart =
          flagPhiBits cfg.m (cfg.flagTbl lvl) wOld (cfg.desc lvl).cShift (cfg.desc lvl).loBits (cfg.desc lvl).hiStart := by
        apply BitVec.eq_of_toNat_eq; exact hOldSem.2.2.symm
      refine ⟨sf, ((rTo39.thenDo (GuardedRunsLe.of_exact rB)).thenDo rH).mono
          (by unfold towerLevelOverhead; omega) (by unfold towerLevelOverhead; omega),
        hMemExc_f, fun r hr h1' => (hsavH r hr h1').trans ((hrB r).trans (hsav_sp2 r hr h1')),
        ⟨by rw [show spTower = spTower + 0 by omega, hsf_sav 0 (by decide), Nat.add_zero]; exact hsavMem.1,
         (hsf_sav 8 (by decide)).trans hsavMem.2.1, (hsf_sav 16 (by decide)).trans hsavMem.2.2.1,
         (hsf_sav 24 (by decide)).trans hsavMem.2.2.2.1, (hsf_sav 32 (by decide)).trans hsavMem.2.2.2.2⟩,
        hpcf, hx10f, hMemF, hreadF, hCfg.hLvlComb lvl hl1 hlL w wOld hLvlW hOldSem.1 hCosEq,
        vecRange59_avg hRngW hOldSem.2.1⟩
    | none =>
      -- MISS: rdMeta16 s (cfg.desc lvl).metaPtr c ≠ occTag16 curEpoch → om.x10 = 0#64, meta set to occTag16!
      rw [hos] at hOS1
      have hmetaNe_p6 : rdMeta16 p6 (cfg.desc lvl).metaPtr c ≠ occTag16 curEpoch := fun h => hOS1 ((hmeta_p6_eq c hcLt).symm.trans h)
      simp only [hmetaNe_p6, ↓reduceIte] at hres_om
      obtain ⟨m1, rm1, hpcm1, hmm1, hrm1⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 39) (by rw [towerSampleCode_length]; decide) hpcsp2) hpcsp2
          (by rw [hx5_sp2eq, hres_om.1, getReg_x0])
      obtain ⟨m2, rm2, hpcm2, hmm2, hx11_m2, hrm2⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 40) (by rw [towerSampleCode_length]; decide) hpcm1) hpcm1 (by decide)
      obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 41) (by rw [towerSampleCode_length]; decide) hpcm2) hpcm2
          hSp10.toRead (i := 4) (by decide)
          (by rw [hrm2 .x20 (by decide), hrm1 .x20, hR_sp2.2.1, hneg16]) (by decide)
      have hpcSt : pcAt (myBase + TOWER_OFF_SAMPLE + 42) +
          signExtend21 (relJalOff (TOWER_OFF_SAMPLE + 42) TOWER_OFF_STORE) = pcAt (myBase + TOWER_OFF_STORE) :=
        pcAt_jl myBase (by omega) (by decide) (by decide)
      obtain ⟨m4, rm4, hpcm4, hmm4, hx1_m4, hrm4⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 42) (by rw [towerSampleCode_length]; decide) hpcm3) hpcm3 hpcSt (by decide)
      have rm14 := ((rm1.thenDo rm2).thenDo rm3).thenDo rm4
      have hmm4_sp2 : m4.mem = sp2.mem := hmm4.trans (hmm3.trans (hmm2.trans hmm1))
      have hsav_m4 : ∀ r, IsBabaiSaved r → r ≠ .x1 → m4.getReg r = s.getReg r := fun r hr h1' => by
        have hne := isBabaiSaved_ne_sm hr
        exact (hrm4 r h1').trans ((hrm3 r hne.2.2.2.1).trans ((hrm2 r hne.2.2.2.2.1).trans ((hrm1 r).trans (hsav_sp2 r hr h1'))))
      have hWShEq : sb + OFF_W_TMP1 + 1280 = sb + OFF_W_SHIFT := by unfold OFF_W_TMP1 OFF_W_SHIFT; omega
      have hDvdW : ∀ j : Fin cfg.m, (2 ^ (cfg.desc lvl).shift : Int) ∣ w j := hCfg.hLvlDiv lvl hl1 hlL w hLvlW
      have hReadW_m4 : readIntVec m4 (sb + wCurOff lvl) cfg.m = w := by
        rw [← hReadW]; funext j; unfold readIntVec
        have : rdW m4 (sb + wCurOff lvl + 8 * j.val) = rdW sp2 (sb + wCurOff lvl + 8 * j.val) := by
          unfold rdW MachineState.getMem; rw [hmm4_sp2]
        rw [this, hmo_sp2 _ (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
            (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_TOWER_STACK at *; omega)
            (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
      have hVeq : (fun j : Fin cfg.m => (BitVec.sshiftRight (rdW m4 (sb + wCurOff lvl + 8 * j.val)) (cfg.desc lvl).shift).toInt) =
          (fun j : Fin cfg.m => w j / (2 ^ (cfg.desc lvl).shift : Int)) := funext fun j => by
        have hwj : (rdW m4 (sb + wCurOff lvl + 8 * j.val)).toInt = w j := congrFun hReadW_m4 j
        rw [(sshiftRight_of_dvd_pow2 hdl.2.2.1 (by rw [hwj]; exact hDvdW j)).1, hwj]
      obtain ⟨st1, rst1, hpcst1, hframe_st1, hsav_st1, hres_st1⟩ :=
        towerStoreVec_spec (regions := regions) hS hB hmy (hSt_sp2.hDescBuf lvl hlL)
          (by simpa only [LevelDescMem, rdW, MachineState.getMem, hmm4_sp2] using hSt_sp2.hDescMem lvl hl1 hlL)
          hSpTop (hSt_sp2.hWCurBuf lvl (by omega)).toRead
          (by rw [hWShEq]; exact hSt_sp2.hWShiftBuf)
          (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
          (hSt_sp2.hBabaiBuf lvl hl1 hlL) hSlotBuf
          (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega)
          (by unfold wCurOff OFF_VEC_SCRATCH OFF_TOWER_STACK at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT OFF_TOWER_STACK at *; omega)
          (by unfold OFF_M_KLEIN OFF_TOWER_STACK at *; omega)
          (by unfold REGION_C_OFF OFF_TOWER_STACK at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT OFF_M_KLEIN at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT OFF_LEVEL_DESC at *; omega)
          (by unfold REGION_C_OFF OFF_M_KLEIN at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
          (stateValid_of_mem_eq (hSt_sp2.hBabaiMem lvl hl1 hlL) fun _ _ => by unfold rdW MachineState.getMem; rw [hmm4_sp2])
          hdl.2.2.2.2.2.2.2.2.2.2.1 hm1 hm65 (by omega)
          (by unfold TOWER_OFF_SAMPLE; omega) hpcm4 hx1_m4
          (by rw [hrm4 .x10 (by decide), hx10_m3, show spTower + 8 * 4 = spTower + 32 by omega]
              have : rdW m2 (spTower + 32) = rdW sp2 (spTower + 32) := by unfold rdW MachineState.getMem; rw [hmm2, hmm1]
              rw [this, hmo_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]; exact hsavMem.2.2.2.2)
          (by rw [hrm4 .x11 (by decide), hrm3 .x11 (by decide), hx11_m2, hrm1 .x10, hx10_sp2])
          ((hsav_m4 .x18 (by decide) (by decide)).trans hx18)
          ((hsav_m4 .x19 (by decide) (by decide)).trans hR.1)
          ((hsav_m4 .x20 (by decide) (by decide)).trans hR.2.1)
          ((hsav_m4 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1)
      rw [hVeq] at hres_st1
      have hst1_sp2 : ∀ a, a < 2 ^ 64 →
          (a < spTower + 48 ∨ spTower + 80 ≤ a) →
          (a < sb + OFF_W_SHIFT ∨ sb + OFF_W_SHIFT + 8 * cfg.m ≤ a) →
          (a < oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c ∨
           oneSlotDataAddr (cfg.desc lvl).dataPtr cfg.slotWords c + 8 * wordsPerVec (cfg.babai lvl).B ≤ a) →
          rdW st1 a = rdW sp2 a := fun a ha h1' h2' h3' => by
        rw [hframe_st1 a ha h1' (by rw [hWShEq]; exact h2') h3']; unfold rdW MachineState.getMem; rw [hmm4_sp2]
      have hMemExc_st1 : MemExcept s st1 (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW =>
        (hst1_sp2 a ha
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hIn.1, by unfold OFF_W_SHIFT OFF_W_DEC at *; omega⟩))))))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, lvl, hl1, hlL, Or.inr ⟨by omega, by omega⟩⟩))))))).trans
          (hMemExc_sp2 a ha hnotW)
      have hsav_st1_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → st1.getReg r = s.getReg r := fun r hr h1' =>
        (hsav_st1 r hr).trans (hsav_m4 r hr h1')
      have hAS_st1 : TowerAbortSafe cfg sb curEpoch q1 st1 :=
        towerAbortSafe_of_oneSlotMeta hCfg (towerAbortSafe_of_memValid hMem1) hl1 hlL hne2 hcLt
          (fun a ha _ _ hnotM hnotD => by
            have hleW := hdl.2.2.2.2.2.2.2.2.2.1
            rw [hst1_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega),
                hmo_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)])
          (fun c' hc' hne => by
            unfold rdMeta16
            have hdiv : 8 * (c' / 4) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
            have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have hleW := hdl.2.2.2.2.2.2.2.2.2.1
            rw [hst1_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega)]
            have h2' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) = rdW om ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) := by
              have h3' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) = rdW q1s ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) := by unfold rdW MachineState.getMem; rw [hsp2_mem]
              rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
            rw [h2']; exact (hoth_om c' (by omega) hne).trans (hmeta_p6_eq c' hc'))
          (by unfold rdMeta16
              have hdiv : 8 * (c / 4) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
              have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              have hleW := hdl.2.2.2.2.2.2.2.2.2.1
              rw [hst1_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                  (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega)]
              have h2' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c / 4)) = rdW om ((cfg.desc lvl).metaPtr + 8 * (c / 4)) := by
                have h3' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c / 4)) = rdW q1s ((cfg.desc lvl).metaPtr + 8 * (c / 4)) := by unfold rdW MachineState.getMem; rw [hsp2_mem]
                rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
              rw [h2']; change (rdMeta16 om (cfg.desc lvl).metaPtr c).toNat / 2 ≤ curEpoch
              rw [hres_om.2]; unfold occTag16; rw [bv64_toNat_eq (by have := hMem1.hEpochLt; omega)]; omega)
          (by have hq : ∀ off, off < 32 → rdW st1 (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
                (hst1_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                  (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                  (by unfold OFF_QCNT256 OFF_W_SHIFT at *; omega)
                  (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)).trans
                  (hmo_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                    (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                    (by unfold OFF_QCNT256 REGION_C_OFF at *; omega))
              rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem1.hQcnt)
      unfold towerStoreCheck
      by_cases hl1Ok : (∑ j : Fin cfg.m, (w j / (2 ^ (cfg.desc lvl).shift : Int)).natAbs) ≤ 2 ^ 60
      · simp only [hl1Ok, decide_true, Bool.true_and, ↓reduceIte] at hres_st1 ⊢
        cases hEnc : (cfg.babai lvl).encode (fun j => w j / (2 ^ (cfg.desc lvl).shift : Int)) with
        | none =>
          rw [hEnc] at hres_st1
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 43) (by rw [towerSampleCode_length]; decide) hpcst1) hpcst1
              (by rw [hres_st1, getReg_x0])
          obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
            step_j_ex (regions := regions) (fetch_of_slice hS.sample (k := 44) (by rw [towerSampleCode_length]; decide) hpcb1) hpcb1
              (pcAt_jl (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
          have hsf_st1 : sf.mem = st1.mem := hmf.trans hmb1
          have hsf_sav : ∀ off, off < 40 → rdW sf (spTower + off) = rdW s (spTower + off) := fun off ho => by
            have : rdW sf (spTower + off) = rdW st1 (spTower + off) := by unfold rdW MachineState.getMem; rw [hsf_st1]
            rw [this, hst1_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK OFF_W_SHIFT at *; omega)
                (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega),
                hmo_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
          refine ⟨sf, (((rTo39.thenDo (GuardedRunsLe.of_exact rm14)).thenDo rst1).thenDo
              (GuardedRunsLe.of_exact (rb1.thenDo rf))).mono
              (by unfold towerLevelOverhead towerStoreCyc; omega) (by unfold towerLevelOverhead towerStoreCyc; omega),
            hMemExc_st1.trans (MemExcept.of_mem_eq hsf_st1 _),
            fun r hr h1' => (hrf r).trans ((hrb1 r).trans (hsav_st1_s r hr h1')),
            ⟨by rw [show spTower = spTower + 0 by omega, hsf_sav 0 (by decide), Nat.add_zero]; exact hsavMem.1,
             (hsf_sav 8 (by decide)).trans hsavMem.2.1, (hsf_sav 16 (by decide)).trans hsavMem.2.2.1,
             (hsf_sav 24 (by decide)).trans hsavMem.2.2.2.1, (hsf_sav 32 (by decide)).trans hsavMem.2.2.2.2⟩,
            hpcf, (hrf .x10).trans ((hrb1 .x10).trans hres_st1), towerAbortSafe_of_mem_eq hAS_st1 hsf_st1⟩
        | some p =>
          rw [hEnc] at hres_st1
          simp only [Option.isSome_some, ↓reduceIte]
          obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 43) (by rw [towerSampleCode_length]; decide) hpcst1) hpcst1
              (by rw [hres_st1.1, getReg_x0]; decide)
              (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
          have hsf_sav : ∀ off, off < 40 → rdW sf (spTower + off) = rdW s (spTower + off) := fun off ho => by
            have : rdW sf (spTower + off) = rdW st1 (spTower + off) := by unfold rdW MachineState.getMem; rw [hmf]
            rw [this, hst1_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK OFF_W_SHIFT at *; omega)
                (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega),
                hmo_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
          have hMemExc_f : MemExcept s sf (SampleWritten cfg sb spTower lvl dstIdx) :=
            hMemExc_st1.trans (MemExcept.of_mem_eq hmf _)
          have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hleW := hdl.2.2.2.2.2.2.2.2.2.1
          have hMemF : TowerMemValid regions image cfg sb outPtr curEpoch sf (arena1.setOneSlot lvl c (some w)) q1 := by
            apply towerMemValid_oneSlot_update (vNew := some w) hMem1 hl1 hlL hne2 hcLt
              (fun a ha hnotTW => hMemExc_f a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo hdst13 hm65 hSW))
              (fun a ha _ _ hnotM hnotSlot => by
                have : rdW sf a = rdW st1 a := by unfold rdW MachineState.getMem; rw [hmf]
                rw [this, hst1_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                    (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega),
                    hmo_sp2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)])
              (fun c' hc' hne => by
                unfold rdMeta16
                have hdiv : 8 * (c' / 4) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
                have h1' : rdW sf ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) = rdW st1 ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) := by
                  unfold rdW MachineState.getMem; rw [hmf]
                rw [h1', hst1_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                    (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega)]
                have h2' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) = rdW om ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) := by
                  have h3' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) = rdW q1s ((cfg.desc lvl).metaPtr + 8 * (c' / 4)) := by
                    unfold rdW MachineState.getMem; rw [hsp2_mem]
                  rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
                rw [h2']; exact (hoth_om c' (by omega) hne).trans (hmeta_p6_eq c' hc'))
              ⟨by unfold rdMeta16
                  have hdiv : 8 * (c / 4) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
                  have h1' : rdW sf ((cfg.desc lvl).metaPtr + 8 * (c / 4)) = rdW st1 ((cfg.desc lvl).metaPtr + 8 * (c / 4)) := by
                    unfold rdW MachineState.getMem; rw [hmf]
                  rw [h1', hst1_sp2 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                      (by unfold OFF_W_SHIFT REGION_C_OFF at *; omega) (by omega)]
                  have h2' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c / 4)) = rdW om ((cfg.desc lvl).metaPtr + 8 * (c / 4)) := by
                    have h3' : rdW sp2 ((cfg.desc lvl).metaPtr + 8 * (c / 4)) = rdW q1s ((cfg.desc lvl).metaPtr + 8 * (c / 4)) := by
                      unfold rdW MachineState.getMem; rw [hsp2_mem]
                    rw [h3', hothq1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
                  rw [h2']; exact hres_om.2,
               hLvlW, hRngW, rfl,
               tier1Safe_of_l1_bound (cfg.babai lvl) _ hdl.2.2.2.2.2.2.2.2.2.2.1 hl1Ok,
               p, hEnc, packedMemEq_of_mem_eq hres_st1.2 fun i _ => by unfold rdW MachineState.getMem; rw [hmf]⟩
              (by have hq : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho => by
                    have : rdW sf (sb + OFF_QCNT256 + off) = rdW st1 (sb + OFF_QCNT256 + off) := by
                      unfold rdW MachineState.getMem; rw [hmf]
                    rw [this, hst1_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                        (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                        (by unfold OFF_QCNT256 OFF_W_SHIFT at *; omega)
                        (by unfold OFF_QCNT256 REGION_C_OFF at *; omega),
                        hmo_sp2 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                        (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                        (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)]
                  rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem1.hQcnt)
          refine ⟨sf, (((rTo39.thenDo (GuardedRunsLe.of_exact rm14)).thenDo rst1).thenDo
              (GuardedRunsLe.of_exact rf)).mono
              (by unfold towerLevelOverhead towerStoreCyc; omega) (by unfold towerLevelOverhead towerStoreCyc; omega),
            hMemExc_f, fun r hr h1' => (hrf r).trans (hsav_st1_s r hr h1'),
            ⟨by rw [show spTower = spTower + 0 by omega, hsf_sav 0 (by decide), Nat.add_zero]; exact hsavMem.1,
             (hsf_sav 8 (by decide)).trans hsavMem.2.1, (hsf_sav 16 (by decide)).trans hsavMem.2.2.1,
             (hsf_sav 24 (by decide)).trans hsavMem.2.2.2.1, (hsf_sav 32 (by decide)).trans hsavMem.2.2.2.2⟩,
            hpcf, hMemF⟩
      · simp only [hl1Ok, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hres_st1 ⊢
        obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 43) (by rw [towerSampleCode_length]; decide) hpcst1) hpcst1
            (by rw [hres_st1, getReg_x0])
        obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hS.sample (k := 44) (by rw [towerSampleCode_length]; decide) hpcb1) hpcb1
            (pcAt_jl (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
        have hsf_st1 : sf.mem = st1.mem := hmf.trans hmb1
        have hsf_sav : ∀ off, off < 40 → rdW sf (spTower + off) = rdW s (spTower + off) := fun off ho => by
          have : rdW sf (spTower + off) = rdW st1 (spTower + off) := by unfold rdW MachineState.getMem; rw [hsf_st1]
          rw [this, hst1_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK OFF_W_SHIFT at *; omega)
              (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega),
              hmo_sp2 _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
        refine ⟨sf, (((rTo39.thenDo (GuardedRunsLe.of_exact rm14)).thenDo rst1).thenDo
            (GuardedRunsLe.of_exact (rb1.thenDo rf))).mono
            (by unfold towerLevelOverhead towerStoreCyc; omega) (by unfold towerLevelOverhead towerStoreCyc; omega),
          hMemExc_st1.trans (MemExcept.of_mem_eq hsf_st1 _),
          fun r hr h1' => (hrf r).trans ((hrb1 r).trans (hsav_st1_s r hr h1')),
          ⟨by rw [show spTower = spTower + 0 by omega, hsf_sav 0 (by decide), Nat.add_zero]; exact hsavMem.1,
           (hsf_sav 8 (by decide)).trans hsavMem.2.1, (hsf_sav 16 (by decide)).trans hsavMem.2.2.1,
           (hsf_sav 24 (by decide)).trans hsavMem.2.2.2.1, (hsf_sav 32 (by decide)).trans hsavMem.2.2.2.2⟩,
          hpcf, (hrf .x10).trans ((hrb1 .x10).trans hres_st1), towerAbortSafe_of_mem_eq hAS_st1 hsf_st1⟩

end Submission.Tower
