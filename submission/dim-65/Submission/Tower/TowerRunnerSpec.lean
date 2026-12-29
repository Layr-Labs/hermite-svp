import Submission.Tower.TowerRunnerWarmup

/-!
# Parameterized Multi-Cycle DGS Tower — Complete `towerRun_randCps_spec` (`TowerRunnerSpec`)

Proves the Level-1 consumer nested `n1Outer × n1Inner` loop (`towerRun_lvl1Inner`, `towerRun_lvl1Outer`)
and the complete master `towerRun_randCps_spec` for `towerRunCode` (117 instrs) on **100% of tapes**!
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

-- =====================================================================
-- Section 2: Level-1 Consumer Nested Loops (`[47..99]`)
-- =====================================================================

/-- Inner Level-1 consumer loop (`[56..96]`, `inner ≥ 1` iterations) matching `towerLvl1LoopModel`! -/
private theorem towerRun_lvl1Inner {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr curEpoch : Nat}
    {B : TowerBases} {s0 : State}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17) :
    ∀ inner (h1 : 1 ≤ inner) (hLt : inner < 2 ^ 63) (s : State) (arena : TowerArenaState cfg.m) (q : Nat),
      TowerMemValid regions image cfg sb outPtr curEpoch s arena q →
      MemExcept s0 s (TowerWritten cfg sb outPtr) →
      s.pc = pcAt (myBase + TOWER_OFF_RUN + 56) →
      s.getReg .x5 = BitVec.ofNat 64 inner →
      s.getReg .x8 = BitVec.ofNat 64 1 →
      s.getReg .x9 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) →
      s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64) →
      TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch s →
      RunSavedFrame s s0 sb cfg.k outPtr →
      (s.getReg .x2 = s0.getReg .x2 ∧ s.getReg .x3 = s0.getReg .x3 ∧ s.getReg .x4 = s0.getReg .x4) →
      let iterCost := towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500090
      let iBound := inner * iterCost + 28 * q + (towerMaxPot cfg - towerCyPot cfg arena 3)
      ∃ joint : ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
        RandCps image (some regions) s (Prod.fst <$> joint) iBound iBound ∧
        ProbEq (Prod.snd <$> joint) (towerLvl1LoopModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) inner arena q) ∧
        ∀ p ∈ support joint,
          let st' := p.1.1; let cy := p.1.2.2
          let code := p.2.1; let optW := p.2.2.1; let ar' := p.2.2.2.1; let q' := p.2.2.2.2
          MemExcept s st' (TowerWritten cfg sb outPtr) ∧
          rdW st' (sb + OFF_TOWER_STACK + 112) = rdW s (sb + OFF_TOWER_STACK + 112) ∧
          RunSavedFrame st' s0 sb cfg.k outPtr ∧
          TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch st' ∧
          st'.getReg .x8 = BitVec.ofNat 64 1 ∧
          st'.getReg .x9 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) ∧
          st'.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64) ∧
          (st'.getReg .x2 = s0.getReg .x2 ∧ st'.getReg .x3 = s0.getReg .x3 ∧ st'.getReg .x4 = s0.getReg .x4) ∧
          q' ≤ q ∧ p.1.2.1 ≤ cy ∧
          cy + towerCyPot cfg arena 3 ≤ inner * iterCost + 28 * (q - q') + towerCyPot cfg ar' 3 ∧
          (code = 0 → st'.pc = pcAt (myBase + TOWER_OFF_RUN + 97) ∧
              TowerMemValid regions image cfg sb outPtr curEpoch st' ar' q') ∧
          (code = 1 → st'.pc = pcAt (myBase + TOWER_OFF_RUN + 103) ∧ st'.getReg .x10 = 1#64 ∧
              ∃ wOut, optW = some wOut ∧ Step3VerifiedVec s0 sb cfg.k cfg.m wOut (fun i => rdW st' (outPtr + 8 * i.val))) ∧
          (code = 2 → st'.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch q' st') ∧
          (code = 0 ∨ code = 1 ∨ code = 2) := by
  classical
  intro inner
  induction inner with
  | zero => intro h1; omega
  | succ m ih =>
    intro _ hmLt s arena q hMem hME0 hpc hx5 hx8 hx9 hx18 hR hF hOth
    have hSt := hMem.hStatic
    have hCfg := hSt.hCfg
    have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
    have hStack := hSt.hStackBuf
    have hStackLt := hStack.lt_pow64
    have hPot2 : ∀ a : TowerArenaState cfg.m, towerCyPot cfg a 2 = towerCyPot cfg a 3 := fun a => by
      unfold towerCyPot; rfl
    have hMax2 : towerMaxPotFrom cfg 2 = towerMaxPot cfg := by unfold towerMaxPot towerMaxPotFrom; rfl
    have hneg8 : BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 128) + signExtend12 (BitVec.ofInt 12 (-8)) =
        BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 8 * 15) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (signExtend12 (BitVec.ofInt 12 (-8))).toNat = 2 ^ 64 - 8 by decide]; omega
    -- [56..59]: SD inner at spRun-8, call sample(2, wCur[1])
    obtain ⟨v0, rv0, hpcv0, hrdv0, hothv0, hrv0⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 56) (by rw [towerRunCode_length]; decide) hpc) hpc hStack
        (i := 15) (by decide) (by rw [hR.2.1, hneg8])
    obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hS.run (k := 57) (by rw [towerRunCode_length]; decide) hpcv0) hpcv0 (by decide)
    obtain ⟨v2, rv2, hpcv2, hmv2, hx11_v2, hrv2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 58) (by rw [towerRunCode_length]; decide) hpcv1) hpcv1 (by decide)
    have hpcSmp : pcAt (myBase + TOWER_OFF_RUN + 59) +
        signExtend21 (relJalOff (TOWER_OFF_RUN + 59) TOWER_OFF_SAMPLE) = pcAt (myBase + TOWER_OFF_SAMPLE) :=
      pcAt_jl myBase (by omega) (by decide) (by decide)
    obtain ⟨v3, rv3, hpcv3, hmv3, hx1_v3, hrv3⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.run (k := 59) (by rw [towerRunCode_length]; decide) hpcv2) hpcv2 hpcSmp (by decide)
    have rv03 := ((rv0.thenDo rv1).thenDo rv2).thenDo rv3
    have hmo_v3 : MemOnlyIn s v3 (sb + OFF_TOWER_STACK + 120) (sb + OFF_TOWER_STACK + 128) := fun a ha hd => by
      have : rdW v3 a = rdW v0 a := by unfold rdW MachineState.getMem; rw [hmv3, hmv2, hmv1]
      rw [this]; exact hothv0 a ha (by omega)
    have hME_v3 : MemExcept s v3 (TowerWritten cfg sb outPtr) := fun a ha hnotW =>
      hmo_v3 a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hMv3 : TowerMemValid regions image cfg sb outPtr curEpoch v3 arena q :=
      towerMemValid_of_nonArenaWrite hMem hME_v3
        (fun a ha _ _ => hmo_v3 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
        (by have hq : ∀ off, off < 32 → rdW v3 (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
              hmo_v3 _ (by have := hCfg.hArenaEnd; unfold OFF_QCNT256 REGION_C_OFF at *; omega) (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
            rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem.hQcnt)
    have hoth_v3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → v3.getReg r = s.getReg r := fun r hr h1' => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 := by
        unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrv3 r h1').trans ((hrv2 r hne.2).trans ((hrv1 r hne.1).trans (hrv0 r)))
    have hRv3 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch v3 :=
      ⟨(hoth_v3 .x19 (by decide) (by decide)).trans hR.1, (hoth_v3 .x20 (by decide) (by decide)).trans hR.2.1,
       (hoth_v3 .x21 (by decide) (by decide)).trans hR.2.2.1, (hoth_v3 .x22 (by decide) (by decide)).trans hR.2.2.2.1,
       (hoth_v3 .x23 (by decide) (by decide)).trans hR.2.2.2.2.1, (hoth_v3 .x24 (by decide) (by decide)).trans hR.2.2.2.2.2.1,
       (hoth_v3 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1, (hoth_v3 .x26 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1,
       (hoth_v3 .x27 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2⟩
    have hWCur1Eq : sb + wCurOff 1 = sb + OFF_VEC_SCRATCH + 640 := by
      unfold wCurOff VEC_STRIDE; rw [Nat.one_mul, Nat.add_assoc]
    obtain ⟨jS, hrcS, hpeqS, hsuppS⟩ :=
      towerSample_randCps_spec (hm1 := hm1) hS hB hmy (cfg.L_f + 1 - 2) 2 1 (myBase + TOWER_OFF_RUN + 60)
        (sb + OFF_TOWER_STACK + 128) v3 arena q rfl (le_refl _) (by have := hCfg.hLf4; omega) (by decide) (by decide)
        (by omega) (by have := hCfg.hLf13; omega) (by have := hStack.1; omega) (by unfold TOWER_OFF_RUN; omega)
        hMv3 hpcv3 hx1_v3
        (by rw [hrv3 .x10 (by decide), hrv2 .x10 (by decide), hx10_v1, sext12_ofNat (by decide)])
        (by rw [hrv3 .x11 (by decide), hx11_v2, hrv1 .x9 (by decide), hrv0 .x9, hx9, Common.bv64_add_sext12_nat (by decide), hWCur1Eq])
        hRv3
    -- Post-sample continuation `[60..96]` + optional recursive IH on `m`!
    set iterCost := towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500090
    let contMdl (r : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
        ProbComp (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :=
      match r.1 with
      | none => pure (2, none, r.2.1, r.2.2)
      | some w =>
        let c := towerCoset cfg 1 w
        match r.2.1.oneSlot 1 c with
        | none =>
          if towerStoreCheck cfg 1 w then
            towerLvl1LoopModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) m (r.2.1.setOneSlot 1 c (some w)) r.2.2
          else pure (2, none, r.2.1, r.2.2)
        | some wOld =>
          let wOut : Fin cfg.m → Int := fun j => (w j + wOld j) / 2
          let ar2 := r.2.1.setOneSlot 1 c none
          if step3IsShort s0 sb cfg.k cfg.m wOut then pure (1, some wOut, ar2, r.2.2)
          else towerLvl1LoopModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) m ar2 r.2.2
    have hCont : ∀ p ∈ support jS,
        let bC := towerLevelOverhead cfg 1 + 5500083 + m * iterCost + 28 * p.2.2.2 + (towerMaxPot cfg - towerCyPot cfg p.2.2.1 3)
        ∃ jC : ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
          RandCps image (some regions) p.1.1 (Prod.fst <$> jC) bC bC ∧
          ProbEq (Prod.snd <$> jC) (contMdl p.2) ∧
          ∀ res ∈ support jC,
            MemExcept p.1.1 res.1.1 (TowerWritten cfg sb outPtr) ∧
            rdW res.1.1 (sb + OFF_TOWER_STACK + 112) = rdW s (sb + OFF_TOWER_STACK + 112) ∧
            RunSavedFrame res.1.1 s0 sb cfg.k outPtr ∧
            TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch res.1.1 ∧
            res.1.1.getReg .x8 = BitVec.ofNat 64 1 ∧
            res.1.1.getReg .x9 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) ∧
            res.1.1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64) ∧
            (res.1.1.getReg .x2 = s0.getReg .x2 ∧ res.1.1.getReg .x3 = s0.getReg .x3 ∧ res.1.1.getReg .x4 = s0.getReg .x4) ∧
            res.2.2.2.2 ≤ p.2.2.2 ∧ res.1.2.1 ≤ res.1.2.2 ∧
            res.1.2.2 + towerCyPot cfg p.2.2.1 3 ≤
              towerLevelOverhead cfg 1 + 5500083 + m * iterCost + 28 * (p.2.2.2 - res.2.2.2.2) + towerCyPot cfg res.2.2.2.1 3 ∧
            (res.2.1 = 0 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 97) ∧
                TowerMemValid regions image cfg sb outPtr curEpoch res.1.1 res.2.2.2.1 res.2.2.2.2) ∧
            (res.2.1 = 1 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 103) ∧ res.1.1.getReg .x10 = 1#64 ∧
                ∃ wOut, res.2.2.1 = some wOut ∧ Step3VerifiedVec s0 sb cfg.k cfg.m wOut (fun i => rdW res.1.1 (outPtr + 8 * i.val))) ∧
            (res.2.1 = 2 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch res.2.2.2.2 res.1.1) ∧
            (res.2.1 = 0 ∨ res.2.1 = 1 ∨ res.2.1 = 2) := by
      intro p hp
      obtain ⟨hpcp, hmep, hsavp, _, _, _, hresp⟩ := hsuppS p hp
      have hMEp_v3 : MemExcept v3 p.1.1 (TowerWritten cfg sb outPtr) := fun a ha hnotTW =>
        hmep a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten (by omega) (by decide) hm65 hSW)
      have hMEp0 : MemExcept s0 p.1.1 (TowerWritten cfg sb outPtr) := hME0.trans (hME_v3.trans hMEp_v3)
      have hStp : TowerStaticValid regions image cfg sb outPtr p.1.1 := towerStaticValid_of_memExcept hMv3.hStatic hMEp_v3
      have hStackp : ∀ off, off < 120 → rdW p.1.1 (sb + OFF_TOWER_STACK + off) = rdW s (sb + OFF_TOWER_STACK + off) := fun off ho =>
        (hmep _ (by omega) (sampleWritten_not_stack_below hm65 (by decide) (by omega) (by omega) (by omega))).trans
          (hmo_v3 _ (by omega) (by omega))
      have hInnerMem : rdW p.1.1 (sb + OFF_TOWER_STACK + 8 * 15) = BitVec.ofNat 64 (m + 1) := by
        rw [hmep _ (by omega) (sampleWritten_not_stack_below hm65 (by decide) (by omega) (by omega) (by omega))]
        have : rdW v3 (sb + OFF_TOWER_STACK + 8 * 15) = rdW v0 (sb + OFF_TOWER_STACK + 8 * 15) := by
          unfold rdW MachineState.getMem; rw [hmv3, hmv2, hmv1]
        rw [this, hrdv0, hx5]
      have hFp : RunSavedFrame p.1.1 s0 sb cfg.k outPtr := runSavedFrame_of_mem_eq hF (fun off ho => hStackp off (by omega))
      have hRp : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch p.1.1 := towerRegs_of_babaiSaved hRv3 hsavp
      have hx8p : p.1.1.getReg .x8 = BitVec.ofNat 64 1 := (hsavp .x8 (by decide)).trans ((hoth_v3 .x8 (by decide) (by decide)).trans hx8)
      have hx9p : p.1.1.getReg .x9 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) := (hsavp .x9 (by decide)).trans ((hoth_v3 .x9 (by decide) (by decide)).trans hx9)
      have hx18p : p.1.1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64) := (hsavp .x18 (by decide)).trans ((hoth_v3 .x18 (by decide) (by decide)).trans hx18)
      have hOthp : p.1.1.getReg .x2 = s0.getReg .x2 ∧ p.1.1.getReg .x3 = s0.getReg .x3 ∧ p.1.1.getReg .x4 = s0.getReg .x4 :=
        ⟨(hsavp .x2 (by decide)).trans ((hoth_v3 .x2 (by decide) (by decide)).trans hOth.1),
         (hsavp .x3 (by decide)).trans ((hoth_v3 .x3 (by decide) (by decide)).trans hOth.2.1),
         (hsavp .x4 (by decide)).trans ((hoth_v3 .x4 (by decide) (by decide)).trans hOth.2.2)⟩
      -- Dispatch on `p.2.1` (`none`, MISS, HIT+short, HIT+notShort)!
      cases hopt : p.2.1 with
      | none =>
        rw [hopt] at hresp
        obtain ⟨s2, rs2, hme2, hstack2, hsav2, hres2⟩ :=
          towerRun_lvl1Post (arena1 := p.2.2.1) (optW := none) hS hB hmy hStp hMEp0 hpcp hx9p hx18p hRp hFp hresp
        dsimp only at hres2
        have hRs2 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch s2 :=
          ⟨(hsav2 .x19 (by decide) (by decide)).trans hRp.1, (hsav2 .x20 (by decide) (by decide)).trans hRp.2.1,
           (hsav2 .x21 (by decide) (by decide)).trans hRp.2.2.1, (hsav2 .x22 (by decide) (by decide)).trans hRp.2.2.2.1,
           (hsav2 .x23 (by decide) (by decide)).trans hRp.2.2.2.2.1, (hsav2 .x24 (by decide) (by decide)).trans hRp.2.2.2.2.2.1,
           (hsav2 .x25 (by decide) (by decide)).trans hRp.2.2.2.2.2.2.1, (hsav2 .x26 (by decide) (by decide)).trans hRp.2.2.2.2.2.2.2.1,
           (hsav2 .x27 (by decide) (by decide)).trans hRp.2.2.2.2.2.2.2.2⟩
        have hFs2 : RunSavedFrame s2 s0 sb cfg.k outPtr := runSavedFrame_of_mem_eq hFp (fun off ho => hstack2 off (by omega))
        have hOths2 : s2.getReg .x2 = s0.getReg .x2 ∧ s2.getReg .x3 = s0.getReg .x3 ∧ s2.getReg .x4 = s0.getReg .x4 :=
          ⟨(hsav2 .x2 (by decide) (by decide)).trans hOthp.1, (hsav2 .x3 (by decide) (by decide)).trans hOthp.2.1,
           (hsav2 .x4 (by decide) (by decide)).trans hOthp.2.2⟩
        simp only [contMdl, hopt]
        rcases rs2 with ⟨stA, cyA, hstA, hcyA, hrunA⟩
        have hJ := joint_of_guardedRuns (2, (none : Option (Fin cfg.m → Int)), p.2.2.1, p.2.2.2) hrunA
        refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
        exact ⟨hme2, (hstack2 112 (by decide)).trans (hStackp 112 (by decide)), hFs2, hRs2,
          (hsav2 .x8 (by decide) (by decide)).trans hx8p, (hsav2 .x9 (by decide) (by decide)).trans hx9p,
          (hsav2 .x18 (by decide) (by decide)).trans hx18p, hOths2, le_refl _, guardedRuns_steps_le_cycles hrunA,
          by omega, (fun h => by cases h), (fun h => by cases h), fun _ => hres2, Or.inr (Or.inr rfl)⟩
      | some w =>
        rw [hopt] at hresp
        obtain ⟨s2, rs2, hme2, hstack2, hsav2, hres2⟩ :=
          towerRun_lvl1Post (optW := some w) hS hB hmy hStp hMEp0 hpcp hx9p hx18p hRp hFp
            ⟨hresp.1, hresp.2.2.1, hresp.2.2.2.1, hresp.2.2.2.2.1, hresp.2.2.2.2.2⟩
        dsimp only at hres2
        have hRs2 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch s2 :=
          ⟨(hsav2 .x19 (by decide) (by decide)).trans hRp.1, (hsav2 .x20 (by decide) (by decide)).trans hRp.2.1,
           (hsav2 .x21 (by decide) (by decide)).trans hRp.2.2.1, (hsav2 .x22 (by decide) (by decide)).trans hRp.2.2.2.1,
           (hsav2 .x23 (by decide) (by decide)).trans hRp.2.2.2.2.1, (hsav2 .x24 (by decide) (by decide)).trans hRp.2.2.2.2.2.1,
           (hsav2 .x25 (by decide) (by decide)).trans hRp.2.2.2.2.2.2.1, (hsav2 .x26 (by decide) (by decide)).trans hRp.2.2.2.2.2.2.2.1,
           (hsav2 .x27 (by decide) (by decide)).trans hRp.2.2.2.2.2.2.2.2⟩
        have hFs2 : RunSavedFrame s2 s0 sb cfg.k outPtr := runSavedFrame_of_mem_eq hFp (fun off ho => hstack2 off (by omega))
        have hOths2 : s2.getReg .x2 = s0.getReg .x2 ∧ s2.getReg .x3 = s0.getReg .x3 ∧ s2.getReg .x4 = s0.getReg .x4 :=
          ⟨(hsav2 .x2 (by decide) (by decide)).trans hOthp.1, (hsav2 .x3 (by decide) (by decide)).trans hOthp.2.1,
           (hsav2 .x4 (by decide) (by decide)).trans hOthp.2.2⟩
        -- Shared helper for `[94..96]` (`inner_next` → `97` if `m=0` else recursive `ih` at `56`)!
        have hInnerNext : ∀ (arNext : TowerArenaState cfg.m),
            s2.pc = pcAt (myBase + TOWER_OFF_RUN + 94) →
            TowerMemValid regions image cfg sb outPtr curEpoch s2 arNext p.2.2.2 →
            towerCyPot cfg arNext 3 = towerCyPot cfg p.2.2.1 3 →
            ∃ jC : ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
              RandCps image (some regions) p.1.1 (Prod.fst <$> jC)
                (towerLevelOverhead cfg 1 + 5500083 + m * iterCost + 28 * p.2.2.2 + (towerMaxPot cfg - towerCyPot cfg p.2.2.1 3))
                (towerLevelOverhead cfg 1 + 5500083 + m * iterCost + 28 * p.2.2.2 + (towerMaxPot cfg - towerCyPot cfg p.2.2.1 3)) ∧
              ProbEq (Prod.snd <$> jC) (towerLvl1LoopModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) m arNext p.2.2.2) ∧
              ∀ res ∈ support jC,
                MemExcept p.1.1 res.1.1 (TowerWritten cfg sb outPtr) ∧
                rdW res.1.1 (sb + OFF_TOWER_STACK + 112) = rdW s (sb + OFF_TOWER_STACK + 112) ∧
                RunSavedFrame res.1.1 s0 sb cfg.k outPtr ∧
                TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch res.1.1 ∧
                res.1.1.getReg .x8 = BitVec.ofNat 64 1 ∧
                res.1.1.getReg .x9 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) ∧
                res.1.1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64) ∧
                (res.1.1.getReg .x2 = s0.getReg .x2 ∧ res.1.1.getReg .x3 = s0.getReg .x3 ∧ res.1.1.getReg .x4 = s0.getReg .x4) ∧
                res.2.2.2.2 ≤ p.2.2.2 ∧ res.1.2.1 ≤ res.1.2.2 ∧
                res.1.2.2 + towerCyPot cfg p.2.2.1 3 ≤
                  towerLevelOverhead cfg 1 + 5500083 + m * iterCost + 28 * (p.2.2.2 - res.2.2.2.2) + towerCyPot cfg res.2.2.2.1 3 ∧
                (res.2.1 = 0 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 97) ∧
                    TowerMemValid regions image cfg sb outPtr curEpoch res.1.1 res.2.2.2.1 res.2.2.2.2) ∧
                (res.2.1 = 1 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 103) ∧ res.1.1.getReg .x10 = 1#64 ∧
                    ∃ wOut, res.2.2.1 = some wOut ∧ Step3VerifiedVec s0 sb cfg.k cfg.m wOut (fun i => rdW res.1.1 (outPtr + 8 * i.val))) ∧
                (res.2.1 = 2 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch res.2.2.2.2 res.1.1) ∧
                (res.2.1 = 0 ∨ res.2.1 = 1 ∨ res.2.1 = 2) := fun arNext hpc94 hMNext hPotNext => by
          obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 94) (by rw [towerRunCode_length]; decide) hpc94) hpc94 hStack.toRead
              (i := 15) (by decide) (by rw [hRs2.2.1, hneg8]) (by decide)
          obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ :=
            step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 95) (by rw [towerRunCode_length]; decide) hpcn1) hpcn1 (by decide)
          have hx5_n2eq : n2.getReg .x5 = BitVec.ofNat 64 m := by
            rw [hx5_n2, hx5_n1, show sb + OFF_TOWER_STACK + 8 * 15 = sb + OFF_TOWER_STACK + 120 by omega,
                hstack2 120 (by decide), show sb + OFF_TOWER_STACK + 120 = sb + OFF_TOWER_STACK + 8 * 15 by omega,
                hInnerMem]
            exact bv64_sub_one_eq (by omega) (by omega)
          have hmn2_s2 : n2.mem = s2.mem := hmn2.trans hmn1
          have hoth_n2 : ∀ r, r ≠ .x5 → n2.getReg r = s2.getReg r := fun r hr => (hrn2 r hr).trans (hrn1 r hr)
          cases m with
          | zero =>
            obtain ⟨n3, rn3, hpcn3, hmn3, hrn3⟩ :=
              step_bne_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 96) (by rw [towerRunCode_length]; decide) hpcn2) hpcn2
                (by rw [hx5_n2eq, getReg_x0])
            have hmn3_s2 : n3.mem = s2.mem := hmn3.trans hmn2_s2
            rcases rs2.thenDo (GuardedRunsLe.of_exact ((rn1.thenDo rn2).thenDo rn3)) with ⟨stA, cyA, hstA, hcyA, hrunA⟩
            have hJ := joint_of_guardedRuns (0, (none : Option (Fin cfg.m → Int)), arNext, p.2.2.2) hrunA
            refine ⟨_, hJ.1.mono (by rw [Nat.zero_mul, Nat.add_zero]; omega) (by rw [Nat.zero_mul, Nat.add_zero]; omega), hJ.2, fun res hres => ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
            refine ⟨hme2.trans (MemExcept.of_mem_eq hmn3_s2 _),
              by unfold rdW MachineState.getMem; rw [hmn3_s2]; exact (hstack2 112 (by decide)).trans (hStackp 112 (by decide)),
              runSavedFrame_of_mem_eq hFs2 (fun _ _ => by unfold rdW MachineState.getMem; rw [hmn3_s2]),
              towerRegs_of_babaiSaved hRs2 (fun r hr => (hrn3 r).trans (hoth_n2 r (by
                unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))),
              (hrn3 .x8).trans ((hoth_n2 .x8 (by decide)).trans ((hsav2 .x8 (by decide) (by decide)).trans hx8p)),
              (hrn3 .x9).trans ((hoth_n2 .x9 (by decide)).trans ((hsav2 .x9 (by decide) (by decide)).trans hx9p)),
              (hrn3 .x18).trans ((hoth_n2 .x18 (by decide)).trans ((hsav2 .x18 (by decide) (by decide)).trans hx18p)),
              ⟨(hrn3 .x2).trans ((hoth_n2 .x2 (by decide)).trans hOths2.1),
               (hrn3 .x3).trans ((hoth_n2 .x3 (by decide)).trans hOths2.2.1),
               (hrn3 .x4).trans ((hoth_n2 .x4 (by decide)).trans hOths2.2.2)⟩,
              le_refl _, guardedRuns_steps_le_cycles hrunA, by rw [hPotNext]; omega,
              fun _ => ⟨hpcn3, towerMemValid_of_nonArenaWrite hMNext (MemExcept.of_mem_eq hmn3_s2 _)
                (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmn3_s2])
                (by unfold rdW MachineState.getMem; rw [hmn3_s2]; exact hMNext.hQcnt)⟩,
              (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
          | succ m' =>
            obtain ⟨n3, rn3, hpcn3, hmn3, hrn3⟩ :=
              step_bne_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 96) (by rw [towerRunCode_length]; decide) hpcn2) hpcn2
                (by rw [hx5_n2eq, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
                    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at htn; omega)
                (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
            have hmn3_s2 : n3.mem = s2.mem := hmn3.trans hmn2_s2
            have hMn3 : TowerMemValid regions image cfg sb outPtr curEpoch n3 arNext p.2.2.2 :=
              towerMemValid_of_nonArenaWrite hMNext (MemExcept.of_mem_eq hmn3_s2 _)
                (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmn3_s2])
                (by unfold rdW MachineState.getMem; rw [hmn3_s2]; exact hMNext.hQcnt)
            have hRn3 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch n3 :=
              towerRegs_of_babaiSaved hRs2 (fun r hr => (hrn3 r).trans (hoth_n2 r (by
                unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))
            obtain ⟨jRec, hrcRec, hpeqRec, hsuppRec⟩ :=
              ih (by omega) (by omega) n3 arNext p.2.2.2 hMn3 (hMEp0.trans (hme2.trans (MemExcept.of_mem_eq hmn3_s2 _)))
                hpcn3 ((hrn3 .x5).trans hx5_n2eq)
                ((hrn3 .x8).trans ((hoth_n2 .x8 (by decide)).trans ((hsav2 .x8 (by decide) (by decide)).trans hx8p)))
                ((hrn3 .x9).trans ((hoth_n2 .x9 (by decide)).trans ((hsav2 .x9 (by decide) (by decide)).trans hx9p)))
                ((hrn3 .x18).trans ((hoth_n2 .x18 (by decide)).trans ((hsav2 .x18 (by decide) (by decide)).trans hx18p)))
                hRn3 (runSavedFrame_of_mem_eq hFs2 (fun _ _ => by unfold rdW MachineState.getMem; rw [hmn3_s2]))
                ⟨(hrn3 .x2).trans ((hoth_n2 .x2 (by decide)).trans hOths2.1),
                 (hrn3 .x3).trans ((hoth_n2 .x3 (by decide)).trans hOths2.2.1),
                 (hrn3 .x4).trans ((hoth_n2 .x4 (by decide)).trans hOths2.2.2)⟩
            obtain ⟨jC, hrcC, hpeqC, hsuppC⟩ :=
              joint_det_pre_le (rs2.thenDo (GuardedRunsLe.of_exact ((rn1.thenDo rn2).thenDo rn3))) hrcRec hpeqRec
            refine ⟨jC, hrcC.mono (by rw [hPotNext]; omega) (by rw [hPotNext]; omega), hpeqC, fun res hres => ?_⟩
            obtain ⟨r0, hr0, h2eq, h1eq, hsteq, hcyeq, hleC⟩ := hsuppC res hres
            obtain ⟨hmer, h112r, hFr, hRr, hx8r, hx9r, hx18r, hOthr, hqle, hstle, hcybd, hc0, hc1, hc2, hcd⟩ := hsuppRec r0 hr0
            rw [h1eq, h2eq]
            refine ⟨hme2.trans ((MemExcept.of_mem_eq hmn3_s2 _).trans hmer),
              h112r.trans (by unfold rdW MachineState.getMem; rw [hmn3_s2]; exact (hstack2 112 (by decide)).trans (hStackp 112 (by decide))),
              hFr, hRr, hx8r, hx9r, hx18r, hOthr, hqle, hleC hstle, by rw [← hPotNext]; omega, hc0, hc1, hc2, hcd⟩
        simp only [contMdl, hopt]
        set c := towerCoset cfg 1 w
        cases hos : p.2.2.1.oneSlot 1 c with
        | none =>
          rw [hos] at hres2; simp only [hos]
          by_cases hstc : towerStoreCheck cfg 1 w = true
          · simp only [hstc, ↓reduceIte] at hres2 ⊢
            exact hInnerNext (p.2.2.1.setOneSlot 1 c (some w)) hres2.1 hres2.2 (towerCyPot_setOneSlot_below cfg p.2.2.1 (some w) (by decide))
          · simp only [hstc, Bool.false_eq_true, ↓reduceIte] at hres2 ⊢
            rcases rs2 with ⟨stA, cyA, hstA, hcyA, hrunA⟩
            have hJ := joint_of_guardedRuns (2, (none : Option (Fin cfg.m → Int)), p.2.2.1, p.2.2.2) hrunA
            refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
            exact ⟨hme2, (hstack2 112 (by decide)).trans (hStackp 112 (by decide)), hFs2, hRs2,
              (hsav2 .x8 (by decide) (by decide)).trans hx8p, (hsav2 .x9 (by decide) (by decide)).trans hx9p,
              (hsav2 .x18 (by decide) (by decide)).trans hx18p, hOths2, le_refl _, guardedRuns_steps_le_cycles hrunA,
              by omega, (fun h => by cases h), (fun h => by cases h), fun _ => hres2, Or.inr (Or.inr rfl)⟩
        | some wOld =>
          rw [hos] at hres2; simp only [hos]
          by_cases hSh : step3IsShort s0 sb cfg.k cfg.m (fun j => (w j + wOld j) / 2) = true
          · simp only [hSh, ↓reduceIte] at hres2 ⊢
            rcases rs2 with ⟨stA, cyA, hstA, hcyA, hrunA⟩
            have hJ := joint_of_guardedRuns (1, some (fun j => (w j + wOld j) / 2), p.2.2.1.setOneSlot 1 c none, p.2.2.2) hrunA
            have hPotN := towerCyPot_setOneSlot_below cfg p.2.2.1 none (l := 1) (c := c) (lvl := 3) (by decide)
            refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
            exact ⟨hme2, (hstack2 112 (by decide)).trans (hStackp 112 (by decide)), hFs2, hRs2,
              (hsav2 .x8 (by decide) (by decide)).trans hx8p, (hsav2 .x9 (by decide) (by decide)).trans hx9p,
              (hsav2 .x18 (by decide) (by decide)).trans hx18p, hOths2, le_refl _, guardedRuns_steps_le_cycles hrunA,
              by rw [hPotN]; omega, (fun h => by cases h), fun _ => ⟨hres2.1, hres2.2.1, _, rfl, hres2.2.2⟩,
              (fun h => by cases h), Or.inr (Or.inl rfl)⟩
          · simp only [hSh, Bool.false_eq_true, ↓reduceIte] at hres2 ⊢
            exact hInnerNext (p.2.2.1.setOneSlot 1 c none) hres2.1 hres2.2 (towerCyPot_setOneSlot_below cfg p.2.2.1 none (by decide))
    -- Bind `jS` with `hCont`!
    let pickC (st1 : State) (m1 : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
        ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)) :=
      if h : ∃ p ∈ support jS, p.1.1 = st1 ∧ p.2 = m1 then (hCont h.choose h.choose_spec.1).choose
      else pure ((st1, 0, 0), (2, none, m1.2.1, m1.2.2))
    let bCFn (_ : State) (m1 : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) : Nat :=
      towerLevelOverhead cfg 1 + 5500083 + m * iterCost + 28 * m1.2.2 + (towerMaxPot cfg - towerCyPot cfg m1.2.1 3)
    let totB := (m + 1) * iterCost - 4 + 28 * q + (towerMaxPot cfg - towerCyPot cfg arena 3)
    have hB := joint_bind_tight (regions := regions) (image := image)
      (stTot := totB) (cyTot := totB) (st2 := bCFn) (cy2 := bCFn) (joint2 := pickC) (mdl2 := contMdl)
      hrcS (by dsimp only [totB, iterCost]; unfold sampleStepBound; rw [hMax2, hPot2, Nat.add_mul, Nat.one_mul]; omega) hpeqS
      (fun p hp => by
        have hex : ∃ p0 ∈ support jS, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
        dsimp only [pickC]; simp only [hex, ↓reduceDIte]
        have hsp := (hCont hex.choose hex.choose_spec.1).choose_spec.1
        have h1 := Eq.mp (congrArg (fun x => RandCps image (some regions) x _ (bCFn x hex.choose.2) (bCFn x hex.choose.2)) hex.choose_spec.2.1) hsp
        exact Eq.mp (congrArg (fun m => RandCps image (some regions) p.1.1 _ (bCFn p.1.1 m) (bCFn p.1.1 m)) hex.choose_spec.2.2) h1)
      (fun p hp => by
        have hex : ∃ p0 ∈ support jS, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
        dsimp only [pickC]; simp only [hex, ↓reduceDIte]
        have hpe := (hCont hex.choose hex.choose_spec.1).choose_spec.2.1
        exact Eq.mp (congrArg (fun m => ProbEq _ (contMdl m)) hex.choose_spec.2.2) hpe)
      (fun p hp => by
        obtain ⟨_, _, _, hqle, hstle, hcybd, _⟩ := hsuppS p hp
        rw [hPot2, hPot2] at hcybd
        have hL0 := towerCyPot_le_maxPot (cfg := cfg) arena 3
        have hL1 := towerCyPot_le_maxPot (cfg := cfg) p.2.2.1 3
        dsimp only [bCFn, totB, iterCost]; rw [Nat.add_mul, Nat.one_mul]; exact ⟨by omega, by omega⟩)
    have hPre := joint_det_pre_ex rv03 hB.1 hB.2.1
    refine ⟨_, hPre.1.mono (by dsimp only [totB, iterCost]; rw [Nat.add_mul, Nat.one_mul]; omega)
        (by dsimp only [totB, iterCost]; rw [Nat.add_mul, Nat.one_mul]; omega),
      hPre.2.1, fun res hres => ?_⟩
    obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
    obtain ⟨p, hp, r2, hr2, rfl⟩ := hB.2.2 q0 hq0
    obtain ⟨_, hmep, _, hqle, hstle, hcybd, _⟩ := hsuppS p hp
    rw [hPot2, hPot2] at hcybd
    have hex : ∃ p0 ∈ support jS, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
    dsimp only [pickC] at hr2; simp only [hex, ↓reduceDIte] at hr2
    have hsp := (hCont hex.choose hex.choose_spec.1).choose_spec.2.2 r2 hr2
    have hme2 : MemExcept p.1.1 r2.1.1 (TowerWritten cfg sb outPtr) :=
      Eq.mp (congrArg (fun x => MemExcept x r2.1.1 (TowerWritten cfg sb outPtr)) hex.choose_spec.2.1) hsp.1
    have hq2le : r2.2.2.2.2 ≤ p.2.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp.2.2.2.2.2.2.2.2.1
    have hst2le : r2.1.2.1 ≤ r2.1.2.2 := hsp.2.2.2.2.2.2.2.2.2.1
    have hcy2bd : r2.1.2.2 + towerCyPot cfg p.2.2.1 3 ≤
        towerLevelOverhead cfg 1 + 5500083 + m * iterCost + 28 * (p.2.2.2 - r2.2.2.2.2) + towerCyPot cfg r2.2.2.2.1 3 := by
      rw [← hex.choose_spec.2.2]; exact hsp.2.2.2.2.2.2.2.2.2.2.1
    have hmeS : MemExcept s p.1.1 (TowerWritten cfg sb outPtr) :=
      hME_v3.trans (fun a ha hnotTW => hmep a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten (by omega) (by decide) hm65 hSW))
    rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
    exact ⟨hmeS.trans hme2, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, by omega, by omega,
      by dsimp only [iterCost] at hcy2bd ⊢; rw [Nat.add_mul, Nat.one_mul]; omega,
      hsp.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Outer Level-1 consumer loop (`[53..99]`, `outer ≥ 1`, `inner = cfg.n1Inner ≥ 1`)! -/
private theorem towerRun_lvl1Outer {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr curEpoch : Nat}
    {B : TowerBases} {s0 : State}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hIn1 : 1 ≤ cfg.n1Inner) :
    ∀ outer (h1 : 1 ≤ outer) (hLt : outer < 2 ^ 63) (s : State) (arena : TowerArenaState cfg.m) (q : Nat),
      TowerMemValid regions image cfg sb outPtr curEpoch s arena q →
      MemExcept s0 s (TowerWritten cfg sb outPtr) →
      s.pc = pcAt (myBase + TOWER_OFF_RUN + 53) →
      s.getReg .x5 = BitVec.ofNat 64 outer →
      s.getReg .x8 = BitVec.ofNat 64 1 →
      s.getReg .x9 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) →
      s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64) →
      TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch s →
      RunSavedFrame s s0 sb cfg.k outPtr →
      (s.getReg .x2 = s0.getReg .x2 ∧ s.getReg .x3 = s0.getReg .x3 ∧ s.getReg .x4 = s0.getReg .x4) →
      let iterCost := towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500100
      let oBound := (outer * cfg.n1Inner) * iterCost + 28 * q + (towerMaxPot cfg - towerCyPot cfg arena 3)
      ∃ joint : ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
        RandCps image (some regions) s (Prod.fst <$> joint) oBound oBound ∧
        ProbEq (Prod.snd <$> joint) (towerLvl1LoopModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) (outer * cfg.n1Inner) arena q) ∧
        ∀ p ∈ support joint,
          let st' := p.1.1; let cy := p.1.2.2
          let code := p.2.1; let optW := p.2.2.1; let ar' := p.2.2.2.1; let q' := p.2.2.2.2
          MemExcept s st' (TowerWritten cfg sb outPtr) ∧
          RunSavedFrame st' s0 sb cfg.k outPtr ∧
          TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch st' ∧
          (st'.getReg .x2 = s0.getReg .x2 ∧ st'.getReg .x3 = s0.getReg .x3 ∧ st'.getReg .x4 = s0.getReg .x4) ∧
          q' ≤ q ∧ p.1.2.1 ≤ cy ∧
          cy + towerCyPot cfg arena 3 ≤ (outer * cfg.n1Inner) * iterCost + 28 * (q - q') + towerCyPot cfg ar' 3 ∧
          (code = 0 → st'.pc = pcAt (myBase + TOWER_OFF_RUN + 100) ∧
              TowerMemValid regions image cfg sb outPtr curEpoch st' ar' q') ∧
          (code = 1 → st'.pc = pcAt (myBase + TOWER_OFF_RUN + 103) ∧ st'.getReg .x10 = 1#64 ∧
              ∃ wOut, optW = some wOut ∧ Step3VerifiedVec s0 sb cfg.k cfg.m wOut (fun i => rdW st' (outPtr + 8 * i.val))) ∧
          (code = 2 → st'.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch q' st') ∧
          (code = 0 ∨ code = 1 ∨ code = 2) := by
  classical
  intro outer
  induction outer with
  | zero => intro h1; omega
  | succ m ih =>
    intro _ hmLt s arena q hMem hME0 hpc hx5 hx8 hx9 hx18 hR hF hOth
    have hSt := hMem.hStatic
    have hCfg := hSt.hCfg
    have hStack := hSt.hStackBuf
    have hStackLt := hStack.lt_pow64
    have hDesc0 : BufOk regions image (sb + OFF_LEVEL_DESC) 8 false := by
      simpa only [Nat.mul_zero, Nat.add_zero] using hSt.hDescBuf 0 (Nat.zero_le _)
    have hneg16 : BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 128) + signExtend12 (BitVec.ofInt 12 (-16)) =
        BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 8 * 14) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (signExtend12 (BitVec.ofInt 12 (-16))).toNat = 2 ^ 64 - 16 by decide]; omega
    -- [53..55]: SD outer at spRun-16, LD x5 = n1Inner, BEQ nt (since n1Inner ≥ 1)
    obtain ⟨v0, rv0, hpcv0, hrdv0, hothv0, hrv0⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 53) (by rw [towerRunCode_length]; decide) hpc) hpc hStack
        (i := 14) (by decide) (by rw [hR.2.1, hneg16])
    obtain ⟨v1, rv1, hpcv1, hmv1, hx5_v1, hrv1⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 54) (by rw [towerRunCode_length]; decide) hpcv0) hpcv0 hDesc0
        (i := 7) (by decide) (by rw [hrv0 .x26, hR.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)]) (by decide)
    have hx5_v1eq : v1.getReg .x5 = BitVec.ofNat 64 cfg.n1Inner := by
      rw [hx5_v1, show sb + OFF_LEVEL_DESC + 8 * 7 = sb + OFF_LEVEL_DESC + 56 by omega,
          hothv0 _ (by have := hCfg.hArenaEnd; unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega) (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK; omega)]
      exact hSt.hHeader.2.2.2.2.2.2.2
    obtain ⟨v2, rv2, hpcv2, hmv2, hrv2⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 55) (by rw [towerRunCode_length]; decide) hpcv1) hpcv1
        (by rw [hx5_v1eq, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
            rw [bv64_toNat_eq (by have := hCfg.hN1In; omega), show (0#64).toNat = 0 from rfl] at htn; omega)
    have rv02 := (rv0.thenDo rv1).thenDo rv2
    have hmo_v2 : MemOnlyIn s v2 (sb + OFF_TOWER_STACK + 112) (sb + OFF_TOWER_STACK + 120) := fun a ha hd => by
      have : rdW v2 a = rdW v0 a := by unfold rdW MachineState.getMem; rw [hmv2, hmv1]
      rw [this]; exact hothv0 a ha (by omega)
    have hME_v2 : MemExcept s v2 (TowerWritten cfg sb outPtr) := fun a ha hnotW =>
      hmo_v2 a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hMv2 : TowerMemValid regions image cfg sb outPtr curEpoch v2 arena q :=
      towerMemValid_of_nonArenaWrite hMem hME_v2
        (fun a ha _ _ => hmo_v2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
        (by have hq : ∀ off, off < 32 → rdW v2 (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
              hmo_v2 _ (by have := hCfg.hArenaEnd; unfold OFF_QCNT256 REGION_C_OFF at *; omega) (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
            rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem.hQcnt)
    have hRv2 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch v2 :=
      towerRegs_of_babaiSaved hR (fun r hr => (hrv2 r).trans ((hrv1 r (by
        unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hrv0 r)))
    obtain ⟨jI, hrcI, hpeqI, hsuppI⟩ :=
      towerRun_lvl1Inner hS hB hmy cfg.n1Inner hIn1 hCfg.hN1In v2 arena q hMv2 (hME0.trans hME_v2) hpcv2
        ((hrv2 .x5).trans hx5_v1eq)
        ((hrv2 .x8).trans ((hrv1 .x8 (by decide)).trans ((hrv0 .x8).trans hx8)))
        ((hrv2 .x9).trans ((hrv1 .x9 (by decide)).trans ((hrv0 .x9).trans hx9)))
        ((hrv2 .x18).trans ((hrv1 .x18 (by decide)).trans ((hrv0 .x18).trans hx18)))
        hRv2 (runSavedFrame_of_mem_eq hF (fun off ho => hmo_v2 _ (by omega) (by omega)))
        ⟨(hrv2 .x2).trans ((hrv1 .x2 (by decide)).trans ((hrv0 .x2).trans hOth.1)),
         (hrv2 .x3).trans ((hrv1 .x3 (by decide)).trans ((hrv0 .x3).trans hOth.2.1)),
         (hrv2 .x4).trans ((hrv1 .x4 (by decide)).trans ((hrv0 .x4).trans hOth.2.2))⟩
    dsimp only at hrcI hsuppI
    set iterCost := towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500100
    let contMdl (r : Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
        ProbComp (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :=
      if r.1 = 0 then towerLvl1LoopModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) (m * cfg.n1Inner) r.2.2.1 r.2.2.2
      else pure r
    have hMdlSplit : towerLvl1LoopModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) ((m + 1) * cfg.n1Inner) arena q =
        (towerLvl1LoopModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) cfg.n1Inner arena q >>= contMdl) := by
      rw [show (m + 1) * cfg.n1Inner = cfg.n1Inner + m * cfg.n1Inner by ring]
      exact towerLvl1LoopModel_add cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) cfg.n1Inner (m * cfg.n1Inner) arena q
    have hCont : ∀ p ∈ support jI,
        let bC := 3 + (m * cfg.n1Inner) * iterCost + 28 * p.2.2.2.2 + (towerMaxPot cfg - towerCyPot cfg p.2.2.2.1 3)
        ∃ jC : ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
          RandCps image (some regions) p.1.1 (Prod.fst <$> jC) bC bC ∧
          ProbEq (Prod.snd <$> jC) (contMdl p.2) ∧
          ∀ res ∈ support jC,
            MemExcept p.1.1 res.1.1 (TowerWritten cfg sb outPtr) ∧
            RunSavedFrame res.1.1 s0 sb cfg.k outPtr ∧
            TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch res.1.1 ∧
            (res.1.1.getReg .x2 = s0.getReg .x2 ∧ res.1.1.getReg .x3 = s0.getReg .x3 ∧ res.1.1.getReg .x4 = s0.getReg .x4) ∧
            res.2.2.2.2 ≤ p.2.2.2.2 ∧ res.1.2.1 ≤ res.1.2.2 ∧
            res.1.2.2 + towerCyPot cfg p.2.2.2.1 3 ≤
              3 + (m * cfg.n1Inner) * iterCost + 28 * (p.2.2.2.2 - res.2.2.2.2) + towerCyPot cfg res.2.2.2.1 3 ∧
            (res.2.1 = 0 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 100) ∧
                TowerMemValid regions image cfg sb outPtr curEpoch res.1.1 res.2.2.2.1 res.2.2.2.2) ∧
            (res.2.1 = 1 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 103) ∧ res.1.1.getReg .x10 = 1#64 ∧
                ∃ wOut, res.2.2.1 = some wOut ∧ Step3VerifiedVec s0 sb cfg.k cfg.m wOut (fun i => rdW res.1.1 (outPtr + 8 * i.val))) ∧
            (res.2.1 = 2 → res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch res.2.2.2.2 res.1.1) ∧
            (res.2.1 = 0 ∨ res.2.1 = 1 ∨ res.2.1 = 2) := by
      intro p hp
      obtain ⟨hmep, h112p, hFp, hRp, hx8p, hx9p, hx18p, hOthp, _, _, _, hc0, hc1, hc2, hcd⟩ := hsuppI p hp
      by_cases h0 : p.2.1 = 0
      · simp only [contMdl, h0, ↓reduceIte]
        obtain ⟨hpc97, hMp⟩ := hc0 h0
        have hOutMem : rdW p.1.1 (sb + OFF_TOWER_STACK + 8 * 14) = BitVec.ofNat 64 (m + 1) := by
          rw [show sb + OFF_TOWER_STACK + 8 * 14 = sb + OFF_TOWER_STACK + 112 by omega, h112p]
          have : rdW v2 (sb + OFF_TOWER_STACK + 112) = rdW v0 (sb + OFF_TOWER_STACK + 8 * 14) := by
            unfold rdW MachineState.getMem; rw [hmv2, hmv1]
          rw [this, hrdv0, hx5]
        obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 97) (by rw [towerRunCode_length]; decide) hpc97) hpc97 hStack.toRead
            (i := 14) (by decide) (by rw [hRp.2.1, hneg16]) (by decide)
        obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 98) (by rw [towerRunCode_length]; decide) hpcn1) hpcn1 (by decide)
        have hx5_n2eq : n2.getReg .x5 = BitVec.ofNat 64 m := by
          rw [hx5_n2, hx5_n1, hOutMem]; exact bv64_sub_one_eq (by omega) (by omega)
        have hmn2p : n2.mem = p.1.1.mem := hmn2.trans hmn1
        have hoth_n2 : ∀ r, r ≠ .x5 → n2.getReg r = p.1.1.getReg r := fun r hr => (hrn2 r hr).trans (hrn1 r hr)
        cases m with
        | zero =>
          obtain ⟨n3, rn3, hpcn3, hmn3, hrn3⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 99) (by rw [towerRunCode_length]; decide) hpcn2) hpcn2
              (by rw [hx5_n2eq, getReg_x0])
          have hmn3p : n3.mem = p.1.1.mem := hmn3.trans hmn2p
          simp only [Nat.zero_mul, towerLvl1LoopModel]
          have hJ := joint_of_guardedRuns (0, (none : Option (Fin cfg.m → Int)), p.2.2.2.1, p.2.2.2.2) ((rn1.thenDo rn2).thenDo rn3)
          refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          exact ⟨MemExcept.of_mem_eq hmn3p _,
            runSavedFrame_of_mem_eq hFp (fun _ _ => by unfold rdW MachineState.getMem; rw [hmn3p]),
            towerRegs_of_babaiSaved hRp (fun r hr => (hrn3 r).trans (hoth_n2 r (by
              unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))),
            ⟨(hrn3 .x2).trans ((hoth_n2 .x2 (by decide)).trans hOthp.1),
             (hrn3 .x3).trans ((hoth_n2 .x3 (by decide)).trans hOthp.2.1),
             (hrn3 .x4).trans ((hoth_n2 .x4 (by decide)).trans hOthp.2.2)⟩,
            le_refl _, le_refl _, by omega,
            fun _ => ⟨hpcn3, towerMemValid_of_nonArenaWrite hMp (MemExcept.of_mem_eq hmn3p _)
              (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmn3p])
              (by unfold rdW MachineState.getMem; rw [hmn3p]; exact hMp.hQcnt)⟩,
            (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
        | succ m' =>
          obtain ⟨n3, rn3, hpcn3, hmn3, hrn3⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 99) (by rw [towerRunCode_length]; decide) hpcn2) hpcn2
              (by rw [hx5_n2eq, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
                  rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at htn; omega)
              (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
          have hmn3p : n3.mem = p.1.1.mem := hmn3.trans hmn2p
          have hMn3 : TowerMemValid regions image cfg sb outPtr curEpoch n3 p.2.2.2.1 p.2.2.2.2 :=
            towerMemValid_of_nonArenaWrite hMp (MemExcept.of_mem_eq hmn3p _)
              (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmn3p])
              (by unfold rdW MachineState.getMem; rw [hmn3p]; exact hMp.hQcnt)
          have hRn3 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch n3 :=
            towerRegs_of_babaiSaved hRp (fun r hr => (hrn3 r).trans (hoth_n2 r (by
              unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))
          obtain ⟨jRec, hrcRec, hpeqRec, hsuppRec⟩ :=
            ih (by omega) (by omega) n3 p.2.2.2.1 p.2.2.2.2 hMn3 (hME0.trans (hME_v2.trans (hmep.trans (MemExcept.of_mem_eq hmn3p _))))
              hpcn3 ((hrn3 .x5).trans hx5_n2eq) ((hrn3 .x8).trans ((hoth_n2 .x8 (by decide)).trans hx8p))
              ((hrn3 .x9).trans ((hoth_n2 .x9 (by decide)).trans hx9p))
              ((hrn3 .x18).trans ((hoth_n2 .x18 (by decide)).trans hx18p))
              hRn3 (runSavedFrame_of_mem_eq hFp (fun _ _ => by unfold rdW MachineState.getMem; rw [hmn3p]))
              ⟨(hrn3 .x2).trans ((hoth_n2 .x2 (by decide)).trans hOthp.1),
               (hrn3 .x3).trans ((hoth_n2 .x3 (by decide)).trans hOthp.2.1),
               (hrn3 .x4).trans ((hoth_n2 .x4 (by decide)).trans hOthp.2.2)⟩
          have hPre := joint_det_pre_ex ((rn1.thenDo rn2).thenDo rn3) hrcRec hpeqRec
          refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
          obtain ⟨r0, hr0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
          obtain ⟨hmer, hFr, hRr, hOthr, hqle, hstle, hcybd, hc0', hc1', hc2', hcd'⟩ := hsuppRec r0 hr0
          rw [h1eq, h2eq, hsteq, hcyeq]
          exact ⟨(MemExcept.of_mem_eq hmn3p _).trans hmer, hFr, hRr, hOthr, hqle, by omega, by omega, hc0', hc1', hc2', hcd'⟩
      · simp only [contMdl, h0, ↓reduceIte]
        have hJ := joint_of_guardedRuns p.2 (GuardedRuns.zero regions image p.1.1)
        refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
        exact ⟨MemExcept.of_mem_eq rfl _, hFp, hRp, hOthp, le_refl _, le_refl _, by omega,
          fun h => absurd h h0, hc1, hc2, hcd⟩
    -- Bind `jI` with `hCont`!
    let pickC (st1 : State) (m1 : Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
        ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)) :=
      if h : ∃ p ∈ support jI, p.1.1 = st1 ∧ p.2 = m1 then (hCont h.choose h.choose_spec.1).choose
      else pure ((st1, 0, 0), m1)
    let bCFn (_ : State) (m1 : Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) : Nat :=
      3 + (m * cfg.n1Inner) * iterCost + 28 * m1.2.2.2 + (towerMaxPot cfg - towerCyPot cfg m1.2.2.1 3)
    let totB := ((m + 1) * cfg.n1Inner) * iterCost - 3 + 28 * q + (towerMaxPot cfg - towerCyPot cfg arena 3)
    have hCostRel : cfg.n1Inner * (towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500090) + 6 ≤ cfg.n1Inner * iterCost := by
      dsimp only [iterCost]
      have h1 : cfg.n1Inner * (towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500090) + cfg.n1Inner * 10 =
          cfg.n1Inner * (towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500100) := by ring
      omega
    have hMulSplit : (m + 1) * cfg.n1Inner * iterCost = cfg.n1Inner * iterCost + m * cfg.n1Inner * iterCost := by ring
    have hI_le_tot : cfg.n1Inner * (towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500090) + 28 * q +
        (towerMaxPot cfg - towerCyPot cfg arena 3) ≤ totB := by
      dsimp only [totB]; rw [hMulSplit]
      have h1 : cfg.n1Inner * (towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500090) ≤
          cfg.n1Inner * iterCost + m * cfg.n1Inner * iterCost - 3 :=
        Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 6) _) (Nat.le_trans hCostRel (Nat.le_add_right _ _)))
      exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
    have hB := joint_bind_tight (regions := regions) (image := image)
      (stTot := totB) (cyTot := totB) (st2 := bCFn) (cy2 := bCFn) (joint2 := pickC) (mdl2 := contMdl)
      hrcI hI_le_tot hpeqI
      (fun p hp => by
        have hex : ∃ p0 ∈ support jI, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
        dsimp only [pickC]; simp only [hex, ↓reduceDIte]
        have hsp := (hCont hex.choose hex.choose_spec.1).choose_spec.1
        have h1 := Eq.mp (congrArg (fun x => RandCps image (some regions) x _ (bCFn x hex.choose.2) (bCFn x hex.choose.2)) hex.choose_spec.2.1) hsp
        exact Eq.mp (congrArg (fun m => RandCps image (some regions) p.1.1 _ (bCFn p.1.1 m) (bCFn p.1.1 m)) hex.choose_spec.2.2) h1)
      (fun p hp => by
        have hex : ∃ p0 ∈ support jI, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
        dsimp only [pickC]; simp only [hex, ↓reduceDIte]
        have hpe := (hCont hex.choose hex.choose_spec.1).choose_spec.2.1
        exact Eq.mp (congrArg (fun m => ProbEq _ (contMdl m)) hex.choose_spec.2.2) hpe)
      (fun p hp => by
        obtain ⟨_, _, _, _, _, _, _, _, hqle, hstle, hcybd, _, _, _, _⟩ := hsuppI p hp
        have hL0 := towerCyPot_le_maxPot (cfg := cfg) arena 3
        have hL1 := towerCyPot_le_maxPot (cfg := cfg) p.2.2.2.1 3
        dsimp only [bCFn, totB]; rw [hMulSplit]; exact ⟨by omega, by omega⟩)
    have hPre := joint_det_pre_ex rv02 hB.1 hB.2.1
    refine ⟨_, hPre.1.mono (by dsimp only [totB]; rw [hMulSplit]; omega) (by dsimp only [totB]; rw [hMulSplit]; omega),
      hPre.2.1.trans (ProbEq.of_eq hMdlSplit.symm), fun res hres => ?_⟩
    obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
    obtain ⟨p, hp, r2, hr2, rfl⟩ := hB.2.2 q0 hq0
    obtain ⟨hmep, _, _, _, _, _, _, _, hqle, hstle, hcybd, _, _, _, _⟩ := hsuppI p hp
    have hex : ∃ p0 ∈ support jI, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
    dsimp only [pickC] at hr2; simp only [hex, ↓reduceDIte] at hr2
    have hsp := (hCont hex.choose hex.choose_spec.1).choose_spec.2.2 r2 hr2
    have hme2 : MemExcept p.1.1 r2.1.1 (TowerWritten cfg sb outPtr) :=
      Eq.mp (congrArg (fun x => MemExcept x r2.1.1 (TowerWritten cfg sb outPtr)) hex.choose_spec.2.1) hsp.1
    have hq2le : r2.2.2.2.2 ≤ p.2.2.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp.2.2.2.2.1
    have hst2le : r2.1.2.1 ≤ r2.1.2.2 := hsp.2.2.2.2.2.1
    have hcy2bd : r2.1.2.2 + towerCyPot cfg p.2.2.2.1 3 ≤
        3 + (m * cfg.n1Inner) * iterCost + 28 * (p.2.2.2.2 - r2.2.2.2.2) + towerCyPot cfg r2.2.2.2.1 3 := by
      rw [← hex.choose_spec.2.2]; exact hsp.2.2.2.2.2.2.1
    rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
    exact ⟨hME_v2.trans (hmep.trans hme2), hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, by omega, by omega,
      by rw [hMulSplit]; omega, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2⟩

-- =====================================================================
-- Section 3: Master Theorem `towerRun_randCps_spec` (`towerRunCode`, 117 Instrs)
-- =====================================================================

/-- **Master `RandCps` + `ProbEq` + Verification Specification of `towerRunCode` (`117` Instrs):**
Unifies BOTH Light (`L_f = 11 [5,6]`) and Heavy (`L_f = 13 [4,4,5]`) trials on **100% of random tapes**:
- Runs in `≤ towerRunMaxDetCyc cfg + 28 * q` steps/cycles (`cy ≤ towerRunMaxDetCyc cfg + 28 * (q - q')`),
- Matches `towerRunModel cfg hm1 (step3IsShort s sb cfg.k cfg.m) arena q` identically in `ProbEq`,
- Writes ONLY `TowerWritten cfg sb outPtr`, preserves ALL `IsBabaiSaved` (`ra, sp, s0..s11`),
- Returns `a0 = 1#64` (verified short vector written to `outPtr`!), `0#64` (clean exhaustion), or `2#64` (abort)! -/
theorem towerRun_randCps_spec {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr curEpoch ret q : Nat}
    {B : TowerBases} {s : State} {arena : TowerArenaState cfg.m}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hMem : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hN1Pos : cfg.n1Outer = 0 ∨ 1 ≤ cfg.n1Inner)
    (hW3 : cfg.warm3 = 0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_RUN))
    (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 cfg.m)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 cfg.k)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 curEpoch)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 sb) :
    let runBound := towerRunMaxDetCyc cfg + 28 * q
    ∃ joint : ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
      RandCps image (some regions) s (Prod.fst <$> joint) runBound runBound ∧
      ProbEq (Prod.snd <$> joint) (towerRunModel cfg hm1 (step3IsShort s sb cfg.k cfg.m) arena q) ∧
      ∀ p ∈ support joint,
        let st' := p.1.1; let cy := p.1.2.2
        let code := p.2.1; let optW := p.2.2.1; let q' := p.2.2.2.2
        st'.pc = pcAt ret ∧
        MemExcept s st' (TowerWritten cfg sb outPtr) ∧
        (∀ r, IsBabaiSaved r → st'.getReg r = s.getReg r) ∧
        q' ≤ q ∧ p.1.2.1 ≤ cy ∧
        cy ≤ towerRunMaxDetCyc cfg + 28 * (q - q') ∧
        st'.getReg .x10 = (if code = 1 then 1#64 else 0#64) ∧
        (code = 0 → TowerMemValid regions image cfg sb outPtr curEpoch st' p.2.2.2.1 q') ∧
        (code = 1 → ∃ wOut, optW = some wOut ∧
          Step3VerifiedVec s sb cfg.k cfg.m wOut (fun i => rdW st' (outPtr + 8 * i.val))) ∧
        (code = 2 → TowerAbortSafe cfg sb curEpoch q' st') ∧
        (code = 0 ∨ code = 1 ∨ code = 2) := by
  classical
  have hSt := hMem.hStatic
  have hCfg := hSt.hCfg
  have hStack := hSt.hStackBuf
  have hDesc0 : BufOk regions image (sb + OFF_LEVEL_DESC) 8 false := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hSt.hDescBuf 0 (Nat.zero_le _)
  -- 1. Prologue [0..26]
  obtain ⟨s1, rPro, hpc1, hmo1, hF1, hR1, hOth1⟩ :=
    towerRun_prologue hS hSt hpc hx10 hx11 hx12 hx13 hx27
  have hME1 : MemExcept s s1 (TowerWritten cfg sb outPtr) := fun a ha hnotW =>
    hmo1 a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have hMem1 : TowerMemValid regions image cfg sb outPtr curEpoch s1 arena q :=
    towerMemValid_of_nonArenaWrite hMem hME1
      (fun a ha _ _ => hmo1 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
      (by have hq : ∀ off, off < 32 → rdW s1 (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
            hmo1 _ (by have := hCfg.hArenaEnd; unfold OFF_QCNT256 REGION_C_OFF at *; omega) (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
          rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem.hQcnt)
  -- Helper: finish any state at `pc ∈ {100, 102, 103}` to `ret` in `≤ 16` steps!
  have hFinish : ∀ (code : Nat) (st : State),
      (code = 0 → st.pc = pcAt (myBase + TOWER_OFF_RUN + 100)) →
      (code = 1 → st.pc = pcAt (myBase + TOWER_OFF_RUN + 103) ∧ st.getReg .x10 = 1#64) →
      (code = 2 → st.pc = pcAt (myBase + TOWER_OFF_RUN + 102)) →
      (code = 0 ∨ code = 1 ∨ code = 2) →
      st.getReg .x20 = BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 128) →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      RunSavedFrame st s sb cfg.k outPtr →
      (st.getReg .x2 = s.getReg .x2 ∧ st.getReg .x3 = s.getReg .x3 ∧ st.getReg .x4 = s.getReg .x4) →
      ∃ sf : State, GuardedRunsLe regions image st sf 16 16 ∧
        sf.pc = pcAt ret ∧ sf.mem = st.mem ∧ sf.getReg .x10 = (if code = 1 then 1#64 else 0#64) ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
    intro code st hc0 hc1 hc2 hcd hx20st hx27st hFst hOthst
    rcases hcd with rfl | rfl | rfl
    · obtain ⟨e1, re1, hpce1, hme1, hx10_1, hre1⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hS.run (k := 100) (by rw [towerRunCode_length]; decide) (hc0 rfl)) (hc0 rfl) (by decide)
      obtain ⟨e2, re2, hpce2, hme2, hre2⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hS.run (k := 101) (by rw [towerRunCode_length]; decide) hpce1) hpce1
          (pcAt_jl (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
      obtain ⟨sf, ref, hpcf, hmf, hx10f, hrf⟩ :=
        towerRun_epilogue hS hStack hret hpce2 ((hre2 .x20).trans ((hre1 .x20 (by decide)).trans hx20st))
          (runSavedFrame_of_mem_eq hFst (fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1])) hra
          ⟨(hre2 .x2).trans ((hre1 .x2 (by decide)).trans hOthst.1),
           (hre2 .x3).trans ((hre1 .x3 (by decide)).trans hOthst.2.1),
           (hre2 .x4).trans ((hre1 .x4 (by decide)).trans hOthst.2.2),
           (hre2 .x27).trans ((hre1 .x27 (by decide)).trans (hx27st.trans hx27.symm))⟩
      exact ⟨sf, GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo ref), hpcf, hmf.trans (hme2.trans hme1),
        hx10f.trans ((hre2 .x10).trans (hx10_1.trans sext12_zero)), hrf⟩
    · obtain ⟨sf, ref, hpcf, hmf, hx10f, hrf⟩ :=
        towerRun_epilogue hS hStack hret (hc1 rfl).1 hx20st hFst hra
          ⟨hOthst.1, hOthst.2.1, hOthst.2.2, hx27st.trans hx27.symm⟩
      exact ⟨sf, (GuardedRunsLe.of_exact ref).mono (by decide) (by decide), hpcf, hmf, hx10f.trans (hc1 rfl).2, hrf⟩
    · obtain ⟨e1, re1, hpce1, hme1, hx10_1, hre1⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hS.run (k := 102) (by rw [towerRunCode_length]; decide) (hc2 rfl)) (hc2 rfl) (by decide)
      obtain ⟨sf, ref, hpcf, hmf, hx10f, hrf⟩ :=
        towerRun_epilogue hS hStack hret hpce1 ((hre1 .x20 (by decide)).trans hx20st)
          (runSavedFrame_of_mem_eq hFst (fun _ _ => by unfold rdW MachineState.getMem; rw [hme1])) hra
          ⟨(hre1 .x2 (by decide)).trans hOthst.1, (hre1 .x3 (by decide)).trans hOthst.2.1,
           (hre1 .x4 (by decide)).trans hOthst.2.2, (hre1 .x27 (by decide)).trans (hx27st.trans hx27.symm)⟩
      exact ⟨sf, (GuardedRunsLe.of_exact (re1.thenDo ref)).mono (by decide) (by decide), hpcf, hmf.trans hme1,
        hx10f.trans (hx10_1.trans sext12_zero), hrf⟩
  -- 2. Phase 1 (Lvl 3 Warmup [27..36] → 37)
  obtain ⟨jW3, hrcW3, hpeqW3, hsuppW3⟩ :=
    towerRun_warmupPhase (s0 := s) hS hB hmy (Or.inl ⟨rfl, rfl, rfl⟩) (fun _ => hW3) hMem1 hpc1 hR1 hF1 hOth1
  simp only [↓reduceIte] at hrcW3 hpeqW3 hsuppW3
  set step3 := towerUnitCost cfg 4 + towerLevelOverhead cfg 3 + 50
  set step2 := towerUnitCost cfg 3 + towerLevelOverhead cfg 2 + 50
  set iter1 := towerUnitCost cfg 2 + towerLevelOverhead cfg 1 + 5500100
  -- 3. Phase 2 + Phase 3 + Epilogue continuation given Phase 1 outcome `(st1, w3)`
  let p23Mdl (w3 : Bool × TowerArenaState cfg.m × Nat) :
      ProbComp (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :=
    if !w3.1 then pure (2, none, w3.2.1, w3.2.2)
    else do
      let w2 ← towerWarmupModel cfg hm1 2 cfg.warm2 w3.2.1 w3.2.2
      if !w2.1 then pure (2, none, w2.2.1, w2.2.2)
      else towerLvl1LoopModel cfg hm1 (step3IsShort s sb cfg.k cfg.m) (cfg.n1Outer * cfg.n1Inner) w2.2.1 w2.2.2
  have hP23 : ∀ p1 ∈ support jW3,
      let ar1 := p1.2.2.1; let q1 := p1.2.2.2
      let b23 := 4 + cfg.warm2 * step2 + 26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * q1 + (towerMaxPot cfg - towerCyPot cfg ar1 3)
      ∃ j23 : ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
        RandCps image (some regions) p1.1.1 (Prod.fst <$> j23) b23 b23 ∧
        ProbEq (Prod.snd <$> j23) (p23Mdl p1.2) ∧
        ∀ res ∈ support j23,
          res.1.1.pc = pcAt ret ∧
          MemExcept p1.1.1 res.1.1 (TowerWritten cfg sb outPtr) ∧
          (∀ r, IsBabaiSaved r → res.1.1.getReg r = s.getReg r) ∧
          res.2.2.2.2 ≤ q1 ∧ res.1.2.1 ≤ res.1.2.2 ∧
          res.1.2.2 + towerCyPot cfg ar1 3 ≤
            4 + cfg.warm2 * step2 + 26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * (q1 - res.2.2.2.2) + towerCyPot cfg res.2.2.2.1 3 ∧
          res.1.1.getReg .x10 = (if res.2.1 = 1 then 1#64 else 0#64) ∧
          (res.2.1 = 0 → TowerMemValid regions image cfg sb outPtr curEpoch res.1.1 res.2.2.2.1 res.2.2.2.2) ∧
          (res.2.1 = 1 → ∃ wOut, res.2.2.1 = some wOut ∧
            Step3VerifiedVec s sb cfg.k cfg.m wOut (fun i => rdW res.1.1 (outPtr + 8 * i.val))) ∧
          (res.2.1 = 2 → TowerAbortSafe cfg sb curEpoch res.2.2.2.2 res.1.1) ∧
          (res.2.1 = 0 ∨ res.2.1 = 1 ∨ res.2.1 = 2) := by
    intro p1 hp1
    obtain ⟨hmep1, hFp1, hRp1, hOthp1, _, _, _, hresp1⟩ := hsuppW3 p1 hp1
    cases hb1 : p1.2.1 with
    | false =>
      rw [hb1] at hresp1; simp only [Bool.false_eq_true, ↓reduceIte] at hresp1
      simp only [p23Mdl, hb1, Bool.not_false, ↓reduceIte]
      obtain ⟨sf, rsf, hpcf, hmf, hx10f, hrf⟩ :=
        hFinish 2 p1.1.1 (fun h => by cases h) (fun h => by cases h) (fun _ => hresp1.1) (Or.inr (Or.inr rfl))
          hRp1.2.1 hRp1.2.2.2.2.2.2.2.2 hFp1 hOthp1
      rcases rsf with ⟨stA, cyA, hstA, hcyA, hrunA⟩
      have hJ := joint_of_guardedRuns (2, (none : Option (Fin cfg.m → Int)), p1.2.2.1, p1.2.2.2) hrunA
      refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
      exact ⟨hpcf, MemExcept.of_mem_eq hmf _, hrf, le_refl _, guardedRuns_steps_le_cycles hrunA, by omega,
        hx10f, (fun h => by cases h), (fun h => by cases h), fun _ => towerAbortSafe_of_mem_eq hresp1.2 hmf, Or.inr (Or.inr rfl)⟩
    | true =>
      rw [hb1] at hresp1; simp only [↓reduceIte] at hresp1
      simp only [p23Mdl, hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨jW2, hrcW2, hpeqW2, hsuppW2⟩ :=
        towerRun_warmupPhase (s0 := s) hS hB hmy (Or.inr ⟨rfl, rfl, rfl⟩) (fun h => absurd h (by decide)) hresp1.2 hresp1.1 hRp1 hFp1 hOthp1
      simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte] at hrcW2 hpeqW2 hsuppW2
      rw [show (2 : Nat) + 1 = 3 by rfl] at hrcW2 hsuppW2
      -- Phase 3 + Epilogue continuation given Phase 2 outcome `(st2, w2)`
      let p3Mdl (w2 : Bool × TowerArenaState cfg.m × Nat) :
          ProbComp (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :=
        if !w2.1 then pure (2, none, w2.2.1, w2.2.2)
        else towerLvl1LoopModel cfg hm1 (step3IsShort s sb cfg.k cfg.m) (cfg.n1Outer * cfg.n1Inner) w2.2.1 w2.2.2
      have hP3 : ∀ p2 ∈ support jW2,
          let ar2 := p2.2.2.1; let q2 := p2.2.2.2
          let b3 := 26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * q2 + (towerMaxPot cfg - towerCyPot cfg ar2 3)
          ∃ j3 : ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
            RandCps image (some regions) p2.1.1 (Prod.fst <$> j3) b3 b3 ∧
            ProbEq (Prod.snd <$> j3) (p3Mdl p2.2) ∧
            ∀ res ∈ support j3,
              res.1.1.pc = pcAt ret ∧
              MemExcept p2.1.1 res.1.1 (TowerWritten cfg sb outPtr) ∧
              (∀ r, IsBabaiSaved r → res.1.1.getReg r = s.getReg r) ∧
              res.2.2.2.2 ≤ q2 ∧ res.1.2.1 ≤ res.1.2.2 ∧
              res.1.2.2 + towerCyPot cfg ar2 3 ≤
                26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * (q2 - res.2.2.2.2) + towerCyPot cfg res.2.2.2.1 3 ∧
              res.1.1.getReg .x10 = (if res.2.1 = 1 then 1#64 else 0#64) ∧
              (res.2.1 = 0 → TowerMemValid regions image cfg sb outPtr curEpoch res.1.1 res.2.2.2.1 res.2.2.2.2) ∧
              (res.2.1 = 1 → ∃ wOut, res.2.2.1 = some wOut ∧
                Step3VerifiedVec s sb cfg.k cfg.m wOut (fun i => rdW res.1.1 (outPtr + 8 * i.val))) ∧
              (res.2.1 = 2 → TowerAbortSafe cfg sb curEpoch res.2.2.2.2 res.1.1) ∧
              (res.2.1 = 0 ∨ res.2.1 = 1 ∨ res.2.1 = 2) := by
        intro p2 hp2
        obtain ⟨hmep2, hFp2, hRp2, hOthp2, _, _, _, hresp2⟩ := hsuppW2 p2 hp2
        cases hb2 : p2.2.1 with
        | false =>
          rw [hb2] at hresp2; simp only [Bool.false_eq_true, ↓reduceIte] at hresp2
          simp only [p3Mdl, hb2, Bool.not_false, ↓reduceIte]
          obtain ⟨sf, rsf, hpcf, hmf, hx10f, hrf⟩ :=
            hFinish 2 p2.1.1 (fun h => by cases h) (fun h => by cases h) (fun _ => hresp2.1) (Or.inr (Or.inr rfl))
              hRp2.2.1 hRp2.2.2.2.2.2.2.2.2 hFp2 hOthp2
          rcases rsf with ⟨stA, cyA, hstA, hcyA, hrunA⟩
          have hJ := joint_of_guardedRuns (2, (none : Option (Fin cfg.m → Int)), p2.2.2.1, p2.2.2.2) hrunA
          refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          exact ⟨hpcf, MemExcept.of_mem_eq hmf _, hrf, le_refl _, guardedRuns_steps_le_cycles hrunA, by omega,
            hx10f, (fun h => by cases h), (fun h => by cases h), fun _ => towerAbortSafe_of_mem_eq hresp2.2 hmf, Or.inr (Or.inr rfl)⟩
        | true =>
          rw [hb2] at hresp2; simp only [↓reduceIte] at hresp2
          simp only [p3Mdl, hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          -- [47..52]: s0 = 1, s2 = descBase + 64, s1 = wCur[0], x5 = n1Outer, BEQ 0 → 100
          obtain ⟨u1, r1, hpc1', hm1s, hx8_1, hr1⟩ :=
            step_li12_ex (regions := regions) (fetch_of_slice hS.run (k := 47) (by rw [towerRunCode_length]; decide) hresp2.1) hresp2.1 (by decide)
          obtain ⟨u2, r2, hpc2', hm2, hx18_2, hr2⟩ :=
            step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 48) (by rw [towerRunCode_length]; decide) hpc1') hpc1' (by decide)
          obtain ⟨u3, r3, hpc3', hm3, hx5_3, hr3⟩ :=
            step_lui_ex (regions := regions) (fetch_of_slice hS.run (k := 49) (by rw [towerRunCode_length]; decide) hpc2') hpc2' (by decide)
          obtain ⟨u4, r4, hpc4', hm4, hx9_4, hr4⟩ :=
            step_add_ex (regions := regions) (fetch_of_slice hS.run (k := 50) (by rw [towerRunCode_length]; decide) hpc3') hpc3' (by decide)
          obtain ⟨u5, r5, hpc5', hm5, hx5_5, hr5⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 51) (by rw [towerRunCode_length]; decide) hpc4') hpc4' hDesc0
              (i := 6) (by decide) (by rw [hr4 .x26 (by decide), hr3 .x26 (by decide), hr2 .x26 (by decide),
                  hr1 .x26 (by decide), hRp2.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)]) (by decide)
          have r15 := (((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5
          have hm5_p2 : u5.mem = p2.1.1.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1s)))
          have hoth5 : ∀ r, r ≠ .x5 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 → u5.getReg r = p2.1.1.getReg r := fun r hr =>
            (hr5 r hr.1).trans ((hr4 r hr.2.2.1).trans ((hr3 r hr.1).trans ((hr2 r hr.2.2.2).trans (hr1 r hr.2.1))))
          have hx9_5 : u5.getReg .x9 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) := by
            have h3 : u3.getReg .x5 = BitVec.ofNat 64 OFF_VEC_SCRATCH := by rw [hx5_3]; decide
            rw [hr5 .x9 (by decide), hx9_4, hr3 .x27 (by decide), hr2 .x27 (by decide), hr1 .x27 (by decide),
                hRp2.2.2.2.2.2.2.2.2, h3, bv64_add]
          have hx5_5eq : u5.getReg .x5 = BitVec.ofNat 64 cfg.n1Outer := by
            rw [hx5_5, show sb + OFF_LEVEL_DESC + 8 * 6 = sb + OFF_LEVEL_DESC + 48 by omega]
            unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1s]; exact hresp2.2.hStatic.hHeader.2.2.2.2.2.2.1
          by_cases hout0 : cfg.n1Outer = 0
          · obtain ⟨u6, r6, hpc6', hm6, hr6⟩ :=
              step_beq_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 52) (by rw [towerRunCode_length]; decide) hpc5') hpc5'
                (by rw [hx5_5eq, hout0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
            have hm6_p2 : u6.mem = p2.1.1.mem := hm6.trans hm5_p2
            obtain ⟨sf, rsf, hpcf, hmf, hx10f, hrf⟩ :=
              hFinish 0 u6 (fun _ => hpc6') (fun h => by cases h) (fun h => by cases h) (Or.inl rfl)
                ((hr6 .x20).trans ((hoth5 .x20 (by decide)).trans hRp2.2.1))
                ((hr6 .x27).trans ((hoth5 .x27 (by decide)).trans hRp2.2.2.2.2.2.2.2.2))
                (runSavedFrame_of_mem_eq hFp2 (fun _ _ => by unfold rdW MachineState.getMem; rw [hm6_p2]))
                ⟨(hr6 .x2).trans ((hoth5 .x2 (by decide)).trans hOthp2.1),
                 (hr6 .x3).trans ((hoth5 .x3 (by decide)).trans hOthp2.2.1),
                 (hr6 .x4).trans ((hoth5 .x4 (by decide)).trans hOthp2.2.2)⟩
            rcases (GuardedRunsLe.of_exact (r15.thenDo r6)).thenDo rsf with ⟨stA, cyA, hstA, hcyA, hrunA⟩
            simp only [hout0, Nat.zero_mul, towerLvl1LoopModel]
            have hJ := joint_of_guardedRuns (0, (none : Option (Fin cfg.m → Int)), p2.2.2.1, p2.2.2.2) hrunA
            refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
            exact ⟨hpcf, MemExcept.of_mem_eq (hmf.trans hm6_p2) _, hrf, le_refl _, guardedRuns_steps_le_cycles hrunA,
              by omega, hx10f, fun _ => towerMemValid_of_nonArenaWrite hresp2.2 (MemExcept.of_mem_eq (hmf.trans hm6_p2) _)
                (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm6_p2])
                (by unfold rdW MachineState.getMem; rw [hmf, hm6_p2]; exact hresp2.2.hQcnt),
              (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
          · have hIn1 : 1 ≤ cfg.n1Inner := by rcases hN1Pos with h | h; exact absurd h hout0; exact h
            obtain ⟨u6, r6, hpc6', hm6, hr6⟩ :=
              step_beq_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 52) (by rw [towerRunCode_length]; decide) hpc5') hpc5'
                (by rw [hx5_5eq, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
                    rw [bv64_toNat_eq (by have := hCfg.hN1Out; omega), show (0#64).toNat = 0 from rfl] at htn; exact hout0 htn)
            have hm6_p2 : u6.mem = p2.1.1.mem := hm6.trans hm5_p2
            have hMu6 : TowerMemValid regions image cfg sb outPtr curEpoch u6 p2.2.2.1 p2.2.2.2 :=
              towerMemValid_of_nonArenaWrite hresp2.2 (MemExcept.of_mem_eq hm6_p2 _)
                (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hm6_p2])
                (by unfold rdW MachineState.getMem; rw [hm6_p2]; exact hresp2.2.hQcnt)
            have hRu6 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch u6 :=
              ⟨(hr6 .x19).trans ((hoth5 .x19 (by decide)).trans hRp2.1), (hr6 .x20).trans ((hoth5 .x20 (by decide)).trans hRp2.2.1),
               (hr6 .x21).trans ((hoth5 .x21 (by decide)).trans hRp2.2.2.1), (hr6 .x22).trans ((hoth5 .x22 (by decide)).trans hRp2.2.2.2.1),
               (hr6 .x23).trans ((hoth5 .x23 (by decide)).trans hRp2.2.2.2.2.1), (hr6 .x24).trans ((hoth5 .x24 (by decide)).trans hRp2.2.2.2.2.2.1),
               (hr6 .x25).trans ((hoth5 .x25 (by decide)).trans hRp2.2.2.2.2.2.2.1), (hr6 .x26).trans ((hoth5 .x26 (by decide)).trans hRp2.2.2.2.2.2.2.2.1),
               (hr6 .x27).trans ((hoth5 .x27 (by decide)).trans hRp2.2.2.2.2.2.2.2.2)⟩
            obtain ⟨jO, hrcO, hpeqO, hsuppO⟩ :=
              towerRun_lvl1Outer (s0 := s) hS hB hmy hIn1 cfg.n1Outer (by omega) hCfg.hN1Out u6 p2.2.2.1 p2.2.2.2
                hMu6 (hME1.trans (hmep1.trans (hmep2.trans (MemExcept.of_mem_eq hm6_p2 _)))) hpc6'
                ((hr6 .x5).trans hx5_5eq)
                (by rw [hr6 .x8, hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hx8_1, sext12_ofNat (by decide)])
                ((hr6 .x9).trans hx9_5)
                (by rw [hr6 .x18, hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hx18_2, hr1 .x26 (by decide),
                        hRp2.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)])
                hRu6 (runSavedFrame_of_mem_eq hFp2 (fun _ _ => by unfold rdW MachineState.getMem; rw [hm6_p2]))
                ⟨(hr6 .x2).trans ((hoth5 .x2 (by decide)).trans hOthp2.1),
                 (hr6 .x3).trans ((hoth5 .x3 (by decide)).trans hOthp2.2.1),
                 (hr6 .x4).trans ((hoth5 .x4 (by decide)).trans hOthp2.2.2)⟩
            -- Attach finish `[100..116]` (`≤ 16` steps) to every `pO ∈ support jO`!
            have hFinAll : ∀ pO ∈ support jO,
                ∃ (sf : State) (stF cyF : Nat), stF ≤ cyF ∧ cyF ≤ 16 ∧
                  GuardedRuns regions image pO.1.1 sf stF cyF ∧
                  sf.pc = pcAt ret ∧ sf.mem = pO.1.1.mem ∧ sf.getReg .x10 = (if pO.2.1 = 1 then 1#64 else 0#64) ∧
                  (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := fun pO hpO => by
              obtain ⟨_, hFO, hRO, hOthO, _, _, _, hc0, hc1, hc2, hcd⟩ := hsuppO pO hpO
              obtain ⟨sf, rsf, hpcf, hmf, hx10f, hrf⟩ :=
                hFinish pO.2.1 pO.1.1 (fun h => (hc0 h).1) (fun h => ⟨(hc1 h).1, (hc1 h).2.1⟩) (fun h => (hc2 h).1) hcd
                  hRO.2.1 hRO.2.2.2.2.2.2.2.2 hFO hOthO
              rcases rsf with ⟨stF, cyF, hstF, hcyF, hrunF⟩
              exact ⟨sf, stF, cyF, guardedRuns_steps_le_cycles hrunF, hcyF, hrunF, hpcf, hmf, hx10f, hrf⟩
            let pickF (stO : State) (mO : Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) : State × Nat × Nat :=
              if h : ∃ pO ∈ support jO, pO.1.1 = stO ∧ pO.2 = mO then
                let hF' := hFinAll h.choose h.choose_spec.1
                (hF'.choose, hF'.choose_spec.choose, hF'.choose_spec.choose_spec.choose)
              else (stO, 0, 0)
            have hBO := joint_bind_tight (regions := regions) (image := image)
              (stTot := (cfg.n1Outer * cfg.n1Inner) * iter1 + 16 + 28 * p2.2.2.2 + (towerMaxPot cfg - towerCyPot cfg p2.2.2.1 3))
              (cyTot := (cfg.n1Outer * cfg.n1Inner) * iter1 + 16 + 28 * p2.2.2.2 + (towerMaxPot cfg - towerCyPot cfg p2.2.2.1 3))
              (st2 := fun _ _ => 16) (cy2 := fun _ _ => 16)
              (joint2 := fun stO mO => pure (pickF stO mO, mO)) (mdl2 := fun r => pure r)
              hrcO (by dsimp only [iter1]; omega) hpeqO
              (fun pO hpO => by
                have hex : ∃ p0 ∈ support jO, p0.1.1 = pO.1.1 ∧ p0.2 = pO.2 := ⟨pO, hpO, rfl, rfl⟩
                dsimp only [pickF]; simp only [hex, ↓reduceDIte, map_pure]
                have hsp := (hFinAll hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec
                have hrun := Eq.mp (congrArg (fun x => GuardedRuns regions image x _ _ _) hex.choose_spec.2.1) hsp.2.2.1
                exact (RandCps.of_guardedRuns hrun).mono (by omega) hsp.2.1)
              (fun _ _ => by rw [map_pure]; exact ProbEq.refl _)
              (fun pO hpO => by
                have hb := hrcO.1 pO.1 (by simp only [support_map, Set.mem_image]; exact ⟨pO, hpO, rfl⟩)
                dsimp only [iter1]; exact ⟨by omega, by omega⟩)
            have hPre := joint_det_pre_ex (r15.thenDo r6) hBO.1 (hBO.2.1.trans (ProbEq.of_eq (bind_pure _)))
            refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
            obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
            obtain ⟨pO, hpO, rF, hrF, rfl⟩ := hBO.2.2 q0 hq0
            simp only [support_pure, Set.mem_singleton_iff] at hrF; subst hrF
            have hex : ∃ p0 ∈ support jO, p0.1.1 = pO.1.1 ∧ p0.2 = pO.2 := ⟨pO, hpO, rfl, rfl⟩
            dsimp only [pickF] at h1eq hsteq hcyeq; simp only [hex, ↓reduceDIte] at h1eq hsteq hcyeq
            have hsp := (hFinAll hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec
            obtain ⟨hmeO, _, _, _, hqOle, hstOle, hcyObd, hc0O, hc1O, hc2O, hcdO⟩ := hsuppO pO hpO
            have hmEq : (hFinAll hex.choose hex.choose_spec.1).choose.mem = pO.1.1.mem :=
              hsp.2.2.2.2.1.trans (congrArg MachineState.mem hex.choose_spec.2.1)
            rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
            refine ⟨hsp.2.2.2.1,
              (MemExcept.of_mem_eq hm6_p2 _).trans (hmeO.trans (MemExcept.of_mem_eq hmEq _)),
              hsp.2.2.2.2.2.2, hqOle, by omega, by dsimp only [iter1]; omega,
              by rw [hsp.2.2.2.2.2.1, hex.choose_spec.2.2],
              fun hc0' => by
                have hM0 := (hc0O hc0').2
                exact towerMemValid_of_nonArenaWrite hM0 (MemExcept.of_mem_eq hmEq _)
                  (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmEq])
                  (by unfold rdW MachineState.getMem; rw [hmEq]; exact hM0.hQcnt),
              fun hc1' => by
                obtain ⟨_, _, wOut, hwEq, hVer⟩ := hc1O hc1'
                refine ⟨wOut, hwEq, ?_⟩
                have hOutSame : (fun i : Fin cfg.k => rdW (hFinAll hex.choose hex.choose_spec.1).choose (outPtr + 8 * i.val)) =
                    fun i => rdW pO.1.1 (outPtr + 8 * i.val) :=
                  funext fun i => by unfold rdW MachineState.getMem; rw [hmEq]
                rw [hOutSame]; exact hVer,
              fun hc2' => towerAbortSafe_of_mem_eq (hc2O hc2').2 hmEq,
              hcdO⟩
      -- Bind Phase 2 (`jW2`) with Phase 3 (`hP3`)!
      let pick3 (st2 : State) (m2 : Bool × TowerArenaState cfg.m × Nat) :
          ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)) :=
        if h : ∃ p ∈ support jW2, p.1.1 = st2 ∧ p.2 = m2 then (hP3 h.choose h.choose_spec.1).choose
        else pure ((st2, 0, 0), (2, none, m2.2.1, m2.2.2))
      let b3Fn (_ : State) (m2 : Bool × TowerArenaState cfg.m × Nat) : Nat :=
        26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * m2.2.2 + (towerMaxPot cfg - towerCyPot cfg m2.2.1 3)
      let b23Tot := 4 + cfg.warm2 * step2 + 26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * p1.2.2.2 +
        (towerMaxPot cfg - towerCyPot cfg p1.2.2.1 3)
      have hB23 := joint_bind_tight (regions := regions) (image := image)
        (stTot := b23Tot) (cyTot := b23Tot) (st2 := b3Fn) (cy2 := b3Fn) (joint2 := pick3) (mdl2 := p3Mdl)
        hrcW2 (by dsimp only [b23Tot, step2]; omega) hpeqW2
        (fun p2 hp2 => by
          have hex : ∃ p0 ∈ support jW2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
          dsimp only [pick3]; simp only [hex, ↓reduceDIte]
          have hsp := (hP3 hex.choose hex.choose_spec.1).choose_spec.1
          have h1 := Eq.mp (congrArg (fun x => RandCps image (some regions) x _ (b3Fn x hex.choose.2) (b3Fn x hex.choose.2)) hex.choose_spec.2.1) hsp
          exact Eq.mp (congrArg (fun m => RandCps image (some regions) p2.1.1 _ (b3Fn p2.1.1 m) (b3Fn p2.1.1 m)) hex.choose_spec.2.2) h1)
        (fun p2 hp2 => by
          have hex : ∃ p0 ∈ support jW2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
          dsimp only [pick3]; simp only [hex, ↓reduceDIte]
          have hpe := (hP3 hex.choose hex.choose_spec.1).choose_spec.2.1
          exact Eq.mp (congrArg (fun m => ProbEq _ (p3Mdl m)) hex.choose_spec.2.2) hpe)
        (fun p2 hp2 => by
          obtain ⟨_, _, _, _, hq2le, hst2le, hcy2bd, _⟩ := hsuppW2 p2 hp2
          have hL1 := towerCyPot_le_maxPot (cfg := cfg) p1.2.2.1 3
          have hL2 := towerCyPot_le_maxPot (cfg := cfg) p2.2.2.1 3
          dsimp only [b3Fn, b23Tot, step2] at hcy2bd ⊢; exact ⟨by omega, by omega⟩)
      refine ⟨_, hB23.1, hB23.2.1, fun res hres => ?_⟩
      obtain ⟨p2, hp2, r3, hr3, rfl⟩ := hB23.2.2 res hres
      obtain ⟨hmep2, _, _, _, hq2le, hst2le, hcy2bd, _⟩ := hsuppW2 p2 hp2
      have hex : ∃ p0 ∈ support jW2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
      dsimp only [pick3] at hr3; simp only [hex, ↓reduceDIte] at hr3
      have hsp3 := (hP3 hex.choose hex.choose_spec.1).choose_spec.2.2 r3 hr3
      have hme3 : MemExcept p2.1.1 r3.1.1 (TowerWritten cfg sb outPtr) :=
        Eq.mp (congrArg (fun x => MemExcept x r3.1.1 (TowerWritten cfg sb outPtr)) hex.choose_spec.2.1) hsp3.2.1
      have hq3le : r3.2.2.2.2 ≤ p2.2.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp3.2.2.2.1
      have hst3le : r3.1.2.1 ≤ r3.1.2.2 := hsp3.2.2.2.2.1
      have hcy3bd : r3.1.2.2 + towerCyPot cfg p2.2.2.1 3 ≤
          26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * (p2.2.2.2 - r3.2.2.2.2) + towerCyPot cfg r3.2.2.2.1 3 := by
        rw [← hex.choose_spec.2.2]; exact hsp3.2.2.2.2.2.1
      dsimp only
      exact ⟨hsp3.1, hmep2.trans hme3, hsp3.2.2.1, by omega, by omega, by dsimp only [step2] at hcy2bd ⊢; omega,
        hsp3.2.2.2.2.2.2.1, hsp3.2.2.2.2.2.2.2.1, hsp3.2.2.2.2.2.2.2.2.1,
        hsp3.2.2.2.2.2.2.2.2.2.1, hsp3.2.2.2.2.2.2.2.2.2.2⟩
  -- 4. Bind Phase 1 (`jW3`) with Phase 2+3+Epilogue (`hP23`) and attach Prologue!
  let pick23 (st1 : State) (m1 : Bool × TowerArenaState cfg.m × Nat) :
      ProbComp ((State × Nat × Nat) × (Nat × Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)) :=
    if h : ∃ p ∈ support jW3, p.1.1 = st1 ∧ p.2 = m1 then (hP23 h.choose h.choose_spec.1).choose
    else pure ((st1, 0, 0), (2, none, m1.2.1, m1.2.2))
  let b23Fn (_ : State) (m1 : Bool × TowerArenaState cfg.m × Nat) : Nat :=
    4 + cfg.warm2 * step2 + 26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * m1.2.2 + (towerMaxPot cfg - towerCyPot cfg m1.2.1 3)
  let bodyTot := 4 + cfg.warm3 * step3 + 4 + cfg.warm2 * step2 + 26 + (cfg.n1Outer * cfg.n1Inner) * iter1 +
    28 * q + (towerMaxPot cfg - towerCyPot cfg arena 3)
  have hB123 := joint_bind_tight (regions := regions) (image := image)
    (stTot := bodyTot) (cyTot := bodyTot) (st2 := b23Fn) (cy2 := b23Fn) (joint2 := pick23) (mdl2 := p23Mdl)
    hrcW3 (by dsimp only [bodyTot, step3]; omega) hpeqW3
    (fun p1 hp1 => by
      have hex : ∃ p0 ∈ support jW3, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
      dsimp only [pick23]; simp only [hex, ↓reduceDIte]
      have hsp := (hP23 hex.choose hex.choose_spec.1).choose_spec.1
      have h1 := Eq.mp (congrArg (fun x => RandCps image (some regions) x _ (b23Fn x hex.choose.2) (b23Fn x hex.choose.2)) hex.choose_spec.2.1) hsp
      exact Eq.mp (congrArg (fun m => RandCps image (some regions) p1.1.1 _ (b23Fn p1.1.1 m) (b23Fn p1.1.1 m)) hex.choose_spec.2.2) h1)
    (fun p1 hp1 => by
      have hex : ∃ p0 ∈ support jW3, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
      dsimp only [pick23]; simp only [hex, ↓reduceDIte]
      have hpe := (hP23 hex.choose hex.choose_spec.1).choose_spec.2.1
      exact Eq.mp (congrArg (fun m => ProbEq _ (p23Mdl m)) hex.choose_spec.2.2) hpe)
    (fun p1 hp1 => by
      obtain ⟨_, _, _, _, hq1le, hst1le, hcy1bd, _⟩ := hsuppW3 p1 hp1
      have hL0 := towerCyPot_le_maxPot (cfg := cfg) arena 3
      have hL1 := towerCyPot_le_maxPot (cfg := cfg) p1.2.2.1 3
      dsimp only [b23Fn, bodyTot, step3] at hcy1bd ⊢; exact ⟨by omega, by omega⟩)
  have hPre := joint_det_pre_ex rPro hB123.1 hB123.2.1
  refine ⟨_, hPre.1.mono (by dsimp only [bodyTot, step3, step2, iter1]; unfold towerRunMaxDetCyc; omega)
      (by dsimp only [bodyTot, step3, step2, iter1]; unfold towerRunMaxDetCyc; omega),
    hPre.2.1, fun res hres => ?_⟩
  obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
  obtain ⟨p1, hp1, r23, hr23, rfl⟩ := hB123.2.2 q0 hq0
  obtain ⟨hmep1, _, _, _, hq1le, hst1le, hcy1bd, _⟩ := hsuppW3 p1 hp1
  have hex : ∃ p0 ∈ support jW3, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
  dsimp only [pick23] at hr23; simp only [hex, ↓reduceDIte] at hr23
  have hsp23 := (hP23 hex.choose hex.choose_spec.1).choose_spec.2.2 r23 hr23
  have hme23 : MemExcept p1.1.1 r23.1.1 (TowerWritten cfg sb outPtr) :=
    Eq.mp (congrArg (fun x => MemExcept x r23.1.1 (TowerWritten cfg sb outPtr)) hex.choose_spec.2.1) hsp23.2.1
  have hq23le : r23.2.2.2.2 ≤ p1.2.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp23.2.2.2.1
  have hst23le : r23.1.2.1 ≤ r23.1.2.2 := hsp23.2.2.2.2.1
  have hcy23bd : r23.1.2.2 + towerCyPot cfg p1.2.2.1 3 ≤
      4 + cfg.warm2 * step2 + 26 + (cfg.n1Outer * cfg.n1Inner) * iter1 + 28 * (p1.2.2.2 - r23.2.2.2.2) +
        towerCyPot cfg r23.2.2.2.1 3 := by
    rw [← hex.choose_spec.2.2]; exact hsp23.2.2.2.2.2.1
  have hLfin := towerCyPot_le_maxPot (cfg := cfg) r23.2.2.2.1 3
  rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
  exact ⟨hsp23.1, hME1.trans (hmep1.trans hme23), hsp23.2.2.1, by omega, by omega,
    by dsimp only [step3, step2, iter1] at hcy1bd hcy23bd ⊢; unfold towerRunMaxDetCyc; omega,
    hsp23.2.2.2.2.2.2.1, hsp23.2.2.2.2.2.2.2.1, hsp23.2.2.2.2.2.2.2.2.1,
    hsp23.2.2.2.2.2.2.2.2.2.1, hsp23.2.2.2.2.2.2.2.2.2.2⟩

end Submission.Tower
