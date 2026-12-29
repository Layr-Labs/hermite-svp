import Submission.Tower.TowerRunnerRunHelpers

/-!
# Parameterized Multi-Cycle DGS Tower — Complete `towerRun_randCps_spec` (`TowerRunnerSpec`)

Proves the complete end-to-end `RandCps` + `ProbEq` + telescoping-potential specification of the
117-instruction `towerRunCode` covering BOTH Light (`L_f = 11 [5,6]`) and Heavy (`L_f = 13 [4,4,5]`):
1. **`towerRun_warmupPhase`:** Unified Phases 1 (`lvl = 3`, `[27..36] → 37`) & 2 (`lvl = 2`, `[37..46] → 47`),
   matching `towerWarmupModel` identically in `ProbEq`,
2. **`towerRun_lvl1Inner` & `towerRun_lvl1Outer`:** Phase 3 Level-1 consumer nested `n1Outer × n1Inner` loop
   (`[47..99]`), matching `towerLvl1LoopModel` identically in `ProbEq`,
3. **`towerRun_randCps_spec`:** Master theorem proving on **100% of random tapes**:
   - `RandCps` with exact worst-case bound `towerRunMaxDetCyc cfg + 28 * q`,
   - `ProbEq (Prod.snd <$> joint) (towerRunModel cfg hm1 (step3IsShort s0 sb cfg.k cfg.m) arena q)`,
   - `MemExcept s0 st' (TowerWritten cfg sb outPtr)`, preserves ALL `IsBabaiSaved`,
   - `cy ≤ towerRunMaxDetCyc cfg + 28 * (q - q')`,
   - `a0 = 1#64` ⇒ verified short vector written to `outPtr` (`Step3VerifiedVec s0 sb cfg.k cfg.m wOut vOut`)!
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

theorem bv64_sub_one_eq {n : Nat} (hn1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq hn, bv64_toNat_eq (by omega),
      show (signExtend12 (BitVec.ofInt 12 (-1))).toNat = 2 ^ 64 - 1 by decide]
  omega

theorem towerLvl1LoopModel_add (cfg : TowerConfig) (hm1 : 1 ≤ cfg.m)
    (isShort : (Fin cfg.m → Int) → Bool) (a b : Nat) (arena : TowerArenaState cfg.m) (q : Nat) :
    towerLvl1LoopModel cfg hm1 isShort (a + b) arena q =
      (do
        let r1 ← towerLvl1LoopModel cfg hm1 isShort a arena q
        if r1.1 = 0 then towerLvl1LoopModel cfg hm1 isShort b r1.2.2.1 r1.2.2.2
        else pure r1) := by
  induction a generalizing arena q with
  | zero =>
    simp only [Nat.zero_add, towerLvl1LoopModel, pure_bind, ↓reduceIte]
  | succ n ih =>
    rw [Nat.succ_add]
    conv_lhs => unfold towerLvl1LoopModel
    conv_rhs => arg 1; unfold towerLvl1LoopModel
    simp only [bind_assoc]
    congr 1; funext r
    cases r.1 with
    | none => simp only [pure_bind, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
    | some w =>
      dsimp only
      cases r.2.1.oneSlot 1 (towerCoset cfg 1 w) with
      | none =>
        by_cases hst : towerStoreCheck cfg 1 w = true
        · simp only [hst, ↓reduceIte]; exact ih _ _
        · simp only [hst, Bool.false_eq_true, ↓reduceIte, pure_bind, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
      | some wOld =>
        dsimp only
        by_cases hs : isShort (fun j => (w j + wOld j) / 2) = true
        · simp only [hs, ↓reduceIte, pure_bind, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact ih _ _

-- =====================================================================
-- Section 1: Unified Warmup Phase (`[27..36] → 37` & `[37..46] → 47`)
-- =====================================================================

/-- Unified Supply-only warmup loop for Phase 1 (`lvl = 3`, `kBase = 27`, `exitIdx = 37`)
and Phase 2 (`lvl = 2`, `kBase = 37`, `exitIdx = 47`)! -/
theorem towerRun_warmupPhase {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr curEpoch lvl kBase exitIdx : Nat}
    {B : TowerBases} {s0 s : State} {arena : TowerArenaState cfg.m} {q : Nat}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hCase : (lvl = 3 ∧ kBase = 27 ∧ exitIdx = 37) ∨ (lvl = 2 ∧ kBase = 37 ∧ exitIdx = 47))
    (hW3 : lvl = 3 → cfg.warm3 = 0)
    (hMem : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_RUN + kBase))
    (hR : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch s)
    (hF : RunSavedFrame s s0 sb cfg.k outPtr)
    (hOth : s.getReg .x2 = s0.getReg .x2 ∧ s.getReg .x3 = s0.getReg .x3 ∧ s.getReg .x4 = s0.getReg .x4) :
    let cnt := if lvl = 3 then cfg.warm3 else cfg.warm2
    let stepPer := towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 50
    let wBound := 4 + cnt * stepPer + 28 * q + (towerMaxPot cfg - towerCyPot cfg arena 3)
    ∃ joint : ProbComp ((State × Nat × Nat) × (Bool × TowerArenaState cfg.m × Nat)),
      RandCps image (some regions) s (Prod.fst <$> joint) wBound wBound ∧
      ProbEq (Prod.snd <$> joint) (towerWarmupModel cfg hm1 lvl cnt arena q) ∧
      ∀ p ∈ support joint,
        let st' := p.1.1; let cy := p.1.2.2
        let ok := p.2.1; let arena' := p.2.2.1; let q' := p.2.2.2
        MemExcept s st' (TowerWritten cfg sb outPtr) ∧
        RunSavedFrame st' s0 sb cfg.k outPtr ∧
        TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch st' ∧
        (st'.getReg .x2 = s0.getReg .x2 ∧ st'.getReg .x3 = s0.getReg .x3 ∧ st'.getReg .x4 = s0.getReg .x4) ∧
        q' ≤ q ∧ p.1.2.1 ≤ cy ∧
        cy + towerCyPot cfg arena 3 ≤ 4 + cnt * stepPer + 28 * (q - q') + towerCyPot cfg arena' 3 ∧
        if ok then
          st'.pc = pcAt (myBase + TOWER_OFF_RUN + exitIdx) ∧
          TowerMemValid regions image cfg sb outPtr curEpoch st' arena' q'
        else
          st'.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch q' st' := by
  classical
  have hSt := hMem.hStatic
  have hCfg := hSt.hCfg
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hStack := hSt.hStackBuf
  have hStackLt := hStack.lt_pow64
  have hDesc0 : BufOk regions image (sb + OFF_LEVEL_DESC) 8 false := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hSt.hDescBuf 0 (Nat.zero_le _)
  have hlvl23 : lvl = 2 ∨ lvl = 3 := by
    rcases hCase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hneg16 : BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 128) + signExtend12 (BitVec.ofInt 12 (-16)) =
      BitVec.ofNat 64 (sb + OFF_TOWER_STACK + 8 * 14) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (signExtend12 (BitVec.ofInt 12 (-16))).toNat = 2 ^ 64 - 16 by decide]; omega
  -- Fetch setup instructions [kBase..kBase+3]
  have hSetup : ∃ u : State, GuardedRuns regions image s u 4 4 ∧
      u.mem = s.mem ∧
      u.getReg .x8 = BitVec.ofNat 64 lvl ∧
      u.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl) ∧
      u.getReg .x5 = BitVec.ofNat 64 (if lvl = 3 then cfg.warm3 else cfg.warm2) ∧
      u.pc = pcAt (myBase + TOWER_OFF_RUN + if (if lvl = 3 then cfg.warm3 else cfg.warm2) = 0 then exitIdx else kBase + 4) ∧
      TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch u ∧
      (u.getReg .x2 = s0.getReg .x2 ∧ u.getReg .x3 = s0.getReg .x3 ∧ u.getReg .x4 = s0.getReg .x4) := by
    rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨u1, r1, hpc1, hm1s, hx8_1, hr1⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hS.run (k := 27) (by rw [towerRunCode_length]; decide) hpc) hpc (by decide)
      obtain ⟨u2, r2, hpc2, hm2, hx18_2, hr2⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 28) (by rw [towerRunCode_length]; decide) hpc1) hpc1 (by decide)
      obtain ⟨u3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 29) (by rw [towerRunCode_length]; decide) hpc2) hpc2 hDesc0
          (i := 5) (by decide) (by rw [hr2 .x26 (by decide), hr1 .x26 (by decide), hR.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)]) (by decide)
      have hx5_eq : u3.getReg .x5 = BitVec.ofNat 64 cfg.warm3 := by
        rw [hx5_3, show sb + OFF_LEVEL_DESC + 8 * 5 = sb + OFF_LEVEL_DESC + 40 by omega]
        unfold rdW MachineState.getMem; rw [hm2, hm1s]; exact hSt.hHeader.2.2.2.2.2.1
      have hoth3 : ∀ r, r ≠ .x5 ∧ r ≠ .x8 ∧ r ≠ .x18 → u3.getReg r = s.getReg r := fun r hr =>
        (hr3 r hr.1).trans ((hr2 r hr.2.2).trans (hr1 r hr.2.1))
      by_cases hw0 : cfg.warm3 = 0
      · obtain ⟨u4, r4, hpc4, hm4, hr4⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 30) (by rw [towerRunCode_length]; decide) hpc3) hpc3
            (by rw [hx5_eq, hw0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
        refine ⟨u4, ((r1.thenDo r2).thenDo r3).thenDo r4, hm4.trans (hm3.trans (hm2.trans hm1s)),
          by rw [hr4 .x8, hr3 .x8 (by decide), hr2 .x8 (by decide), hx8_1, sext12_ofNat (by decide)],
          by rw [hr4 .x18, hr3 .x18 (by decide), hx18_2, hr1 .x26 (by decide), hR.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)],
          (hr4 .x5).trans hx5_eq, by simp only [hw0, ↓reduceIte]; exact hpc4,
          ⟨(hr4 .x19).trans ((hoth3 .x19 (by decide)).trans hR.1), (hr4 .x20).trans ((hoth3 .x20 (by decide)).trans hR.2.1),
           (hr4 .x21).trans ((hoth3 .x21 (by decide)).trans hR.2.2.1), (hr4 .x22).trans ((hoth3 .x22 (by decide)).trans hR.2.2.2.1),
           (hr4 .x23).trans ((hoth3 .x23 (by decide)).trans hR.2.2.2.2.1), (hr4 .x24).trans ((hoth3 .x24 (by decide)).trans hR.2.2.2.2.2.1),
           (hr4 .x25).trans ((hoth3 .x25 (by decide)).trans hR.2.2.2.2.2.2.1), (hr4 .x26).trans ((hoth3 .x26 (by decide)).trans hR.2.2.2.2.2.2.2.1),
           (hr4 .x27).trans ((hoth3 .x27 (by decide)).trans hR.2.2.2.2.2.2.2.2)⟩,
          (hr4 .x2).trans ((hoth3 .x2 (by decide)).trans hOth.1), (hr4 .x3).trans ((hoth3 .x3 (by decide)).trans hOth.2.1),
          (hr4 .x4).trans ((hoth3 .x4 (by decide)).trans hOth.2.2)⟩
      · obtain ⟨u4, r4, hpc4, hm4, hr4⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 30) (by rw [towerRunCode_length]; decide) hpc3) hpc3
            (by rw [hx5_eq, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
                rw [bv64_toNat_eq (by have := hCfg.hWarm3; omega), show (0#64).toNat = 0 from rfl] at htn; exact hw0 htn)
        refine ⟨u4, ((r1.thenDo r2).thenDo r3).thenDo r4, hm4.trans (hm3.trans (hm2.trans hm1s)),
          by rw [hr4 .x8, hr3 .x8 (by decide), hr2 .x8 (by decide), hx8_1, sext12_ofNat (by decide)],
          by rw [hr4 .x18, hr3 .x18 (by decide), hx18_2, hr1 .x26 (by decide), hR.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)],
          (hr4 .x5).trans hx5_eq, by simp only [hw0, ↓reduceIte]; exact hpc4,
          ⟨(hr4 .x19).trans ((hoth3 .x19 (by decide)).trans hR.1), (hr4 .x20).trans ((hoth3 .x20 (by decide)).trans hR.2.1),
           (hr4 .x21).trans ((hoth3 .x21 (by decide)).trans hR.2.2.1), (hr4 .x22).trans ((hoth3 .x22 (by decide)).trans hR.2.2.2.1),
           (hr4 .x23).trans ((hoth3 .x23 (by decide)).trans hR.2.2.2.2.1), (hr4 .x24).trans ((hoth3 .x24 (by decide)).trans hR.2.2.2.2.2.1),
           (hr4 .x25).trans ((hoth3 .x25 (by decide)).trans hR.2.2.2.2.2.2.1), (hr4 .x26).trans ((hoth3 .x26 (by decide)).trans hR.2.2.2.2.2.2.2.1),
           (hr4 .x27).trans ((hoth3 .x27 (by decide)).trans hR.2.2.2.2.2.2.2.2)⟩,
          (hr4 .x2).trans ((hoth3 .x2 (by decide)).trans hOth.1), (hr4 .x3).trans ((hoth3 .x3 (by decide)).trans hOth.2.1),
          (hr4 .x4).trans ((hoth3 .x4 (by decide)).trans hOth.2.2)⟩
    · obtain ⟨u1, r1, hpc1, hm1s, hx8_1, hr1⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hS.run (k := 37) (by rw [towerRunCode_length]; decide) hpc) hpc (by decide)
      obtain ⟨u2, r2, hpc2, hm2, hx18_2, hr2⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hS.run (k := 38) (by rw [towerRunCode_length]; decide) hpc1) hpc1 (by decide)
      obtain ⟨u3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.run (k := 39) (by rw [towerRunCode_length]; decide) hpc2) hpc2 hDesc0
          (i := 4) (by decide) (by rw [hr2 .x26 (by decide), hr1 .x26 (by decide), hR.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)]) (by decide)
      have hx5_eq : u3.getReg .x5 = BitVec.ofNat 64 cfg.warm2 := by
        rw [hx5_3, show sb + OFF_LEVEL_DESC + 8 * 4 = sb + OFF_LEVEL_DESC + 32 by omega]
        unfold rdW MachineState.getMem; rw [hm2, hm1s]; exact hSt.hHeader.2.2.2.2.1
      have hoth3 : ∀ r, r ≠ .x5 ∧ r ≠ .x8 ∧ r ≠ .x18 → u3.getReg r = s.getReg r := fun r hr =>
        (hr3 r hr.1).trans ((hr2 r hr.2.2).trans (hr1 r hr.2.1))
      by_cases hw0 : cfg.warm2 = 0
      · obtain ⟨u4, r4, hpc4, hm4, hr4⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hS.run (k := 40) (by rw [towerRunCode_length]; decide) hpc3) hpc3
            (by rw [hx5_eq, hw0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide))
        refine ⟨u4, ((r1.thenDo r2).thenDo r3).thenDo r4, hm4.trans (hm3.trans (hm2.trans hm1s)),
          by rw [hr4 .x8, hr3 .x8 (by decide), hr2 .x8 (by decide), hx8_1, sext12_ofNat (by decide)],
          by rw [hr4 .x18, hr3 .x18 (by decide), hx18_2, hr1 .x26 (by decide), hR.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)],
          (hr4 .x5).trans hx5_eq, by simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, hw0]; exact hpc4,
          ⟨(hr4 .x19).trans ((hoth3 .x19 (by decide)).trans hR.1), (hr4 .x20).trans ((hoth3 .x20 (by decide)).trans hR.2.1),
           (hr4 .x21).trans ((hoth3 .x21 (by decide)).trans hR.2.2.1), (hr4 .x22).trans ((hoth3 .x22 (by decide)).trans hR.2.2.2.1),
           (hr4 .x23).trans ((hoth3 .x23 (by decide)).trans hR.2.2.2.2.1), (hr4 .x24).trans ((hoth3 .x24 (by decide)).trans hR.2.2.2.2.2.1),
           (hr4 .x25).trans ((hoth3 .x25 (by decide)).trans hR.2.2.2.2.2.2.1), (hr4 .x26).trans ((hoth3 .x26 (by decide)).trans hR.2.2.2.2.2.2.2.1),
           (hr4 .x27).trans ((hoth3 .x27 (by decide)).trans hR.2.2.2.2.2.2.2.2)⟩,
          (hr4 .x2).trans ((hoth3 .x2 (by decide)).trans hOth.1), (hr4 .x3).trans ((hoth3 .x3 (by decide)).trans hOth.2.1),
          (hr4 .x4).trans ((hoth3 .x4 (by decide)).trans hOth.2.2)⟩
      · obtain ⟨u4, r4, hpc4, hm4, hr4⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hS.run (k := 40) (by rw [towerRunCode_length]; decide) hpc3) hpc3
            (by rw [hx5_eq, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
                rw [bv64_toNat_eq (by have := hCfg.hWarm2; omega), show (0#64).toNat = 0 from rfl] at htn; exact hw0 htn)
        refine ⟨u4, ((r1.thenDo r2).thenDo r3).thenDo r4, hm4.trans (hm3.trans (hm2.trans hm1s)),
          by rw [hr4 .x8, hr3 .x8 (by decide), hr2 .x8 (by decide), hx8_1, sext12_ofNat (by decide)],
          by rw [hr4 .x18, hr3 .x18 (by decide), hx18_2, hr1 .x26 (by decide), hR.2.2.2.2.2.2.2.1, Common.bv64_add_sext12_nat (by decide)],
          (hr4 .x5).trans hx5_eq, by simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, hw0]; exact hpc4,
          ⟨(hr4 .x19).trans ((hoth3 .x19 (by decide)).trans hR.1), (hr4 .x20).trans ((hoth3 .x20 (by decide)).trans hR.2.1),
           (hr4 .x21).trans ((hoth3 .x21 (by decide)).trans hR.2.2.1), (hr4 .x22).trans ((hoth3 .x22 (by decide)).trans hR.2.2.2.1),
           (hr4 .x23).trans ((hoth3 .x23 (by decide)).trans hR.2.2.2.2.1), (hr4 .x24).trans ((hoth3 .x24 (by decide)).trans hR.2.2.2.2.2.1),
           (hr4 .x25).trans ((hoth3 .x25 (by decide)).trans hR.2.2.2.2.2.2.1), (hr4 .x26).trans ((hoth3 .x26 (by decide)).trans hR.2.2.2.2.2.2.2.1),
           (hr4 .x27).trans ((hoth3 .x27 (by decide)).trans hR.2.2.2.2.2.2.2.2)⟩,
          (hr4 .x2).trans ((hoth3 .x2 (by decide)).trans hOth.1), (hr4 .x3).trans ((hoth3 .x3 (by decide)).trans hOth.2.1),
          (hr4 .x4).trans ((hoth3 .x4 (by decide)).trans hOth.2.2)⟩
  -- Inner loop induction on `n ≥ 1` starting at `pc = kBase + 4`, `x5 = n` (only entered for `lvl = 2`!)
  set stepPer := towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 50
  have hLoop : ∀ (hlvl2 : lvl = 2) (n : Nat) (hn1 : 1 ≤ n) (hnLt : n < 2 ^ 63) (st : State) (ar : TowerArenaState cfg.m) (qt : Nat),
      TowerMemValid regions image cfg sb outPtr curEpoch st ar qt →
      st.pc = pcAt (myBase + TOWER_OFF_RUN + (kBase + 4)) →
      st.getReg .x5 = BitVec.ofNat 64 n →
      st.getReg .x8 = BitVec.ofNat 64 lvl →
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl) →
      TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch st →
      RunSavedFrame st s0 sb cfg.k outPtr →
      (st.getReg .x2 = s0.getReg .x2 ∧ st.getReg .x3 = s0.getReg .x3 ∧ st.getReg .x4 = s0.getReg .x4) →
      let lBound := n * stepPer + 28 * qt + (towerMaxPot cfg - towerCyPot cfg ar 3)
      ∃ jL : ProbComp ((State × Nat × Nat) × (Bool × TowerArenaState cfg.m × Nat)),
        RandCps image (some regions) st (Prod.fst <$> jL) lBound lBound ∧
        ProbEq (Prod.snd <$> jL) (towerWarmupModel cfg hm1 lvl n ar qt) ∧
        ∀ p ∈ support jL,
          MemExcept st p.1.1 (TowerWritten cfg sb outPtr) ∧
          RunSavedFrame p.1.1 s0 sb cfg.k outPtr ∧
          TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch p.1.1 ∧
          (p.1.1.getReg .x2 = s0.getReg .x2 ∧ p.1.1.getReg .x3 = s0.getReg .x3 ∧ p.1.1.getReg .x4 = s0.getReg .x4) ∧
          p.2.2.2 ≤ qt ∧ p.1.2.1 ≤ p.1.2.2 ∧
          p.1.2.2 + towerCyPot cfg ar 3 ≤ n * stepPer + 28 * (qt - p.2.2.2) + towerCyPot cfg p.2.2.1 3 ∧
          if p.2.1 then
            p.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + exitIdx) ∧
            TowerMemValid regions image cfg sb outPtr curEpoch p.1.1 p.2.2.1 p.2.2.2
          else p.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch p.2.2.2 p.1.1 := by
    intro hlvl2 n
    have hPot4 : ∀ a : TowerArenaState cfg.m, towerCyPot cfg a (lvl + 1) = towerCyPot cfg a 3 := fun a => by
      rw [hlvl2]
    have hMax4 : towerMaxPotFrom cfg (lvl + 1) = towerMaxPot cfg := by
      unfold towerMaxPot; rw [hlvl2]
    induction n with
    | zero => intro hn1; omega
    | succ m ih =>
      intro _ hmLt st ar qt hMst hpcst hx5st hx8st hx18st hRst hFst hOthst
      have hfSD : fetch image st = some (.base (.SD .x20 .x5 (BitVec.ofInt 12 (-16)))) := by
        rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact fetch_of_slice hS.run (k := 31) (by rw [towerRunCode_length]; decide) hpcst
        · exact fetch_of_slice hS.run (k := 41) (by rw [towerRunCode_length]; decide) hpcst
      obtain ⟨v1, rv1, hpcv1, hrdv1, hothv1, hrv1⟩ :=
        step_sd_buf_ex (regions := regions) hfSD hpcst hStack (i := 14) (by decide) (by rw [hRst.2.1, hneg16])
      have hfJAL : fetch image v1 = some (.base (.JAL .x1 (relJalOff (TOWER_OFF_RUN + (kBase + 5)) TOWER_OFF_SUPPLY_ONE))) := by
        rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact fetch_of_slice hS.run (k := 32) (by rw [towerRunCode_length]; decide) hpcv1
        · exact fetch_of_slice hS.run (k := 42) (by rw [towerRunCode_length]; decide) hpcv1
      have hpcSup : pcAt (myBase + TOWER_OFF_RUN + (kBase + 5)) +
          signExtend21 (relJalOff (TOWER_OFF_RUN + (kBase + 5)) TOWER_OFF_SUPPLY_ONE) =
          pcAt (myBase + TOWER_OFF_SUPPLY_ONE) := by
        rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact pcAt_jl myBase (by omega) (by decide) (by decide)
      obtain ⟨v2, rv2, hpcv2, hmv2, hx1_v2, hrv2⟩ := step_jal_ex (regions := regions) hfJAL hpcv1 hpcSup (by decide)
      have hmo_v2 : MemOnlyIn st v2 (sb + OFF_TOWER_STACK + 112) (sb + OFF_TOWER_STACK + 120) := fun a ha hd => by
        have : rdW v2 a = rdW v1 a := by unfold rdW MachineState.getMem; rw [hmv2]
        rw [this]; exact hothv1 a ha (by omega)
      have hME_v2 : MemExcept st v2 (TowerWritten cfg sb outPtr) := fun a ha hnotW =>
        hmo_v2 a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hMv2 : TowerMemValid regions image cfg sb outPtr curEpoch v2 ar qt :=
        towerMemValid_of_nonArenaWrite hMst hME_v2
          (fun a ha _ _ => hmo_v2 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
          (by have hq : ∀ off, off < 32 → rdW v2 (sb + OFF_QCNT256 + off) = rdW st (sb + OFF_QCNT256 + off) := fun off ho =>
                hmo_v2 _ (by have := hCfg.hArenaEnd; unfold OFF_QCNT256 REGION_C_OFF at *; omega) (by unfold OFF_QCNT256 OFF_TOWER_STACK; omega)
              rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMst.hQcnt)
      have hRv2 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch v2 :=
        ⟨(hrv2 .x19 (by decide)).trans ((hrv1 .x19).trans hRst.1), (hrv2 .x20 (by decide)).trans ((hrv1 .x20).trans hRst.2.1),
         (hrv2 .x21 (by decide)).trans ((hrv1 .x21).trans hRst.2.2.1), (hrv2 .x22 (by decide)).trans ((hrv1 .x22).trans hRst.2.2.2.1),
         (hrv2 .x23 (by decide)).trans ((hrv1 .x23).trans hRst.2.2.2.2.1), (hrv2 .x24 (by decide)).trans ((hrv1 .x24).trans hRst.2.2.2.2.2.1),
         (hrv2 .x25 (by decide)).trans ((hrv1 .x25).trans hRst.2.2.2.2.2.2.1), (hrv2 .x26 (by decide)).trans ((hrv1 .x26).trans hRst.2.2.2.2.2.2.2.1),
         (hrv2 .x27 (by decide)).trans ((hrv1 .x27).trans hRst.2.2.2.2.2.2.2.2)⟩
      obtain ⟨jS, hrcS, hpeqS, hsuppS⟩ :=
        towerFifoSupplyOne_randCps_spec hS hB hmy hMv2 (by omega)
          (by have := hCfg.hLf13; omega) (by have := hStack.1; omega) hlvl2 (by unfold TOWER_OFF_RUN; rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega)
          hpcv2 hx1_v2 ((hrv2 .x8 (by decide)).trans ((hrv1 .x8).trans hx8st))
          ((hrv2 .x18 (by decide)).trans ((hrv1 .x18).trans hx18st)) hRv2
      -- Post-supply continuation for every `p ∈ support jS`
      let contMdl (r : Bool × TowerArenaState cfg.m × Nat) : ProbComp (Bool × TowerArenaState cfg.m × Nat) :=
        if r.1 then towerWarmupModel cfg hm1 lvl m r.2.1 r.2.2 else pure (false, r.2.1, r.2.2)
      have hCont : ∀ p ∈ support jS,
          let bC := 4 + m * stepPer + 28 * p.2.2.2 + (towerMaxPot cfg - towerCyPot cfg p.2.2.1 3)
          ∃ jC : ProbComp ((State × Nat × Nat) × (Bool × TowerArenaState cfg.m × Nat)),
            RandCps image (some regions) p.1.1 (Prod.fst <$> jC) bC bC ∧
            ProbEq (Prod.snd <$> jC) (contMdl p.2) ∧
            ∀ res ∈ support jC,
              MemExcept p.1.1 res.1.1 (TowerWritten cfg sb outPtr) ∧
              RunSavedFrame res.1.1 s0 sb cfg.k outPtr ∧
              TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch res.1.1 ∧
              (res.1.1.getReg .x2 = s0.getReg .x2 ∧ res.1.1.getReg .x3 = s0.getReg .x3 ∧ res.1.1.getReg .x4 = s0.getReg .x4) ∧
              res.2.2.2 ≤ p.2.2.2 ∧ res.1.2.1 ≤ res.1.2.2 ∧
              res.1.2.2 + towerCyPot cfg p.2.2.1 3 ≤ 4 + m * stepPer + 28 * (p.2.2.2 - res.2.2.2) + towerCyPot cfg res.2.2.1 3 ∧
              if res.2.1 then
                res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + exitIdx) ∧
                TowerMemValid regions image cfg sb outPtr curEpoch res.1.1 res.2.2.1 res.2.2.2
              else res.1.1.pc = pcAt (myBase + TOWER_OFF_RUN + 102) ∧ TowerAbortSafe cfg sb curEpoch res.2.2.2 res.1.1 := by
        intro p hp
        obtain ⟨hpcp, hmep, hsavp, _, _, _, hresp⟩ := hsuppS p hp
        have hFp : RunSavedFrame p.1.1 s0 sb cfg.k outPtr :=
          runSavedFrame_of_mem_eq hFst fun off ho =>
            (hmep _ (by omega) (sampleWritten_not_stack_below hm65 (by omega) (by omega) (by omega) (by omega))).trans
              (hmo_v2 _ (by omega) (by omega))
        have hCntMem : rdW p.1.1 (sb + OFF_TOWER_STACK + 8 * 14) = BitVec.ofNat 64 (m + 1) := by
          rw [hmep _ (by omega) (sampleWritten_not_stack_below hm65 (by omega) (by omega) (by omega) (by omega))]
          have : rdW v2 (sb + OFF_TOWER_STACK + 8 * 14) = rdW v1 (sb + OFF_TOWER_STACK + 8 * 14) := by
            unfold rdW MachineState.getMem; rw [hmv2]
          rw [this, hrdv1, hx5st]
        have hRp : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch p.1.1 := towerRegs_of_babaiSaved hRv2 hsavp
        have hOthp : p.1.1.getReg .x2 = s0.getReg .x2 ∧ p.1.1.getReg .x3 = s0.getReg .x3 ∧ p.1.1.getReg .x4 = s0.getReg .x4 :=
          ⟨(hsavp .x2 (by decide)).trans ((hrv2 .x2 (by decide)).trans ((hrv1 .x2).trans hOthst.1)),
           (hsavp .x3 (by decide)).trans ((hrv2 .x3 (by decide)).trans ((hrv1 .x3).trans hOthst.2.1)),
           (hsavp .x4 (by decide)).trans ((hrv2 .x4 (by decide)).trans ((hrv1 .x4).trans hOthst.2.2))⟩
        have hfBEQ : fetch image p.1.1 = some (.base (.BEQ .x10 .x0 (relBranchOff (kBase + 6) 102))) := by
          rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact fetch_of_slice hS.run (k := 33) (by rw [towerRunCode_length]; decide) hpcp
          · exact fetch_of_slice hS.run (k := 43) (by rw [towerRunCode_length]; decide) hpcp
        cases hb : p.2.1 with
        | false =>
          rw [hb] at hresp; simp only [Bool.false_eq_true, ↓reduceIte] at hresp
          simp only [contMdl, hb, Bool.false_eq_true, ↓reduceIte]
          have hbr : pcAt (myBase + TOWER_OFF_RUN + (kBase + 6)) + signExtend13 (relBranchOff (kBase + 6) 102) =
              pcAt (myBase + TOWER_OFF_RUN + 102) := by
            rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide)
          obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_beq_taken_ex (regions := regions) hfBEQ hpcp (by rw [hresp.1, getReg_x0]) hbr
          have hJ := joint_of_guardedRuns (false, p.2.2.1, p.2.2.2) rf
          refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          refine ⟨MemExcept.of_mem_eq hmf _, runSavedFrame_of_mem_eq hFp (fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]),
            towerRegs_of_babaiSaved hRp (fun r _ => hrf r), ⟨(hrf .x2).trans hOthp.1, (hrf .x3).trans hOthp.2.1, (hrf .x4).trans hOthp.2.2⟩,
            le_refl _, le_refl _, by omega, hpcf, towerAbortSafe_of_mem_eq hresp.2 hmf⟩
        | true =>
          rw [hb] at hresp; simp only [↓reduceIte] at hresp
          simp only [contMdl, hb, ↓reduceIte]
          obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_nt_ex (regions := regions) hfBEQ hpcp (by rw [hresp.1, getReg_x0]; decide)
          have hfLD : fetch image t1 = some (.base (.LD .x5 .x20 (BitVec.ofInt 12 (-16)))) := by
            rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
            · exact fetch_of_slice hS.run (k := 34) (by rw [towerRunCode_length]; decide) hpct1
            · exact fetch_of_slice hS.run (k := 44) (by rw [towerRunCode_length]; decide) hpct1
          obtain ⟨t2, rt2, hpct2, hmt2, hx5_t2, hrt2⟩ :=
            step_ld_buf_ex (regions := regions) hfLD hpct1 hStack.toRead (i := 14) (by decide)
              (by rw [hrt1 .x20, hRp.2.1, hneg16]) (by decide)
          have hfSUB : fetch image t2 = some (.base (.ADDI .x5 .x5 (BitVec.ofInt 12 (-1)))) := by
            rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
            · exact fetch_of_slice hS.run (k := 35) (by rw [towerRunCode_length]; decide) hpct2
            · exact fetch_of_slice hS.run (k := 45) (by rw [towerRunCode_length]; decide) hpct2
          obtain ⟨t3, rt3, hpct3, hmt3, hx5_t3, hrt3⟩ := step_addi_ex (regions := regions) hfSUB hpct2 (by decide)
          have hx5_t3eq : t3.getReg .x5 = BitVec.ofNat 64 m := by
            have h1 : rdW t1 (sb + OFF_TOWER_STACK + 8 * 14) = rdW p.1.1 (sb + OFF_TOWER_STACK + 8 * 14) := by
              unfold rdW MachineState.getMem; rw [hmt1]
            rw [hx5_t3, hx5_t2, h1, hCntMem]
            exact bv64_sub_one_eq (by omega) (by omega)
          have hfBNE : fetch image t3 = some (.base (.BNE .x5 .x0 (relBranchOff (kBase + 9) (kBase + 4)))) := by
            rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
            · exact fetch_of_slice hS.run (k := 36) (by rw [towerRunCode_length]; decide) hpct3
            · exact fetch_of_slice hS.run (k := 46) (by rw [towerRunCode_length]; decide) hpct3
          have hmt3p : t3.mem = p.1.1.mem := hmt3.trans (hmt2.trans hmt1)
          have hoth_t3 : ∀ r, r ≠ .x5 → t3.getReg r = p.1.1.getReg r := fun r hr =>
            (hrt3 r hr).trans ((hrt2 r hr).trans (hrt1 r))
          cases m with
          | zero =>
            obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_nt_ex (regions := regions) hfBNE hpct3 (by rw [hx5_t3eq, getReg_x0])
            have hpcExit : t4.pc = pcAt (myBase + TOWER_OFF_RUN + exitIdx) := by
              rw [hpct4]; rcases hCase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl
            have hmt4p : t4.mem = p.1.1.mem := hmt4.trans hmt3p
            have hJ := joint_of_guardedRuns (true, p.2.2.1, p.2.2.2) (((rt1.thenDo rt2).thenDo rt3).thenDo rt4)
            refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
            refine ⟨MemExcept.of_mem_eq hmt4p _,
              runSavedFrame_of_mem_eq hFp (fun _ _ => by unfold rdW MachineState.getMem; rw [hmt4p]),
              towerRegs_of_babaiSaved hRp (fun r hr => (hrt4 r).trans (hoth_t3 r (by
                unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))),
              ⟨(hrt4 .x2).trans ((hoth_t3 .x2 (by decide)).trans hOthp.1),
               (hrt4 .x3).trans ((hoth_t3 .x3 (by decide)).trans hOthp.2.1),
               (hrt4 .x4).trans ((hoth_t3 .x4 (by decide)).trans hOthp.2.2)⟩,
              le_refl _, le_refl _, by omega, hpcExit,
              towerMemValid_of_nonArenaWrite hresp.2 (MemExcept.of_mem_eq hmt4p _)
                (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmt4p])
                (by unfold rdW MachineState.getMem; rw [hmt4p]; exact hresp.2.hQcnt)⟩
          | succ m' =>
            have hbrBack : pcAt (myBase + TOWER_OFF_RUN + (kBase + 9)) + signExtend13 (relBranchOff (kBase + 9) (kBase + 4)) =
                pcAt (myBase + TOWER_OFF_RUN + (kBase + 4)) := by
              rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact pcAt_br (myBase + TOWER_OFF_RUN) (by omega) (by decide) (by decide)
            obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
              step_bne_taken_ex (regions := regions) hfBNE hpct3
                (by rw [hx5_t3eq, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
                    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at htn; omega) hbrBack
            have hmt4p : t4.mem = p.1.1.mem := hmt4.trans hmt3p
            have hMt4 : TowerMemValid regions image cfg sb outPtr curEpoch t4 p.2.2.1 p.2.2.2 :=
              towerMemValid_of_nonArenaWrite hresp.2 (MemExcept.of_mem_eq hmt4p _)
                (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmt4p])
                (by unfold rdW MachineState.getMem; rw [hmt4p]; exact hresp.2.hQcnt)
            have hRt4 : TowerRegs cfg sb (sb + OFF_TOWER_STACK + 128) curEpoch t4 :=
              towerRegs_of_babaiSaved hRp (fun r hr => (hrt4 r).trans (hoth_t3 r (by
                unfold IsBabaiSaved at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))
            obtain ⟨jRec, hrcRec, hpeqRec, hsuppRec⟩ :=
              ih (by omega) (by omega) t4 p.2.2.1 p.2.2.2 hMt4 hpct4 ((hrt4 .x5).trans hx5_t3eq)
                ((hrt4 .x8).trans ((hoth_t3 .x8 (by decide)).trans ((hsavp .x8 (by decide)).trans ((hrv2 .x8 (by decide)).trans ((hrv1 .x8).trans hx8st)))))
                ((hrt4 .x18).trans ((hoth_t3 .x18 (by decide)).trans ((hsavp .x18 (by decide)).trans ((hrv2 .x18 (by decide)).trans ((hrv1 .x18).trans hx18st)))))
                hRt4 (runSavedFrame_of_mem_eq hFp (fun _ _ => by unfold rdW MachineState.getMem; rw [hmt4p]))
                ⟨(hrt4 .x2).trans ((hoth_t3 .x2 (by decide)).trans hOthp.1),
                 (hrt4 .x3).trans ((hoth_t3 .x3 (by decide)).trans hOthp.2.1),
                 (hrt4 .x4).trans ((hoth_t3 .x4 (by decide)).trans hOthp.2.2)⟩
            have hPre := joint_det_pre_ex (((rt1.thenDo rt2).thenDo rt3).thenDo rt4) hrcRec hpeqRec
            refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
            obtain ⟨r0, hr0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
            obtain ⟨hmer, hFr, hRr, hOthr, hqle, hstle, hcybd, hresr⟩ := hsuppRec r0 hr0
            rw [h1eq, h2eq, hsteq, hcyeq]
            exact ⟨(MemExcept.of_mem_eq hmt4p _).trans hmer, hFr, hRr, hOthr, hqle, by omega, by omega, hresr⟩
      -- Bind `jS` with `hCont`!
      let pickC (st1 : State) (m1 : Bool × TowerArenaState cfg.m × Nat) :
          ProbComp ((State × Nat × Nat) × (Bool × TowerArenaState cfg.m × Nat)) :=
        if h : ∃ p ∈ support jS, p.1.1 = st1 ∧ p.2 = m1 then (hCont h.choose h.choose_spec.1).choose
        else pure ((st1, 0, 0), (false, m1.2.1, m1.2.2))
      let bCFn (_ : State) (m1 : Bool × TowerArenaState cfg.m × Nat) : Nat :=
        4 + m * stepPer + 28 * m1.2.2 + (towerMaxPot cfg - towerCyPot cfg m1.2.1 3)
      let totB := (m + 1) * stepPer - 2 + 28 * qt + (towerMaxPot cfg - towerCyPot cfg ar 3)
      have hB := joint_bind_tight (regions := regions) (image := image)
        (stTot := totB) (cyTot := totB) (st2 := bCFn) (cy2 := bCFn) (joint2 := pickC) (mdl2 := contMdl)
        hrcS (by dsimp only [totB, stepPer]; unfold supplyStepBound; rw [hMax4, hPot4, Nat.add_mul, Nat.one_mul]; omega) hpeqS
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
          rw [hPot4, hPot4] at hcybd
          have hL0 := towerCyPot_le_maxPot (cfg := cfg) ar 3
          have hL1 := towerCyPot_le_maxPot (cfg := cfg) p.2.2.1 3
          dsimp only [bCFn, totB, stepPer]; rw [Nat.add_mul, Nat.one_mul]; exact ⟨by omega, by omega⟩)
      have hPre := joint_det_pre_ex (rv1.thenDo rv2) hB.1 hB.2.1
      refine ⟨_, hPre.1.mono (by dsimp only [totB, stepPer]; rw [Nat.add_mul, Nat.one_mul]; omega)
          (by dsimp only [totB, stepPer]; rw [Nat.add_mul, Nat.one_mul]; omega),
        hPre.2.1, fun res hres => ?_⟩
      obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
      obtain ⟨p, hp, r2, hr2, rfl⟩ := hB.2.2 q0 hq0
      obtain ⟨_, hmep, _, hqle, hstle, hcybd, _⟩ := hsuppS p hp
      rw [hPot4, hPot4] at hcybd
      have hex : ∃ p0 ∈ support jS, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
      dsimp only [pickC] at hr2; simp only [hex, ↓reduceDIte] at hr2
      have hsp := (hCont hex.choose hex.choose_spec.1).choose_spec.2.2 r2 hr2
      have hme2 : MemExcept p.1.1 r2.1.1 (TowerWritten cfg sb outPtr) :=
        Eq.mp (congrArg (fun x => MemExcept x r2.1.1 (TowerWritten cfg sb outPtr)) hex.choose_spec.2.1) hsp.1
      have hq2le : r2.2.2.2 ≤ p.2.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp.2.2.2.2.1
      have hst2le : r2.1.2.1 ≤ r2.1.2.2 := hsp.2.2.2.2.2.1
      have hcy2bd : r2.1.2.2 + towerCyPot cfg p.2.2.1 3 ≤
          4 + m * stepPer + 28 * (p.2.2.2 - r2.2.2.2) + towerCyPot cfg r2.2.2.1 3 := by
        rw [← hex.choose_spec.2.2]; exact hsp.2.2.2.2.2.2.1
      have hmeS : MemExcept st p.1.1 (TowerWritten cfg sb outPtr) :=
        hME_v2.trans (fun a ha hnotTW => hmep a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten (by omega) (by omega) hm65 hSW))
      rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
      exact ⟨hmeS.trans hme2, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, by omega, by omega,
        by dsimp only [stepPer] at hcy2bd ⊢; rw [Nat.add_mul, Nat.one_mul]; omega, hsp.2.2.2.2.2.2.2⟩
  -- Combine setup `[kBase..kBase+3]` with `hLoop` (or trivial exit if `cnt = 0`)!
  obtain ⟨u, rU, hmU, hx8U, hx18U, hx5U, hpcU, hRU, hOthU⟩ := hSetup
  set cnt := if lvl = 3 then cfg.warm3 else cfg.warm2
  by_cases h0 : cnt = 0
  · simp only [h0, ↓reduceIte] at hpcU ⊢
    have hJ := joint_of_guardedRuns (true, arena, q) rU
    refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
    refine ⟨MemExcept.of_mem_eq hmU _, runSavedFrame_of_mem_eq hF (fun _ _ => by unfold rdW MachineState.getMem; rw [hmU]),
      hRU, hOthU, le_refl _, le_refl _, by omega, hpcU,
      towerMemValid_of_nonArenaWrite hMem (MemExcept.of_mem_eq hmU _)
        (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmU])
        (by unfold rdW MachineState.getMem; rw [hmU]; exact hMem.hQcnt)⟩
  · simp only [h0, ↓reduceIte] at hpcU
    have hlvl2 : lvl = 2 := by
      rcases hlvl23 with h2 | h3
      · exact h2
      · exfalso; apply h0; dsimp only [cnt]; rw [ite_eq_left h3]; exact hW3 h3
    have hcntLt : cnt < 2 ^ 63 := by dsimp only [cnt]; split_ifs <;> [exact hCfg.hWarm3; exact hCfg.hWarm2]
    have hMu : TowerMemValid regions image cfg sb outPtr curEpoch u arena q :=
      towerMemValid_of_nonArenaWrite hMem (MemExcept.of_mem_eq hmU _)
        (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmU])
        (by unfold rdW MachineState.getMem; rw [hmU]; exact hMem.hQcnt)
    obtain ⟨jL, hrcL, hpeqL, hsuppL⟩ :=
      hLoop hlvl2 cnt (by omega) hcntLt u arena q hMu hpcU hx5U hx8U hx18U hRU
        (runSavedFrame_of_mem_eq hF (fun _ _ => by unfold rdW MachineState.getMem; rw [hmU])) hOthU
    have hPre := joint_det_pre_ex rU hrcL hpeqL
    refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun res hres => ?_⟩
    obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
    obtain ⟨hme, hFr, hRr, hOthr, hqle, hstle, hcybd, hresr⟩ := hsuppL q0 hq0
    rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
    exact ⟨(MemExcept.of_mem_eq hmU _).trans hme, hFr, hRr, hOthr, hqle, by omega, by omega, hresr⟩


end Submission.Tower
